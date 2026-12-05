# checker_log_registry.ps1 - the CHECKER-LOG REGISTRY, dot-sourced by two PreToolUse hooks:
#   block_checker_truncation.ps1        (Bash / PowerShell) WRITES an entry for every file a checker's
#                                        output was redirected or piped into, in a call it ALLOWED;
#                                        and DENIES a later call that reads a registered file
#                                        through anything but a whole read.
#   block_checker_log_partial_read.ps1  (Read / Grep) DENIES a Read with offset/limit, or a Grep, on a
#                                        registered file.
#
# WHY A REGISTRY. A hook sees ONE command string. "Run the checker into a log" and "read the log's
# first three lines" are two separate tool calls, and each string is clean on its own. Measured
# 2026-12-04: both calls were allowed, and so was a Read with limit=2 on the same log. The only way
# for call B to know what call A wrote is state that outlives call A - this file.
#
# WHERE. Outside the repository, per machine: $env:LOCALAPPDATA\ZeroParadox\checker_logs.jsonl, one
# JSON object per line. ZP_CHECKER_LOG_REGISTRY overrides the path; the control suite uses that to
# run every row against a private registry. An agent cannot set it for a hook: a hook's environment
# comes from the harness, not from the agent's command (shell state does not persist across calls).
#
# MATCHING FAILS CLOSED. An entry carries the resolved absolute path when the spelling could be
# resolved ($env:X, %X%, ~, $HOME, a `$v = '...'` assignment earlier in the same command, a relative
# path against the call's cwd when the command never changes directory) and ALWAYS its leaf name. A
# read matches an entry when both paths resolve and are equal; when either side did not resolve, the
# LEAF decides; a wildcard read matches by leaf pattern. So a re-spelled path cannot escape, and the
# price is a false deny on an unrelated file that happens to share a checker log's name - read it
# whole, or name your logs distinctly.
#
# AN UNREADABLE REGISTRY IS NOT AN EMPTY ONE (R-ZERONULL). Read-CheckerLogRegistry returns
# Ok = $false on an I/O error or a malformed line, and both hooks then fail closed. A MISSING file is
# an empty registry: nothing has been recorded yet.

function Get-CheckerLogRegistryPath {
    if ($env:ZP_CHECKER_LOG_REGISTRY) { return $env:ZP_CHECKER_LOG_REGISTRY }
    $base = $env:LOCALAPPDATA
    if (-not $base) { $base = [IO.Path]::GetTempPath() }
    return (Join-Path $base 'ZeroParadox\checker_logs.jsonl')
}

function Read-CheckerLogRegistry {
    $p = Get-CheckerLogRegistryPath
    $res = @{ Ok = $true; Exists = $false; Entries = @(); Error = ''; Path = $p }
    if (-not (Test-Path -LiteralPath $p)) { return $res }
    $res.Exists = $true
    for ($attempt = 0; $attempt -lt 3; $attempt++) {
        try {
            $lines = [IO.File]::ReadAllLines($p)
            $list = New-Object System.Collections.Generic.List[object]
            foreach ($ln in $lines) {
                if ([string]::IsNullOrWhiteSpace($ln)) { continue }
                $o = ConvertFrom-Json -InputObject $ln -ErrorAction Stop
                if ($null -eq $o -or -not ($o.leaf -is [string]) -or [string]::IsNullOrWhiteSpace($o.leaf)) { throw "malformed entry: $ln" }
                $list.Add(@{ Full = "$($o.full)"; Leaf = "$($o.leaf)" })
            }
            $res.Entries = $list.ToArray(); $res.Ok = $true; $res.Error = ''
            return $res
        } catch {
            # A concurrent append can be caught half-written; retry before calling it unreadable.
            $res.Ok = $false; $res.Error = "$($_.Exception.Message)"
            Start-Sleep -Milliseconds 60
        }
    }
    return $res
}

# Appends entries (each @{ Full; Leaf; Spelling }) not already present. Throws on failure, so a caller
# inside a try fails closed.
function Add-CheckerLogRegistryEntries($entries, $existing, [string]$session) {
    $p = Get-CheckerLogRegistryPath
    $dir = Split-Path -Parent $p
    if (-not (Test-Path -LiteralPath $dir)) { New-Item -ItemType Directory -Path $dir -Force | Out-Null }
    $sb = New-Object System.Text.StringBuilder
    $seen = New-Object System.Collections.Generic.HashSet[string]
    foreach ($e in @($existing)) { [void]$seen.Add("$($e.Full)|$($e.Leaf)") }
    foreach ($e in @($entries)) {
        $key = "$($e.Full)|$($e.Leaf)"
        if (-not $seen.Add($key)) { continue }
        $line = @{ full = "$($e.Full)"; leaf = "$($e.Leaf)"; spelling = "$($e.Spelling)"; session = $session;
                   ts = (Get-Date).ToUniversalTime().ToString('o') } | ConvertTo-Json -Compress
        [void]$sb.Append($line).Append("`n")
    }
    if ($sb.Length -eq 0) { return }
    $bytes = (New-Object Text.UTF8Encoding($false)).GetBytes($sb.ToString())
    $last = $null
    for ($attempt = 0; $attempt -lt 5; $attempt++) {
        try {
            $fs = New-Object IO.FileStream($p, [IO.FileMode]::Append, [IO.FileAccess]::Write, [IO.FileShare]::Read)
            try { $fs.Write($bytes, 0, $bytes.Length) } finally { $fs.Dispose() }
            return
        } catch { $last = $_; Start-Sleep -Milliseconds 60 }
    }
    throw "could not append to the checker-log registry $p ($($last.Exception.Message))"
}

function Get-PathLeaf([string]$s) {
    $t = $s.Trim().TrimEnd('\', '/')
    return (($t -split '[\\/]')[-1]).ToLowerInvariant()
}

# Expands the spellings a hook can expand without running anything. Returns $null when any part is
# left unresolved - the caller then falls back to the leaf.
function Resolve-SpelledPath([string]$spelling, [string]$cwd, $vars, [bool]$cwdStable) {
    if ([string]::IsNullOrWhiteSpace($spelling)) { return $null }
    $s = $spelling.Trim()
    if ($s -match '^-[A-Za-z]+:(.+)$') { $s = $Matches[1] }
    if ($s -match '^/([a-zA-Z])(/.*)?$') { $s = $Matches[1] + ':' + $(if ($Matches[2]) { $Matches[2] } else { '\' }) }
    if ($s -match '^~([\\/].*)?$') { $s = "$env:USERPROFILE" + $Matches[1] }
    $out = New-Object System.Text.StringBuilder
    $i = 0
    while ($i -lt $s.Length) {
        $c = $s[$i]
        if ($c -eq '%') {
            $j = $s.IndexOf('%', $i + 1)
            if ($j -gt $i + 1 -and $s.Substring($i + 1, $j - $i - 1) -match '^\w+$') {
                $v = [Environment]::GetEnvironmentVariable($s.Substring($i + 1, $j - $i - 1))
                if ($null -eq $v) { return $null }
                [void]$out.Append($v); $i = $j + 1; continue
            }
        }
        if ($c -eq '$') {
            $m = [regex]::Match($s.Substring($i), '^\$(\{(?<n>[^}]+)\}|(?<n>env:\w+|\w+))')
            if (-not $m.Success) { return $null }
            $name = $m.Groups['n'].Value
            $v = $null
            if ($name -match '(?i)^env:(\w+)$') { $v = [Environment]::GetEnvironmentVariable($Matches[1]) }
            elseif ($null -ne $vars -and $vars.ContainsKey($name.ToLowerInvariant())) { $v = $vars[$name.ToLowerInvariant()] }
            elseif ($name -ieq 'HOME') { $v = "$env:USERPROFILE" }
            elseif ($name -ieq 'PWD') { if ($cwdStable) { $v = $cwd } }
            elseif ($name -match '^(TEMP|TMP|USERPROFILE|LOCALAPPDATA|APPDATA)$') { $v = [Environment]::GetEnvironmentVariable($name) }
            if ([string]::IsNullOrEmpty($v)) { return $null }
            [void]$out.Append($v); $i += $m.Length; continue
        }
        if ($c -eq '(' -or $c -eq '`') { return $null }
        [void]$out.Append($c); $i++
    }
    $r = $out.ToString()
    if ($r -match '^/([a-zA-Z])(/.*)?$') { $r = $Matches[1] + ':' + $(if ($Matches[2]) { $Matches[2] } else { '\' }) }
    if ($r -match '[*?\[]') { return $null }
    if (-not [IO.Path]::IsPathRooted($r) -or $r -match '^[\\/][^\\/]') {
        if (-not $cwdStable -or [string]::IsNullOrWhiteSpace($cwd)) { return $null }
        $r = Join-Path $cwd $r
    }
    try { $full = [IO.Path]::GetFullPath($r) } catch { return $null }
    return $full.ToLowerInvariant()
}

# Does the spelled path name a registered checker log?
function Test-CheckerLogHit([string]$spelling, $entries, [string]$cwd, $vars, [bool]$cwdStable) {
    if ([string]::IsNullOrWhiteSpace($spelling) -or @($entries).Count -eq 0) { return $false }
    $leaf = Get-PathLeaf $spelling
    $wild = $spelling -match '[*?]'
    $full = $null
    if (-not $wild) { $full = Resolve-SpelledPath $spelling $cwd $vars $cwdStable }
    if ($null -ne $full) { $leaf = Get-PathLeaf $full }
    if ($leaf -match '^\$' -or $leaf -eq '') { return $false }
    foreach ($e in @($entries)) {
        if ($wild) { if ($e.Leaf -like $leaf) { return $true }; continue }
        if ($null -ne $full -and $e.Full) { if ($e.Full -eq $full) { return $true }; continue }
        if ($e.Leaf -eq $leaf) { return $true }
    }
    return $false
}
