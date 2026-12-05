# block_checker_log_partial_read.ps1
# PreToolUse hook (Read, Grep) - DENIES a partial read of a file a checker under tools/verify wrote:
#   - Read with `offset` or `limit` on a registered file (a whole Read stays allowed);
#   - Grep whose `path` is a registered FILE (a Grep is a filter by construction).
#
# WHY. block_checker_truncation.ps1 sees Bash/PowerShell command strings only. Measured 2026-12-04:
# a checker run into a scratch log, then the Read tool with limit=2 on that log, returned two lines
# and no hook fired - settings.json had no Read or Grep matcher at all. The registry the Bash/
# PowerShell hook writes (checker_log_registry.ps1) is how this hook knows which files are checker
# output; see that file for where it lives and how matching fails closed.
#
# NOT AFFECTED: a whole Read of anything; a limited Read or a Grep of a file no checker wrote
# (build.log included, unless a checker's output was redirected into it); a Grep over a DIRECTORY.
#
# IT FAILS CLOSED: empty or unparseable input, or an unreadable registry when the call is partial,
# is DENIED.
#
# Controls: tools\verify\claude_hooks\test_block_checker_truncation.ps1 (the Read/Grep section).

$raw = [Console]::In.ReadToEnd()

function Deny([string]$reason) {
    $out = @{
        hookSpecificOutput = @{
            hookEventName            = 'PreToolUse'
            permissionDecision       = 'deny'
            permissionDecisionReason = $reason
        }
    }
    Write-Output ($out | ConvertTo-Json -Compress -Depth 5)
    exit 0
}

$GUIDANCE = @'
READ CHECKER OUTPUT WHOLE: the Read tool with no offset and no limit (allow_large: true if it is
big), or Get-Content <file> with no -Tail/-TotalCount and no filter after it. A green exit is not
"clean" - checkers exit 0 while printing warnings, counts and remedies, and the part a limit or a
pattern removes is exactly the part you were not already looking for. If the output is genuinely
too large to read whole, say so: that is a finding about the checker's reporting, not a licence to
sample it. If this file is NOT checker output (a reused name), write new output under a distinct name.
'@

if ([string]::IsNullOrWhiteSpace($raw)) {
    Deny "BLOCKED (fail-closed): the checker-log read hook received empty input and cannot tell what was requested.`n`n$GUIDANCE"
}
try { $data = ConvertFrom-Json -InputObject $raw -ErrorAction Stop } catch {
    Deny "BLOCKED (fail-closed): the checker-log read hook could not parse its input.`n`n$GUIDANCE"
}
if ($null -eq $data -or $null -eq $data.tool_input) {
    Deny "BLOCKED (fail-closed): the checker-log read hook found no tool_input.`n`n$GUIDANCE"
}
$tool = "$($data.tool_name)"
$ti = $data.tool_input

$target = $null; $what = $null
if ($tool -eq 'Grep') {
    $target = $ti.path
    if ([string]::IsNullOrWhiteSpace("$target")) { exit 0 }   # a search of the working directory
    $what = 'a Grep of'
} else {
    # Read (and any other file_path tool this matcher is pointed at): partial = offset or limit set.
    $partial = ($null -ne $ti.offset) -or ($null -ne $ti.limit)
    if (-not $partial) { exit 0 }
    $target = $ti.file_path
    if (-not ($target -is [string]) -or [string]::IsNullOrWhiteSpace($target)) {
        Deny "BLOCKED (fail-closed): a partial Read with no usable file_path; the hook cannot tell whether it cuts checker output.`n`n$GUIDANCE"
    }
    $what = "a Read with offset/limit (offset=$($ti.offset), limit=$($ti.limit)) of"
}
$target = "$target"

try {
    . (Join-Path $PSScriptRoot 'checker_log_registry.ps1')
    if ($null -ne $ti.zp_selftest_throw) { throw 'selftest seam' }
    $cwd = "$($data.cwd)"; if ([string]::IsNullOrWhiteSpace($cwd)) { $cwd = (Get-Location).Path }
    if ($tool -eq 'Grep') {
        $probe = $target
        if (-not [IO.Path]::IsPathRooted($probe)) { $probe = Join-Path $cwd $probe }
        if (Test-Path -LiteralPath $probe -PathType Container) { exit 0 }   # directory search: not covered
    }
    $REG = Read-CheckerLogRegistry
    if (-not $REG.Ok) {
        Deny "BLOCKED (fail-closed): the checker-log registry ($($REG.Path)) is unreadable ($($REG.Error)), so the hook cannot tell whether $target holds checker output. Read the file whole, or report the broken registry.`n`n$GUIDANCE"
    }
    $hit = Test-CheckerLogHit $target @($REG.Entries) $cwd @{} $true
} catch {
    Deny "BLOCKED (fail-closed): the checker-log read hook failed ($($_.Exception.Message)), so it cannot rule out a partial read of checker output.`n`n$GUIDANCE"
}
if (-not $hit) { exit 0 }

Deny @"
BLOCKED: $what a file a checker under tools/verify wrote ($target).

That file is in the checker-log registry ($($REG.Path)): a checker's output was redirected or piped
into it in an earlier tool call. Reading part of it is the same cut as `| Select-Object -First N`.

$GUIDANCE
"@
