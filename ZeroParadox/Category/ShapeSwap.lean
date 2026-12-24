import ZeroParadox.Category.ChoicePerCarrier

/-!
# Exchanging two subsets without excluded middle: when the exchange undoes itself

## Engineer's Take

I've always thought that what we were lacking was some kind of an operator for how zero and infinity
can swap places. That's from back at the very beginning of the project. My understanding has grown as
the project has.

---

## Formal Overview (AI-assisted)

`swapCol A B` is the transposition of two subsets `A` and `B` in the powerset of a type, written with and, or, not and `Same`.
Excluded middle, its weak form and WLPO: hypotheses, conclusions or sides of an iff. Tables: `ZeroParadox/Category/ShapeSwap.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.ShapeSwap

open PerCarrier

/-! ## § I. The exchange -/

/-- `Statement:` `p`, or `q`, or neither. -/
def ThreeWay (p q : Prop) : Prop := p ∨ q ∨ (¬ p ∧ ¬ q)

/-- `Statement:` if `p` and `q` are each decided, one of the three holds. -/
theorem threeWay_of_decided {p q : Prop} (hp : p ∨ ¬ p) (hq : q ∨ ¬ q) : ThreeWay p q :=
  hp.elim Or.inl fun np => hq.elim (fun k => Or.inr (Or.inl k)) fun nq => Or.inr (Or.inr ⟨np, nq⟩)

/-- `Statement:` for `p` and `q` that exclude each other, one of the three holds iff both are decided. -/
theorem threeWay_iff_decided {p q : Prop} (h : p → ¬ q) :
    ThreeWay p q ↔ (p ∨ ¬ p) ∧ (q ∨ ¬ q) := by
  refine ⟨?_, fun k => threeWay_of_decided k.1 k.2⟩
  rintro (hp | hq | ⟨np, nq⟩)
  · exact ⟨Or.inl hp, Or.inr (h hp)⟩
  · exact ⟨Or.inr fun hp => h hp hq, Or.inl hq⟩
  · exact ⟨Or.inr np, Or.inr nq⟩

section Col
variable {X : Type*}

/-- `Statement:` `E` and `F` have the same members. -/
def Same (E F : X → Prop) : Prop := ∀ x, E x ↔ F x

/-- `Statement:` `Same` is symmetric. -/
theorem Same.symm {E F : X → Prop} (h : Same E F) : Same F E := fun x => (h x).symm

/-- `Statement:` `Same` is transitive. -/
theorem Same.trans {E F G : X → Prop} (h : Same E F) (k : Same F G) : Same E G :=
  fun x => (h x).trans (k x)

/-- `Statement:` `E` is the empty subset iff it has no member. -/
theorem same_empty_iff (E : X → Prop) : Same E (fun _ => False) ↔ ∀ x, ¬ E x :=
  ⟨fun h x k => (h x).1 k, fun h x => ⟨h x, False.elim⟩⟩

/-- `Statement:` `x` is a member iff `E x` and `E` is neither `A` nor `B`, or `E` is `A` and `B x`, or `E` is `B` and `A x`. -/
def swapCol (A B E : X → Prop) : X → Prop := fun x =>
  (E x ∧ ¬ Same E A ∧ ¬ Same E B) ∨ (Same E A ∧ B x) ∨ (Same E B ∧ A x)

/-- `Statement:` exchanging `A` and `B` twice gives `E` back. -/
abbrev UndoesAt (A B E : X → Prop) : Prop := Same (swapCol A B (swapCol A B E)) E

variable {A B E F : X → Prop}

/-- `Statement:` `A` goes to `B`. -/
theorem swapCol_left (h : Same E A) : Same (swapCol A B E) B := fun x =>
  ⟨fun k => k.elim (fun k => absurd h k.2.1)
     (fun k => k.elim And.right fun k => (k.1 x).1 ((h x).2 k.2)),
   fun k => Or.inr (Or.inl ⟨h, k⟩)⟩

/-- `Statement:` `B` goes to `A`. -/
theorem swapCol_right (h : Same E B) : Same (swapCol A B E) A := fun x =>
  ⟨fun k => k.elim (fun k => absurd h k.2.2)
     (fun k => k.elim (fun k => (k.1 x).1 ((h x).2 k.2)) And.right),
   fun k => Or.inr (Or.inr ⟨h, k⟩)⟩

/-- `Statement:` a subset that is neither `A` nor `B` stays. -/
theorem swapCol_neither (h : ¬ Same E A ∧ ¬ Same E B) : Same (swapCol A B E) E := fun _ =>
  ⟨fun k => k.elim And.left (fun k => k.elim (fun k => absurd k.1 h.1) fun k => absurd k.1 h.2),
   fun k => Or.inl ⟨k, h⟩⟩

/-- `Statement:` `swapCol A B` respects `Same`. -/
theorem swapCol_congr (h : Same E F) : Same (swapCol A B E) (swapCol A B F) := fun x =>
  have t : ∀ G : X → Prop, Same E G ↔ Same F G := fun _ => ⟨h.symm.trans, h.trans⟩
  or_congr (and_congr (h x) (and_congr (not_congr (t A)) (not_congr (t B))))
    (or_congr (and_congr (t A) Iff.rfl) (and_congr (t B) Iff.rfl))

-- Statement: the order of the two subsets does not matter.
example (A B E : X → Prop) : Same (swapCol A B E) (swapCol B A E) := fun _ =>
  or_congr (and_congr Iff.rfl and_comm) or_comm

/-! ## § II. The criterion at one subset -/

/-- `Statement:` if `E` is `A`, or `B`, or neither, the exchange undoes itself at `E`. -/
theorem inv_of_threeWay (h : ThreeWay (Same E A) (Same E B)) :
    UndoesAt A B E := by
  rcases h with h | h | h
  · exact (swapCol_right (swapCol_left h)).trans h.symm
  · exact (swapCol_left (swapCol_right h)).trans h.symm
  · have e := swapCol_neither h
    exact (swapCol_neither ⟨fun k => h.1 (e.symm.trans k), fun k => h.2 (e.symm.trans k)⟩).trans e

/-- `Statement:` a member of the exchanged subset settles whether `E` is `A`, `B` or neither. -/
theorem threeWay_of_mem {x : X} (h : swapCol A B E x) : ThreeWay (Same E A) (Same E B) :=
  h.elim (fun k => Or.inr (Or.inr k.2)) fun k => k.elim (fun k => Or.inl k.1)
    fun k => Or.inr (Or.inl k.1)

/-- `Statement:` for inhabited `A` and `B`: the exchange undoes itself at `E` iff, if `E` has a member, `E` is
`A`, or `B`, or neither. -/
theorem inv_iff_inhabited (hA : ∃ a, A a) (hB : ∃ b, B b) :
    UndoesAt A B E ↔ ((∃ x, E x) → ThreeWay (Same E A) (Same E B)) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have key : ∀ x, swapCol A B (swapCol A B E) x → ThreeWay (Same E A) (Same E B) := by
    rintro x (h | h | h)
    · exact threeWay_of_mem h.1
    · exact threeWay_of_mem ((h.1 a).2 ha)
    · exact threeWay_of_mem ((h.1 b).2 hb)
  exact ⟨fun H ⟨x, hx⟩ => key x ((H x).2 hx), fun H x =>
    ⟨fun h => (inv_of_threeWay (key x h) x).1 h, fun h => (inv_of_threeWay (H ⟨x, h⟩) x).2 h⟩⟩

/-- `Statement:` for `A` empty: the exchange undoes itself at `E` iff "`E` is `B`" is `¬¬`-stable and, if `E` has
a member, decided. -/
theorem inv_iff_empty (hA : ∀ x, ¬ A x) :
    UndoesAt A B E ↔
      ((¬¬ Same E B → Same E B) ∧ ((∃ x, E x) → Same E B ∨ ¬ Same E B)) := by
  constructor
  · intro H
    have stab : ¬¬ Same E B → Same E B := fun hnn x => by
      constructor
      · intro hx
        rcases (H x).2 hx with k | k | k
        · rcases k.1 with j | j | j
          · exact absurd j.2.2 hnn
          · exact j.2
          · exact absurd j.2 (hA x)
        · exact k.2
        · exact absurd k.2 (hA x)
      · intro hb
        refine (H x).1 (Or.inr (Or.inl ⟨fun y => ⟨fun s => ?_, fun a => absurd a (hA y)⟩, hb⟩))
        rcases s with j | j | j
        · exact absurd j.2.2 hnn
        · exact absurd (fun e : Same E B => hA y ((j.1 y).1 ((e y).2 j.2))) hnn
        · exact j.2
    refine ⟨stab, fun ⟨x, hx⟩ => ?_⟩
    rcases (H x).2 hx with k | k | k
    · rcases k.1 with j | j | j
      · exact Or.inr j.2.2
      · exact absurd ((j.1 x).1 hx) (hA x)
      · exact Or.inl j.1
    · exact Or.inl (stab fun hn => hA x ((k.1 x).1
        (Or.inl ⟨hx, fun e => hA x ((e x).1 hx), hn⟩)))
    · exact absurd k.2 (hA x)
  · rintro ⟨stab, dec⟩ x
    have go : (∃ y, E y) → UndoesAt A B E := fun ⟨y, hy⟩ =>
      inv_of_threeWay ((dec ⟨y, hy⟩).elim (fun h => Or.inr (Or.inl h))
        fun h => Or.inr (Or.inr ⟨fun e => hA y ((e y).1 hy), h⟩))
    refine ⟨fun k => ?_, fun hx => (go ⟨x, hx⟩ x).2 hx⟩
    rcases k with k | k | k
    · rcases k.1 with j | j | j
      · exact j.1
      · exact absurd (swapCol_left j.1) k.2.2
      · exact absurd j.2 (hA x)
    · refine (stab fun hn => ?_ : Same E B) x |>.2 k.2
      have hE : ∀ y, ¬ E y := fun y hy => hA y ((k.1 y).1
        (Or.inl ⟨hy, fun e => hA y ((e y).1 hy), hn⟩))
      exact hA x ((k.1 x).1 (Or.inr (Or.inl ⟨fun y => ⟨fun h => absurd h (hE y), fun h => absurd h (hA y)⟩, k.2⟩)))
    · exact absurd k.2 (hA x)

end Col

/-! ## § III. The law at every subset, and what each implication costs -/

section Total
variable {X : Type*} {A B : X → Prop}

/-- `Statement:` excluded middle, assumed, gives the law at every subset. -/
theorem inv_of_em (em : ExcludedMiddle) (E : X → Prop) : UndoesAt A B E :=
  inv_of_threeWay (threeWay_of_decided (em _) (em _))

/-- `Statement:` for `A` empty and `B` inhabited: the law at every subset gives excluded middle (left to
right), and excluded middle, assumed, gives the law (right to left). -/
theorem total_empty_iff_em (hA : ∀ x, ¬ A x) (hB : ∃ b, B b) :
    (∀ E : X → Prop, UndoesAt A B E) ↔ ExcludedMiddle := by
  refine ⟨fun H => em_of_dne fun q hnn => ?_, fun em => inv_of_em em⟩
  have s := ((inv_iff_empty hA).1 (H fun x => B x ∧ q)).1
    (fun hn => hnn fun hq => hn fun x => ⟨And.left, fun h => ⟨h, hq⟩⟩)
  exact hB.elim fun b hb => ((s b).2 hb).2

/-- `Statement:` for `{a}` and `{b}`, `a ≠ b`, equality with `a` and with `b` decided: the law at every subset
gives weak excluded middle (left to right), and weak excluded middle, assumed, gives the law (right to left). -/
theorem total_singletons_iff_wem {a b : X} (hab : a ≠ b)
    (ia : ∀ x : X, x = a ∨ x ≠ a) (ib : ∀ x : X, x = b ∨ x ≠ b) :
    (∀ E : X → Prop, UndoesAt (· = a) (· = b) E) ↔ WeakExcludedMiddle := by
  constructor
  · intro H r
    rcases (inv_iff_inhabited (A := (· = a)) (B := (· = b)) ⟨a, rfl⟩ ⟨b, rfl⟩).1
      (H fun x => x = a ∨ (x = b ∧ r))
      ⟨a, Or.inl rfl⟩ with t | t | t
    · exact Or.inl fun hr => hab ((t b).1 (Or.inr ⟨rfl, hr⟩)).symm
    · exact absurd ((t a).1 (Or.inl rfl)) hab
    · exact Or.inr fun hr => t.1 fun _ => ⟨fun k => k.elim id fun k => absurd k.2 hr, Or.inl⟩
  · intro wem E
    refine (inv_iff_inhabited (A := (· = a)) (B := (· = b)) ⟨a, rfl⟩ ⟨b, rfl⟩).2 fun ⟨x, hx⟩ => ?_
    have dec : ∀ c : X, (∀ y : X, y = c ∨ y ≠ c) → Same E (· = c) ∨ ¬ Same E (· = c) := fun c ic =>
      (wem (Same E (· = c))).elim Or.inr fun hnn => Or.inl (by
        have all : ∀ y, E y → y = c := fun y hy =>
          (ic y).elim id fun hn => absurd (fun k => hn ((k y).1 hy)) hnn
        exact fun y => ⟨all y, fun hy => by rw [show y = c from hy, ← all x hx]; exact hx⟩)
    exact threeWay_of_decided (dec a ia) (dec b ib)

/-- `Statement:` for `{a}` and `{b}`, `a ≠ b`: if the law holds at every subset, equality with `a` is decided. -/
theorem isolated_of_total_singletons {a b : X} (hab : a ≠ b)
    (H : ∀ E : X → Prop, UndoesAt (· = a) (· = b) E) (x : X) : x = a ∨ x ≠ a := by
  rcases (inv_iff_inhabited (A := (· = a)) (B := (· = b)) ⟨a, rfl⟩ ⟨b, rfl⟩).1 (H (· = x))
    ⟨x, rfl⟩ with t | t | t
  · exact Or.inl ((t x).1 rfl)
  · exact Or.inr fun e => hab (e.symm.trans ((t x).1 rfl))
  · exact Or.inr fun e => t.1 fun _ => by rw [e]

/-- `Statement:` for `{a}` and `{b}`, `a ≠ b`: the law at every subset gives that equality with `a` and with `b`
is decided and weak excluded middle holds (left to right); these three, assumed, give the law (right to left). -/
theorem total_singletons_iff {a b : X} (hab : a ≠ b) :
    (∀ E : X → Prop, UndoesAt (· = a) (· = b) E) ↔
      (∀ x : X, x = a ∨ x ≠ a) ∧ (∀ x : X, x = b ∨ x ≠ b) ∧ WeakExcludedMiddle := by
  refine ⟨fun H => ?_, fun h => (total_singletons_iff_wem hab h.1 h.2.1).2 h.2.2⟩
  have sy : ∀ F : X → Prop, Same (swapCol (· = b) (· = a) F) (swapCol (· = a) (· = b) F) :=
    fun _ _ => or_congr (and_congr Iff.rfl and_comm) or_comm
  have ia := isolated_of_total_singletons hab H
  have ib := isolated_of_total_singletons hab.symm fun E =>
    (sy _).trans ((swapCol_congr (sy E)).trans (H E))
  exact ⟨ia, ib, (total_singletons_iff_wem hab ia ib).1 H⟩

/-- `Statement:` for `A` with two different points and `B` inhabited: the law at every subset gives excluded middle
(left to right), and excluded middle, assumed, gives the law (right to left). -/
theorem total_twoPoint_iff_em {a a' : X} (haa : a' ≠ a) (ha : A a) (ha' : A a')
    (hB : ∃ b, B b) : (∀ E : X → Prop, UndoesAt A B E) ↔ ExcludedMiddle := by
  refine ⟨fun H r => ?_, fun em => inv_of_em em⟩
  have full : ∀ c, r → Same (fun x => A x ∧ (x = c ∨ r)) A :=
    fun _ hr _ => ⟨And.left, fun h => ⟨h, Or.inr hr⟩⟩
  have crit := fun c (hc : A c) => (inv_iff_inhabited ⟨a, ha⟩ hB).1
    (H fun x => A x ∧ (x = c ∨ r)) ⟨c, hc, Or.inl rfl⟩
  rcases crit a ha with t | t | t
  · exact Or.inl (((t a').2 ha').2.resolve_left haa)
  · rcases crit a' ha' with u | u | u
    · exact Or.inl (((u a).2 ha).2.resolve_left haa.symm)
    · exact Or.inl (((u a).2 ((t a).1 ⟨ha, Or.inl rfl⟩)).2.resolve_left haa.symm)
    · exact Or.inr fun hr => u.1 (full a' hr)
  · exact Or.inr fun hr => t.1 (full a hr)

/-- `Statement:` for inhabited `A` and `B`: if at every `E` where the exchange undoes itself "`E` is `A`" is
`¬¬`-stable, excluded middle holds. -/
theorem em_of_inv_imp_stable (hA : ∃ a, A a) (hB : ∃ b, B b)
    (H : ∀ E : X → Prop, UndoesAt A B E → ¬¬ Same E A → Same E A) : ExcludedMiddle :=
  em_of_dne fun q hnn => by
    have e : q → Same (fun x => A x ∧ q) A := fun hq _ => ⟨And.left, fun h => ⟨h, hq⟩⟩
    have s := H (fun x => A x ∧ q) ((inv_iff_inhabited hA hB).2 fun ⟨_, hx⟩ => Or.inl (e hx.2))
      fun hn => hnn fun hq => hn (e hq)
    exact hA.elim fun a ha => ((s a).2 ha).2

end Total

/-- `Statement:` for `∅` and `{b}`, with a point `c ≠ b`: "if `E` is `{b}` is `¬¬`-stable, the law holds at `E`",
for every `E`, gives weak excluded middle (left to right); weak excluded middle, assumed, gives it (right to left). -/
theorem stable_imp_inv_iff_wem {X : Type*} {b c : X} (hcb : c ≠ b) :
    (∀ E : X → Prop, (¬¬ Same E (· = b) → Same E (· = b)) → UndoesAt (fun _ => False) (· = b) E)
      ↔ WeakExcludedMiddle := by
  have crit := fun E : X → Prop => inv_iff_empty (A := fun _ : X => False) (B := fun x => x = b)
    (E := E) (fun _ => id)
  constructor
  · intro H q
    have r : Same (fun x => x = b ∨ (x = c ∧ q)) (· = b) ↔ ¬ q :=
      ⟨fun s hq => hcb ((s c).1 (Or.inr ⟨rfl, hq⟩)),
       fun hn _ => ⟨fun h => h.elim id fun h => absurd h.2 hn, Or.inl⟩⟩
    exact (((crit _).1 (H _ fun hnn => r.2 fun hq => hnn fun s => r.1 s hq)).2
      ⟨b, Or.inl rfl⟩).imp r.1 fun h hn => h (r.2 hn)
  · intro wem E st
    exact (crit E).2 ⟨st, fun _ => (wem (Same E (· = b))).elim Or.inr fun h => Or.inl (st h)⟩

/-- `Statement:` for `∅` and `{b}`: "if the law holds at `E`, whether `E` is `{b}` is decided", for every `E`,
gives weak excluded middle (left to right); weak excluded middle, assumed, gives it (right to left). -/
theorem inv_imp_dec_iff_wem {X : Type*} (b : X) :
    (∀ E : X → Prop, UndoesAt (fun _ => False) (· = b) E → Same E (· = b) ∨ ¬ Same E (· = b))
      ↔ WeakExcludedMiddle := by
  have crit := fun E : X → Prop => inv_iff_empty (A := fun _ : X => False) (B := fun x => x = b)
    (E := E) (fun _ => id)
  constructor
  · intro H q
    have r : Same (fun x => x = b ∧ ¬ q) (· = b) ↔ ¬ q :=
      ⟨fun s => ((s b).2 rfl).2, fun hn _ => ⟨And.left, fun h => ⟨h, hn⟩⟩⟩
    exact (H _ ((crit _).2 ⟨fun hnn => r.2 fun hq => hnn fun s => r.1 s hq,
      fun ⟨_, hx⟩ => Or.inl (r.2 hx.2)⟩)).imp r.1 fun h hn => h (r.2 hn)
  · intro wem E h
    exact (wem (Same E (· = b))).elim Or.inr fun k => Or.inl (((crit E).1 h).1 k)

/-- `Statement:` for a decidable `p`, `c = true ↔ p` iff `c != decide p` is `false`. -/
theorem eq_true_iff_iff_bne (c : Bool) (p : Prop) [d : Decidable p] :
    (c = true ↔ p) ↔ (c != decide p) = false := by
  cases c <;> cases d with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

/-- `Statement:` for `∅` and `{0}` in `ℕ`: the law at every `Bool`-valued subset gives WLPO (left to right), and
WLPO, assumed, gives the law there (right to left). -/
theorem decided_nat_iff_wlpo :
    (∀ e : ℕ → Bool, UndoesAt (fun _ => False) (· = 0) fun n => e n = true) ↔ WLPO := by
  have crit := fun E : ℕ → Prop => inv_iff_empty (A := fun _ : ℕ => False) (B := fun x => x = 0)
    (E := E) (fun _ => id)
  constructor
  · intro H t
    have c : Same (fun n : ℕ => (n.casesOn true t : Bool) = true) (· = 0) ↔ ∀ n, t n = false := by
      constructor
      · intro s n
        cases hn : t n with
        | false => rfl
        | true => exact absurd ((s (n + 1)).1 hn) (Nat.succ_ne_zero n)
      · intro s n
        cases n with
        | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
        | succ n => exact ⟨fun k => absurd ((s n).symm.trans k) (by decide),
            fun k => absurd k (Nat.succ_ne_zero n)⟩
    exact (((crit _).1 (H fun n => n.casesOn true t)).2 ⟨0, rfl⟩).imp c.1 fun k j => k (c.2 j)
  · intro H e
    refine (crit _).2 ⟨fun hnn n => Decidable.byContradiction fun k => hnn fun s => k (s n), fun _ => ?_⟩
    have c : Same (fun n => e n = true) (· = 0) ↔ ∀ n, (e n != decide (n = 0)) = false :=
      forall_congr' fun n => eq_true_iff_iff_bne (e n) (n = 0)
    exact (H fun n => e n != decide (n = 0)).imp c.2 fun k j => k (c.1 j)

/-! ## § IV. From the law to decided membership -/

section Recover
variable {X : Type*} {A B S : X → Prop}

/-- `Statement:` if a property of subsets holds at `{x ∈ S | q}` for every `q`, for one inhabited `S`, and gives
decided membership, excluded middle holds. -/
theorem em_of_recover (Φ : (X → Prop) → Prop) {s : X} (hs : S s)
    (hΦ : ∀ q : Prop, Φ fun x => S x ∧ q) (H : ∀ E, Φ E → ∀ x, E x ∨ ¬ E x) : ExcludedMiddle :=
  fun q => (H _ (hΦ q) s).imp And.right fun h hq => h ⟨hs, hq⟩

/-- `Statement:` for inhabited `A` and `B`, and `S` that is `A`, or is `B`, or is neither: the exchange undoes itself
at `{x ∈ S | q}`, for every `q`. -/
theorem inv_third (hA : ∃ a, A a) (hB : ∃ b, B b)
    (t : ThreeWay (Same S A) (Same S B)) (q : Prop) : UndoesAt A B fun x => S x ∧ q :=
  (inv_iff_inhabited hA hB).2 fun ⟨_, hx⟩ =>
    have e : Same (fun x => S x ∧ q) S := fun _ => ⟨And.left, fun h => ⟨h, hx.2⟩⟩
    t.imp e.trans (Or.imp e.trans fun k =>
      ⟨fun j => k.1 (e.symm.trans j), fun j => k.2 (e.symm.trans j)⟩)

/-- `Statement:` for `A` empty and `S` different from `B`: the exchange undoes itself at `{x ∈ S | q}`, for every `q`. -/
theorem inv_third_empty (hA : ∀ x, ¬ A x) (hSB : ¬ Same S B) (q : Prop) :
    UndoesAt A B fun x => S x ∧ q := by
  have n : q → ¬ Same (fun x => S x ∧ q) B := fun hq k =>
    hSB fun x => ⟨fun h => (k x).1 ⟨h, hq⟩, fun h => ((k x).2 h).1⟩
  refine (inv_iff_empty hA).2 ⟨fun nn => ?_, fun ⟨_, hx⟩ => Or.inr (n hx.2)⟩
  have nq : ¬ q := fun hq => nn (n hq)
  exact fun x => ⟨fun h => absurd h.2 nq, fun b => (nn fun k => nq ((k x).2 b).2).elim⟩

/-- `Statement:` for inhabited `A` and `B`: "if the law holds at `E`, membership in `E` is decided", for every `E`,
gives excluded middle (left to right); excluded middle, assumed, gives it (right to left). -/
theorem recover_inhabited_iff_em (hA : ∃ a, A a) (hB : ∃ b, B b) :
    (∀ E : X → Prop, UndoesAt A B E → ∀ x, E x ∨ ¬ E x) ↔ ExcludedMiddle :=
  ⟨fun H => hA.elim fun _ ha =>
    em_of_recover (S := A) _ ha (inv_third hA hB (Or.inl fun _ => Iff.rfl)) H, fun em _ _ _ => em _⟩

/-- `Statement:` for `A` empty and an inhabited `S` different from `B`: if the law at `E` gives decided membership
in `E`, for every `E`, excluded middle holds. -/
theorem em_of_recover_third_empty {s : X} (hs : S s) (hA : ∀ x, ¬ A x) (hSB : ¬ Same S B)
    (H : ∀ E, UndoesAt A B E → ∀ x, E x ∨ ¬ E x) : ExcludedMiddle :=
  em_of_recover _ hs (inv_third_empty hA hSB) H

/-- `Statement:` on `Unit`, for `∅` and the full subset: "if the law holds at `E`, membership in `E` is decided",
for every `E`, gives weak excluded middle (left to right); weak excluded middle, assumed, gives it (right to left). -/
theorem recover_unit_iff_wem :
    (∀ E : Unit → Prop, UndoesAt (fun _ => False) (fun _ => True) E → ∀ x, E x ∨ ¬ E x)
      ↔ WeakExcludedMiddle := by
  have c : ∀ E : Unit → Prop, Same E (fun _ => True) ↔ E () :=
    fun E => ⟨fun h => (h ()).2 trivial, fun h _ => ⟨fun _ => trivial, fun _ => h⟩⟩
  refine Iff.trans ⟨fun H q hs => ?_, fun H E h x => ?_⟩ stable_imp_dec_iff_wem
  · refine H (fun _ => q) ((inv_iff_empty (fun _ => id)).2 ⟨fun hnn => ?_, ?_⟩) ()
    · exact (c _).2 (hs fun hn => hnn fun h => hn ((c _).1 h))
    · exact fun ⟨_, h⟩ => Or.inl ((c _).2 h)
  · have s := ((inv_iff_empty (fun _ => id)).1 h).1
    exact H (E x) fun hnn => (c E).1 (s fun hn => hnn fun hx => hn ((c E).2 hx))

end Recover

/-! ## § V. Two instances: `flipLoops`, and the step sets of a motion -/

/-- `Statement:` `flipCol E b`, the column of `flipLoops` at `b`, is the exchange of `∅` and `{b}`. -/
theorem flipCol_same_swapCol {n : ℕ} (E : Fin n → Prop) (b : Fin n) :
    Same (flipCol E b) (swapCol (fun _ => False) (· = b) E) := fun x => by
  constructor
  · rintro (⟨h, k⟩ | ⟨h, k⟩)
    · exact Or.inl ⟨h, fun j => (j x).1 h, k⟩
    · exact Or.inr (Or.inl ⟨(same_empty_iff E).2 k, h⟩)
  · rintro (h | h | h)
    · exact Or.inl ⟨h.1, h.2.2⟩
    · exact Or.inr ⟨h.2, (same_empty_iff E).1 h.1⟩
    · exact h.2.elim

-- Statement: `Only E b` is "`E` is `{b}`", by definition.
example {n : ℕ} (E : Fin n → Prop) (b : Fin n) : Only E b ↔ Same E (· = b) := Iff.rfl

-- Statement: `flipCol_flipCol_iff` (`ZeroParadox/Category/ChoicePerCarrier.lean`), derived from `inv_iff_empty`.
example {n : ℕ} (E : Fin n → Prop) (b : Fin n) :
    (∀ x, flipCol (flipCol E b) b x ↔ E x) ↔
      ((¬¬ Only E b → Only E b) ∧ (E b → Only E b ∨ ¬ Only E b)) := by
  have h : Same (flipCol (flipCol E b) b) _ :=
    (flipCol_same_swapCol _ b).trans (swapCol_congr (flipCol_same_swapCol E b))
  refine Iff.trans ⟨h.symm.trans, h.trans⟩ ((inv_iff_empty (B := (· = b)) (fun _ => id)).trans
    (and_congr_right fun _ => ⟨fun k hb => k ⟨b, hb⟩, fun k ⟨x, hx⟩ => ?_⟩))
  exact (Decidable.em (x = b)).elim (fun e => k (e ▸ hx)) fun e => Or.inr fun j => e ((j x).1 hx)

/-- `Statement:` the set of points `y` steps to is `{y}` iff `y` steps to itself and to nothing else. -/
theorem same_step_iff_selfOnlyAt {α : Type*} (M : Motion α) (y : α) :
    Same (M.step y) (· = y) ↔ M.SelfOnlyAt y :=
  ⟨fun h => ⟨(h y).2 rfl, fun b => (h b).1⟩,
   fun h b => ⟨h.2 b, fun k => by rw [show b = y from k]; exact h.1⟩⟩

-- Statement: and it is `∅` iff `y` has no step at all, not even to itself.
example {α : Type*} (M : Motion α) (y : α) : Same (M.step y) (fun _ => False) ↔ M.NoStepAt y :=
  same_empty_iff _

/-- `Statement:` at a point `y` of a motion on any carrier, exchanging `∅` and `{y}` undoes itself at the step set
of `y` iff `SelfOnlyAt y` is `¬¬`-stable and, if `y` steps to some point, decided. -/
theorem motion_inv_iff {α : Type*} (M : Motion α) (y : α) :
    UndoesAt (fun _ => False) (· = y) (M.step y) ↔
      ((¬¬ M.SelfOnlyAt y → M.SelfOnlyAt y) ∧
        ((∃ z, M.step y z) → M.SelfOnlyAt y ∨ ¬ M.SelfOnlyAt y)) :=
  have e := same_step_iff_selfOnlyAt M y
  (inv_iff_empty (B := (· = y)) (fun _ => id)).trans (and_congr
    (imp_congr (not_congr (not_congr e)) e) (imp_congr Iff.rfl (or_congr e (not_congr e))))

/-! ## § VI. Exchanging two points of a type -/

section Points
variable {α : Type*}

/-- `Statement:` the relation taking `a` to `b`, `b` to `a`, and any point that is neither to itself. -/
def transposeRel (a b x y : α) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x ≠ a ∧ x ≠ b ∧ y = x)

/-- `Statement:` the relation has a value at `x` iff `x` is `a`, or `b`, or neither. -/
theorem transposeRel_total_iff (a b x : α) :
    (∃ y, transposeRel a b x y) ↔ ThreeWay (x = a) (x = b) := by
  constructor
  · rintro ⟨y, h | h | h⟩
    exacts [Or.inl h.1, Or.inr (Or.inl h.1), Or.inr (Or.inr ⟨h.1, h.2.1⟩)]
  · rintro (h | h | h)
    exacts [⟨b, Or.inl ⟨h, rfl⟩⟩, ⟨a, Or.inr (Or.inl ⟨h, rfl⟩)⟩, ⟨x, Or.inr (Or.inr ⟨h.1, h.2, rfl⟩)⟩]

/-- `Statement:` the relation followed by itself is the identity at `x` iff `x` is `a`, or `b`, or neither. -/
theorem transposeRel_inv_iff (a b x : α) :
    (∀ z, (∃ y, transposeRel a b x y ∧ transposeRel a b y z) ↔ z = x) ↔
      ThreeWay (x = a) (x = b) := by
  constructor
  · intro H
    exact (transposeRel_total_iff a b x).1 (((H x).2 rfl).imp fun _ => And.left)
  · intro t z
    constructor
    · rintro ⟨y, h | h | h, k | k | k⟩
      · exact k.2.trans (h.2.symm.trans (k.1.trans h.1.symm))
      · exact k.2.trans h.1.symm
      · exact absurd h.2 k.2.1
      · exact k.2.trans h.1.symm
      · exact k.2.trans (h.2.symm.trans (k.1.trans h.1.symm))
      · exact absurd h.2 k.1
      · exact absurd (h.2.2.symm.trans k.1) h.1
      · exact absurd (h.2.2.symm.trans k.1) h.2.1
      · exact k.2.2.trans h.2.2
    · rintro rfl
      rcases t with t | t | t
      · exact ⟨b, Or.inl ⟨t, rfl⟩, Or.inr (Or.inl ⟨rfl, t⟩)⟩
      · exact ⟨a, Or.inr (Or.inl ⟨t, rfl⟩), Or.inl ⟨rfl, t⟩⟩
      · exact ⟨z, Or.inr (Or.inr ⟨t.1, t.2, rfl⟩), Or.inr (Or.inr ⟨t.1, t.2, rfl⟩)⟩

/-- `Statement:` for `a ≠ b`, the relation followed by itself is the identity at every point iff `a` and `b` are
both isolated (equality with each is decided). -/
theorem transposeRel_inv_iff_isolated {a b : α} (hab : a ≠ b) :
    (∀ x z, (∃ y, transposeRel a b x y ∧ transposeRel a b y z) ↔ z = x) ↔
      ((∀ x, x = a ∨ x ≠ a) ∧ (∀ x, x = b ∨ x ≠ b)) :=
  (forall_congr' fun x => (transposeRel_inv_iff a b x).trans
    (threeWay_iff_decided fun k j => hab (k.symm.trans j))).trans forall_and

-- Statement: the data form `Isolated` (`ZeroParadox/Category/ChoicePerCarrier.lean`) gives the form used here.
example {β : Type} {a : β} (d : Isolated a) (x : β) : x = a ∨ x ≠ a := @Decidable.em _ (d x)

/-- `Statement:` `g` exchanges `a` and `b`, fixes every point that is neither, and is an involution. -/
def IsSwapFn (g : α → α) (a b : α) : Prop :=
  g a = b ∧ g b = a ∧ (∀ x, x ≠ a → x ≠ b → g x = x) ∧ Function.Involutive g

end Points

/-- `Statement:` the subsets of `Bool` with at most one element. -/
def SubsingletonSet : Type := {E : Bool → Prop // ∀ x y, E x → E y → x = y}

/-- `Statement:` the subset `{c}` of `Bool`. -/
def ptSet (c : Bool) : SubsingletonSet := ⟨(· = c), fun _ _ h k => h.trans k.symm⟩

/-- `Statement:` the preimage of a subset under `not`. -/
def notSet (E : SubsingletonSet) : SubsingletonSet :=
  ⟨fun x => E.1 (!x), fun x y h k => by
    have := E.2 _ _ h k; revert this; cases x <;> cases y <;> decide⟩

/-- `Statement:` two such subsets with the same members are equal. -/
theorem subsingletonSet_ext {E F : SubsingletonSet} (h : Same E.1 F.1) : E = F :=
  Subtype.ext (funext fun x => propext (h x))

/-- `Statement:` `{true}` and `{false}` are different. -/
theorem ptSet_ne : ptSet true ≠ ptSet false := fun h => by
  have : (true = true) = (true = false) := congrArg (fun E : SubsingletonSet => E.1 true) h
  exact absurd (this.mp rfl) (by decide)

/-- `Statement:` `notSet` exchanges `{true}` and `{false}`, fixes every subset that is neither, and is an
involution. -/
theorem isSwapFn_notSet : IsSwapFn notSet (ptSet true) (ptSet false) := by
  refine ⟨subsingletonSet_ext fun x => ?_, subsingletonSet_ext fun x => ?_,
    fun E h1 h2 => subsingletonSet_ext fun x => ?_, fun E => subsingletonSet_ext fun x => ?_⟩
  · show (!x) = true ↔ x = false; cases x <;> decide
  · show (!x) = false ↔ x = true; cases x <;> decide
  · have none : ∀ c, ¬ E.1 c := fun c hc => by
      have e : E = ptSet c := subsingletonSet_ext fun y =>
        ⟨fun hy => E.2 _ _ hy hc, fun hy => by rw [show y = c from hy]; exact hc⟩
      cases c
      · exact h2 e
      · exact h1 e
    exact ⟨fun h => absurd h (none _), fun h => absurd h (none _)⟩
  · show E.1 (!!x) ↔ E.1 x; cases x <;> exact Iff.rfl

/-- `Statement:` "if `a ≠ b` and `IsSwapFn g a b`, then `a` is isolated", over every `Type`, gives excluded
middle (left to right, at `notSet`), and excluded middle, assumed, gives it (right to left). -/
theorem isolated_of_swapFn_iff_em :
    (∀ (α : Type) (a b : α) (g : α → α), a ≠ b → IsSwapFn g a b → ∀ x, x = a ∨ x ≠ a)
      ↔ ExcludedMiddle := by
  refine ⟨fun H q => ?_, fun em _ _ _ _ _ _ _ => em _⟩
  refine (H SubsingletonSet _ _ notSet ptSet_ne isSwapFn_notSet
    ⟨fun x => x = true ∧ q, fun _ _ h k => h.1.trans k.1.symm⟩).imp (fun h => ?_) fun h hq =>
      h (subsingletonSet_ext fun _ => ⟨And.left, fun k => ⟨k, hq⟩⟩)
  have : (true = true ∧ q) = (true = true) := congrArg (fun E : SubsingletonSet => E.1 true) h
  exact (this.mpr rfl).2

/-- `Statement:` on `Prop`, a `g` with `IsSwapFn g True False` gives excluded middle (left to right), and excluded
middle, assumed, gives one, `Not` (right to left). -/
theorem swapFn_prop_iff_em : (∃ g : Prop → Prop, IsSwapFn g True False) ↔ ExcludedMiddle := by
  constructor
  · rintro ⟨g, h1, _, _, inv⟩
    refine em_of_dne fun q hnn => ?_
    have n : ¬ g q := fun hg => hnn fun hq => by rw [eq_true hq, h1] at hg; exact hg
    have : q = True := by rw [← inv q, eq_false n, ← h1, inv]
    exact of_eq_true this
  · intro em
    refine ⟨Not, eq_false fun h => h trivial, eq_true id, fun p h1 h2 => ?_,
      fun p => propext ⟨fun h => (em p).elim id fun k => absurd k h, fun h k => k h⟩⟩
    exact (em p).elim (fun h => absurd (eq_true h) h1) fun h => absurd (eq_false h) h2

/-! ## § VII. Controls -/

-- Statement: with decidable equality the relation of § VI followed by itself is the identity at every point.
example {α : Type*} [DecidableEq α] (a b x z : α) :
    (∃ y, transposeRel a b x y ∧ transposeRel a b y z) ↔ z = x :=
  (transposeRel_inv_iff a b x).2 (threeWay_of_decided (Decidable.em _) (Decidable.em _)) z

-- Statement: over `Empty` the law and decided membership both hold, with no hypothesis.
example (A B E : Empty → Prop) : UndoesAt A B E ∧ ∀ x, E x ∨ ¬ E x :=
  ⟨fun x => x.elim, fun x => x.elim⟩

-- Statement: over `Fin n`, with membership in each decided, the law holds; over `ℕ`: `decided_nat_iff_wlpo`.
example {n : ℕ} (A B E : Fin n → Prop) [DecidablePred A] [DecidablePred B] [DecidablePred E] :
    UndoesAt A B E := by
  have d : ∀ F : Fin n → Prop, [DecidablePred F] → Same E F ∨ ¬ Same E F := fun F _ => by
    unfold Same; exact Decidable.em _
  exact inv_of_threeWay (threeWay_of_decided (d A) (d B))

/-- `Statement:` the formula of `swapCol` with any two properties `P`, `Q` of subsets as the tests. -/
def swapPred {X : Type*} (P Q : (X → Prop) → Prop) (A B E : X → Prop) : X → Prop := fun x =>
  (E x ∧ ¬ P E ∧ ¬ Q E) ∨ (P E ∧ B x) ∨ (Q E ∧ A x)

-- Statement: `swapCol` is the case where the tests are "is `A`" and "is `B`".
example {X : Type*} (A B E : X → Prop) : swapCol A B E = swapPred (Same · A) (Same · B) A B E := rfl

/-- `Statement:` with both tests constantly false the formula is the identity. -/
theorem swapPred_false {X : Type*} (A B E : X → Prop) :
    Same (swapPred (fun _ => False) (fun _ => False) A B E) E := fun _ =>
  ⟨fun h => h.elim And.left fun h => h.elim (fun h => h.1.elim) fun h => h.1.elim,
   fun h => Or.inl ⟨h, id, id⟩⟩

-- Statement: for that identity too, on a type with a point, "if it fixes `E`, membership in `E` is decided",
-- for every `E`, gives excluded middle.
example {X : Type*} (s : X) (A B : X → Prop)
    (H : ∀ E : X → Prop, Same (swapPred (fun _ => False) (fun _ => False) A B E) E →
      ∀ x, E x ∨ ¬ E x) : ExcludedMiddle :=
  em_of_recover _ (S := fun _ => True) (s := s) trivial (fun _ => swapPred_false A B _) H

-- Statement: with one test constantly true and the other constantly false, the formula undoes itself at `E` iff
-- `E` is `B`.
example {X : Type*} (A B E : X → Prop) :
    Same (swapPred (fun _ => True) (fun _ => False) A B
      (swapPred (fun _ => True) (fun _ => False) A B E)) E ↔ Same E B := by
  have k : ∀ F : X → Prop, Same (swapPred (fun _ => True) (fun _ => False) A B F) B := fun F _ =>
    ⟨fun h => h.elim (fun h => absurd trivial h.2.1) fun h => h.elim And.right fun h => h.1.elim,
     fun h => Or.inr (Or.inl ⟨trivial, h⟩)⟩
  exact ⟨fun h => h.symm.trans (k _), fun h => (k _).trans h.symm⟩

end ZeroParadox.ShapeSwap

section PurityCheck
open ZeroParadox.ShapeSwap

#print axioms ThreeWay
#print axioms threeWay_of_decided
#print axioms threeWay_iff_decided
#print axioms ZeroParadox.ShapeSwap.Same
#print axioms ZeroParadox.ShapeSwap.Same.symm
#print axioms ZeroParadox.ShapeSwap.Same.trans
#print axioms same_empty_iff
#print axioms swapCol
#print axioms UndoesAt
#print axioms swapCol_left
#print axioms swapCol_right
#print axioms swapCol_neither
#print axioms swapCol_congr
#print axioms inv_of_threeWay
#print axioms threeWay_of_mem
#print axioms inv_iff_inhabited
#print axioms inv_iff_empty
#print axioms inv_of_em
#print axioms total_empty_iff_em
#print axioms total_singletons_iff_wem
#print axioms isolated_of_total_singletons
#print axioms total_singletons_iff
#print axioms total_twoPoint_iff_em
#print axioms em_of_inv_imp_stable
#print axioms stable_imp_inv_iff_wem
#print axioms inv_imp_dec_iff_wem
#print axioms eq_true_iff_iff_bne
#print axioms decided_nat_iff_wlpo
#print axioms em_of_recover
#print axioms inv_third
#print axioms inv_third_empty
#print axioms recover_inhabited_iff_em
#print axioms em_of_recover_third_empty
#print axioms recover_unit_iff_wem
#print axioms flipCol_same_swapCol
#print axioms same_step_iff_selfOnlyAt
#print axioms motion_inv_iff
#print axioms transposeRel
#print axioms transposeRel_total_iff
#print axioms transposeRel_inv_iff
#print axioms transposeRel_inv_iff_isolated
#print axioms IsSwapFn
#print axioms SubsingletonSet
#print axioms ptSet
#print axioms notSet
#print axioms subsingletonSet_ext
#print axioms ptSet_ne
#print axioms isSwapFn_notSet
#print axioms isolated_of_swapFn_iff_em
#print axioms swapFn_prop_iff_em
#print axioms swapPred
#print axioms swapPred_false

end PurityCheck
