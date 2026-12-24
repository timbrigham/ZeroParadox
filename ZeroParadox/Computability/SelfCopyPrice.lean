import ZeroParadox.Category.ChoicePrices
import ZeroParadox.Computability.SelfCopyReference

/-!
# The price of a self-copy map with exactly one fixed point, on every infinite type

## Engineer's Take

You can always have choice but not need it, but never need it without having it. The entire difference
is a lower bound, where something actually implies choice, more specifically than just that it was
used in the process of creation.

---

## Formal Overview (AI-assisted)

Prices `exists_selfCopyRef_of_infinite`, asked of every `Type`: `scrAll_iff`. Choice principles: hypotheses, conclusions or sides of an iff.
Table, classification, prior art, what is open: `ZeroParadox/Computability/SelfCopyPrice.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.SelfCopyPrice

open PerCarrier ChoicePrices

/-! ## § I. The principles -/

-- Statement: "infinite" is Mathlib's `Infinite`, which is "not `Finite`".
example (α : Type) : Infinite α ↔ ¬ Finite α := ⟨fun h => h.not_finite, fun h => ⟨h⟩⟩

/-- `Statement:` S: every infinite type has a `SelfCopyRef` map. -/
def SCRAll : Prop := ∀ α : Type, Infinite α → ∃ f : α → α, SelfCopyRef f

/-- `Statement:` every infinite type has a one-to-one self-map that is not onto. -/
def DedNotOnto : Prop :=
  ∀ α : Type, Infinite α → ∃ f : α → α, Function.Injective f ∧ ¬ Function.Surjective f

/-- `Statement:` every infinite type has a one-to-one self-map and a point outside its range. -/
def DedMissed : Prop :=
  ∀ α : Type, Infinite α → ∃ f : α → α, Function.Injective f ∧ ∃ y, ∀ x, f x ≠ y

/-- `Statement:` E: every infinite type embeds ℕ. -/
def NatEmb : Prop := ∀ α : Type, Infinite α → ∃ e : ℕ → α, Function.Injective e

/-- `Statement:` F: every infinite type has a one-to-one self-map with no fixed point. -/
def FixFree : Prop := ∀ α : Type, Infinite α → ∃ f : α → α, Function.Injective f ∧ ∀ x, f x ≠ x

/-- `Statement:` every infinite type has a permutation with no fixed point. -/
def FixFreePerm : Prop := ∀ α : Type, Infinite α → ∃ σ : Equiv.Perm α, ∀ x, σ x ≠ x

/-- `Statement:` every type that ℕ embeds in has a `SelfCopyRef` map. -/
def NatEmbToSCR : Prop :=
  ∀ α : Type, (∃ e : ℕ → α, Function.Injective e) → ∃ f : α → α, SelfCopyRef f

/-- `Statement:` countable choice: a total relation from ℕ to a type contains a function. -/
def CountableChoice : Prop :=
  ∀ (β : Type) (R : ℕ → β → Prop), (∀ n, ∃ b, R n b) → ∃ f : ℕ → β, ∀ n, R n (f n)

-- `DecData` is a definition so that a local `d : DecData` is not picked up as an instance.
/-- `Statement:` a decision of every proposition, as data. -/
def DecData : Type := ∀ p : Prop, Decidable p

-- Statement: its truncation is `DecAll`.
example : DecAll ↔ Nonempty DecData := Iff.rfl

/-- `Statement:` CONTROL: S is the corpus theorem `exists_selfCopyRef_of_infinite`, closed over every `Type`. -/
theorem scrAll_classical : SCRAll := fun _ _ => exists_selfCopyRef_of_infinite

/-! ## § II. Facts at one type -/

/-- `Statement:` the iterates of a one-to-one `f` at a point outside its range embed ℕ. -/
theorem natEmb_of_missed {α : Type} (f : α → α) (hi : Function.Injective f) (y : α)
    (hy : ∀ x, f x ≠ y) : Function.Injective (fun n : ℕ => f^[n] y) := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n =>
      have h' : y = f (f^[n] y) := h.trans (Function.iterate_succ_apply' f n y)
      exact absurd h'.symm (hy _)
  | succ m ih =>
    intro n h
    cases n with
    | zero =>
      have h' : f (f^[m] y) = y := (Function.iterate_succ_apply' f m y).symm.trans h
      exact absurd h' (hy _)
    | succ n =>
      have h' : f (f^[m] y) = f (f^[n] y) :=
        (Function.iterate_succ_apply' f m y).symm.trans (h.trans (Function.iterate_succ_apply' f n y))
      exact congrArg Nat.succ (ih (hi h'))

/-- `Statement:` a type that ℕ embeds in is infinite. -/
theorem infinite_of_natEmb {α : Type} (e : ℕ → α) (he : Function.Injective e) : Infinite α :=
  ⟨fun hf => by
    cases hf with | @intro n E =>
    obtain ⟨i, j, hij, -, h⟩ := natPigeonhole n (fun i => (E (e i)).val) fun i _ => (E (e i)).isLt
    have : i = j := he (E.injective (Fin.ext h))
    omega⟩

/-- `Statement:` a function from a finite type to ℕ is bounded. -/
theorem exists_bound_of_finite {α : Type} (hf : Finite α) (g : α → ℕ) : ∃ B, ∀ x, g x < B := by
  cases hf with | @intro n E =>
  have key : ∀ k, k ≤ n → ∃ B, ∀ i : Fin n, i.val < k → g (E.symm i) < B := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, fun i hi => absurd hi (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, hB⟩ := ih (by omega)
      refine ⟨B + g (E.symm ⟨k, by omega⟩) + 1, fun i hi => ?_⟩
      cases Nat.decEq i.val k with
      | isTrue h =>
        have : i = ⟨k, by omega⟩ := Fin.ext h
        rw [this]; omega
      | isFalse h => have := hB i (by omega); omega
  obtain ⟨B, hB⟩ := key n (Nat.le_refl n)
  refine ⟨B, fun x => ?_⟩
  have := hB (E x) (E x).isLt
  rwa [E.symm_apply_apply] at this

/-- `Statement:` under excluded middle, a self-map that is not onto misses some point. -/
theorem exists_missed_of_em (em : ExcludedMiddle) {α : Type} (f : α → α)
    (hs : ¬ Function.Surjective f) : ∃ y, ∀ x, f x ≠ y :=
  (em _).elim id fun hn => absurd (fun y => (em (∃ x, f x = y)).elim id fun k =>
    absurd ⟨y, fun x hx => k ⟨x, hx⟩⟩ hn) hs

/-! ## § III. Lower bounds -/

/-- `Statement:` "every infinite type has a point" gives excluded middle. -/
theorem em_of_nonempty (h : ∀ α : Type, Infinite α → Nonempty α) : ExcludedMiddle :=
  nonempty_of_not_finite_all_iff_em.1 fun α hα => h α ⟨hα⟩

/-- `Statement:` S gives excluded middle. -/
theorem em_of_scrAll (h : SCRAll) : ExcludedMiddle :=
  em_of_nonempty fun α hα => (h α hα).elim fun _ hf => hf.2.2.exists.elim fun b _ => ⟨b⟩

/-- `Statement:` E gives excluded middle. -/
theorem em_of_natEmb (h : NatEmb) : ExcludedMiddle :=
  em_of_nonempty fun α hα => (h α hα).elim fun e _ => ⟨e 0⟩

/-- `Statement:` if `Prop` is finite, there is a decision of every proposition, truncated. -/
theorem decAll_of_finite_prop (hf : Finite Prop) : DecAll := by
  cases hf with | @intro n E =>
  exact ⟨fun p => decidable_of_iff (E p = E True)
    ⟨fun k => of_eq_true (E.injective k), fun hp => congrArg E (eq_true hp)⟩⟩

/-- `Statement:` E gives a decision of every proposition, truncated. -/
theorem decAll_of_natEmb (h : NatEmb) : DecAll := by
  have em := em_of_natEmb h
  have hnot : ¬ Infinite Prop := fun hi => by
    obtain ⟨e, he⟩ := h Prop hi
    have two : ∀ i, e i = True ∨ e i = False := fun i => (em (e i)).imp eq_true eq_false
    have h01 : e 0 ≠ e 1 := fun k => absurd (he k) (by omega)
    have h02 : e 0 ≠ e 2 := fun k => absurd (he k) (by omega)
    have h12 : e 1 ≠ e 2 := fun k => absurd (he k) (by omega)
    rcases two 0 with a | a <;> rcases two 1 with b | b <;> rcases two 2 with c | c <;>
      first
        | exact h01 (a.trans b.symm)
        | exact h02 (a.trans c.symm)
        | exact h12 (b.trans c.symm)
  have hfin : Finite Prop := (em (Finite Prop)).elim id fun hn => absurd ⟨hn⟩ hnot
  exact decAll_of_finite_prop hfin

-- Reading: (cited, not claimed) Higgs's involution theorem; sources in `ZeroParadox/Computability/SelfCopyPrice.md`.
/-- `Statement:` a one-to-one self-map of `Prop` is its own inverse. -/
theorem higgs (f : Prop → Prop) (hi : Function.Injective f) : ∀ p, f (f p) = p := by
  have ft : ∀ p : Prop, p → f p = f True := fun p hp => congrArg f (eq_true hp)
  have h1 : f (f (f True)) = f True := by
    apply propext
    constructor
    · intro hu
      have ut : f (f True) → f True := fun u => (ft _ u) ▸ hu
      have tu : f True → f (f True) := fun t => (ft _ t).symm ▸ t
      have e : f (f True) = f True := propext ⟨ut, tu⟩
      have hu' : f (f True) := by rw [e] at hu; exact hu
      exact ut hu'
    · intro t
      have u : f (f True) := (ft _ t).symm ▸ t
      exact (ft _ u).symm ▸ t
  have h2 : f (f True) = True := hi h1
  intro p
  apply propext
  constructor
  · intro h
    exact of_eq_true (hi (hi ((eq_true h).trans h2.symm)))
  · intro hp
    rw [eq_true hp]; exact of_eq_true h2

/-- `Statement:` the "not onto" form gives `¬¬ DecAll`. -/
theorem nn_decAll_of_dedNotOnto (h : DedNotOnto) : ¬¬ DecAll := fun hn => by
  obtain ⟨f, hi, hs⟩ := h Prop ⟨fun hf => hn (decAll_of_finite_prop hf)⟩
  exact hs fun p => ⟨f p, higgs f hi p⟩

section Glue

/-- `Statement:` the relation on `A` that identifies two points iff they are equal or `q` holds. -/
def glue (A : Type) (q : Prop) : Setoid A :=
  ⟨fun a b => a = b ∨ q, fun _ => Or.inl rfl, fun h => h.imp Eq.symm id,
   fun h1 h2 => h1.elim (fun e => e ▸ h2) Or.inr⟩

variable {A : Type} {q : Prop}

/-- `Statement:` the class of `a` in the quotient of `A` by `glue A q`. -/
def glueMk (q : Prop) (a : A) : Quotient (glue A q) := Quotient.mk _ a

/-- `Statement:` two classes are equal iff the points are equal or `q` holds. -/
theorem glueMk_eq {a b : A} : glueMk q a = glueMk q b ↔ a = b ∨ q :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- `Statement:` if `q` holds, the quotient has at most one point. -/
theorem glue_all_eq (hq : q) (x y : Quotient (glue A q)) : x = y := by
  induction x using Quotient.ind; induction y using Quotient.ind; exact Quotient.sound (Or.inr hq)

end Glue

/-- `Statement:` F asked only of types that ℕ embeds in gives excluded middle. -/
theorem em_of_fixFree_on_natEmb
    (h : ∀ α : Type, (∃ e : ℕ → α, Function.Injective e) →
      ∃ f : α → α, Function.Injective f ∧ ∀ x, f x ≠ x) : ExcludedMiddle := by
  intro q
  obtain ⟨f, hi, hx⟩ := h (ℕ ⊕ Quotient (glue Bool q)) ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  have hv : q → f (.inr (glueMk q true)) = f (.inr (glueMk q false)) := fun hq => by
    rw [glue_all_eq hq (glueMk q true) (glueMk q false)]
  cases h1 : f (.inr (glueMk q true)) with
  | inr c => exact Or.inr fun hq => hx _ (h1.trans (by rw [glue_all_eq hq c (glueMk q true)]))
  | inl m =>
    cases h2 : f (.inr (glueMk q false)) with
    | inr c => exact Or.inr fun hq => by have := hv hq; rw [h1, h2] at this; cases this
    | inl n =>
      cases Nat.decEq m n with
      | isTrue e =>
        have := Sum.inr.inj (hi (h1.trans ((congrArg Sum.inl e).trans h2.symm)))
        exact (glueMk_eq.1 this).elim (fun k => Bool.noConfusion k) Or.inl
      | isFalse e => exact Or.inr fun hq => e (by have := hv hq; rw [h1, h2] at this; exact Sum.inl.inj this)

/-- `Statement:` F gives excluded middle. -/
theorem em_of_fixFree (h : FixFree) : ExcludedMiddle :=
  em_of_fixFree_on_natEmb fun α ⟨e, he⟩ => h α (infinite_of_natEmb e he)

/-- `Statement:` among three points of `Fin 3` and a fourth, two of the first three are equal or one is the fourth. -/
theorem fin3_pigeon : ∀ x0 x1 x2 y : Fin 3,
    x0 = x1 ∨ x0 = x2 ∨ x1 = x2 ∨ x0 = y ∨ x1 = y ∨ x2 = y := by decide

/-- `Statement:` among three points of `Bool`, some two are equal. -/
theorem bool_pigeon : ∀ x0 x1 x2 : Bool, x0 = x1 ∨ x0 = x2 ∨ x1 = x2 := by decide

/-- `Statement:` "every type that ℕ embeds in has a `SelfCopyRef` map" gives excluded middle. -/
theorem em_of_natEmbToSCR (h : NatEmbToSCR) : ExcludedMiddle := by
  intro q
  obtain ⟨f, hi, -, b, hb, hu⟩ :=
    h (ℕ ⊕ (Quotient (glue (Fin 3) q) ⊕ Quotient (glue Bool q))) ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  let a : Fin 3 → ℕ ⊕ (Quotient (glue (Fin 3) q) ⊕ Quotient (glue Bool q)) := fun i => .inr (.inl (glueMk q i))
  let c : Bool → ℕ ⊕ (Quotient (glue (Fin 3) q) ⊕ Quotient (glue Bool q)) := fun i => .inr (.inr (glueMk q i))
  have ha : ∀ i j, f (a i) = f (a j) → i = j ∨ q := fun i j k =>
    glueMk_eq.1 (Sum.inl.inj (Sum.inr.inj (hi k)))
  have hc : ∀ i j, f (c i) = f (c j) → i = j ∨ q := fun i j k =>
    glueMk_eq.1 (Sum.inr.inj (Sum.inr.inj (hi k)))
  have hac : ∀ i j, f (a i) ≠ f (c j) := fun i j k => by cases Sum.inr.inj (hi k)
  have qa : q → ∀ i j, f (a i) = f (a j) := fun hq i j => by
    show f (.inr (.inl (glueMk q i))) = f (.inr (.inl (glueMk q j))); rw [glue_all_eq hq (glueMk q i) (glueMk q j)]
  have qc : q → ∀ i j, f (c i) = f (c j) := fun hq i j => by
    show f (.inr (.inr (glueMk q i))) = f (.inr (.inr (glueMk q j))); rw [glue_all_eq hq (glueMk q i) (glueMk q j)]
  have a3 : ∀ {i j : Fin 3}, i ≠ j → f (a i) = f (a j) → q := fun hij k => (ha _ _ k).resolve_left hij
  rcases h0 : f (a 0) with m | x0 | x0
  · rcases h1 : f (a 1) with n | y | y
    · cases Nat.decEq m n with
      | isTrue e => exact Or.inl (a3 (by decide) (h0.trans ((congrArg Sum.inl e).trans h1.symm)))
      | isFalse e => exact Or.inr fun hq => e (by have := qa hq 0 1; rw [h0, h1] at this; exact Sum.inl.inj this)
    · exact Or.inr fun hq => by have := qa hq 0 1; rw [h0, h1] at this; cases this
    · exact Or.inr fun hq => by have := qa hq 0 1; rw [h0, h1] at this; cases this
  · -- three-point block stays in place
    rcases k0 : f (c true) with m | y0 | y0
    · rcases k1 : f (c false) with n | y | y
      · cases Nat.decEq m n with
        | isTrue e =>
          exact (hc _ _ (k0.trans ((congrArg Sum.inl e).trans k1.symm))).elim (fun k => Bool.noConfusion k) Or.inl
        | isFalse e =>
          exact Or.inr fun hq => e (by have := qc hq true false; rw [k0, k1] at this; exact Sum.inl.inj this)
      · exact Or.inr fun hq => by have := qc hq true false; rw [k0, k1] at this; cases this
      · exact Or.inr fun hq => by have := qc hq true false; rw [k0, k1] at this; cases this
    · rcases h1 : f (a 1) with n | x1 | x1
      · exact Or.inr fun hq => by have := qa hq 0 1; rw [h0, h1] at this; cases this
      · rcases h2 : f (a 2) with n | x2 | x2
        · exact Or.inr fun hq => by have := qa hq 0 2; rw [h0, h2] at this; cases this
        · induction x0 using Quotient.ind with | _ x0 =>
          induction x1 using Quotient.ind with | _ x1 =>
          induction x2 using Quotient.ind with | _ x2 =>
          induction y0 using Quotient.ind with | _ y0 =>
          rcases fin3_pigeon x0 x1 x2 y0 with e | e | e | e | e | e
          · exact Or.inl (a3 (i := 0) (j := 1) (by decide) (by rw [h0, h1, e]))
          · exact Or.inl (a3 (i := 0) (j := 2) (by decide) (by rw [h0, h2, e]))
          · exact Or.inl (a3 (i := 1) (j := 2) (by decide) (by rw [h1, h2, e]))
          · exact absurd (by rw [h0, k0, e]) (hac 0 true)
          · exact absurd (by rw [h1, k0, e]) (hac 1 true)
          · exact absurd (by rw [h2, k0, e]) (hac 2 true)
        · exact Or.inr fun hq => by have := qa hq 0 2; rw [h0, h2] at this; cases this
      · exact Or.inr fun hq => by have := qa hq 0 1; rw [h0, h1] at this; cases this
    · refine Or.inr fun hq => ?_
      have e1 : f (a 0) = a 0 := h0.trans (by show _ = Sum.inr (Sum.inl _); rw [glue_all_eq hq x0 (glueMk q 0)])
      have e2 : f (c true) = c true := k0.trans (by
        show _ = Sum.inr (Sum.inr _); rw [glue_all_eq hq y0 (glueMk q true)])
      have : a 0 = c true := (hu _ e1).trans (hu _ e2).symm
      cases Sum.inr.inj this
  · rcases h1 : f (a 1) with n | x1 | x1
    · exact Or.inr fun hq => by have := qa hq 0 1; rw [h0, h1] at this; cases this
    · exact Or.inr fun hq => by have := qa hq 0 1; rw [h0, h1] at this; cases this
    · rcases h2 : f (a 2) with n | x2 | x2
      · exact Or.inr fun hq => by have := qa hq 0 2; rw [h0, h2] at this; cases this
      · exact Or.inr fun hq => by have := qa hq 0 2; rw [h0, h2] at this; cases this
      · induction x0 using Quotient.ind with | _ x0 =>
        induction x1 using Quotient.ind with | _ x1 =>
        induction x2 using Quotient.ind with | _ x2 =>
        rcases bool_pigeon x0 x1 x2 with e | e | e
        · exact Or.inl (a3 (i := 0) (j := 1) (by decide) (by rw [h0, h1, e]))
        · exact Or.inl (a3 (i := 0) (j := 2) (by decide) (by rw [h0, h2, e]))
        · exact Or.inl (a3 (i := 1) (j := 2) (by decide) (by rw [h1, h2, e]))

/-- `Statement:` E gives functional relation reification from ℕ to every type. -/
theorem frr_nat_of_natEmb (h : NatEmb) (β : Type) : FRR ℕ β := by
  intro R hR
  let X := {l : List β // ∀ i b, l[i]? = some b → R i b}
  have hlen : ∀ x y : X, x.1.length = y.1.length → x = y := fun x y hxy => by
    refine Subtype.ext (List.ext_getElem? fun i => ?_)
    cases hx : x.1[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.1 hx
      exact (List.getElem?_eq_none_iff.2 (hxy ▸ this)).symm
    | some b =>
      cases hy : y.1[i]? with
      | none =>
        have h1 := List.getElem?_eq_none_iff.1 hy
        rw [List.getElem?_eq_none_iff.2 (hxy ▸ h1)] at hx; cases hx
      | some b' => rw [(hR i).unique (x.2 _ _ hx) (y.2 _ _ hy)]
  have hex : ∀ n, ∃ x : X, x.1.length = n := by
    intro n
    induction n with
    | zero => exact ⟨⟨[], fun i b hb => by cases hb⟩, rfl⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨b, hb, -⟩ := hR n
      refine ⟨⟨x.1 ++ [b], fun i c hc => ?_⟩, by rw [List.length_append, hx]; rfl⟩
      rcases Nat.lt_or_ge i x.1.length with hi | hi
      · rw [List.getElem?_append_left hi] at hc; exact x.2 _ _ hc
      · rw [List.getElem?_append_right hi] at hc
        cases hk : i - x.1.length with
        | zero =>
          rw [hk] at hc
          have e1 : b = c := Option.some.inj hc
          have e2 : i = n := by omega
          rw [e2, ← e1]; exact hb
        | succ k => rw [hk] at hc; cases hc
  obtain ⟨e, he⟩ := h X ⟨fun hf => by
    obtain ⟨B, hB⟩ := exists_bound_of_finite hf (fun x : X => x.1.length)
    obtain ⟨x, hx⟩ := hex B
    have := hB x
    omega⟩
  have hfar : ∀ n, ∃ m, n < (e m).1.length := by
    intro n
    cases (inferInstance : Decidable (∃ m, m < n + 2 ∧ n < (e m).1.length)) with
    | isTrue h => exact h.imp fun _ h => h.2
    | isFalse hn =>
      obtain ⟨i, j, hij, -, hh⟩ := natPigeonhole (n + 1) (fun m => (e m).1.length) fun i hi => by
        cases Nat.decLt n (e i).1.length with
        | isTrue h => exact absurd ⟨i, hi, h⟩ hn
        | isFalse h => show (e i).1.length < n + 1; omega
      have := he (hlen _ _ hh)
      exfalso; omega
  refine ⟨fun n => (e (Nat.find (hfar n))).1[n]'(Nat.find_spec (hfar n)), fun n => ?_⟩
  exact (e (Nat.find (hfar n))).2 n _ (List.getElem?_eq_getElem _)

/-! ## § IV. The exact price -/

/-- `Statement:` the "misses a point" form gives E. -/
theorem natEmb_of_dedMissed (h : DedMissed) : NatEmb := fun α hα =>
  (h α hα).elim fun f hf => hf.2.elim fun y hy => ⟨_, natEmb_of_missed f hf.1 y hy⟩

/-- `Statement:` the "not onto" form and excluded middle give the "misses a point" form. -/
theorem dedMissed_of_dedNotOnto_em (h : DedNotOnto) (em : ExcludedMiddle) : DedMissed :=
  fun α hα => (h α hα).elim fun f hf => ⟨f, hf.1, exists_missed_of_em em f hf.2⟩

section WithDec
variable (d : DecData) {α : Type} (e : ℕ → α) (he : Function.Injective e)

/-- `Statement:` the least `n` with `e n = x`, or `none` if there is none. -/
def seqIndex (x : α) : Option ℕ :=
  match d (∃ n, e n = x) with
  | isTrue h => some (@Nat.find _ (fun n => d (e n = x)) h)
  | isFalse _ => none

include he in
/-- `Statement:` for a one-to-one `e`, the index of `e n` is `n`. -/
theorem seqIndex_apply (n : ℕ) : seqIndex d e (e n) = some n := by
  unfold seqIndex
  cases d (∃ m, e m = e n) with
  | isTrue h => exact congrArg some (he (@Nat.find_spec _ (fun m => d (e m = e n)) h))
  | isFalse h => exact absurd ⟨n, rfl⟩ h

/-- `Statement:` if the index of `x` is `n`, then `e n = x`. -/
theorem seqIndex_some {x : α} {n : ℕ} (h : seqIndex d e x = some n) : e n = x := by
  unfold seqIndex at h
  cases hd : d (∃ m, e m = x) with
  | isTrue k =>
    rw [hd] at h
    have : @Nat.find _ (fun n => d (e n = x)) k = n := Option.some.inj h
    rw [← this]; exact @Nat.find_spec _ (fun n => d (e n = x)) k
  | isFalse k => rw [hd] at h; cases h

/-- `Statement:` `α ⊕ ℕ` into `α`: for `e` one-to-one, `e n` goes to `e (2 * n)`, `n` in ℕ to `e (2 * n + 1)`, and
the rest stays. -/
def absorbTo : α ⊕ ℕ → α
  | .inl x => match seqIndex d e x with
    | some n => e (2 * n)
    | none => x
  | .inr n => e (2 * n + 1)

/-- `Statement:` `α` into `α ⊕ ℕ`: for `e` one-to-one, `e (2 * n)` goes to `e n`, `e (2 * n + 1)` to `n` in ℕ, and
the rest stays. -/
def absorbFrom (x : α) : α ⊕ ℕ :=
  match seqIndex d e x with
  | some n => if n % 2 = 0 then .inl (e (n / 2)) else .inr (n / 2)
  | none => .inl x

/-- `Statement:` given a decision of every proposition, if ℕ embeds in `α` then `α ⊕ ℕ` is equivalent to `α`. -/
def absorb : α ⊕ ℕ ≃ α where
  toFun := absorbTo d e
  invFun := absorbFrom d e
  left_inv := by
    rintro (x | n)
    · cases h : seqIndex d e x with
      | none =>
        have h1 : absorbTo d e (.inl x) = x := by simp only [absorbTo, h]
        rw [h1]; simp only [absorbFrom, h]
      | some n =>
        have h1 : absorbTo d e (.inl x) = e (2 * n) := by simp only [absorbTo, h]
        rw [h1]; simp only [absorbFrom, seqIndex_apply d e he]
        rw [ite_eq_left (by omega), show 2 * n / 2 = n by omega, seqIndex_some d e h]
    · show absorbFrom d e (e (2 * n + 1)) = _
      simp only [absorbFrom, seqIndex_apply d e he]
      rw [ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]
  right_inv := by
    intro x
    cases h : seqIndex d e x with
    | none =>
      have h1 : absorbFrom d e x = .inl x := by simp only [absorbFrom, h]
      rw [h1]; simp only [absorbTo, h]
    | some n =>
      cases Nat.decEq (n % 2) 0 with
      | isTrue k =>
        have h1 : absorbFrom d e x = .inl (e (n / 2)) := by simp only [absorbFrom, h]; rw [ite_eq_left k]
        rw [h1]; simp only [absorbTo, seqIndex_apply d e he]
        rw [show 2 * (n / 2) = n by omega, seqIndex_some d e h]
      | isFalse k =>
        have h1 : absorbFrom d e x = .inr (n / 2) := by simp only [absorbFrom, h]; rw [ite_eq_right k]
        rw [h1]; show e (2 * (n / 2) + 1) = x
        rw [show 2 * (n / 2) + 1 = n by omega, seqIndex_some d e h]

end WithDec

/-- `Statement:` `SelfCopyRef` is carried along an equivalence. -/
theorem selfCopyRef_conj {α β : Type} (E : α ≃ β) (g : α → α) (h : SelfCopyRef g) :
    SelfCopyRef (fun x => E (g (E.symm x))) := by
  obtain ⟨hi, hs, b, hb, hu⟩ := h
  refine ⟨fun x y k => E.symm.injective (hi (E.injective k)), fun k => hs fun y => ?_, E b, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := k (E y); exact ⟨E.symm x, E.injective hx⟩
  · show E (g (E.symm (E b))) = E b
    rw [E.symm_apply_apply, hb]
  · intro y hy
    have h1 : g (E.symm y) = E.symm y := E.injective (hy.trans (E.apply_symm_apply y).symm)
    rw [← hu _ h1, E.apply_symm_apply]

/-- `Statement:` a one-to-one `g` with no fixed point, beside `natSCR` on ℕ, is a `SelfCopyRef` map on `α ⊕ ℕ`. -/
theorem selfCopyRef_sum {α : Type} (g : α → α) (hi : Function.Injective g) (hg : ∀ x, g x ≠ x) :
    SelfCopyRef (Sum.map g natSCR) := by
  obtain ⟨ni, ns, b, hb, hu⟩ := natSCR_selfCopyRef
  refine ⟨?_, fun hs => ns fun y => ?_, .inr b, congrArg Sum.inr hb, ?_⟩
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (hi (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (ni (Sum.inr.inj h))
  · obtain ⟨x | x, hx⟩ := hs (.inr y)
    · cases hx
    · exact ⟨x, Sum.inr.inj hx⟩
  · rintro (x | x) hx
    · exact absurd (Sum.inl.inj hx) (hg x)
    · exact congrArg Sum.inr (hu x (Sum.inr.inj hx))

/-- `Statement:` given `DecAll`, `α` has a `SelfCopyRef` map iff ℕ embeds in `α` and `α` has a one-to-one
self-map with no fixed point. -/
theorem scr_iff_perType (hd : DecAll) (α : Type) : (∃ f : α → α, SelfCopyRef f) ↔
    (∃ e : ℕ → α, Function.Injective e) ∧ ∃ g : α → α, Function.Injective g ∧ ∀ x, g x ≠ x := by
  have em : ExcludedMiddle := em_of_decAll hd
  obtain ⟨d⟩ : Nonempty DecData := hd
  constructor
  · rintro ⟨f, hi, hs, b, hb, hu⟩
    obtain ⟨a, ha⟩ := exists_missed_of_em em f hs
    refine ⟨⟨_, natEmb_of_missed f hi a ha⟩, fun x => @ite _ (x = b) (d _) a (f x), ?_, ?_⟩
    · intro x y h
      cases d (x = b) with
      | isTrue k1 => cases d (y = b) with
        | isTrue k2 => exact k1.trans k2.symm
        | isFalse k2 =>
          simp only [ite_eq_left k1, ite_eq_right k2] at h; exact absurd h.symm (ha y)
      | isFalse k1 => cases d (y = b) with
        | isTrue k2 => simp only [ite_eq_right k1, ite_eq_left k2] at h; exact absurd h (ha x)
        | isFalse k2 => simp only [ite_eq_right k1, ite_eq_right k2] at h; exact hi h
    · intro x h
      cases d (x = b) with
      | isTrue k => simp only [ite_eq_left k] at h; exact ha b (hb.trans (k.symm.trans h.symm))
      | isFalse k => simp only [ite_eq_right k] at h; exact k (hu x h)
  · rintro ⟨⟨e, he⟩, g, gi, hg⟩
    exact ⟨_, selfCopyRef_conj (absorb d e he) _ (selfCopyRef_sum g gi hg)⟩

/-- `Statement:` S gives E. -/
theorem natEmb_of_scrAll (h : SCRAll) : NatEmb :=
  natEmb_of_dedMissed (dedMissed_of_dedNotOnto_em
    (fun α hα => (h α hα).imp fun _ hf => ⟨hf.1, hf.2.1⟩) (em_of_scrAll h))

/-- `Statement:` the "misses a point" form iff E. -/
theorem dedMissed_iff_natEmb : DedMissed ↔ NatEmb := by
  refine ⟨natEmb_of_dedMissed, fun h α hα => ?_⟩
  obtain ⟨d⟩ : Nonempty DecData := decAll_of_natEmb h
  obtain ⟨e, he⟩ := h α hα
  refine ⟨fun x => absorb d e he (.inl x), fun x y k => Sum.inl.inj ((absorb d e he).injective k),
    absorb d e he (.inr 0), fun x k => ?_⟩
  cases (absorb d e he).injective k

/-- `Statement:` E iff the "not onto" form and excluded middle. -/
theorem natEmb_iff_dedNotOnto_and_em : NatEmb ↔ DedNotOnto ∧ ExcludedMiddle :=
  ⟨fun h => ⟨fun α hα => (dedMissed_iff_natEmb.2 h α hα).imp fun _ hf =>
      ⟨hf.1, fun hs => hf.2.elim fun y hy => (hs y).elim hy⟩, em_of_natEmb h⟩,
   fun h => natEmb_of_dedMissed (dedMissed_of_dedNotOnto_em h.1 h.2)⟩

/-- `Statement:` MAIN: S iff E and F. -/
theorem scrAll_iff : SCRAll ↔ NatEmb ∧ FixFree := by
  constructor
  · intro h
    have hN := natEmb_of_scrAll h
    exact ⟨hN, fun α hα => ((scr_iff_perType (decAll_of_natEmb hN) α).1 (h α hα)).2⟩
  · rintro ⟨hN, hF⟩ α hα
    exact (scr_iff_perType (decAll_of_natEmb hN) α).2 ⟨hN α hα, hF α hα⟩

/-- `Statement:` S iff the "not onto" form and F. -/
theorem scrAll_iff_dedNotOnto_and_fixFree : SCRAll ↔ DedNotOnto ∧ FixFree :=
  scrAll_iff.trans ⟨fun h => ⟨(natEmb_iff_dedNotOnto_and_em.1 h.1).1, h.2⟩,
    fun h => ⟨natEmb_iff_dedNotOnto_and_em.2 ⟨h.1, em_of_fixFree h.2⟩, h.2⟩⟩

/-- `Statement:` "E gives S" iff "E gives F". -/
theorem clause_cost : (NatEmb → SCRAll) ↔ (NatEmb → FixFree) :=
  ⟨fun h k => (scrAll_iff.1 (h k)).2, fun h k => scrAll_iff.2 ⟨k, h k⟩⟩

/-- `Statement:` S gives the choice fragment. -/
theorem choiceFragment_of_scrAll (h : SCRAll) : ChoiceFragment :=
  cf_iff_decAll.2 (decAll_of_natEmb (scrAll_iff.1 h).1)

/-! ## § V. The permutation form -/

section Orbits
variable {α : Type} (f : α → α)

/-- `Statement:` `x` is the `n`-th iterate of `f` at some point outside the range of `f`. -/
def FromMissed (n : ℕ) (x : α) : Prop := ∃ a, (∀ z, f z ≠ a) ∧ f^[n] a = x

variable {f}

/-- `Statement:` for a one-to-one `f`, at most one `n` has `FromMissed f n x`. -/
theorem fromMissed_unique (hi : Function.Injective f) :
    ∀ {m n : ℕ} {x : α}, FromMissed f m x → FromMissed f n x → m = n
  | 0, 0, _, _, _ => rfl
  | 0, n + 1, _, ⟨_, ha, e⟩, ⟨b, _, e'⟩ =>
    absurd ((Function.iterate_succ_apply' f n b).symm.trans (e'.trans e.symm)) (ha _)
  | m + 1, 0, _, ⟨a, _, e⟩, ⟨_, hb, e'⟩ =>
    absurd ((Function.iterate_succ_apply' f m a).symm.trans (e.trans e'.symm)) (hb _)
  | m + 1, n + 1, _, ⟨a, ha, e⟩, ⟨b, hb, e'⟩ =>
    congrArg Nat.succ (fromMissed_unique hi ⟨a, ha, rfl⟩ ⟨b, hb, hi
      ((Function.iterate_succ_apply' f n b).symm.trans ((e'.trans e.symm).trans
        (Function.iterate_succ_apply' f m a)))⟩)

/-- `Statement:` for a one-to-one `f`, `f x` is `n + 1` steps along iff `x` is `n` steps along. -/
theorem fromMissed_succ (hi : Function.Injective f) {n : ℕ} {x : α} :
    FromMissed f (n + 1) (f x) ↔ FromMissed f n x :=
  ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, hi ((Function.iterate_succ_apply' f n a).symm.trans e)⟩,
   fun ⟨a, ha, e⟩ => ⟨a, ha, (Function.iterate_succ_apply' f n a).trans (congrArg f e)⟩⟩

/-- `Statement:` a point `n + 1` steps along is `f` of a point `n` steps along. -/
theorem fromMissed_pred {n : ℕ} {y : α} (h : FromMissed f (n + 1) y) :
    ∃ x, FromMissed f n x ∧ y = f x :=
  h.elim fun a ⟨ha, e⟩ => ⟨f^[n] a, ⟨a, ha, rfl⟩, e.symm.trans (Function.iterate_succ_apply' f n a)⟩

variable (f) in
/-- `Statement:` `y = f x` with `x` an even number of steps along or no number of steps along, or `x = f y`
with `y` an even number of steps along. -/
def OrbitSwap (x y : α) : Prop :=
  (∃ n, FromMissed f (2 * n) x ∧ y = f x) ∨ (∃ n, FromMissed f (2 * n) y ∧ x = f y) ∨
    ((¬ ∃ n, FromMissed f n x) ∧ y = f x)

/-- `Statement:` every natural number is `2 * k` or `2 * k + 1` for some `k`. -/
theorem exists_two_mul (n : ℕ) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 :=
  ⟨n / 2, (Nat.mod_two_eq_zero_or_one n).imp (fun _ => by omega) fun _ => by omega⟩

/-- `Statement:` under excluded middle, for a one-to-one `f`, `OrbitSwap f` relates each `x` to exactly one `y`. -/
theorem orbitSwap_right (em : ExcludedMiddle) (hi : Function.Injective f) (x : α) :
    ∃! y, OrbitSwap f x y := by
  rcases em (∃ n, FromMissed f n x) with ⟨n, hn⟩ | hx
  · rcases exists_two_mul n with ⟨k, rfl | rfl⟩
    · refine ⟨f x, Or.inl ⟨k, hn, rfl⟩, ?_⟩
      rintro y (⟨_, -, e⟩ | ⟨m, hm, e⟩ | ⟨h, -⟩)
      · exact e
      · have := fromMissed_unique hi hn (e ▸ (fromMissed_succ hi).2 hm)
        exfalso; omega
      · exact absurd ⟨_, hn⟩ h
    · obtain ⟨y, hy, e⟩ := fromMissed_pred hn
      refine ⟨y, Or.inr (Or.inl ⟨k, hy, e⟩), ?_⟩
      rintro z (⟨m, hm, -⟩ | ⟨_, -, e'⟩ | ⟨h, -⟩)
      · have := fromMissed_unique hi hn hm
        exfalso; omega
      · exact hi (e'.symm.trans e)
      · exact absurd ⟨_, hn⟩ h
  · refine ⟨f x, Or.inr (Or.inr ⟨hx, rfl⟩), ?_⟩
    rintro y (⟨_, -, e⟩ | ⟨m, hm, e⟩ | ⟨-, e⟩)
    · exact e
    · exact absurd ⟨_, e ▸ (fromMissed_succ hi).2 hm⟩ hx
    · exact e

/-- `Statement:` under excluded middle, for a one-to-one `f`, `OrbitSwap f` relates exactly one `x` to each `y`. -/
theorem orbitSwap_left (em : ExcludedMiddle) (hi : Function.Injective f) (y : α) :
    ∃! x, OrbitSwap f x y := by
  rcases em (∃ n, FromMissed f n y) with ⟨n, hn⟩ | hy
  · have no : ∀ x, (¬ ∃ n, FromMissed f n x) → y ≠ f x := fun x hx e => by
      cases n with
      | zero => exact hn.elim fun a ha => ha.1 x (e.symm.trans ha.2.symm)
      | succ n => exact hx ⟨n, (fromMissed_succ hi).1 (e ▸ hn)⟩
    rcases exists_two_mul n with ⟨k, rfl | rfl⟩
    · refine ⟨f y, Or.inr (Or.inl ⟨k, hn, rfl⟩), ?_⟩
      rintro x (⟨m, hm, e⟩ | ⟨_, -, e⟩ | ⟨h, e⟩)
      · have := fromMissed_unique hi hn (e ▸ (fromMissed_succ hi).2 hm)
        exfalso; omega
      · exact e
      · exact absurd e (no x h)
    · obtain ⟨x, hx, e⟩ := fromMissed_pred hn
      refine ⟨x, Or.inl ⟨k, hx, e⟩, ?_⟩
      rintro z (⟨_, -, e'⟩ | ⟨m, hm, -⟩ | ⟨h, e'⟩)
      · exact hi (e'.symm.trans e)
      · have := fromMissed_unique hi hn hm
        exfalso; omega
      · exact absurd e' (no z h)
  · rcases em (∃ x, f x = y) with ⟨x, e⟩ | h
    · refine ⟨x, Or.inr (Or.inr ⟨fun ⟨n, hn⟩ => hy ⟨_, e ▸ (fromMissed_succ hi).2 hn⟩, e.symm⟩), ?_⟩
      rintro z (⟨_, -, e'⟩ | ⟨m, hm, -⟩ | ⟨-, e'⟩)
      · exact hi (e'.symm.trans e.symm)
      · exact absurd ⟨_, hm⟩ hy
      · exact hi (e'.symm.trans e.symm)
    · exact absurd ⟨0, y, fun x hx => h ⟨x, hx⟩, rfl⟩ hy

/-- `Statement:` if `f` has no fixed point, `OrbitSwap f` relates no point to itself. -/
theorem orbitSwap_irrefl (hx : ∀ x, f x ≠ x) (x : α) : ¬ OrbitSwap f x x := by
  rintro (⟨_, -, e⟩ | ⟨_, -, e⟩ | ⟨-, e⟩) <;> exact hx x e.symm

end Orbits

/-- `Statement:` under excluded middle, a one-to-one self-map with no fixed point gives a relation that
relates each point to exactly one, exactly one to each point, and no point to itself. -/
theorem exists_fixFree_permGraph_of_em (em : ExcludedMiddle) {α : Type}
    (h : ∃ f : α → α, Function.Injective f ∧ ∀ x, f x ≠ x) :
    ∃ R : α → α → Prop, (∀ x, ∃! y, R x y) ∧ (∀ y, ∃! x, R x y) ∧ ∀ x, ¬ R x x :=
  h.elim fun f hf => ⟨OrbitSwap f, orbitSwap_right em hf.1, orbitSwap_left em hf.1, orbitSwap_irrefl hf.2⟩

/-- `Statement:` given excluded middle and unique choice into `α`, `α` has a permutation with no fixed point iff it
has a one-to-one self-map with no fixed point. -/
theorem exists_fixFree_perm_iff (em : ExcludedMiddle) {α : Type} (uc : UCAt α) :
    (∃ σ : Equiv.Perm α, ∀ x, σ x ≠ x) ↔ ∃ f : α → α, Function.Injective f ∧ ∀ x, f x ≠ x := by
  refine ⟨fun ⟨σ, h⟩ => ⟨σ, σ.injective, h⟩, fun h => ?_⟩
  obtain ⟨R, hr, hl, hn⟩ := exists_fixFree_permGraph_of_em em h
  obtain ⟨u⟩ := uc
  exact ⟨⟨fun x => (u _ (hr x)).1, fun y => (u _ (hl y)).1,
    fun x => (hl _).unique (u _ (hl _)).2 (u _ (hr x)).2,
    fun y => (hr _).unique (u _ (hr _)).2 (u _ (hl y)).2⟩, fun x e =>
    hn x ((congrArg (R x) e).mp (u _ (hr x)).2)⟩

/-- `Statement:` the permutation form gives F. -/
theorem fixFree_of_fixFreePerm (h : FixFreePerm) : FixFree :=
  fun α hα => (h α hα).elim fun σ hσ => ⟨σ, σ.injective, hσ⟩

/-- `Statement:` given unique choice at every type, F iff the permutation form. -/
theorem fixFree_iff_fixFreePerm (uc : UniqueChoice) : FixFree ↔ FixFreePerm :=
  ⟨fun h α hα => (exists_fixFree_perm_iff (em_of_fixFree h) (uc α)).2 (h α hα), fixFree_of_fixFreePerm⟩

/-- `Statement:` E and the permutation form give S. -/
theorem scrAll_of_natEmb_of_fixFreePerm (hN : NatEmb) (hF : FixFreePerm) : SCRAll :=
  scrAll_iff.2 ⟨hN, fixFree_of_fixFreePerm hF⟩

/-- `Statement:` given unique choice at every type, S iff E and the permutation form. -/
theorem scrAll_iff_natEmb_and_fixFreePerm (uc : UniqueChoice) : SCRAll ↔ NatEmb ∧ FixFreePerm :=
  scrAll_iff.trans (and_congr_right fun _ => fixFree_iff_fixFreePerm uc)

/-! ## § VI. Over countable choice -/

section CC
variable {α : Type} (d : DecData) (x0 : α) (L : ℕ → List α)

/-- `Statement:` the first entry of `L l.length` that is not in `l`, or `x0` if there is none. -/
def pickFresh (l : List α) : α := ((L l.length).find? (fun x => @decide (x ∉ l) (d _))).getD x0

/-- `Statement:` the list built from `[]` by adding `pickFresh` of the list so far, `n` times. -/
def freshList : ℕ → List α
  | 0 => []
  | n + 1 => pickFresh d x0 L (freshList n) :: freshList n

/-- `Statement:` the point picked at stage `n` is in every later list. -/
theorem pickFresh_mem (n k : ℕ) : pickFresh d x0 L (freshList d x0 L n) ∈ freshList d x0 L (n + 1 + k) := by
  induction k with
  | zero => exact List.mem_cons_self
  | succ k ih => exact List.mem_cons_of_mem _ ih

/-- `Statement:` if each `L n` has `n + 1` entries and no repeats, the point picked is not in the list. -/
theorem pickFresh_notMem (hL : ∀ n, (L n).Nodup ∧ (L n).length = n + 1) (a : List α) :
    pickFresh d x0 L a ∉ a := by
  unfold pickFresh
  cases h : (L a.length).find? (fun x => @decide (x ∉ a) (d _)) with
  | some x =>
    have h' : @decide (x ∉ a) (d _) = true := List.find?_some (p := fun x => @decide (x ∉ a) (d _)) h
    exact @of_decide_eq_true _ (d _) h'
  | none =>
    exfalso
    have hsub : L a.length ⊆ a := fun x hx => by
      have := List.find?_eq_none.1 h x hx
      cases d (x ∈ a) with
      | isTrue k => exact k
      | isFalse k => exact absurd (@decide_eq_true _ (d _) k) this
    have := ((hL a.length).1.subperm hsub).length_le
    have := (hL a.length).2
    omega

end CC

/-- `Statement:` given a decision of every proposition, a type listed without repeats is finite. -/
theorem finite_of_nodup_list {α : Type} (d : DecData) (l : List α) (hn : l.Nodup)
    (hc : ∀ x, x ∈ l) : Finite α := by
  have hl : ∀ x, ∃ i, l[i]? = some x := fun x => List.mem_iff_getElem?.1 (hc x)
  let i : α → ℕ := fun x => @Nat.find _ (fun n => d (l[n]? = some x)) (hl x)
  have hi : ∀ x, l[i x]? = some x := fun x => @Nat.find_spec _ (fun n => d (l[n]? = some x)) (hl x)
  have hlt : ∀ x, i x < l.length := fun x => (List.getElem?_eq_some_iff.1 (hi x)).1
  refine Finite.intro (n := l.length) ⟨fun x => ⟨i x, hlt x⟩, fun k => l[k.val], fun x => ?_, fun k => ?_⟩
  · exact (List.getElem?_eq_some_iff.1 (hi x)).2
  · refine Fin.ext ?_
    have h1 : l[i l[k.val]]? = l[k.val]? := (hi _).trans (List.getElem?_eq_getElem k.isLt).symm
    exact (List.Nodup.getElem?_inj (hlt _) hn).1 h1

/-- `Statement:` countable choice and `DecAll` give E. -/
theorem natEmb_of_cc_decAll (cc : CountableChoice) (hd : DecAll) : NatEmb := by
  intro α hα
  obtain ⟨d⟩ : Nonempty DecData := hd
  have hex : ∀ n, ∃ l : List α, l.Nodup ∧ l.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], List.nodup_nil, rfl⟩
    | succ n ih =>
      obtain ⟨l, h1, h2⟩ := ih
      cases d (∃ x, x ∉ l) with
      | isTrue h =>
        obtain ⟨x, hx⟩ := h
        exact ⟨x :: l, List.nodup_cons.2 ⟨hx, h1⟩, congrArg Nat.succ h2⟩
      | isFalse h =>
        refine absurd (finite_of_nodup_list d l h1 fun x => ?_) hα.not_finite
        cases d (x ∈ l) with
        | isTrue k => exact k
        | isFalse k => exact absurd ⟨x, k⟩ h
  obtain ⟨L, hL⟩ := cc _ _ fun n => hex (n + 1)
  obtain ⟨x0, -⟩ := List.exists_mem_of_length_pos (show 0 < (L 0).length by rw [(hL 0).2]; omega)
  have lt : ∀ m n, m < n → pickFresh d x0 L (freshList d x0 L m) ≠
      pickFresh d x0 L (freshList d x0 L n) := fun m n hmn h => by
    refine pickFresh_notMem d x0 L hL (freshList d x0 L n) ?_
    rw [← h]
    have := pickFresh_mem d x0 L m (n - (m + 1))
    rwa [show m + 1 + (n - (m + 1)) = n by omega] at this
  refine ⟨fun n => pickFresh d x0 L (freshList d x0 L n), fun m n h => ?_⟩
  rcases Nat.lt_trichotomy m n with k | k | k
  · exact absurd h (lt _ _ k)
  · exact k
  · exact absurd h.symm (lt _ _ k)

/-- `Statement:` given countable choice, E iff the choice fragment. -/
theorem natEmb_iff_choiceFragment_of_cc (cc : CountableChoice) : NatEmb ↔ ChoiceFragment :=
  ⟨fun h => cf_iff_decAll.2 (decAll_of_natEmb h), fun h => natEmb_of_cc_decAll cc (cf_iff_decAll.1 h)⟩

-- Neither side of the next equivalence is proved or refuted here.
/-- `Statement:` given countable choice, "excluded middle gives E" iff "excluded middle gives `DecAll`". -/
theorem em_gap_of_cc (cc : CountableChoice) :
    (ExcludedMiddle → NatEmb) ↔ (ExcludedMiddle → DecAll) :=
  ⟨fun h em => decAll_of_natEmb (h em), fun h em => natEmb_of_cc_decAll cc (h em)⟩

/-- `Statement:` given countable choice, S iff the choice fragment and F. -/
theorem scrAll_iff_of_cc (cc : CountableChoice) : SCRAll ↔ ChoiceFragment ∧ FixFree :=
  scrAll_iff.trans (and_congr_left fun _ => natEmb_iff_choiceFragment_of_cc cc)

/-- `Statement:` given countable choice and unique choice into `Bool`, S iff F. -/
theorem scrAll_iff_fixFree (cc : CountableChoice) (uc : UCAt Bool) : SCRAll ↔ FixFree :=
  (scrAll_iff_of_cc cc).trans ⟨And.right, fun h =>
    ⟨cf_iff_em_and_ucBool.2 ⟨em_of_fixFree h, uc⟩, h⟩⟩

/-! ## § VII. The upper bound: Zermelo choice, as a hypothesis -/

section Tower
variable {E : Type} (s : (E → Prop) → E → Prop)

/-- `Statement:` the predicates generated by `s` and by unions. -/
inductive ClosedTower : (E → Prop) → Prop
  | step (A : E → Prop) : ClosedTower A → ClosedTower (s A)
  | union (C : (E → Prop) → Prop) : (∀ A, C A → ClosedTower A) → ClosedTower (fun e => ∃ A, C A ∧ A e)

variable (em : ExcludedMiddle) (h1 : ∀ A e, A e → s A e)
include em h1

/-- `Statement:` given excluded middle, if `s` only adds, and every generated `B ⊆ A` is `A` or has `s B ⊆ A`, then
for every generated `B`, `B ⊆ A` or `s A ⊆ B`. -/
theorem closedTower_cmp_of_ext {A : E → Prop}
    (hA : ∀ B, ClosedTower s B → (∀ e, B e → A e) → B = A ∨ ∀ e, s B e → A e) :
    ∀ B, ClosedTower s B → (∀ e, B e → A e) ∨ (∀ e, s A e → B e) := by
  intro B hB
  induction hB with
  | step B hB ih =>
    rcases ih with k | k
    · rcases hA B hB k with rfl | l
      · exact Or.inr fun _ h => h
      · exact Or.inl l
    · exact Or.inr fun e he => h1 _ _ (k e he)
  | union C hC ih =>
    rcases em (∃ D, C D ∧ ∀ e, s A e → D e) with ⟨D, hD, k⟩ | k
    · exact Or.inr fun e he => ⟨D, hD, k e he⟩
    · exact Or.inl fun e ⟨D, hD, he⟩ => (ih D hD).elim (fun l => l e he) fun l => absurd ⟨D, hD, l⟩ k

/-- `Statement:` given excluded middle, if `s` only adds, then for generated `A` and `B` with `B ⊆ A`, `B` is `A` or
`s B ⊆ A`. -/
theorem closedTower_ext {A : E → Prop} (hA : ClosedTower s A) :
    ∀ B, ClosedTower s B → (∀ e, B e → A e) → B = A ∨ ∀ e, s B e → A e := by
  have anti : ∀ {P Q : E → Prop}, (∀ e, P e → Q e) → (∀ e, Q e → P e) → P = Q :=
    fun h k => funext fun e => propext ⟨h e, k e⟩
  induction hA with
  | step A _ ih =>
    intro B hB hBA
    rcases closedTower_cmp_of_ext s em h1 ih B hB with k | k
    · rcases ih B hB k with rfl | l
      · exact Or.inr fun _ h => h
      · exact Or.inr fun e he => h1 _ _ (l e he)
    · exact Or.inl (anti hBA k)
  | union C hC ih =>
    intro B hB hBU
    rcases em (∃ D, C D ∧ ∀ e, B e → D e) with ⟨D, hD, k⟩ | k
    · rcases ih D hD B hB k with rfl | l
      · rcases closedTower_cmp_of_ext s em h1 (ih B hD) _ (ClosedTower.union C hC) with m | m
        · exact Or.inl (anti hBU m)
        · exact Or.inr m
      · exact Or.inr fun e he => ⟨D, hD, l e he⟩
    · exact Or.inl (anti hBU fun e ⟨D, hD, he⟩ =>
        (closedTower_cmp_of_ext s em h1 (ih D hD) B hB).elim (fun l => absurd ⟨D, hD, l⟩ k)
          fun l => l e (h1 _ _ he))

/-- `Statement:` given excluded middle, if `s` only adds, then for generated `A` and `B`, `B ⊆ A` or `s A ⊆ B`. -/
theorem closedTower_cmp {A : E → Prop} (hA : ClosedTower s A) :
    ∀ B, ClosedTower s B → (∀ e, B e → A e) ∨ (∀ e, s A e → B e) :=
  closedTower_cmp_of_ext s em h1 (closedTower_ext s em h1 hA)

/-- `Statement:` under the same hypotheses, excluded middle included, any two generated predicates are comparable by inclusion. -/
theorem closedTower_total {A B : E → Prop} (hA : ClosedTower s A) (hB : ClosedTower s B) :
    (∀ e, B e → A e) ∨ (∀ e, A e → B e) :=
  (closedTower_cmp s em h1 hA B hB).imp id fun k e he => k e (h1 _ _ he)

end Tower

/-- `Statement:` the step on predicates of `Bool` that adds `false`, and adds everything once `false` is in. -/
def fillStep (A : Bool → Prop) (e : Bool) : Prop := A e ∨ e = false ∨ A false

/-- `Statement:` "any two predicates generated by `fillStep` and unions are comparable by inclusion" gives excluded
middle (left to right); excluded middle, assumed, gives it (right to left). -/
theorem closedTower_fillStep_total_iff_em :
    (∀ A B : Bool → Prop, ClosedTower fillStep A → ClosedTower fillStep B →
      (∀ e, B e → A e) ∨ ∀ e, A e → B e) ↔ ExcludedMiddle := by
  refine ⟨fun h r => ?_, fun em _ _ hA hB => closedTower_total fillStep em (fun _ _ => Or.inl) hA hB⟩
  have h0 : ClosedTower fillStep (fun e => ∃ A : Bool → Prop, False ∧ A e) :=
    .union (fun _ => False) fun _ k => k.elim
  have h1 := h0.step
  have h3 := ClosedTower.union (s := fillStep) (fun A => r ∧ A = fillStep (fillStep _)) fun A k => k.2 ▸ h1.step
  rcases h _ _ h1 h3 with k | k
  · refine Or.inr fun hr => ?_
    rcases k true ⟨_, ⟨hr, rfl⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ with ⟨_, f, _⟩ | f | ⟨_, f, _⟩
    · exact f
    · cases f
    · exact f
  · obtain ⟨_, ⟨hr, _⟩, _⟩ := k false (Or.inr (Or.inl rfl))
    exact Or.inl hr

/-- `Statement:` the conclusion of `closedTower_total`, for every type and every `s` that only adds, gives excluded
middle (left to right); excluded middle, assumed, gives it (right to left). -/
theorem closedTower_total_iff_em :
    (∀ (E : Type) (s : (E → Prop) → E → Prop), (∀ A e, A e → s A e) → ∀ A B : E → Prop,
      ClosedTower s A → ClosedTower s B → (∀ e, B e → A e) ∨ ∀ e, A e → B e) ↔ ExcludedMiddle :=
  ⟨fun h => closedTower_fillStep_total_iff_em.1 (h Bool fillStep fun _ _ => Or.inl),
    fun em _ s h1 _ _ hA hB => closedTower_total s em h1 hA hB⟩

section Pairing
variable {α : Type}

/-- `Statement:` `x` is an entry of some pair in `A`. -/
def Covered (A : α × α → Prop) (x : α) : Prop := ∃ e, A e ∧ (e.1 = x ∨ e.2 = x)

/-- `Statement:` the entries of `e` are distinct and neither is an entry of a pair in `A`. -/
def FreePair (A : α × α → Prop) (e : α × α) : Prop := e.1 ≠ e.2 ∧ ¬ Covered A e.1 ∧ ¬ Covered A e.2

/-- `Statement:` `A` with the chosen `FreePair` added, if there is one. -/
def addPair (c : ∀ S : α × α → Prop, (∃ b, S b) → {b // S b}) (A : α × α → Prop) : α × α → Prop :=
  fun e => A e ∨ ∃ h : ∃ e, FreePair A e, e = (c (FreePair A) h).1

/-- `Statement:` the entries of each pair in `A` are distinct, and two pairs in `A` that share an entry are equal. -/
def IsPairing (A : α × α → Prop) : Prop := (∀ e, A e → e.1 ≠ e.2) ∧
  ∀ e e' x, A e → A e' → (e.1 = x ∨ e.2 = x) → (e'.1 = x ∨ e'.2 = x) → e = e'

end Pairing

/-- `Statement:` given `ZermeloAC`, every type has a pairing that leaves out at most one point. -/
theorem exists_maximal_pairing (ac : ZermeloAC) (α : Type) :
    ∃ M : α × α → Prop, IsPairing M ∧ ∀ x y, ¬ Covered M x → ¬ Covered M y → x = y := by
  have em := em_of_zermeloAC ac
  obtain ⟨c⟩ := ac (α × α)
  have h1 : ∀ A e, A e → addPair c A e := fun _ _ => Or.inl
  have good : ∀ A, ClosedTower (addPair c) A → IsPairing A := by
    intro A hA
    induction hA with
    | step A hA ih =>
      refine ⟨fun e he => he.elim (ih.1 e) fun ⟨h, q⟩ => q ▸ (c (FreePair A) h).2.1, ?_⟩
      rintro e e' x (he | ⟨h, q⟩) (he' | ⟨h', q'⟩) hx hx'
      · exact ih.2 e e' x he he' hx hx'
      · exfalso
        have ok := (c (FreePair A) h').2
        rw [← q'] at ok
        rcases hx' with r | r
        · exact ok.2.1 (r ▸ ⟨e, he, hx⟩)
        · exact ok.2.2 (r ▸ ⟨e, he, hx⟩)
      · exfalso
        have ok := (c (FreePair A) h).2
        rw [← q] at ok
        rcases hx with r | r
        · exact ok.2.1 (r ▸ ⟨e', he', hx'⟩)
        · exact ok.2.2 (r ▸ ⟨e', he', hx'⟩)
      · exact q.trans q'.symm
    | union C hC ih =>
      refine ⟨fun e ⟨A, hA, he⟩ => (ih A hA).1 e he, ?_⟩
      rintro e e' x ⟨A, hA, he⟩ ⟨B, hB, he'⟩ hx hx'
      rcases closedTower_total (addPair c) em h1 (hC A hA) (hC B hB) with k | k
      · exact (ih A hA).2 e e' x he (k _ he') hx hx'
      · exact (ih B hB).2 e e' x (k _ he) he' hx hx'
  have hM : ClosedTower (addPair c) (fun e => ∃ A, ClosedTower (addPair c) A ∧ A e) :=
    ClosedTower.union _ fun _ h => h
  refine ⟨_, good _ hM, fun x y hx hy => (em (x = y)).elim id fun hne => ?_⟩
  exfalso
  have hex : ∃ e, FreePair (fun e => ∃ A, ClosedTower (addPair c) A ∧ A e) e := ⟨(x, y), hne, hx, hy⟩
  have ok := (c _ hex).2
  exact ok.2.1 ⟨(c _ hex).1, ⟨_, ClosedTower.step _ hM, Or.inr ⟨hex, rfl⟩⟩, Or.inl rfl⟩

/-- `Statement:` `ZermeloAC` gives `DecAll`. -/
theorem decAll_of_zermeloAC (ac : ZermeloAC) : DecAll :=
  decAll_iff_em_and_ucBool.2 ⟨em_of_zermeloAC ac, ucAt_of_zermeloAt (ac Bool)⟩

/-- `Statement:` `ZermeloAC` gives countable choice. -/
theorem cc_of_zermeloAC (ac : ZermeloAC) : CountableChoice := fun β R h =>
  (ac β).elim fun c => ⟨fun n => (c (R n) (h n)).1, fun n => (c (R n) (h n)).2⟩

/-- `Statement:` `ZermeloAC` gives F. -/
theorem fixFree_of_zermeloAC (ac : ZermeloAC) : FixFree := by
  intro α hα
  obtain ⟨e, he⟩ := natEmb_of_cc_decAll (cc_of_zermeloAC ac) (decAll_of_zermeloAC ac) α hα
  obtain ⟨M, ⟨hne, huq⟩, hM⟩ := exists_maximal_pairing ac α
  obtain ⟨d⟩ : Nonempty DecData := decAll_of_zermeloAC ac
  obtain ⟨c⟩ := ac α
  let P : α → α → Prop := fun x y => M (x, y) ∨ M (y, x)
  have cov : ∀ x, ¬ (∃ y, P x y) → ¬ Covered M x := fun x h ⟨⟨u, v⟩, hm, k⟩ => by
    rcases k with k | k
    · exact h ⟨v, Or.inl ((show u = x from k) ▸ hm)⟩
    · exact h ⟨u, Or.inr ((show v = x from k) ▸ hm)⟩
  have back : ∀ x y z, P x z → P y z → x = y := by
    rintro x y z (h | h) (h' | h')
    · exact congrArg Prod.fst (huq _ _ z h h' (Or.inr rfl) (Or.inr rfl))
    · have := huq _ _ z h h' (Or.inr rfl) (Or.inl rfl)
      exact (congrArg Prod.fst this).trans (congrArg Prod.snd this)
    · have := huq _ _ z h h' (Or.inl rfl) (Or.inr rfl)
      exact (congrArg Prod.snd this).trans (congrArg Prod.fst this)
    · exact congrArg Prod.snd (huq _ _ z h h' (Or.inl rfl) (Or.inl rfl))
  have irr : ∀ x, ¬ P x x := fun x h => h.elim (fun k => hne _ k rfl) fun k => hne _ k rfl
  let g : α ⊕ ℕ → α ⊕ ℕ := fun z => match z with
    | .inl x => match d (∃ y, P x y) with
      | isTrue h => .inl (c (P x) h).1
      | isFalse _ => .inr 0
    | .inr n => .inr (n + 1)
  have gl : ∀ x, (∃ y, P x y ∧ g (.inl x) = .inl y) ∨ ((¬ ∃ y, P x y) ∧ g (.inl x) = .inr 0) := by
    intro x
    show (∃ y, P x y ∧ (match d (∃ y, P x y) with
      | isTrue h => .inl (c (P x) h).1
      | isFalse _ => .inr 0 : α ⊕ ℕ) = .inl y) ∨ ((¬ ∃ y, P x y) ∧ (match d (∃ y, P x y) with
      | isTrue h => .inl (c (P x) h).1
      | isFalse _ => .inr 0 : α ⊕ ℕ) = .inr 0)
    cases d (∃ y, P x y) with
    | isTrue h => exact Or.inl ⟨_, (c (P x) h).2, rfl⟩
    | isFalse h => exact Or.inr ⟨h, rfl⟩
  have gi : Function.Injective g := by
    rintro (x | m) (y | n) h
    · rcases gl x with ⟨u, hu, eu⟩ | ⟨hu, eu⟩ <;> rcases gl y with ⟨v, hv, ev⟩ | ⟨hv, ev⟩ <;> rw [eu, ev] at h
      · exact congrArg Sum.inl (back x y u hu ((Sum.inl.inj h).symm ▸ hv))
      · cases h
      · cases h
      · exact congrArg Sum.inl (hM x y (cov x hu) (cov y hv))
    · rcases gl x with ⟨u, hu, eu⟩ | ⟨hu, eu⟩ <;> rw [eu] at h
      · cases h
      · exact absurd (Sum.inr.inj h) (by omega)
    · rcases gl y with ⟨u, hu, eu⟩ | ⟨hu, eu⟩ <;> rw [eu] at h
      · cases h
      · exact absurd (Sum.inr.inj h) (by omega)
    · have := Sum.inr.inj h
      exact congrArg Sum.inr (by omega)
  have gf : ∀ z, g z ≠ z := by
    rintro (x | n) h
    · rcases gl x with ⟨u, hu, eu⟩ | ⟨hu, eu⟩ <;> rw [eu] at h
      · exact irr x ((Sum.inl.inj h) ▸ hu)
      · cases h
    · have := Sum.inr.inj h
      omega
  let A := absorb d e he
  refine ⟨fun x => A (g (A.symm x)), fun x y h => A.symm.injective (gi (A.injective h)), fun x h => ?_⟩
  exact gf (A.symm x) (A.injective (h.trans (A.apply_symm_apply x).symm))

/-- `Statement:` `ZermeloAC` gives S. -/
theorem scrAll_of_zermeloAC (ac : ZermeloAC) : SCRAll :=
  scrAll_iff.2 ⟨natEmb_of_cc_decAll (cc_of_zermeloAC ac) (decAll_of_zermeloAC ac), fixFree_of_zermeloAC ac⟩

/-! ## § VIII. Controls -/

/-- `Statement:` a finite type has no `SelfCopyRef` map. -/
theorem not_exists_selfCopyRef_of_finite {α : Type} [Finite α] : ¬ ∃ f : α → α, SelfCopyRef f :=
  fun ⟨f, hf⟩ => no_selfCopyRef_of_finite_constructive f hf

-- Statement: `Unit` and `Empty` have none; ℕ has one, with no hypothesis.
example : ¬ ∃ f : Unit → Unit, SelfCopyRef f := fun ⟨_, _, hs, _⟩ => hs fun y => ⟨y, rfl⟩
example : ¬ ∃ f : Empty → Empty, SelfCopyRef f := fun ⟨_, _, _, b, _⟩ => b.elim
example : ∃ f : ℕ → ℕ, SelfCopyRef f := ⟨_, natSCR_selfCopyRef⟩

/-- `Statement:` `Bool` has no `SelfCopyRef` map. -/
theorem not_exists_selfCopyRef_bool : ¬ ∃ f : Bool → Bool, SelfCopyRef f :=
  @not_exists_selfCopyRef_of_finite Bool (Finite.intro (n := 2) ⟨fun b => cond b 1 0, fun i => decide (i.val = 1),
    fun b => by cases b <;> rfl, fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl⟩)

/-- `Statement:` `Fin 3` has no `SelfCopyRef` map. -/
theorem not_exists_selfCopyRef_fin3 : ¬ ∃ f : Fin 3 → Fin 3, SelfCopyRef f :=
  @not_exists_selfCopyRef_of_finite (Fin 3) (Finite.intro (Equiv.refl _))

/-- `Statement:` `Bool` has a one-to-one self-map with no fixed point. -/
theorem bool_fixFree : ∃ f : Bool → Bool, Function.Injective f ∧ ∀ x, f x ≠ x := by
  refine ⟨not, fun a b h => ?_, fun a h => ?_⟩
  · cases a <;> cases b <;> first | rfl | cases h
  · cases a <;> cases h

/-- `Statement:` `Fin 3` has a one-to-one self-map with no fixed point. -/
theorem fin3_fixFree : ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ ∀ x, f x ≠ x :=
  ⟨fun i => i + 1, fun a b h => (show ∀ a b : Fin 3, a + 1 = b + 1 → a = b by decide) a b h,
    fun a h => (show ∀ a : Fin 3, a + 1 ≠ a by decide) a h⟩

-- Statement: so has `Empty`, and `Unit` has none.
example : ∃ f : Empty → Empty, Function.Injective f ∧ ∀ x, f x ≠ x := ⟨id, fun x => x.elim, fun x => x.elim⟩
example : ¬ ∃ f : Unit → Unit, Function.Injective f ∧ ∀ x, f x ≠ x := fun ⟨_, _, h⟩ => h () rfl

/-- `Statement:` with no decision assumed, a one-to-one `g` on `α` with no fixed point and a point outside its
range give a `SelfCopyRef` map on `Option α`. -/
theorem exists_selfCopyRef_option {α : Type} (g : α → α) (hi : Function.Injective g) (hg : ∀ x, g x ≠ x) (y : α)
    (hy : ∀ x, g x ≠ y) : ∃ f : Option α → Option α, SelfCopyRef f := by
  refine ⟨Option.map g, Option.map_injective hi, fun hs => ?_, none, rfl, ?_⟩
  · obtain ⟨x, hx⟩ := hs (some y)
    cases x with
    | none => cases hx
    | some x => exact hy x (Option.some.inj hx)
  · intro x hx
    cases x with
    | none => rfl
    | some x => exact absurd (Option.some.inj hx) (hg x)

end ZeroParadox.SelfCopyPrice

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox.SelfCopyPrice

-- The statement controls and the other definitions.
#print axioms SCRAll
#print axioms DedNotOnto
#print axioms DedMissed
#print axioms NatEmb
#print axioms FixFree
#print axioms FixFreePerm
#print axioms NatEmbToSCR
#print axioms CountableChoice
#print axioms DecData
#print axioms glue
#print axioms glueMk
#print axioms seqIndex
#print axioms absorbTo
#print axioms absorbFrom
#print axioms absorb
#print axioms FromMissed
#print axioms OrbitSwap
#print axioms pickFresh
#print axioms freshList
#print axioms ClosedTower
#print axioms fillStep
#print axioms Covered
#print axioms FreePair
#print axioms addPair
#print axioms IsPairing
-- The one declaration here that reports `Classical.choice`: it restates the corpus theorem.
#print axioms scrAll_classical
-- The reductions, the equivalences and the controls.
#print axioms natEmb_of_missed
#print axioms infinite_of_natEmb
#print axioms exists_bound_of_finite
#print axioms exists_missed_of_em
#print axioms em_of_nonempty
#print axioms em_of_scrAll
#print axioms em_of_natEmb
#print axioms decAll_of_finite_prop
#print axioms decAll_of_natEmb
#print axioms higgs
#print axioms nn_decAll_of_dedNotOnto
#print axioms glueMk_eq
#print axioms glue_all_eq
#print axioms em_of_fixFree_on_natEmb
#print axioms em_of_fixFree
#print axioms fin3_pigeon
#print axioms bool_pigeon
#print axioms em_of_natEmbToSCR
#print axioms frr_nat_of_natEmb
#print axioms natEmb_of_dedMissed
#print axioms dedMissed_of_dedNotOnto_em
#print axioms seqIndex_apply
#print axioms seqIndex_some
#print axioms selfCopyRef_conj
#print axioms selfCopyRef_sum
#print axioms scr_iff_perType
#print axioms natEmb_of_scrAll
#print axioms dedMissed_iff_natEmb
#print axioms natEmb_iff_dedNotOnto_and_em
#print axioms scrAll_iff
#print axioms scrAll_iff_dedNotOnto_and_fixFree
#print axioms clause_cost
#print axioms choiceFragment_of_scrAll
#print axioms fromMissed_unique
#print axioms fromMissed_succ
#print axioms fromMissed_pred
#print axioms exists_two_mul
#print axioms orbitSwap_right
#print axioms orbitSwap_left
#print axioms orbitSwap_irrefl
#print axioms exists_fixFree_permGraph_of_em
#print axioms exists_fixFree_perm_iff
#print axioms fixFree_of_fixFreePerm
#print axioms fixFree_iff_fixFreePerm
#print axioms scrAll_of_natEmb_of_fixFreePerm
#print axioms scrAll_iff_natEmb_and_fixFreePerm
#print axioms pickFresh_mem
#print axioms pickFresh_notMem
#print axioms finite_of_nodup_list
#print axioms natEmb_of_cc_decAll
#print axioms natEmb_iff_choiceFragment_of_cc
#print axioms em_gap_of_cc
#print axioms scrAll_iff_of_cc
#print axioms scrAll_iff_fixFree
#print axioms closedTower_cmp_of_ext
#print axioms closedTower_ext
#print axioms closedTower_cmp
#print axioms closedTower_total
#print axioms closedTower_fillStep_total_iff_em
#print axioms closedTower_total_iff_em
#print axioms exists_maximal_pairing
#print axioms decAll_of_zermeloAC
#print axioms cc_of_zermeloAC
#print axioms fixFree_of_zermeloAC
#print axioms scrAll_of_zermeloAC
#print axioms not_exists_selfCopyRef_of_finite
#print axioms not_exists_selfCopyRef_bool
#print axioms not_exists_selfCopyRef_fin3
#print axioms bool_fixFree
#print axioms fin3_fixFree
#print axioms exists_selfCopyRef_option

end PurityCheck
