/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equivalent Boolean splits preserve bounded adaptive continuation leaves and stable optimal selection. -/

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.List.Perm.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.EquivalentQueries

variable {Q X : Type*} [DecidableEq Q]

/-- The candidates giving one answer to a query. -/
def branch (read : Q → X → Bool) (H : Finset X) (q : Q) (answer : Bool) : Finset X :=
  H.filter fun x => read q x = answer

/-- A query strictly splits the candidates when both answers are realized. -/
def Splits (read : Q → X → Bool) (H : Finset X) (q : Q) : Prop :=
  (branch read H q false).Nonempty ∧ (branch read H q true).Nonempty

instance (read : Q → X → Bool) (H : Finset X) (q : Q) : Decidable (Splits read H q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Equality of the two answer classes, allowing an exchange of their names. -/
def SameSplit (read : Q → X → Bool) (H : Finset X) (p q : Q) : Prop :=
  (branch read H p false = branch read H q false ∧
    branch read H p true = branch read H q true) ∨
  (branch read H p false = branch read H q true ∧
    branch read H p true = branch read H q false)

/-- Legal queries that realize both answers on the current candidates. -/
def eligible (read : Q → X → Bool) (H : Finset X) (A : Finset Q) : Finset Q :=
  A.filter (Splits read H)

/-- A deterministic selector sees the remaining budget, current candidates
and strictly splitting legal queries. It may stop early. -/
structure Selector (X Q : Type*) where
  choose : ℕ → Finset X → Finset Q → Option Q
  legal : ∀ d H A q, choose d H A = some q → q ∈ A

/-- Evaluate the adaptive policy, removing each asked query from its own
continuation pool. The result lists the terminal candidate sets. -/
def leaves (read : Q → X → Bool) (policy : Selector X Q) :
    ℕ → Finset X → Finset Q → List (Finset X)
  | 0, H, _ => [H]
  | d+1, H, A =>
    match policy.choose (d+1) H (eligible read H A) with
    | none => [H]
    | some q => leaves read policy d (branch read H q false) (A.erase q) ++
                leaves read policy d (branch read H q true) (A.erase q)

omit [DecidableEq Q] in
private theorem branch_subset (read : Q → X → Bool) (H : Finset X) (q : Q) (b : Bool) :
    branch read H q b ⊆ H := Finset.filter_subset _ _

omit [DecidableEq Q] in
private theorem not_splits_of_subset_branch (read : Q → X → Bool) {S H : Finset X}
    {q : Q} {b : Bool} (h : S ⊆ branch read H q b) : ¬ Splits read S q := by
  intro hsplit
  -- The answer opposite to b cannot occur on S.
  cases b
  · obtain ⟨x, hx⟩ := hsplit.2
    exact Bool.false_ne_true ((Finset.mem_filter.mp (h (Finset.mem_filter.mp hx).1)).2.symm.trans
      (Finset.mem_filter.mp hx).2)
  · obtain ⟨x, hx⟩ := hsplit.1
    exact Ne.symm Bool.false_ne_true ((Finset.mem_filter.mp (h (Finset.mem_filter.mp hx).1)).2.symm.trans
      (Finset.mem_filter.mp hx).2)

omit [DecidableEq Q] in
private theorem eligible_eq_of_subset (read : Q → X → Bool) {S H : Finset X}
    (sub : S ⊆ H) {A B : Finset Q} (same : eligible read H A = eligible read H B) :
    eligible read S A = eligible read S B := by
  have lift (q : Q) (split : Splits read S q) : Splits read H q :=
    ⟨split.1.mono (Finset.filter_subset_filter _ sub),
      split.2.mono (Finset.filter_subset_filter _ sub)⟩
  ext q
  by_cases hq : Splits read S q
  · have hs := lift q hq
    have hm := Finset.ext_iff.mp same q
    simp [eligible, hs] at hm
    simpa [eligible, hq] using hm
  · simp [eligible, hq]

/-- Two legal pools with the same strictly splitting queries at the current
candidate set produce identical adaptive leaf lists for every budget. -/
theorem leaves_eq_of_eligible_eq (read : Q → X → Bool) (policy : Selector X Q)
    (d : ℕ) (H : Finset X) (A B : Finset Q)
    (same : eligible read H A = eligible read H B) :
    leaves read policy d H A = leaves read policy d H B := by
  induction d generalizing H A B with
  | zero => rfl
  | succ d ih =>
    rw [leaves, leaves, same]
    cases policy.choose (d+1) H (eligible read H B) with
    | none => rfl
    | some q =>
      have child (b : Bool) : leaves read policy d (branch read H q b) (A.erase q) =
          leaves read policy d (branch read H q b) (B.erase q) := by
        apply ih
        have hEq := congrArg (fun T : Finset Q => T.erase q)
          (eligible_eq_of_subset read (branch_subset read H q b) same)
        simpa only [eligible, Finset.filter_erase] using hEq
      simp only
      rw [child false, child true]

private theorem leaves_after_equal_branches (read : Q → X → Bool) (policy : Selector X Q)
    (d : ℕ) (H : Finset X) (A : Finset Q) (p q : Q) (a b : Bool)
    (same : branch read H p a = branch read H q b) :
    leaves read policy d (branch read H p a) (A.erase p) =
      leaves read policy d (branch read H q b) (A.erase q) := by
  conv_rhs => rw [← same]
  apply leaves_eq_of_eligible_eq
  have hp := not_splits_of_subset_branch read (Finset.Subset.rfl :
    branch read H p a ⊆ branch read H p a)
  have hq := not_splits_of_subset_branch read (show branch read H p a ⊆ branch read H q b from same ▸ Finset.Subset.rfl)
  have hp' : p ∉ eligible read (branch read H p a) A := fun h => hp (Finset.mem_filter.mp h).2
  have hq' : q ∉ eligible read (branch read H p a) A := fun h => hq (Finset.mem_filter.mp h).2
  simp only [eligible, Finset.filter_erase,
    Finset.erase_eq_of_notMem (show p ∉ A.filter (Splits read (branch read H p a)) from hp'),
    Finset.erase_eq_of_notMem (show q ∉ A.filter (Splits read (branch read H p a)) from hq')]

/-- Two equivalent first queries have the same subsequent terminal candidate
sets up to permutation, with each continuation deleting its own query. -/
theorem leaves_after_sameSplit (read : Q → X → Bool) (policy : Selector X Q)
    (d : ℕ) (H : Finset X) (A : Finset Q) (p q : Q)
    (same : SameSplit read H p q) :
    (leaves read policy d (branch read H p false) (A.erase p) ++
      leaves read policy d (branch read H p true) (A.erase p)).Perm
    (leaves read policy d (branch read H q false) (A.erase q) ++
      leaves read policy d (branch read H q true) (A.erase q)) := by
  rcases same with ⟨hfalse, htrue⟩ | ⟨hfalse, htrue⟩
  · rw [leaves_after_equal_branches read policy d H A p q false false hfalse,
        leaves_after_equal_branches read policy d H A p q true true htrue]
  · rw [leaves_after_equal_branches read policy d H A p q false true hfalse,
        leaves_after_equal_branches read policy d H A p q true false htrue]
    exact List.perm_append_comm

omit [DecidableEq Q] in
private theorem sameSplit_refl (read : Q → X → Bool) (H : Finset X) (q : Q) :
    SameSplit read H q q := Or.inl ⟨rfl, rfl⟩

omit [DecidableEq Q] in
private theorem sameSplit_trans {read : Q → X → Bool} {H : Finset X} {p q r : Q}
    (h : SameSplit read H p q) (k : SameSplit read H q r) : SameSplit read H p r := by
  rcases h with ⟨hf, ht⟩ | ⟨hf, ht⟩ <;> rcases k with ⟨kf, kt⟩ | ⟨kf, kt⟩
  · exact Or.inl ⟨hf.trans kf, ht.trans kt⟩
  · exact Or.inr ⟨hf.trans kf, ht.trans kt⟩
  · exact Or.inr ⟨hf.trans kt, ht.trans kf⟩
  · exact Or.inl ⟨hf.trans kt, ht.trans kf⟩

section Order

variable {L V : Type*} [LinearOrder L] [LinearOrder V]

/-- Minimize the score first, then minimize the query in the fixed order. -/
def IsBest (score : L → V) (A : Finset L) (p : L) : Prop :=
  p ∈ A ∧ ∀ q ∈ A, score p ≤ score q ∧ (score p = score q → p ≤ q)

/-- Keep the least available member of each class of queries with the same split. -/
noncomputable def representatives (read : L → X → Bool) (H : Finset X)
    (A : Finset L) : Finset L := by
  classical
  exact A.filter fun p => ∀ q ∈ A, SameSplit read H p q → p ≤ q

/-- Selecting the least minimizer gives the same answer before and after keeping
only the least available representative of each split. The score must be
constant on these classes in the original pool. -/
theorem isBest_iff_representatives (read : L → X → Bool) (H : Finset X)
    (A : Finset L) (score : L → V)
    (invariant : ∀ p ∈ A, ∀ q ∈ A, SameSplit read H p q → score p = score q) (p : L) :
    IsBest score A p ↔ IsBest score (representatives read H A) p := by
  classical
  constructor
  · rintro ⟨hp, best⟩
    refine ⟨Finset.mem_filter.mpr ⟨hp, fun q hq same => (best q hq).2
      (invariant p hp q hq same)⟩, ?_⟩
    exact fun q hq => best q (Finset.mem_filter.mp hq).1
  · rintro ⟨hp, best⟩
    have hpA := (Finset.mem_filter.mp hp).1
    refine ⟨hpA, fun q hq => ?_⟩
    let C := A.filter fun r => SameSplit read H q r
    have hC : C.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, sameSplit_refl read H q⟩⟩
    let r := C.min' hC
    have hrC : r ∈ C := Finset.min'_mem C hC
    obtain ⟨hrA, hqr⟩ := Finset.mem_filter.mp hrC
    have hr : r ∈ representatives read H A := Finset.mem_filter.mpr ⟨hrA, fun t ht hrt =>
      Finset.min'_le C t (Finset.mem_filter.mpr ⟨ht, sameSplit_trans hqr hrt⟩)⟩
    have hscore := invariant q hq r hrA hqr
    have hrq : r ≤ q := Finset.min'_le C q (Finset.mem_filter.mpr ⟨hq, sameSplit_refl read H q⟩)
    exact ⟨(best r hr).1.trans_eq hscore.symm,
      fun equal => ((best r hr).2 (equal.trans hscore)).trans hrq⟩

end Order

end D5.S3.ConceptDynamics.Coding.DecisionTrees.EquivalentQueries
