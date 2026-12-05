/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence
   mirror-E: none(waiver:evidence - not - specified - by - formal - manifest)
   anchors: []
   utility: none
   digest: The two numerical moves give a length-graded recurrence for crossing - profile fibers. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.Song1212Moves
import all D5.S3.Combinatorics.Permutation.Cayley.Song1212Moves
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting primitive 1212-avoiders by crossing profile

The minimum-position fiber determines the old length. The new word in either
case has the profile of the numerical transition. Regrouping the smaller
words by profile gives a length-graded recurrence.
-/

public section

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1212

open scoped BigOperators

/-- Numerical states have finitely many possible values at each of the finitely
many gaps. The array is extended by zero outside the word. -/
@[expose] def Profile (n : ℕ) :=
  {d : ℕ → ℕ // (∀ b, d b ≤ n) ∧ ∀ b, n < b → d b = 0}

instance {n : ℕ} : Finite (Profile n) := by
  let f (d : Profile n) (i : Fin (n + 1)) : Fin (n + 1) :=
    ⟨d.val i.val, Nat.lt_succ_of_le (d.prop.1 i.val)⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  funext b
  by_cases hb : b < n + 1
  · exact congrArg Fin.val (congrFun h ⟨b, hb⟩)
  · rw [x.prop.2 b (by omega), y.prop.2 b (by omega)]

noncomputable instance {n : ℕ} : Fintype (Profile n) := Fintype.ofFinite _

instance {n k : ℕ} : Finite (Augmented n k) := inferInstanceAs (Finite {w :
  {f : Fin n → Fin k // Function.Surjective f} // Avoids w.val ∧ NoFlats w.val})

instance {p s : ℕ} {a : Fin s} {d : ℕ → ℕ} : Finite (GapMove p s a d) := by
  unfold GapMove
  infer_instance

instance {p s : ℕ} {a : Fin s} {d : ℕ → ℕ} : Finite (SplitMove p s a d) := by
  unfold SplitMove
  infer_instance

/-- The bounded profile of a word, with zero beyond the final gap. -/
noncomputable def wordProfile {n : ℕ} {A : Type*} (w : Fin n → A) : Profile n :=
  ⟨profile w,
    fun b => (profile_le_iff w b n).2 (fun i _ _ _ _ => i.isLt),
    fun b hb => Nat.eq_zero_of_le_zero ((profile_le_iff w b 0).2
      (fun _ j _ hj _ => (Nat.not_lt_of_ge hj (Nat.lt_trans j.isLt hb)).elim))⟩

/-- The profile fiber at exact alphabet size. -/
@[expose] def ProfileFiber {n : ℕ} (k : ℕ) (d : Profile n) :=
  {w : Augmented n k // wordProfile w.val.val = d}

instance {n k : ℕ} {d : Profile n} : Finite (ProfileFiber k d) := by
  unfold ProfileFiber
  infer_instance

/-- A chosen number of minima is positive and at most the degree. -/
abbrev PositiveCut (n : ℕ) := {s : Fin (n + 1) // 0 < s.val}

instance {n : ℕ} : Fintype (PositiveCut n) := inferInstance

private noncomputable def minCut {n k : ℕ} (w : Augmented n (k + 1)) : PositiveCut n :=
  ⟨⟨(minSlots w.val.val).card, Nat.lt_succ_of_le (minSlots_le w.val.val)⟩,
    minSlots_pos w.val.val w.val.prop⟩

def first {s : ℕ} (hs : 0 < s) : Fin s := ⟨0, hs⟩

@[expose] def SplitParents (p s k : ℕ) (a : Fin s) : Type :=
  match p with
  | 0 => Empty
  | p + 1 => Σ w : Augmented p k, SplitMove p s a (profile w.val.val)

/-- The gap branch carries a primitive parent at the reduced length. The split
branch carries a primitive parent one position shorter. -/
@[expose] def MoveParts (p s k : ℕ) (a : Fin s) : Type :=
  (Σ w : Augmented p k, GapMove p s a (profile w.val.val)) ⊕ SplitParents p s k a

private noncomputable def casesAt {s k : ℕ} (a : Fin s) (ha : a.val = 0) (p : ℕ) :
    Reduced p s k a ≃ MoveParts p s k a :=
  match p with
  | 0 => (reducedEmptyEquiv a ha).trans (Equiv.sumEmpty _ Empty).symm
  | _ + 1 => reducedCasesEquiv a ha

/-- Deletion followed by the two-case inverse, on a fixed number of minima. -/
noncomputable def decomposedFiber {p s k : ℕ} (a : Fin s) (ha : a.val = 0) :
    {w : Augmented (p + s) (k + 1) // (minSlots w.val.val).card = s} ≃ MoveParts p s k a :=
  (minimumEquiv a ha).trans (casesAt a ha p)

/-- Profile computed directly from the move and the parent's profile. -/
noncomputable def moveOutput {p s k : ℕ} {a : Fin s} :
    MoveParts p s k a → (ℕ → ℕ) :=
  match p with
  | 0 => Sum.elim (fun x => gapTransition x.2) Empty.elim
  | _ + 1 => Sum.elim (fun x => gapTransition x.2) (fun x => splitTransition x.2)

private theorem arrival_profile {p s k : ℕ} (a : Fin s) (ha : a.val = 0)
    (x : MoveParts p s k a) :
    profile ((decomposedFiber a ha).symm x).val.val.val = moveOutput x := by
  funext c
  cases p with
  | zero =>
    cases x with
    | inl x => exact profile_insertMin x.2.val x.1.val.val c
    | inr x => cases x
  | succ p =>
    cases x with
    | inl x => exact profile_insertMin x.2.val x.1.val.val c
    | inr x =>
      change profile (insertMin x.2.2.val (x.1.val.val ∘ duplicateIndex x.2.1)) c =
        splitTransition x.2 c
      rw [profile_insertMin]
      change insertProfile _ _ _ = insertProfile _ _ _
      apply congrArg (fun f => insertProfile x.2.2.val f c)
      funext b
      exact profile_duplicate x.1.val.val x.2.1 b

private noncomputable def cutEquiv {p s n k : ℕ} (h : p + s = n) (hs : 0 < s) :
    {w : Augmented n (k + 1) // (minSlots w.val.val).card = s} ≃
      MoveParts p s k (first hs) := by
  subst n
  exact decomposedFiber (first hs) rfl

private theorem cutEquiv_profile {p s n k : ℕ} (h : p + s = n) (hs : 0 < s)
    (x : MoveParts p s k (first hs)) :
    profile ((cutEquiv h hs).symm x).val.val.val = moveOutput x := by
  subst n
  exact arrival_profile (first hs) rfl x

private noncomputable def forCut {n k : ℕ} (s : PositiveCut n) :
    {w : Augmented n (k + 1) // minCut w = s} ≃
      MoveParts (n - s.val.val) s.val.val k (first s.prop) :=
  (Equiv.subtypeEquiv (Equiv.refl _) fun _ => ⟨
    fun h => congrArg (fun x : PositiveCut n => x.val.val) h,
    fun h => Subtype.ext (Fin.ext h)⟩).trans
      (cutEquiv (Nat.sub_add_cancel (Nat.le_of_lt_succ s.val.isLt)) s.prop)

/-- The two inverse moves over all minimum multiplicities, at fixed output rank. -/
noncomputable def decompose {n k : ℕ} :
    Augmented n (k + 1) ≃
      Σ s : PositiveCut n, MoveParts (n - s.val.val) s.val.val k (first s.prop) :=
  (Equiv.sigmaFiberEquiv minCut).symm.trans (Equiv.sigmaCongrRight forCut)

private theorem arrival_at {n k : ℕ} (w : Augmented n (k + 1)) :
    profile w.val.val = moveOutput ((decompose w).2) := by
  let s := minCut w
  let x := forCut s ⟨w, rfl⟩
  have h := cutEquiv_profile (Nat.sub_add_cancel (Nat.le_of_lt_succ s.val.isLt)) s.prop x
  change profile ((forCut s).symm x).val.val.val = moveOutput x at h
  change profile w.val.val = moveOutput x
  have he := (forCut s).symm_apply_apply ⟨w, rfl⟩
  simpa only [x, he] using h

private noncomputable def profileDecompose {n k : ℕ} (d : Profile n) :
    ProfileFiber (k + 1) d ≃ Σ s : PositiveCut n,
      {x : MoveParts (n - s.val.val) s.val.val k (first s.prop) // moveOutput x = d.val} := by
  let check (x : Σ s : PositiveCut n, MoveParts (n - s.val.val) s.val.val k (first s.prop)) :=
    moveOutput x.2 = d.val
  let e : ProfileFiber (k + 1) d ≃ {x // check x} :=
    Equiv.subtypeEquiv decompose (fun w => by
      change wordProfile w.val.val = d ↔ moveOutput (decompose w).2 = d.val
      constructor
      · intro hw
        exact (arrival_at w).symm.trans (congrArg Subtype.val hw)
      · intro hw
        apply Subtype.ext
        exact (arrival_at w).trans hw)
  exact e.trans {
    toFun := fun x => ⟨x.val.1, x.val.2, x.prop⟩
    invFun := fun x => ⟨⟨x.1, x.2.val⟩, x.2.prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Sums over source profiles with one summand per move that lands in the prescribed
profile. The first displayed sum is the gap branch, the second the split branch. -/
noncomputable def gapWeight (p s k : ℕ) (a : Fin s) (d : ℕ → ℕ) : ℕ :=
  ∑ e : Profile p, Nat.card (ProfileFiber k e) *
    Nat.card {m : GapMove p s a e.val // gapTransition m = d}

noncomputable def splitWeight (p s k : ℕ) (a : Fin s) (d : ℕ → ℕ) : ℕ :=
  match p with
  | 0 => 0
  | p + 1 => ∑ e : Profile p, Nat.card (ProfileFiber k e) *
      Nat.card {m : SplitMove p s a e.val // splitTransition m = d}

private noncomputable def regroup {p k : ℕ} {D : (ℕ → ℕ) → Type}
    (f : ∀ {e}, D e → ℕ → ℕ) (d : ℕ → ℕ) :
    {x : Σ w : Augmented p k, D (profile w.val.val) // f x.2 = d} ≃
      Σ e : Profile p, ProfileFiber k e × {m : D e.val // f m = d} where
  toFun x := ⟨wordProfile x.val.1.val.val, ⟨x.val.1, rfl⟩, ⟨x.val.2, x.prop⟩⟩
  invFun x := by
    rcases x with ⟨e, ⟨w, hw⟩, m, hm⟩
    subst e
    exact ⟨⟨w, m⟩, hm⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨e, ⟨w, hw⟩, m, hm⟩; subst e; rfl

private theorem gapCount (p s k : ℕ) (a : Fin s) (d : ℕ → ℕ) :
    Nat.card {x : Σ w : Augmented p k, GapMove p s a (profile w.val.val) //
      gapTransition x.2 = d} = gapWeight p s k a d := by
  refine (Nat.card_congr (regroup (p := p) (k := k) (D := fun e => GapMove p s a e)
    (fun {_} => gapTransition) d)).trans ?_
  simp only [Nat.card_sigma, Nat.card_prod, gapWeight]

private theorem splitCount (p s k : ℕ) (a : Fin s) (d : ℕ → ℕ) :
    Nat.card {x : Σ w : Augmented p k, SplitMove p s a (profile w.val.val) //
      splitTransition x.2 = d} = splitWeight (p + 1) s k a d := by
  refine (Nat.card_congr (regroup (p := p) (k := k) (D := fun e => SplitMove p s a e)
    (fun {_} => splitTransition) d)).trans ?_
  simp only [Nat.card_sigma, Nat.card_prod, splitWeight]

private theorem partsCount (p s k : ℕ) (a : Fin s) (d : ℕ → ℕ) :
    Nat.card {x : MoveParts p s k a // moveOutput x = d} =
      gapWeight p s k a d + splitWeight p s k a d := by
  cases p with
  | zero =>
    rw [splitWeight, Nat.add_zero, ← gapCount]
    apply Nat.card_congr
    exact {
      toFun := fun x => match x with
        | ⟨.inl y, hy⟩ => ⟨y, hy⟩
        | ⟨.inr e, _⟩ => e.elim
      invFun := fun x => ⟨.inl x.val, x.prop⟩
      left_inv := by
        rintro ⟨x, hx⟩
        cases x with
        | inl _ => rfl
        | inr e => cases e
      right_inv := fun _ => rfl }
  | succ p =>
    have : Finite {x : Σ w : Augmented (p + 1) k, GapMove (p + 1) s a (profile w.val.val) //
        gapTransition x.2 = d} :=
      Finite.of_equiv _ (regroup (p := p + 1) (k := k) (D := fun e => GapMove (p + 1) s a e)
        (fun {_} => gapTransition) d).symm
    have : Finite {x : Σ w : Augmented p k, SplitMove p s a (profile w.val.val) //
        splitTransition x.2 = d} :=
      Finite.of_equiv _ (regroup (p := p) (k := k) (D := fun e => SplitMove p s a e)
        (fun {_} => splitTransition) d).symm
    rw [← gapCount, ← splitCount, ← Nat.card_sum]
    apply Nat.card_congr
    exact {
      toFun := fun x => match x with
        | ⟨.inl y, hy⟩ => .inl ⟨y, hy⟩
        | ⟨.inr y, hy⟩ => .inr ⟨y, hy⟩
      invFun := Sum.elim (fun x => ⟨.inl x.val, x.prop⟩) (fun x => ⟨.inr x.val, x.prop⟩)
      left_inv := by rintro ⟨x, hx⟩; cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- The all-length, exact-rank profile recurrence. Its source degrees are
`n - s` and (when a split is possible) `n - s - 1`. -/
theorem profile_recurrence (n k : ℕ) (d : Profile n) :
    Nat.card (ProfileFiber (k + 1) d) = ∑ s : PositiveCut n, (
      gapWeight (n - s.val.val) s.val.val k (first s.prop) d.val +
        splitWeight (n - s.val.val) s.val.val k (first s.prop) d.val) := by
  have hfinite (s : PositiveCut n) : Finite
      {x : MoveParts (n - s.val.val) s.val.val k (first s.prop) // moveOutput x = d.val} := by
    have : Finite (MoveParts (n - s.val.val) s.val.val k (first s.prop)) :=
      Finite.of_equiv _ (decomposedFiber (k := k) (first s.prop) rfl)
    infer_instance
  rw [Nat.card_congr (profileDecompose d), Nat.card_sigma]
  exact Finset.sum_congr rfl fun s _ => partsCount _ _ _ _ _


private theorem support_bound {n k : ℕ} (w : Augmented n k) : k ≤ n := by
  simpa using Fintype.card_le_of_surjective _ w.val.prop

private theorem profile_zero_of_large_rank {n k : ℕ} (d : Profile n) (hk : n < k) :
    Nat.card (ProfileFiber k d) = 0 := by
  have : IsEmpty (ProfileFiber k d) := ⟨fun w => (Nat.not_le_of_lt hk) (support_bound w.val)⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private theorem profile_zero_of_no_alphabet {n : ℕ} (hn : 0 < n) (d : Profile n) :
    Nat.card (ProfileFiber 0 d) = 0 := by
  have : IsEmpty (ProfileFiber 0 d) := ⟨fun w => Fin.elim0 (w.val.val.val ⟨0, hn⟩)⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- A profile weight sums the exact alphabet sizes of its words. -/
noncomputable def weight {n : ℕ} (d : Profile n) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.card (ProfileFiber k d)

private theorem weight_at_larger_cutoff {p m : ℕ} (d : Profile p) (h : p < m) :
    (∑ k ∈ Finset.range m, Nat.card (ProfileFiber k d)) = weight d := by
  unfold weight
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro k _ hk
  exact profile_zero_of_large_rank d (by simpa using hk)

private theorem sum_gapWeight {p s m : ℕ} (a : Fin s) (d : ℕ → ℕ) (hm : p < m) :
    (∑ k ∈ Finset.range m, gapWeight p s k a d) =
      ∑ e : Profile p, weight e * Nat.card {x : GapMove p s a e.val // gapTransition x = d} := by
  unfold gapWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_mul, weight_at_larger_cutoff e hm]

noncomputable def allSplitWeight (p s : ℕ) (a : Fin s) (d : ℕ → ℕ) : ℕ :=
  match p with
  | 0 => 0
  | p + 1 => ∑ e : Profile p, weight e *
      Nat.card {x : SplitMove p s a e.val // splitTransition x = d}

private theorem sum_splitWeight {p s m : ℕ} (a : Fin s) (d : ℕ → ℕ) (hm : p < m) :
    (∑ k ∈ Finset.range m, splitWeight p s k a d) = allSplitWeight p s a d := by
  cases p with
  | zero => simp [splitWeight, allSplitWeight]
  | succ p =>
    simp only [splitWeight, allSplitWeight]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_mul, weight_at_larger_cutoff e (by omega)]

/-- For positive degree the fiber weight sums the previous weight once per
admissible move producing the target profile. -/
theorem weight_recurrence (n : ℕ) (hn : 0 < n) (d : Profile n) :
    weight d = ∑ s : PositiveCut n, (
      (∑ e : Profile (n - s.val.val), weight e *
        Nat.card {m : GapMove (n - s.val.val) s.val.val (first s.prop) e.val //
          gapTransition m = d.val}) +
      allSplitWeight (n - s.val.val) s.val.val (first s.prop) d.val) := by
  unfold weight
  rw [Finset.sum_range_succ', profile_zero_of_no_alphabet hn d, Nat.add_zero]
  simp_rw [profile_recurrence n]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hp : n - s.val.val < n := Nat.sub_lt hn s.prop
  rw [Finset.sum_add_distrib, sum_gapWeight _ _ hp, sum_splitWeight _ _ hp]
  rfl

/-- The empty seed has exactly one history. The zero degree admits only the
all - zero profile. -/
theorem seed_weight (d : Profile 0) : weight d = 1 := by
  classical
  have hd (b : ℕ) : d.val b = 0 := Nat.eq_zero_of_le_zero (d.prop.1 b)
  have hs : Unique (ProfileFiber 0 d) := {
    default := ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩,
      fun h => Fin.elim0 h.choose, fun {i} => Fin.elim0 i⟩, by
        apply Subtype.ext
        funext b
        rw [hd]
        exact Nat.eq_zero_of_le_zero ((profile_le_iff _ _ 0).2 fun i => Fin.elim0 i)⟩
    uniq := by
      intro w
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact Fin.elim0 i }
  simp [weight, Nat.card_eq_fintype_card]

/-- The sum of all fiber weights gives the total in each positive degree.
The zero-degree seed is excluded from the primitive count. -/
@[expose] noncomputable def primitiveCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∑ k ∈ Finset.range (n + 1), Nat.card (Augmented n k)

theorem primitive_count_fibers (n : ℕ) (hn : 0 < n) :
    primitiveCount n = ∑ d : Profile n, weight d := by
  rw [primitiveCount, ite_eq_right (Nat.ne_of_gt hn)]
  unfold weight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv (fun w : Augmented n k => wordProfile w.val.val)).symm

end D5.S3.Combinatorics.Permutation.Cayley.Song1212
