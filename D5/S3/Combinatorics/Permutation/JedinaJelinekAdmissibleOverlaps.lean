/- GID: D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite counting recurrence and limiting probability for prescribed admissible overlaps. -/

import D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissible overlaps of permutations

Karolína Jediná and Vít Jelínek, [*Avoiding All Patterns Except One*,
arXiv:2612.14788v1](https://arxiv.org/html/2612.14788v1), define admissible
overlaps in §1 and ask for the limiting probability of a prescribed overlap
set in §5. The recurrence partitions by the first later admissible overlap.
Its normalized terms are controlled by the hypergeometric first moment and
a summable factorial bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps

open scoped BigOperators

section FiniteRecurrence

/-- The sum of completion multiplicities over the allowed shared sizes in
`X ∪ {j}`. Each size `m` contributes
`(n - j).choose (j - m) ^ 2 * (n - j - (j - m)).factorial`. -/
def overlapWeight (X : Finset ℕ) (n j : ℕ) : ℕ :=
  ∑ m ∈ insert j X, overlapMultiplicity n j m

/-- The number of size-`n` permutations whose admissible overlap set is
exactly `X ∪ {n}`. -/
noncomputable def overlapCount (X : Finset ℕ) (n : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // admissibleOverlaps π = insert n X}

/-- Prescribing the overlaps through `j` counts each possible common pattern
once with the same multiplicity. -/
private theorem card_admissibleOverlaps_through {n j : ℕ} (hjn : j ≤ n)
    (Y : Finset ℕ) (hjY : j ∈ Y) :
    Nat.card {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic j = Y} =
      Nat.card {ρ : Equiv.Perm (Fin j) // admissibleOverlaps ρ = Y} *
        ∑ m ∈ Y, overlapMultiplicity n j m := by
  classical
  let Through := {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic j = Y}
  let Patterns := {ρ : Equiv.Perm (Fin j) // admissibleOverlaps ρ = Y}
  have overlap (π : Through) : j ∈ admissibleOverlaps π.val := by
    have hj : j ∈ admissibleOverlaps π.val ∩ Finset.Iic j := by
      rw [π.property]
      exact hjY
    exact (Finset.mem_inter.mp hj).1
  let common (π : Through) : Patterns :=
    ⟨prefixPattern π.val hjn,
      (admissibleOverlaps_common_pattern π.val _ hjn rfl
        ((mem_admissibleOverlaps_iff π.val hjn).mp (overlap π))).symm.trans π.property⟩
  change Nat.card Through = Nat.card Patterns * _
  rw [card_eq_sum_card_fibers common]
  calc
    _ = ∑ _ : Patterns, ∑ m ∈ Y, overlapMultiplicity n j m := by
      apply Finset.sum_congr rfl
      intro ρ _
      let e : {π : Through // common π = ρ} ≃ CommonPatternFiber hjn ρ.val :=
        { toFun := fun π =>
            have hp : prefixPattern π.val.val hjn = ρ.val := congrArg Subtype.val π.property
            ⟨π.val.val, hp, ((mem_admissibleOverlaps_iff π.val.val hjn).mp (overlap π.val)).trans hp⟩
          invFun := fun π => ⟨⟨π.val,
            (admissibleOverlaps_common_pattern π.val ρ.val hjn π.property.1 π.property.2).trans
              ρ.property⟩, Subtype.ext π.property.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, card_commonPatternFiber, ρ.property]
    _ = _ := by simp [Nat.card_eq_fintype_card]

private theorem laterOverlaps_nonempty {n ℓ : ℕ} (π : Equiv.Perm (Fin n)) (hn : ℓ < n) :
    (admissibleOverlaps π ∩ Finset.Ioc ℓ n).Nonempty :=
  ⟨n, Finset.mem_inter.mpr ⟨self_mem_admissibleOverlaps π, Finset.mem_Ioc.mpr ⟨hn, le_rfl⟩⟩⟩

private noncomputable def firstLaterOverlap {n ℓ : ℕ} (π : Equiv.Perm (Fin n)) (hn : ℓ < n) :
    ↥(Finset.Ioc ℓ n) :=
  let h := laterOverlaps_nonempty π hn
  ⟨_, (Finset.mem_inter.mp (Finset.min'_mem _ h)).2⟩

private theorem firstLaterOverlap_spec {n ℓ : ℕ} (π : Equiv.Perm (Fin n)) (hn : ℓ < n) :
    (firstLaterOverlap π hn).val ∈ admissibleOverlaps π ∧
      ∀ k ∈ admissibleOverlaps π, ℓ < k → (firstLaterOverlap π hn).val ≤ k := by
  refine ⟨(Finset.mem_inter.mp (Finset.min'_mem _ (laterOverlaps_nonempty π hn))).1, ?_⟩
  intro k hk hℓk
  exact Finset.min'_le _ k (Finset.mem_inter.mpr
    ⟨hk, Finset.mem_Ioc.mpr ⟨hℓk, (mem_admissibleOverlaps.mp hk).choose⟩⟩)

private theorem firstLaterOverlap_eq_iff {n ℓ : ℕ} {X : Finset ℕ}
    (hX : ∀ k ∈ X, k ≤ ℓ) (π : Equiv.Perm (Fin n)) (hn : ℓ < n)
    (j : ↥(Finset.Ioc ℓ n)) :
    (admissibleOverlaps π ∩ Finset.Iic ℓ = X ∧ firstLaterOverlap π hn = j) ↔
      admissibleOverlaps π ∩ Finset.Iic j.val = insert j.val X := by
  have hℓj := (Finset.mem_Ioc.mp j.property).1
  obtain ⟨hFirst, hMin⟩ := firstLaterOverlap_spec π hn
  constructor
  · rintro ⟨hBase, rfl⟩
    ext k
    simp only [Finset.mem_inter, Finset.mem_Iic, Finset.mem_insert]
    constructor
    · rintro ⟨hk, hkj⟩
      by_cases hℓk : ℓ < k
      · exact Or.inl (le_antisymm hkj (hMin k hk hℓk))
      · right
        rw [← hBase]
        exact Finset.mem_inter.mpr ⟨hk, Finset.mem_Iic.mpr (le_of_not_gt hℓk)⟩
    · rintro (rfl | hk)
      · exact ⟨hFirst, le_rfl⟩
      · have hkAO : k ∈ admissibleOverlaps π := by
          rw [← hBase] at hk
          exact (Finset.mem_inter.mp hk).1
        exact ⟨hkAO, (hX k hk).trans hℓj.le⟩
  · intro hThrough
    have through (k : ℕ) :
        (k ∈ admissibleOverlaps π ∧ k ≤ j.val) ↔ k = j.val ∨ k ∈ X := by
      simpa only [Finset.mem_inter, Finset.mem_Iic, Finset.mem_insert] using
        (Finset.ext_iff.mp hThrough k)
    refine ⟨?_, ?_⟩
    · ext k
      simp only [Finset.mem_inter, Finset.mem_Iic]
      constructor
      · rintro ⟨hk, hkℓ⟩
        rcases (through k).mp ⟨hk, hkℓ.trans hℓj.le⟩ with rfl | hkX
        · exact (hℓj.not_ge hkℓ).elim
        · exact hkX
      · intro hkX
        exact ⟨((through k).mpr (Or.inr hkX)).1, hX k hkX⟩
    · have hjAO := ((through j.val).mpr (Or.inl rfl)).1
      have hFirst_le := hMin j.val hjAO hℓj
      rcases (through _).mp ⟨hFirst, hFirst_le⟩ with hEq | hFirstX
      · exact Subtype.ext hEq
      · exact ((Finset.mem_Ioc.mp (firstLaterOverlap π hn).property).1.not_ge (hX _ hFirstX)).elim

/-- The permutations with overlap set `X` through `ℓ` partition by their
first overlap in `(ℓ, n]`. The endpoint `n` is always available. -/
private theorem card_firstLaterOverlap_partition {n ℓ : ℕ} {X : Finset ℕ}
    (hX : ∀ k ∈ X, k ≤ ℓ) (hn : ℓ < n) :
    Nat.card {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic ℓ = X} =
      ∑ j ∈ Finset.Ioc ℓ n, overlapCount X j * overlapWeight X n j := by
  let Through := {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic ℓ = X}
  let first (π : Through) := firstLaterOverlap π.val hn
  change Nat.card Through = _
  rw [card_eq_sum_card_fibers first,
    ← Finset.sum_coe_sort (Finset.Ioc ℓ n) (fun j => overlapCount X j * overlapWeight X n j)]
  apply Finset.sum_congr rfl
  intro j _
  let e : {π : Through // first π = j} ≃
      {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic j.val = insert j.val X} :=
    { toFun := fun π => ⟨π.val.val,
        (firstLaterOverlap_eq_iff hX π.val.val hn j).mp ⟨π.val.property, π.property⟩⟩
      invFun := fun π =>
        let h := (firstLaterOverlap_eq_iff hX π.val hn j).mpr π.property
        ⟨⟨π.val, h.1⟩, h.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,
    card_admissibleOverlaps_through (Finset.mem_Ioc.mp j.property).2 _ (Finset.mem_insert_self _ _)]
  rfl

private theorem overlapWeight_self {X : Finset ℕ} {n : ℕ} (hX : ∀ m ∈ X, m ≤ n) :
    overlapWeight X n n = 1 := by
  unfold overlapWeight
  calc
    _ = ∑ m ∈ insert n X, if m = n then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      by_cases heq : m = n
      · subst m
        simp [overlapMultiplicity]
      · have hmX := (Finset.mem_insert.mp hm).resolve_left heq
        have hlt : 0 < n - m := Nat.sub_pos_of_lt (lt_of_le_of_ne (hX m hmX) heq)
        simp [overlapMultiplicity, heq, Nat.choose_eq_zero_of_lt hlt]
    _ = 1 := by simp

/-- The finite counting recurrence at and above the maximum of the prescribed
overlap set. The sum accounts for first overlaps strictly between that maximum
and the full size `n`. -/
private theorem overlapCount_recurrence (X : Finset ℕ) (hX : X.Nonempty) {n : ℕ}
    (hn : X.max' hX ≤ n) :
    let ℓ := X.max' hX
    overlapCount X n + (∑ j ∈ Finset.Ioo ℓ n, overlapCount X j * overlapWeight X n j) =
      overlapCount X ℓ * overlapWeight X n ℓ := by
  dsimp only
  let ℓ := X.max' hX
  have hMax : ∀ k ∈ X, k ≤ ℓ := fun k hk => Finset.le_max' X k hk
  have hℓ : ℓ ∈ X := Finset.max'_mem X hX
  have hBase := card_admissibleOverlaps_through hn X hℓ
  have hInsert : insert ℓ X = X := Finset.insert_eq_of_mem hℓ
  have hBase' :
      Nat.card {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic ℓ = X} =
        overlapCount X ℓ * overlapWeight X n ℓ := by
    unfold overlapCount overlapWeight
    rw [hInsert]
    exact hBase
  change overlapCount X n + (∑ j ∈ Finset.Ioo ℓ n, _) = _
  change ℓ ≤ n at hn
  rcases hn.eq_or_lt with heq | hlt
  · rw [← heq, Finset.Ioo_self, Finset.sum_empty, add_zero, overlapWeight_self hMax, mul_one]
  · rw [← hBase', card_firstLaterOverlap_partition hMax hlt, ← Finset.Ioo_insert_right hlt,
      Finset.sum_insert Finset.right_notMem_Ioo, overlapWeight_self (fun k hk => (hMax k hk).trans hn),
      mul_one]

end FiniteRecurrence

open Filter Finset
open scoped Topology

section OverlapDistribution

/-- Distribution of the intersection size of two size-`j` subsets of a size-`n`
ground set. The first subset is fixed and the second is uniform. -/
private noncomputable def hypergeometricQ (n j m : ℕ) : ℝ :=
  (j.choose m : ℝ) * ((n - j).choose (j - m) : ℝ) / (n.choose j : ℝ)

private theorem hypergeometricQ_nonneg (n j m : ℕ) : 0 ≤ hypergeometricQ n j m := by
  unfold hypergeometricQ
  positivity

private theorem hypergeometricQ_mass {n j : ℕ} (hjn : j ≤ n) :
    (∑ m ∈ range (j + 1), hypergeometricQ n j m) = 1 := by
  have hsplit : j + (n - j) = n := by omega
  have hcount : (∑ m ∈ range (j + 1), j.choose m * (n - j).choose (j - m)) =
      n.choose j := by
    simpa only [hsplit, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
      (Nat.add_choose_eq j (n - j) j).symm
  have hcast : (∑ m ∈ range (j + 1), (j.choose m : ℝ) * ((n - j).choose (j - m) : ℝ)) =
      (n.choose j : ℝ) := by exact_mod_cast hcount
  have hc : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hjn
  unfold hypergeometricQ
  rw [← Finset.sum_div, hcast, div_self hc]

/-- Count an intersection together with a marked member of that intersection. -/
private theorem hypergeometric_weighted_count {n j : ℕ} (hjn : j ≤ n) :
    (∑ m ∈ range (j + 1), m * j.choose m * (n - j).choose (j - m)) =
      j * (n - 1).choose (j - 1) := by
  cases j with
  | zero => simp
  | succ k =>
    have hsplit : k + (n - (k + 1)) = n - 1 := by omega
    change (∑ m ∈ range (k + 1 + 1), m * (k + 1).choose m *
      (n - (k + 1)).choose (k + 1 - m)) = (k + 1) * (n - 1).choose k
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_mul, add_zero]
    calc
      _ = ∑ m ∈ range (k + 1), (k + 1) * (k.choose m *
          (n - (k + 1)).choose (k - m)) := by
        refine sum_congr rfl fun m _ => ?_
        rw [show k + 1 - (m + 1) = k - m by omega,
          Nat.mul_comm (m + 1) ((k + 1).choose (m + 1)),
          ← Nat.add_one_mul_choose_eq, Nat.mul_assoc]
      _ = (k + 1) * (n - 1).choose k := by
        rw [← Finset.mul_sum]
        congr 1
        simpa only [hsplit, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
          (Nat.add_choose_eq k (n - (k + 1)) k).symm

/-- The first moment is exactly `j²/n`, with the zero sample giving moment zero
also when the ground set is empty. -/
private theorem hypergeometricQ_first_moment {n j : ℕ} (hjn : j ≤ n) :
    (∑ m ∈ range (j + 1), (m : ℝ) * hypergeometricQ n j m) =
      (j : ℝ)^2 / (n : ℝ) := by
  by_cases hj : j = 0
  · subst j
    simp [hypergeometricQ]
  have hn : n ≠ 0 := by omega
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hc : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hjn
  have hcount : (∑ m ∈ range (j + 1), (m : ℝ) * (j.choose m : ℝ) *
      ((n - j).choose (j - m) : ℝ)) = (j : ℝ) * ((n - 1).choose (j - 1) : ℝ) := by
    exact_mod_cast hypergeometric_weighted_count hjn
  have hmarked : (n : ℝ) * ((n - 1).choose (j - 1) : ℝ) =
      (n.choose j : ℝ) * (j : ℝ) := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact_mod_cast Nat.add_one_mul_choose_eq n' j'
  unfold hypergeometricQ
  simp_rw [← mul_div_assoc, ← mul_assoc]
  rw [← Finset.sum_div, hcount]
  apply (div_eq_div_iff hc hnreal).mpr
  rw [pow_two]
  calc
    _ = (j : ℝ) * ((n : ℝ) * ((n - 1).choose (j - 1) : ℝ)) := by ac_rfl
    _ = _ := by rw [hmarked]; ac_rfl

/-- The multiplicity for an intersection of size `m`, divided by the number of
size-`n` permutations. If `n - j < j - m`, the complement binomial is zero. -/
private theorem overlapMultiplicity_normalized (n j m : ℕ) (hmj : m ≤ j) (hjn : j ≤ n) :
    (overlapMultiplicity n j m : ℝ) / (n.factorial : ℝ) =
      (m.factorial : ℝ) / (j.factorial : ℝ)^2 * hypergeometricQ n j m := by
  by_cases h : j - m ≤ n - j
  · have hintersection :
        (j.choose m : ℝ) * (m.factorial : ℝ) * ((j - m).factorial : ℝ) =
          (j.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmj
    have hcomplement :
        ((n - j).choose (j - m) : ℝ) * ((j - m).factorial : ℝ) *
          ((n - j - (j - m)).factorial : ℝ) = ((n - j).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    have hground :
        (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
          (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hchoose : (n.choose j : ℝ) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero hjn
    have hchooseComplement : ((n - j).choose (j - m) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero h
    have hquotient :
        (j.factorial : ℝ) / ((j - m).factorial : ℝ) =
          (j.choose m : ℝ) * (m.factorial : ℝ) :=
      (div_eq_iff (by positivity)).mpr hintersection.symm
    simp only [overlapMultiplicity, Nat.cast_mul, Nat.cast_pow, hypergeometricQ]
    calc
      _ = ((n - j).choose (j - m) : ℝ) /
          ((n.choose j : ℝ) * (j.factorial : ℝ) * ((j - m).factorial : ℝ)) := by
        rw [← hground, ← hcomplement]
        field_simp [hchoose, hchooseComplement]
      _ = ((j.factorial : ℝ) / ((j - m).factorial : ℝ)) / (j.factorial : ℝ)^2 *
          (((n - j).choose (j - m) : ℝ) / (n.choose j : ℝ)) := by
        field_simp [hchoose]
      _ = _ := by
        rw [hquotient]
        ring
  · have hzero := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)
    simp [overlapMultiplicity, hypergeometricQ, hzero]

end OverlapDistribution

section LimitEstimates

/-- The contribution from intersection sizes in `X`, with `q n j` the normalized
distribution on the intersection size. -/
private noncomputable def smallIntersectionKernel (X : Finset ℕ) (a : ℕ → ℕ) (q : ℕ → ℕ → ℕ → ℝ)
    (n j : ℕ) : ℝ :=
  (a j : ℝ) / (j.factorial : ℝ)^2 *
    ∑ m ∈ range (j + 1), (if m ∈ X then (m.factorial : ℝ) else 0) * q n j m

/-- The mass and first-moment estimates give convergence at the anchor and in the
sum over `ell < j < n`. -/
private theorem smallIntersectionKernel_limits {X : Finset ℕ} {ell : ℕ} {a : ℕ → ℕ}
    {q : ℕ → ℕ → ℕ → ℝ} (hzero : 0 ∈ X) (hX : ∀ m ∈ X, m ≤ ell)
    (ha : ∀ j, ell ≤ j → a j ≤ j.factorial)
    (hq : ∀ n j m, ell ≤ j → j ≤ n → m ≤ j → 0 ≤ q n j m)
    (hmass : ∀ n j, ell ≤ j → j ≤ n → ∑ m ∈ range (j + 1), q n j m = 1)
    (hmoment : ∀ n j, ell ≤ j → j ≤ n →
      (∑ m ∈ range (j + 1), (m : ℝ) * q n j m) ≤ (j : ℝ)^2 / (n : ℝ)) :
    Tendsto (fun n => smallIntersectionKernel X a q n ell) atTop
      (𝓝 ((a ell : ℝ) / (ell.factorial : ℝ)^2)) ∧
    Tendsto (fun n => ∑ j ∈ Ico (ell + 1) n, smallIntersectionKernel X a q n j) atTop
      (𝓝 (∑' j : ℕ, if ell < j then (a j : ℝ) / (j.factorial : ℝ)^2 else 0)) := by
  let weight (m : ℕ) : ℝ := if m ∈ X then (m.factorial : ℝ) else 0
  let scale (j : ℕ) : ℝ := (a j : ℝ) / (j.factorial : ℝ)^2
  have hscale_nonneg (j : ℕ) : 0 ≤ scale j := by
    dsimp [scale]
    positivity
  have hscale_le {j : ℕ} (hj : ell ≤ j) : scale j ≤ 1 / (j.factorial : ℝ) := by
    dsimp [scale]
    have hfac : 0 < (j.factorial : ℝ) := by positivity
    have ha_real : (a j : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast ha j hj
    calc
      (a j : ℝ) / (j.factorial : ℝ)^2 ≤ (j.factorial : ℝ) / (j.factorial : ℝ)^2 :=
        div_le_div_of_nonneg_right ha_real (by positivity)
      _ = 1 / (j.factorial : ℝ) := by field_simp
  have hweight_nonneg (m : ℕ) : 0 ≤ weight m := by
    dsimp [weight]
    split <;> positivity
  have hweight_le (m : ℕ) : weight m ≤ (ell.factorial : ℝ) := by
    by_cases hm : m ∈ X
    · simp only [weight, ite_eq_left hm]
      exact_mod_cast Nat.factorial_le (hX m hm)
    · simp only [weight, ite_eq_right hm]
      positivity
  have hweight_sub (m : ℕ) : |weight m - 1| ≤ (ell.factorial : ℝ) * (m : ℝ) := by
    by_cases hm : m = 0
    · subst m
      simp [weight, hzero]
    · have hm_real : (1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      have hfac_one : (1 : ℝ) ≤ (ell.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos ell
      have habs : |weight m - 1| ≤ (ell.factorial : ℝ) := by
        exact abs_le.mpr ⟨by linarith [hweight_nonneg m], by linarith [hweight_le m]⟩
      exact habs.trans (le_mul_of_one_le_right (by positivity) hm_real)
  have hnonneg {n j : ℕ} (hj : ell ≤ j) (hjn : j ≤ n) :
      0 ≤ smallIntersectionKernel X a q n j := by
    change 0 ≤ scale j * ∑ m ∈ range (j + 1), weight m * q n j m
    refine mul_nonneg (hscale_nonneg j) (sum_nonneg fun m hm => ?_)
    exact mul_nonneg (hweight_nonneg m) (hq n j m hj hjn (Nat.lt_succ_iff.mp (mem_range.mp hm)))
  have hbound {n j : ℕ} (hj : ell ≤ j) (hjn : j ≤ n) :
      smallIntersectionKernel X a q n j ≤ (ell.factorial : ℝ) / (j.factorial : ℝ) := by
    change scale j * (∑ m ∈ range (j + 1), weight m * q n j m) ≤ _
    have hsum : (∑ m ∈ range (j + 1), weight m * q n j m) ≤ (ell.factorial : ℝ) := by
      calc
        _ ≤ ∑ m ∈ range (j + 1), (ell.factorial : ℝ) * q n j m := by
          refine sum_le_sum fun m hm => ?_
          exact mul_le_mul_of_nonneg_right (hweight_le m)
            (hq n j m hj hjn (Nat.lt_succ_iff.mp (mem_range.mp hm)))
        _ = _ := by rw [← mul_sum, hmass n j hj hjn, mul_one]
    calc
      _ ≤ scale j * (ell.factorial : ℝ) := mul_le_mul_of_nonneg_left hsum (hscale_nonneg j)
      _ ≤ (1 / (j.factorial : ℝ)) * (ell.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (hscale_le hj) (by positivity)
      _ = _ := by rw [div_mul_eq_mul_div, one_mul]
  have hpoint {j : ℕ} (hj : ell ≤ j) :
      Tendsto (fun n => smallIntersectionKernel X a q n j) atTop (𝓝 (scale j)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (scale j * (ell.factorial : ℝ) * (j : ℝ)^2))
    filter_upwards [eventually_ge_atTop j] with n hjn
    rw [Real.dist_eq]
    change |scale j * (∑ m ∈ range (j + 1), weight m * q n j m) - scale j| ≤ _
    have hdiff :
        (∑ m ∈ range (j + 1), weight m * q n j m) - 1 =
          ∑ m ∈ range (j + 1), (weight m - 1) * q n j m := by
      simp only [sub_mul, one_mul, sum_sub_distrib, hmass n j hj hjn]
    have herror :
        |(∑ m ∈ range (j + 1), weight m * q n j m) - 1| ≤
          (ell.factorial : ℝ) * ((j : ℝ)^2 / (n : ℝ)) := by
      rw [hdiff]
      calc
        _ ≤ ∑ m ∈ range (j + 1), |(weight m - 1) * q n j m| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ range (j + 1), ((ell.factorial : ℝ) * (m : ℝ)) * q n j m := by
          refine sum_le_sum fun m hm => ?_
          have hqm := hq n j m hj hjn (Nat.lt_succ_iff.mp (mem_range.mp hm))
          rw [abs_mul, abs_of_nonneg hqm]
          exact mul_le_mul_of_nonneg_right (hweight_sub m) hqm
        _ = (ell.factorial : ℝ) * (∑ m ∈ range (j + 1), (m : ℝ) * q n j m) := by
          simp only [mul_sum, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmoment n j hj hjn) (by positivity)
    have hfactor :
        scale j * (∑ m ∈ range (j + 1), weight m * q n j m) - scale j =
          scale j * ((∑ m ∈ range (j + 1), weight m * q n j m) - 1) := by
      rw [mul_sub, mul_one]
    rw [hfactor, abs_mul, abs_of_nonneg (hscale_nonneg j)]
    calc
      _ ≤ scale j * ((ell.factorial : ℝ) * ((j : ℝ)^2 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left herror (hscale_nonneg j)
      _ = _ := by simp only [← mul_div_assoc, mul_assoc]
  refine ⟨hpoint le_rfl, ?_⟩
  let term (n j : ℕ) : ℝ :=
    if j ∈ Ico (ell + 1) n then smallIntersectionKernel X a q n j else 0
  have hterm (j : ℕ) : Tendsto (fun n => term n j) atTop
      (𝓝 (if ell < j then scale j else 0)) := by
    by_cases hj : ell < j
    · rw [ite_eq_left hj]
      refine (hpoint hj.le).congr' ?_
      filter_upwards [eventually_ge_atTop (j + 1)] with n hn
      have hmem : j ∈ Ico (ell + 1) n := mem_Ico.mpr ⟨hj, by omega⟩
      simp only [term, ite_eq_left hmem]
    · rw [ite_eq_right hj]
      have hz (n : ℕ) : term n j = 0 := by
        have hmem : j ∉ Ico (ell + 1) n := fun h => hj (mem_Ico.mp h).1
        simp only [term, ite_eq_right hmem]
      simpa only [hz] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
  have hmajorant : Summable (fun j : ℕ => (ell.factorial : ℝ) / (j.factorial : ℝ)) := by
    have hrecip : Summable (fun j : ℕ => 1 / (j.factorial : ℝ)) := by
      simpa only [one_pow] using Real.summable_pow_div_factorial 1
    simpa only [mul_one_div] using hrecip.mul_left (ell.factorial : ℝ)
  have hdom (n j : ℕ) : ‖term n j‖ ≤ (ell.factorial : ℝ) / (j.factorial : ℝ) := by
    by_cases hj : j ∈ Ico (ell + 1) n
    · obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
      have hEll : ell ≤ j := (Nat.le_succ ell).trans hlo
      simp only [term, ite_eq_left hj, Real.norm_eq_abs, abs_of_nonneg (hnonneg hEll hhi.le)]
      exact hbound hEll hhi.le
    · simp only [term, ite_eq_right hj, norm_zero]
      positivity
  have hlimit := tendsto_tsum_of_dominated_convergence hmajorant hterm (Eventually.of_forall hdom)
  have hrow (n : ℕ) : (∑' j, term n j) = ∑ j ∈ Ico (ell + 1) n, smallIntersectionKernel X a q n j := by
    rw [tsum_eq_sum (s := Ico (ell + 1) n) (fun j hj => by simp only [term, ite_eq_right hj])]
    exact sum_congr rfl (fun j hj => by simp only [term, ite_eq_left hj])
  simpa only [hrow, scale] using hlimit

private theorem choose_two_le_choose {n j : ℕ} (hlo : 2 ≤ j) (hhi : j + 2 ≤ n) :
    n.choose 2 ≤ n.choose j := by
  have half (k : ℕ) (hk : 2 ≤ k) : k ≤ n / 2 → n.choose 2 ≤ n.choose k := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih =>
      intro h
      have hk : k < n / 2 := by omega
      exact (ih hk.le).trans (Nat.choose_le_succ_of_lt_half_left hk)
  by_cases hj : j ≤ n / 2
  · exact half j hlo hj
  · rw [← Nat.choose_symm (show j ≤ n by omega)]
    exact half (n - j) (by omega) (by omega)

/-- The sum excludes the endpoint (j=n), whose summand would be (1). -/
private theorem sum_Ico_inv_choose_le (n : ℕ) :
    (∑ j ∈ Ico 2 n, (n.choose j : ℝ)⁻¹) ≤ 3 / (n : ℝ) := by
  by_cases hn : n ≤ 2
  · rw [Ico_eq_empty_of_le hn, sum_empty]
    positivity
  have hlast : n.choose (n - 1) = n :=
    (Nat.choose_symm (show 1 ≤ n by omega)).trans (Nat.choose_one_right n)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hprev : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    linarith
  have hc : 0 < (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    positivity
  have hrecip : (n.choose 2 : ℝ)⁻¹ = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [Nat.cast_choose_two, inv_div]
  have hcard : ((Ico 2 (n - 1)).card : ℝ) ≤ (n : ℝ) - 1 := by
    calc
      ((Ico 2 (n - 1)).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast Nat.sub_le (n - 1) 2
      _ = (n : ℝ) - 1 := by simp [Nat.cast_sub (show 1 ≤ n by omega)]
  have hsplit : Ico 2 n = insert (n - 1) (Ico 2 (n - 1)) := by
    rw [← Nat.Ico_succ_right_eq_insert_Ico (show 2 ≤ n - 1 by omega)]
    congr 1
    omega
  rw [hsplit, sum_insert (by simp), hlast]
  calc
    (n : ℝ)⁻¹ + ∑ j ∈ Ico 2 (n - 1), (n.choose j : ℝ)⁻¹
        ≤ (n : ℝ)⁻¹ + ∑ _j ∈ Ico 2 (n - 1), (n.choose 2 : ℝ)⁻¹ := by
      apply add_le_add_right
      apply sum_le_sum
      intro j hj
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
      apply inv_anti₀ hc
      exact_mod_cast choose_two_le_choose hlo (by omega)
    _ ≤ (n : ℝ)⁻¹ + ((n : ℝ) - 1) * (n.choose 2 : ℝ)⁻¹ := by
      rw [sum_const, nsmul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hc.le)) _
    _ = 3 / (n : ℝ) := by
      rw [hrecip]
      field_simp
      ring

/-- Weights bounded above by one and a later lower endpoint preserve the estimate. -/
private theorem sum_Ico_mul_inv_choose_le {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℝ}
    (hw : ∀ j, k ≤ j → w j ≤ 1) (n : ℕ) :
    (∑ j ∈ Ico k n, w j * (n.choose j : ℝ)⁻¹) ≤ 3 / (n : ℝ) := by
  have hsub : Ico k n ⊆ Ico 2 n := by
    intro j hj
    obtain ⟨hkj, hjn⟩ := mem_Ico.mp hj
    exact mem_Ico.mpr ⟨hk.trans hkj, hjn⟩
  calc
    (∑ j ∈ Ico k n, w j * (n.choose j : ℝ)⁻¹)
        ≤ ∑ j ∈ Ico k n, (n.choose j : ℝ)⁻¹ := by
      apply sum_le_sum
      intro j hj
      exact mul_le_of_le_one_left (by positivity) (hw j (mem_Ico.mp hj).1)
    _ ≤ ∑ j ∈ Ico 2 n, (n.choose j : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 3 / (n : ℝ) := sum_Ico_inv_choose_le n

private theorem tendsto_sum_Ico_mul_inv_choose {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℝ}
    (hw₀ : ∀ j, k ≤ j → 0 ≤ w j) (hw₁ : ∀ j, k ≤ j → w j ≤ 1) :
    Tendsto (fun n : ℕ => ∑ j ∈ Ico k n, w j * (n.choose j : ℝ)⁻¹) atTop (𝓝 0) := by
  refine squeeze_zero ?_ (sum_Ico_mul_inv_choose_le hk hw₁)
    (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
  intro n
  exact sum_nonneg (fun j hj => mul_nonneg (hw₀ j (mem_Ico.mp hj).1) (by positivity))

/-- The normalized diagonal in the overlap recurrence has the same bound and limit. -/
private theorem factorial_diagonal_bound_and_limit {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℕ}
    (ha : ∀ j, k ≤ j → a j ≤ j.factorial) :
    (∀ n : ℕ, (∑ j ∈ Ico k n, (a j : ℝ) * ((n - j).factorial : ℝ) /
      (n.factorial : ℝ)) ≤ 3 / (n : ℝ)) ∧
    Tendsto (fun n : ℕ => ∑ j ∈ Ico k n, (a j : ℝ) * ((n - j).factorial : ℝ) /
      (n.factorial : ℝ)) atTop (𝓝 0) := by
  let w (j : ℕ) : ℝ := (a j : ℝ) / (j.factorial : ℝ)
  have hw₀ (j : ℕ) : 0 ≤ w j := by
    dsimp [w]
    positivity
  have hw₁ (j : ℕ) (hj : k ≤ j) : w j ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (j.factorial : ℝ))).mpr
    exact_mod_cast ha j hj
  have hsum (n : ℕ) :
      (∑ j ∈ Ico k n, w j * (n.choose j : ℝ)⁻¹) =
      ∑ j ∈ Ico k n, (a j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ) := by
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n := (mem_Ico.mp hj).2.le
    have hfac : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hchoose : (n.choose j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hjn).ne'
    rw [← hfac]
    dsimp [w]
    field_simp
  constructor
  · intro n
    rw [← hsum]
    exact sum_Ico_mul_inv_choose_le hk hw₁ n
  · simpa only [hsum] using tendsto_sum_Ico_mul_inv_choose hk (fun j _ => hw₀ j) hw₁

end LimitEstimates

section Limit

private theorem overlapCount_le_factorial (X : Finset ℕ) (n : ℕ) :
    overlapCount X n ≤ n.factorial := by
  calc
    overlapCount X n ≤ Nat.card (Equiv.Perm (Fin n)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = n.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private theorem sum_normalized_multiplicity {X : Finset ℕ} {n j : ℕ} (hjn : j ≤ n)
    (hX : ∀ m ∈ X, m ≤ j) :
    (overlapCount X j : ℝ) * (∑ m ∈ X, (overlapMultiplicity n j m : ℝ)) /
        (n.factorial : ℝ) =
      smallIntersectionKernel X (overlapCount X) hypergeometricQ n j := by
  have hfilter : ((range (j + 1)).filter fun m => m ∈ X) = X := by
    ext m
    simp only [mem_filter, mem_range, Nat.lt_succ_iff]
    exact and_iff_right_of_imp (hX m)
  simp only [smallIntersectionKernel, ite_mul, zero_mul, ← sum_filter, hfilter]
  calc
    _ = ∑ m ∈ X, (overlapCount X j : ℝ) *
        ((overlapMultiplicity n j m : ℝ) / (n.factorial : ℝ)) := by
      rw [mul_div_assoc, sum_div, mul_sum]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [overlapMultiplicity_normalized n j m (hX m hm) hjn]
      ring

private theorem normalized_weight_at_anchor {X : Finset ℕ} {n j : ℕ} (hjn : j ≤ n)
    (hX : ∀ m ∈ X, m ≤ j) (hj : j ∈ X) :
    (overlapCount X j : ℝ) * (overlapWeight X n j : ℝ) / (n.factorial : ℝ) =
      smallIntersectionKernel X (overlapCount X) hypergeometricQ n j := by
  simp only [overlapWeight, insert_eq_of_mem hj, Nat.cast_sum]
  exact sum_normalized_multiplicity hjn hX

private theorem normalized_weight_above_anchor {X : Finset ℕ} {n j : ℕ} (hjn : j ≤ n)
    (hX : ∀ m ∈ X, m ≤ j) (hj : j ∉ X) :
    (overlapCount X j : ℝ) * (overlapWeight X n j : ℝ) / (n.factorial : ℝ) =
      smallIntersectionKernel X (overlapCount X) hypergeometricQ n j +
        (overlapCount X j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ) := by
  have hself : overlapMultiplicity n j j = (n - j).factorial := by
    simp [overlapMultiplicity]
  rw [overlapWeight, sum_insert hj, hself]
  simp only [Nat.cast_add, Nat.cast_sum, mul_add, add_div, sum_normalized_multiplicity hjn hX]
  exact add_comm _ _

/-- For every finite prescribed overlap set containing zero and one, the
probability of exactly that set together with the full size has the stated limit.
The infinite sum is indexed over `j > ell` via its indicator on `ℕ`. -/
private theorem overlapCount_tendsto (X : Finset ℕ) (hzero : 0 ∈ X) (hone : 1 ∈ X) :
    let ell := X.max' ⟨0, hzero⟩
    Tendsto (fun n : ℕ => (overlapCount X n : ℝ) / (n.factorial : ℝ)) atTop
      (𝓝 ((overlapCount X ell : ℝ) / (ell.factorial : ℝ)^2 -
        ∑' j : ℕ, if ell < j then (overlapCount X j : ℝ) / (j.factorial : ℝ)^2 else 0)) := by
  dsimp only
  let hnonempty : X.Nonempty := ⟨0, hzero⟩
  let ell := X.max' hnonempty
  let a := overlapCount X
  let kernel := smallIntersectionKernel X a hypergeometricQ
  have hX : ∀ m ∈ X, m ≤ ell := fun m hm => X.le_max' m hm
  have hell : ell ∈ X := X.max'_mem hnonempty
  have htwo : 2 ≤ ell + 1 := Nat.succ_le_succ (hX 1 hone)
  have ha : ∀ j, a j ≤ j.factorial := overlapCount_le_factorial X
  obtain ⟨hAnchor, hTail⟩ := smallIntersectionKernel_limits (a := a) (q := hypergeometricQ)
    hzero hX (fun j _ => ha j) (fun n j m _ _ _ => hypergeometricQ_nonneg n j m)
    (fun _ _ _ hjn => hypergeometricQ_mass hjn)
    (fun _ _ _ hjn => (hypergeometricQ_first_moment hjn).le)
  have hDiagonal := (factorial_diagonal_bound_and_limit htwo (fun j _ => ha j)).2
  have hnormalized :
      (fun n => kernel n ell -
        ((∑ j ∈ Ico (ell + 1) n, kernel n j) +
          ∑ j ∈ Ico (ell + 1) n, (a j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ)))
      =ᶠ[atTop] (fun n => (a n : ℝ) / (n.factorial : ℝ)) := by
    filter_upwards [eventually_ge_atTop ell] with n hn
    have hinterval : Ioo ell n = Ico (ell + 1) n := by
      ext j
      simp only [mem_Ioo, mem_Ico, Nat.succ_le_iff]
    have hNat : a n + (∑ j ∈ Ico (ell + 1) n, a j * overlapWeight X n j) =
        a ell * overlapWeight X n ell := by
      rw [← hinterval]
      exact overlapCount_recurrence X hnonempty hn
    have hReal : (a n : ℝ) +
        (∑ j ∈ Ico (ell + 1) n, (a j : ℝ) * (overlapWeight X n j : ℝ)) =
        (a ell : ℝ) * (overlapWeight X n ell : ℝ) := by
      exact_mod_cast hNat
    have hAnchorEq : (a ell : ℝ) * (overlapWeight X n ell : ℝ) / (n.factorial : ℝ) =
        kernel n ell := normalized_weight_at_anchor hn hX hell
    have hTailEq :
        (∑ j ∈ Ico (ell + 1) n,
          (a j : ℝ) * (overlapWeight X n j : ℝ) / (n.factorial : ℝ)) =
        (∑ j ∈ Ico (ell + 1) n, kernel n j) +
          ∑ j ∈ Ico (ell + 1) n, (a j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
      exact normalized_weight_above_anchor hhi.le
        (fun m hm => (hX m hm).trans (Nat.le_of_succ_le hlo))
        (fun hjX => (Nat.not_succ_le_self ell) (hlo.trans (hX j hjX)))
    have hdiv := congrArg (fun r : ℝ => r / (n.factorial : ℝ)) hReal
    simp only [add_div, sum_div, hAnchorEq, hTailEq] at hdiv
    exact (eq_sub_of_add_eq hdiv).symm
  simpa only [add_zero] using (hAnchor.sub (hTail.add hDiagonal)).congr' hnormalized

end Limit

/-- For a finite set `X` containing zero and one, the exact overlap counts
satisfy the first-later-overlap recurrence at every size from `max X` onward.
Their probabilities converge to the normalized anchor count minus the
factorial-square tail. -/
theorem result (X : Finset ℕ) (hzero : 0 ∈ X) (hone : 1 ∈ X) :
    let ℓ := X.max' ⟨0, hzero⟩
    (∀ n : ℕ, ℓ ≤ n →
      overlapCount X n + (∑ j ∈ Ioo ℓ n, overlapCount X j * overlapWeight X n j) =
        overlapCount X ℓ * overlapWeight X n ℓ) ∧
    Tendsto (fun n : ℕ => (overlapCount X n : ℝ) / (n.factorial : ℝ)) atTop
      (𝓝 ((overlapCount X ℓ : ℝ) / (ℓ.factorial : ℝ)^2 -
        ∑' j : ℕ, if ℓ < j then (overlapCount X j : ℝ) / (j.factorial : ℝ)^2 else 0)) :=
  ⟨fun _ hn => overlapCount_recurrence X ⟨0, hzero⟩ hn, overlapCount_tendsto X hzero hone⟩

end D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps
