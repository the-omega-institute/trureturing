/- GID: D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48VacuumWordTrace
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Ordered Virasoro vacuum words, their zero modes and grade-three traces at c=48. -/

import D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree
import D5.S3.VertexAlgebra.StateField.SkewSymmetry
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Finite.List

/-! Vacuum words span the graded Virasoro vacuum descendants. Their zero modes
act by a scalar on weight-three primaries, and skew symmetry computes the vacuum
descendant diagonal entry. Source: c=48 research checkpoint
`d4bd775d9401ff077706315ede318025a6cf04b7`, C48VacuumWordTrace.lean. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48VacuumWard

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open BorcherdsPermutations (modesOfStateField)
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V}

local notation "μ" => modesOfStateField F.stateField

section Descendants

open StateFieldResidueReconstruction (integerBinomial epsilon)

/-- Each integer entry `r` applies `L₋ᵣ` in operator order to the given state. -/
noncomputable def descendant (F : StateFieldVertexAlgebra V) (ω x : V) : List ℤ → V
  | [] => x
  | r :: rs => modesOfStateField F.stateField (1 - r) ω (descendant F ω x rs)

/-- The vacuum word is the corresponding descendant of the vacuum. -/
theorem descendant_vacuum_eq_word (ω : V) (rs : List ℤ) :
    descendant F ω F.vacuum rs = vacuumWord F ω rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [descendant, vacuumWord, ih]

/-- The level-`d` span uses all negative-mode words of total degree `d`. -/
noncomputable def descendantLevel (F : StateFieldVertexAlgebra V) (ω x : V)
    (d : ℤ) : Submodule ℂ V :=
  Submodule.span ℂ {y | ∃ rs : List ℤ, (∀ r ∈ rs, 0 < r) ∧
    rs.sum = d ∧ descendant F ω x rs = y}

private theorem vacuumWord_append_one {ω : V} (rs : List ℤ) :
    vacuumWord F ω (rs ++ [1]) = 0 := by
  induction rs with
  | nil =>
    rw [List.nil_append, vacuumWord, vacuumWord, show (1 : ℤ) - 1 = 0 by decide]
    exact F.creativity ω 0 (by decide)
  | cons r rs ih => simp only [List.cons_append, vacuumWord, ih, map_zero]

private theorem vacuumWord_swap {ω : V}
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (pre : List ℤ) (r t : ℤ) (rs : List ℤ) (hr : 0 < r) (ht : 0 < t) :
    vacuumWord F ω (pre ++ r :: t :: rs) =
      vacuumWord F ω (pre ++ t :: r :: rs) +
        ((t - r : ℤ) : ℂ) • vacuumWord F ω (pre ++ (r + t) :: rs) := by
  induction pre with
  | nil =>
    have h := vir (-r) (-t) (vacuumWord F ω rs)
    have hc : central (-r) (-t) = 0 := by
      simp only [central, show -r + -t ≠ 0 by omega, ↓reduceIte]
    simpa only [List.nil_append, vacuumWord, hc, Int.cast_zero, zero_smul, add_zero,
      show -r + 1 = 1 - r by omega, show -t + 1 = 1 - t by omega,
      show -r - -t = t - r by omega, show -r + -t + 1 = 1 - (r + t) by omega] using h
  | cons a pre ih => simp only [List.cons_append, vacuumWord, ih, map_add, map_smul]

private theorem vacuumWord_sub_mem_of_perm {ω : V}
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (S : Submodule ℂ V) {rs ts : List ℤ} (perm : rs.Perm ts)
    (pre : List ℤ) (positive : ∀ r ∈ pre ++ rs, 0 < r)
    (shorter : ∀ us : List ℤ, (∀ r ∈ us, 0 < r) → us.sum = (pre ++ rs).sum →
      us.length < (pre ++ rs).length → vacuumWord F ω us ∈ S) :
    vacuumWord F ω (pre ++ rs) - vacuumWord F ω (pre ++ ts) ∈ S := by
  induction perm generalizing pre with
  | nil => rw [sub_self]; exact S.zero_mem
  | cons a perm ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (pre ++ [a])
        (by simpa only [List.append_assoc, List.singleton_append] using positive)
        (by simpa only [List.append_assoc, List.singleton_append] using shorter)
  | swap t r tail =>
    have hr := positive r (by simp)
    have ht := positive t (by simp)
    rw [vacuumWord_swap vir pre r t tail hr ht, add_sub_cancel_left]
    apply S.smul_mem
    apply shorter
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact positive q (List.mem_append_left _ hq)
      · rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · exact positive q (List.mem_append_right _ (by simp [hq]))
    · simp only [List.sum_append, List.sum_cons]
      omega
    · simp
  | trans p q ihp ihq =>
    have sameSum := (p.append_left pre).sum_eq
    have sameLength := (p.append_left pre).length_eq
    have hy := ihq pre
      (fun r hr => positive r ((p.append_left pre).mem_iff.mpr hr))
      (fun us hu hsum hlen => shorter us hu (hsum.trans sameSum.symm) (sameLength ▸ hlen))
    simpa only [sub_add_sub_cancel] using S.add_mem (ihp pre positive shorter) hy

/-- Virasoro commutation orders the vacuum descendants at each weight. A
commutator shortens the word, and any ordered word ending in `L₋₁` vanishes. -/
theorem descendantLevel_eq_span_ordered {ω : V}
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    (d : ℤ) :
    descendantLevel F ω F.vacuum d = Submodule.span ℂ
      {v | ∃ rs : List ℤ, (∀ r ∈ rs, 1 < r) ∧ rs.Pairwise (· ≥ ·) ∧
        rs.sum = d ∧ vacuumWord F ω rs = v} := by
  let S := Submodule.span ℂ
    {v | ∃ rs : List ℤ, (∀ r ∈ rs, 1 < r) ∧ rs.Pairwise (· ≥ ·) ∧
      rs.sum = d ∧ vacuumWord F ω rs = v}
  have ordered (rs : List ℤ) (hp : ∀ r ∈ rs, 0 < r) (hs : rs.sum = d)
      (ho : rs.Pairwise (· ≥ ·)) : vacuumWord F ω rs ∈ S := by
    rcases rs.eq_nil_or_concat' with rfl | ⟨pre, r, rfl⟩
    · exact Submodule.subset_span ⟨[], by simp, by simp, hs, rfl⟩
    have hr := hp r (by simp)
    by_cases h : r = 1
    · rw [h, vacuumWord_append_one]
      exact S.zero_mem
    · refine Submodule.subset_span ⟨pre ++ [r], ?_, ho, hs, rfl⟩
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · have htr := (List.pairwise_append.mp ho).2.2 t ht r (by simp)
        omega
      · have : t = r := List.mem_singleton.mp ht
        omega
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨rs, hp, hs, rfl⟩
    rw [descendant_vacuum_eq_word]
    change vacuumWord F ω rs ∈ S
    induction hlen : rs.length using Nat.strong_induction_on generalizing rs with
    | h k ih =>
      let ts := rs.mergeSort (· ≥ ·)
      have perm : rs.Perm ts := (List.mergeSort_perm _ _).symm
      have hts := ordered ts (fun r hr => hp r (perm.mem_iff.mpr hr))
        (perm.sum_eq.symm.trans hs) (List.sortedGE_mergeSort.pairwise)
      have diff := vacuumWord_sub_mem_of_perm vir S perm [] (by simpa using hp)
        (fun us hu hsum hlt => ih us.length (by simpa [hlen] using hlt) us hu
          (by simpa [hs] using hsum) rfl)
      simpa only [List.nil_append, sub_add_cancel] using S.add_mem diff hts
  · apply Submodule.span_le.mpr
    rintro _ ⟨rs, hp, _, hs, rfl⟩
    exact Submodule.subset_span ⟨rs, fun r hr => lt_trans (by decide) (hp r hr), hs,
      descendant_vacuum_eq_word ω rs⟩

/-- Any family covering the ordered words of a level and consisting of valid
words at that level spans the vacuum descendants. -/
theorem descendantLevel_eq_span_word_family {ω : V} {ι : Type*}
    (vir : ∀ (m n : ℤ) (x : V),
      μ (m + 1) ω (μ (n + 1) ω x) =
        μ (n + 1) ω (μ (m + 1) ω x) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω x + (central m n : ℂ) • x)
    {d : ℤ} (word : ι → List ℤ)
    (valid : ∀ i r, r ∈ word i → 1 < r) (weight : ∀ i, (word i).sum = d)
    (cover : ∀ rs : List ℤ, (∀ r ∈ rs, 1 < r) → rs.Pairwise (· ≥ ·) →
      rs.sum = d → rs ∈ Set.range word) :
    descendantLevel F ω F.vacuum d = Submodule.span ℂ
      (Set.range fun i => vacuumWord F ω (word i)) := by
  apply le_antisymm
  · rw [descendantLevel_eq_span_ordered vir]
    apply Submodule.span_le.mpr
    rintro _ ⟨rs, hp, ho, hs, rfl⟩
    obtain ⟨i, rfl⟩ := cover rs hp ho hs
    exact Submodule.subset_span ⟨i, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨word i, fun r hr => lt_trans (by decide)
      (valid i r hr), weight i, descendant_vacuum_eq_word ω _⟩

/-- Each descendant level is finite dimensional. Positive word entries at
level `d` bound both the word length and every entry by `d`. -/
theorem finiteDimensional_descendantLevel (F : StateFieldVertexAlgebra V) (ω x : V)
    (d : ℤ) : FiniteDimensional ℂ (descendantLevel F ω x d) := by
  classical
  apply FiniteDimensional.span_of_finite
  let I := Fin (d.toNat + 1)
  let value : I → ℤ := fun i => (i.val : ℤ)
  have bounded : ∀ rs : List ℤ, (∀ r ∈ rs, 0 < r) →
      (rs.length : ℤ) ≤ rs.sum ∧ ∀ r ∈ rs, r ≤ rs.sum := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      intro hrs
      obtain ⟨hlen, hentry⟩ := ih (fun s hs => hrs s (by simp [hs]))
      have hr := hrs r (by simp)
      simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      refine ⟨by omega, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · have := hentry s hs
        omega
  refine ((List.finite_length_le I d.toNat).image
    (fun rs => descendant F ω x (rs.map value))).subset ?_
  rintro _ ⟨rs, hrs, hsum, rfl⟩
  obtain ⟨hlen, hentry⟩ := bounded rs hrs
  let lift (r : ℤ) (hr : 0 < r ∧ r ≤ d) : I :=
    ⟨r.toNat, by omega⟩
  have h (r : ℤ) (hr : r ∈ rs) : 0 < r ∧ r ≤ d :=
    ⟨hrs r hr, hsum ▸ hentry r hr⟩
  refine ⟨rs.pmap lift h, by simp only [Set.mem_ofPred_eq, List.length_pmap]; omega, ?_⟩
  apply congrArg (descendant F ω x)
  rw [List.map_pmap]
  calc
    _ = rs.pmap (fun r _ => r) h := by
      apply List.pmap_congr_left
      intro r _ hr _
      exact Int.toNat_of_nonneg hr.1.le
    _ = rs := by simp [List.pmap_eq_map]

private theorem descendantLevel_word {ω x : V} (rs : List ℤ)
    (hrs : ∀ r ∈ rs, 0 < r) :
    descendant F ω x rs ∈ descendantLevel F ω x rs.sum :=
  Submodule.subset_span ⟨rs, hrs, rfl, rfl⟩

private theorem descendantLevel_nonpositive {ω x y : V} {d : ℤ} (hd : d ≤ 0)
    (hy : y ∈ descendantLevel F ω x d) :
    y ∈ if d = 0 then Submodule.span ℂ {x} else ⊥ := by
  classical
  refine (Submodule.span_le.mpr ?_) hy
  rintro _ ⟨rs, hrs, hsum, rfl⟩
  cases rs with
  | nil =>
    simp only [List.sum_nil] at hsum
    simp [← hsum, descendant, Submodule.mem_span_singleton_self]
  | cons r rs =>
    have hr := hrs r (by simp)
    have htail : 0 ≤ rs.sum :=
      List.sum_nonneg fun s hs => (hrs s (by simp [hs])).le
    simp only [List.sum_cons] at hsum
    omega

private theorem negative_mode_mem_descendantLevel {ω x y : V} {d m : ℤ} (hm : m < 0)
    (hy : y ∈ descendantLevel F ω x d) :
    μ (m + 1) ω y ∈ descendantLevel F ω x (d - m) := by
  change y ∈ (descendantLevel F ω x (d - m)).comap (μ (m + 1) ω)
  refine (Submodule.span_le.mpr ?_) hy
  rintro _ ⟨rs, hrs, rfl, rfl⟩
  have h := descendantLevel_word (F := F) (ω := ω) (x := x) (-m :: rs) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · exact hrs r hr)
  rwa [descendant, List.sum_cons, show 1 - -m = m + 1 by omega,
    show -m + rs.sum = rs.sum - m by omega] at h

private theorem virasoro_mode_mem_descendantLevel_at {ω x : V} {h : ℂ}
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (weight : μ 1 ω x = h • x)
    (m d : ℤ) {y : V} (hy : y ∈ descendantLevel F ω x d) :
    μ (m + 1) ω y ∈ descendantLevel F ω x (d - m) := by
  suffices words : ∀ (rs : List ℤ), (∀ r ∈ rs, 0 < r) → ∀ m : ℤ,
      μ (m + 1) ω (descendant F ω x rs) ∈ descendantLevel F ω x (rs.sum - m) by
    change y ∈ (descendantLevel F ω x (d - m)).comap (μ (m + 1) ω)
    refine (Submodule.span_le.mpr ?_) hy
    rintro _ ⟨rs, hrs, rfl, rfl⟩
    exact words rs hrs m
  intro rs
  induction rs with
  | nil =>
    intro _ m
    have hx := descendantLevel_word (F := F) (ω := ω) (x := x) [] (by simp)
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · exact negative_mode_mem_descendantLevel hm hx
    · simp only [List.sum_nil, sub_zero, zero_add, descendant] at *
      rw [weight]
      exact Submodule.smul_mem _ _ hx
    · rw [descendant, highest m hm]
      exact Submodule.zero_mem _
  | cons r rs ih =>
    intro hrs m
    have hr := hrs r (by simp)
    have tail : ∀ s ∈ rs, 0 < s := fun s hs => hrs s (by simp [hs])
    rw [descendant, List.sum_cons, show 1 - r = -r + 1 by omega, vir]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · have pass := negative_mode_mem_descendantLevel
        (show -r < 0 by omega) (ih tail m)
      simpa only [show rs.sum - m - -r = r + rs.sum - m by omega] using pass
    · apply Submodule.smul_mem
      simpa only [show m + -r = m - r by omega,
        show rs.sum - (m - r) = r + rs.sum - m by omega] using ih tail (m - r)
    · by_cases hm : m + -r = 0
      · rw [show r + rs.sum - m = rs.sum by omega]
        exact Submodule.smul_mem _ _ (descendantLevel_word rs tail)
      · simp [central, hm]

/-- Every Virasoro mode shifts the descendant level by its negative index. -/
theorem virasoro_mode_mem_descendantLevel {ω x : V} {h : ℤ}
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (weight : μ 1 ω x = (h : ℂ) • x)
    (m d : ℤ) {y : V} (hy : y ∈ descendantLevel F ω x d) :
    μ (m + 1) ω y ∈ descendantLevel F ω x (d - m) :=
  virasoro_mode_mem_descendantLevel_at vir highest weight m d hy

set_option backward.isDefEq.respectTransparency false in
/-- The vacuum field acts by the identity at mode −1 and by zero elsewhere. -/
theorem vacuum_mode_apply (j : ℤ) (y : V) :
    μ j F.vacuum y = if j = -1 then y else 0 := by
  classical
  change (VertexOperator.ncoeff (F.stateField F.vacuum) j) y = _
  rw [F.vacuum_field, FieldNormalProduct.identityField, VertexOperator.ncoeff_of_coeff]
  by_cases hj : j = -1
  · simp [hj]
  · simp [hj, show -j - 1 ≠ 0 by omega]

/-- The ordinary iterate formula obtained by setting the first Borcherds index to zero. -/
theorem borcherds_iterate_zero (a u x : V) (j k : ℤ) :
    μ j (μ k a u) x = ∑ᶠ i : ℕ, ((-1 : ℂ) ^ i * integerBinomial k i) •
      (μ (k - i) a (μ (j + i) u x) -
        epsilon k • μ (j + k - i) u (μ i a x)) := by
  have raw := (F.borcherds a u x 0 j k).2.2.2
  change (∑ᶠ i : ℕ, integerBinomial 0 i • μ (0 + j - i) (μ (k + i) a u) x) =
    ∑ᶠ i : ℕ, ((-1 : ℂ) ^ i * integerBinomial k i) •
      (μ (0 + k - i) a (μ (j + i) u x) -
        epsilon k • μ (j + k - i) u (μ (0 + i) a x)) at raw
  rw [finsum_eq_single _ 0] at raw
  · simpa only [integerBinomial, Ring.choose_zero_right, Int.cast_one,
      Nat.cast_zero, add_zero, zero_add, sub_zero, one_smul] using raw
  · intro i hi
    rw [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi), Int.cast_zero, zero_smul]

private theorem vacuumWord_mode_mem_descendantLevel_at {ω x : V} {h : ℂ}
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (weight : μ 1 ω x = h • x)
    (rs : List ℤ) (d j : ℤ) {y : V} (hy : y ∈ descendantLevel F ω x d) :
    μ j (vacuumWord F ω rs) y ∈ descendantLevel F ω x (d + rs.sum - j - 1) := by
  classical
  induction rs generalizing d j y with
  | nil =>
    simp only [vacuumWord, List.sum_nil, add_zero]
    rw [vacuum_mode_apply]
    split
    · rename_i hj
      simpa [hj] using hy
    · exact Submodule.zero_mem _
  | cons r rs ih =>
    rw [vacuumWord, borcherds_iterate_zero, List.sum_cons]
    have term (i : ℕ) :
        ((-1 : ℂ) ^ i * integerBinomial (1 - r) i) •
          (μ (1 - r - i) ω (μ (j + i) (vacuumWord F ω rs) y) -
            epsilon (1 - r) • μ (j + (1 - r) - i) (vacuumWord F ω rs) (μ i ω y)) ∈
          descendantLevel F ω x (d + (r + rs.sum) - j - 1) := by
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_))
      · have hf := virasoro_mode_mem_descendantLevel_at vir highest weight
          (-r - i) _ (ih d (j + i) hy)
        simpa only [show -r - (i : ℤ) + 1 = 1 - r - i by omega,
          show d + rs.sum - (j + (i : ℤ)) - 1 - (-r - i) = d + (r + rs.sum) - j - 1 by
            omega] using hf
      · have hs := virasoro_mode_mem_descendantLevel_at vir highest weight ((i : ℤ) - 1) d hy
        rw [sub_add_cancel] at hs
        have hg := ih _ (j + (1 - r) - i) hs
        simpa only [show d - ((i : ℤ) - 1) + rs.sum - (j + (1 - r) - i) - 1 =
          d + (r + rs.sum) - j - 1 by omega] using hg
    rw [finsum_def]
    split
    · exact Submodule.sum_mem _ fun i _ => term i
    · exact Submodule.zero_mem _

/-- Every mode of a vacuum word preserves the Virasoro descendants of a
highest-weight vector, with the shift given by the word's weight and mode index. -/
theorem vacuumWord_mode_mem_descendantLevel {ω x : V} {h : ℤ}
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (weight : μ 1 ω x = (h : ℂ) • x)
    (rs : List ℤ) (d j : ℤ) {y : V} (hy : y ∈ descendantLevel F ω x d) :
    μ j (vacuumWord F ω rs) y ∈ descendantLevel F ω x (d + rs.sum - j - 1) :=
  vacuumWord_mode_mem_descendantLevel_at vir highest weight rs d j hy

end Descendants

section ZeroModes

/-- The scalar of a vacuum word on the highest-weight-three line. -/
def primaryEigenvalue : List ℤ → ℤ
  | [] => 1
  | r :: rs =>
    (if r % 2 = 0 then 1 else -1) * (rs.sum + 3 * (r - 1)) * primaryEigenvalue rs

/-- The zero-mode scalar of a vacuum word at highest weight `p`. -/
def primaryEigenvalueAt (p : ℂ) : List ℤ → ℂ
  | [] => 1
  | r :: rs => (if r % 2 = 0 then 1 else -1) *
      ((rs.sum : ℂ) + p * ((r : ℂ) - 1)) * primaryEigenvalueAt p rs

open StateFieldResidueReconstruction (integerBinomial epsilon)

private theorem primary_zero_mode_step {ω x u : V} {r w : ℤ} {p : ℂ}
    (translate : F.translation = μ 0 ω)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (weight : μ 1 ω x = p • x)
    (above : ∀ j ≥ w, μ j u x = 0) (hr : 1 < r) :
    μ (r + w - 1) (μ (1 - r) ω u) x =
      ((if r % 2 = 0 then 1 else -1) * ((w : ℂ) + p * ((r : ℂ) - 1))) •
        μ (w - 1) u x := by
  classical
  have cov := F.covariance u w
  change F.translation * μ w u - μ w u * F.translation = -(w : ℂ) • μ (w - 1) u at cov
  have covx := LinearMap.congr_fun cov x
  simp only [LinearMap.sub_apply, Module.End.mul_apply,
    above w le_rfl, map_zero, zero_sub, translate, neg_smul] at covx
  have move : μ w u (μ 0 ω x) = (w : ℂ) • μ (w - 1) u x := neg_injective covx
  let sign : ℂ := if r % 2 = 0 then 1 else -1
  have eps : epsilon (1 - r) = -sign := by
    rw [epsilon, neg_one_zpow_eq_ite]
    by_cases parity : r % 2 = 0
    · have odd : ¬ Even (1 - r) := by rw [Int.even_iff]; omega
      simp [sign, parity, odd]
    · have even : Even (1 - r) := by rw [Int.even_iff]; omega
      simp [sign, parity, even]
  rw [borcherds_iterate_zero]
  have simplify (i : ℕ) :
      μ (1 - r - i) ω (μ (r + w - 1 + i) u x) -
        epsilon (1 - r) • μ (r + w - 1 + (1 - r) - i) u (μ i ω x) =
      sign • μ (w - i) u (μ i ω x) := by
    rw [above _ (by omega), map_zero, eps, neg_smul, zero_sub, neg_neg,
      show r + w - 1 + (1 - r) - (i : ℤ) = w - i by omega]
  simp_rw [simplify]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, one_mul, integerBinomial, Ring.choose_zero_right,
      Ring.choose_one_right, Int.cast_one, Nat.cast_zero, sub_zero,
      Nat.cast_one, move, weight, map_smul, smul_smul, ← add_smul]
    apply congrArg (fun c : ℂ => c • μ (w - 1) u x)
    push_cast
    change sign * (w : ℂ) + (-1 * (1 - (r : ℂ))) * sign * p =
      sign * ((w : ℂ) + p * ((r : ℂ) - 1))
    ring
  · intro i hi
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun h => hi ?_)
    dsimp only
    rw [show (i : ℤ) = ((i : ℤ) - 1) + 1 by omega,
      highest ((i : ℤ) - 1) (by omega), map_zero, smul_zero, smul_zero]

/-- The zero mode of a vacuum word acts by the same scalar on every
highest-weight vector of weight `p`. -/
theorem vacuumWord_zero_mode_on_primary_at {ω x : V} {p : ℂ}
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (translate : F.translation = μ 0 ω)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (weight : μ 1 ω x = p • x)
    (rs : List ℤ) (valid : ∀ r ∈ rs, 1 < r) :
    μ (rs.sum - 1) (vacuumWord F ω rs) x = primaryEigenvalueAt p rs • x := by
  induction rs with
  | nil => simp [vacuumWord, primaryEigenvalueAt, vacuum_mode_apply]
  | cons r rs ih =>
    have hx := descendantLevel_word (F := F) (ω := ω) (x := x) [] (by simp)
    change x ∈ descendantLevel F ω x 0 at hx
    have above (j : ℤ) (hj : rs.sum ≤ j) : μ j (vacuumWord F ω rs) x = 0 := by
      have mem := vacuumWord_mode_mem_descendantLevel_at vir highest weight rs 0 j hx
      have low := descendantLevel_nonpositive (by omega) mem
      have neg : (0 : ℤ) + rs.sum - j - 1 ≠ 0 := by omega
      simpa [neg, show rs.sum - j - 1 ≠ 0 by omega] using low
    rw [List.sum_cons, vacuumWord, primary_zero_mode_step translate highest weight above
      (valid r (by simp)), ih (fun s hs => valid s (by simp [hs])),
      primaryEigenvalueAt, smul_smul]

private theorem primaryEigenvalueAt_three (rs : List ℤ) :
    primaryEigenvalueAt 3 rs = (primaryEigenvalue rs : ℂ) := by
  induction rs with
  | nil => simp [primaryEigenvalueAt, primaryEigenvalue]
  | cons r rs ih =>
    by_cases h : r % 2 = 0 <;>
      simp [primaryEigenvalueAt, primaryEigenvalue, ih, h]

/-- The integer specialization of the zero-mode scalar at weight three. -/
theorem vacuumWord_zero_mode_on_primary {ω x : V}
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (translate : F.translation = μ 0 ω)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (weight : μ 1 ω x = (3 : ℂ) • x)
    (rs : List ℤ) (valid : ∀ r ∈ rs, 1 < r) :
    μ (rs.sum - 1) (vacuumWord F ω rs) x = (primaryEigenvalue rs : ℂ) • x := by
  rw [vacuumWord_zero_mode_on_primary_at vir translate highest weight rs valid,
    primaryEigenvalueAt_three]

/-- The trace on grade three is the vacuum-line scalar plus the dimension
of the primary summand times the Borcherds-derived scalar. -/
theorem vacuumWord_trace_grade_three {G : Grading F} {ω : V}
    {P : Type*} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    (iP : P →ₗ[ℂ] V) (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ z : P × ℂ, (e z : V) = iP z.1 + z.2 • μ (-2) ω F.vacuum)
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (translate : F.translation = μ 0 ω)
    (highest : ∀ (p : P) (m : ℤ), 0 < m → μ (m + 1) ω (iP p) = 0)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    (rs : List ℤ) (valid : ∀ r ∈ rs, 1 < r)
    (hw : vacuumWord F ω rs ∈ G.grade rs.sum) :
    LinearMap.trace ℂ (G.grade 3) (G.modeBlock hw 3 3) =
      (e.symm (G.modeBlock hw 3 3 (e (0, 1)))).2 +
        (Module.finrank ℂ P : ℂ) * (primaryEigenvalue rs : ℂ) := by
  let a := (primaryEigenvalue rs : ℂ)
  let T := e.symm.conj (G.modeBlock hw 3 3)
  let v := T (0, 1)
  have primary (p : P) : T (p, 0) = (a • p, 0) := by
    apply e.injective
    dsimp only [T, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.symm_symm,
      LinearEquiv.coe_coe]
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change μ (rs.sum + 3 - 3 - 1) (vacuumWord F ω rs) (e (p, 0)) =
      (e (a • p, 0) : V)
    rw [add_sub_cancel_right, coords, coords]
    simp only [zero_smul, add_zero, map_smul]
    exact vacuumWord_zero_mode_on_primary vir translate (highest p) (weightThree p) rs valid
  have matrix : T = LinearMap.prodMap (a • LinearMap.id) (v.2 • LinearMap.id) +
      (LinearMap.snd ℂ P ℂ).smulRight (v.1, (0 : ℂ)) := by
    apply LinearMap.ext
    intro z
    have split : z = (z.1, (0 : ℂ)) + z.2 • ((0 : P), (1 : ℂ)) := by
      ext <;> simp
    conv_lhs => rw [split, map_add, map_smul, primary]
    change (a • z.1, (0 : ℂ)) + z.2 • v =
      (a • z.1, v.2 * z.2) + z.2 • (v.1, (0 : ℂ))
    ext <;> simp [mul_comm v.2]
  rw [← LinearMap.trace_conj' (G.modeBlock hw 3 3) e.symm, show e.symm.conj _ = T from rfl,
    matrix, map_add, LinearMap.trace_prodMap', LinearMap.trace_smulRight,
    map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_id, Module.finrank_self,
    Nat.cast_one, smul_eq_mul, smul_eq_mul, mul_one]
  change a * (Module.finrank ℂ P : ℂ) + v.2 + 0 =
    v.2 + (Module.finrank ℂ P : ℂ) * a
  ring

private theorem vacuum_descendant_mode (ω u : V) (n : ℤ) (hn : 1 ≤ n) :
    μ n (μ (-2) ω F.vacuum) u = -(n : ℂ) • μ (n - 1) ω u := by
  classical
  have binom (i : ℕ) : (-1 : ℂ)^i * integerBinomial (-2) i = (i : ℂ) + 1 := by
    rw [integerBinomial, Ring.choose_neg', Ring.multichoose_two]
    simp only [Units.smul_def, zsmul_eq_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
      Int.cast_add, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [borcherds_iterate_zero]
  have first (i : ℕ) : μ (n + i) F.vacuum u = 0 := by
    rw [vacuum_mode_apply]
    simp [show n + (i : ℤ) ≠ -1 by omega]
  simp_rw [binom, first, map_zero, zero_sub, vacuum_mode_apply]
  let k := (n - 1).toNat
  rw [finsum_eq_single _ k]
  · have hk : (k : ℤ) = n - 1 := by dsimp [k]; omega
    simp only [hk, show n + (-2) - (n - 1) = -1 by omega, ↓reduceIte,
      epsilon, show (-1 : ℂ) ^ (-2 : ℤ) = 1 by norm_num, one_smul, smul_neg]
    have scalar : (k : ℂ) + 1 = (n : ℂ) := by exact_mod_cast (show (k : ℤ) + 1 = n by omega)
    rw [scalar]
    simp [neg_smul]
  · intro i hi
    have term : n + (-2) - (i : ℤ) ≠ -1 := by
      intro h
      apply hi
      dsimp [k]
      omega
    simp [term]

/-- Skew symmetry reduces the zero mode on `L₋₃1` to two positive
Virasoro modes when grade one vanishes and grade zero is the vacuum line. -/
theorem zero_mode_on_vacuum_descendant {G : Grading F} {ω u : V} {w : ℤ}
    (homega : ω ∈ G.grade 2) (hu : u ∈ G.grade w) (hw : 4 ≤ w)
    (gradeOne : G.grade 1 = ⊥) (gradeZero : G.grade 0 = Submodule.span ℂ {F.vacuum}) :
    μ (w - 1) u (μ (-2) ω F.vacuum) =
      epsilon w • (-(w - 1 : ℤ) : ℂ) • μ (w - 2) ω u +
        epsilon w • (w : ℂ) • F.translation (μ (w - 1) ω u) := by
  classical
  have h := ((SkewSymmetry.skew_symmetry F u (μ (-2) ω F.vacuum)).1 (w - 1)).2
  change μ (w - 1) u (μ (-2) ω F.vacuum) =
    ∑ᶠ i : ℕ, (((-1 : ℂ) ^ (w - 1 + i + 1)) / (i.factorial : ℂ)) •
      (F.translation ^ i) (μ (w - 1 + i) (μ (-2) ω F.vacuum) u) at h
  have coefficient (i : ℕ) :
      μ (w - 1 + i) (μ (-2) ω F.vacuum) u =
        -((w - 1 + (i : ℤ) : ℤ) : ℂ) • μ (w - 2 + i) ω u := by
    rw [vacuum_descendant_mode _ _ _ (by omega),
      show w - 1 + (i : ℤ) - 1 = w - 2 + i by omega]
  simp_rw [coefficient] at h
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)] at h
  · rw [h]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.factorial_zero, Nat.factorial_one, div_one, add_zero, pow_zero,
      pow_one, Module.End.one_apply, map_smul, epsilon, sub_add_cancel]
    rw [show w - 2 + 1 = w - 1 by omega,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
    simp [smul_smul]
  · intro i hi
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun h₂ => hi ?_)
    dsimp only
    have hgrade := G.mode_mem homega hu (w - 2 + i)
    rw [show (2 : ℤ) + w - (w - 2 + (i : ℤ)) - 1 = 3 - i by omega] at hgrade
    rcases lt_trichotomy i 3 with hlo | rfl | hhi
    · have heq : i = 2 := by omega
      subst i
      change μ (w - 2 + 2) ω u ∈ G.grade 1 at hgrade
      rw [gradeOne, Submodule.mem_bot] at hgrade
      norm_num only [Nat.cast_ofNat]
      rw [hgrade, smul_zero, map_zero, smul_zero]
    · change μ (w - 2 + 3) ω u ∈ G.grade 0 at hgrade
      rw [gradeZero, Submodule.mem_span_singleton] at hgrade
      norm_num only [Nat.cast_ofNat]
      obtain ⟨c, hc⟩ := hgrade
      have ht : (F.translation ^ (3 : ℕ)) F.vacuum = 0 := by
        rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Module.End.mul_apply,
          F.translation_vacuum, map_zero]
      rw [← hc, map_smul, map_smul, ht, smul_zero, smul_zero, smul_zero]
    · rw [G.negative _ (by omega), Submodule.mem_bot] at hgrade
      rw [hgrade, smul_zero, map_zero, smul_zero]

private theorem vacuum_descendant_ward_readout {G : Grading F} {ω u : V} {w : ℤ}
    (homega : ω ∈ G.grade 2) (hu : u ∈ G.grade w) (hw : 4 ≤ w)
    (gradeOne : G.grade 1 = ⊥) (gradeZero : G.grade 0 = Submodule.span ℂ {F.vacuum})
    (translate : F.translation = μ 0 ω)
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (γ : V →ₗ[ℂ] ℂ) :
    γ (μ 4 ω (μ (w - 1) u (μ (-2) ω F.vacuum))) / 96 =
      epsilon w * (-(w - 1 : ℤ) : ℂ) * γ (μ 4 ω (μ (w - 2) ω u)) / 96 +
        epsilon w * (w : ℂ) * γ (μ 3 ω (μ (w - 1) ω u)) / 24 := by
  let y := μ (w - 1) ω u
  have hy : y ∈ G.grade 2 := by
    simpa only [show (2 : ℤ) + w - (w - 1) - 1 = 2 by omega] using
      G.mode_mem homega hu (w - 1)
  have down := G.mode_mem homega hy 4
  have hz : μ 4 ω y = 0 := by
    rwa [show (2 : ℤ) + 2 - 4 - 1 = -1 by decide, G.negative _ (by decide),
      Submodule.mem_bot] at down
  have move : μ 4 ω (F.translation y) = (4 : ℂ) • μ 3 ω y := by
    rw [translate]
    have step := vir 3 (-1) y
    norm_num [central] at step
    simpa [hz] using step
  rw [zero_mode_on_vacuum_descendant homega hu hw gradeOne gradeZero]
  simp only [y] at move
  simp only [map_add, map_smul, move, smul_eq_mul]
  ring

/-- The vacuum diagonal entry of a weight-`w` zero mode on grade three is
the two-row Ward readout given by skew symmetry. -/
theorem zero_mode_vacuum_coordinate {G : Grading F} {ω u : V} {w : ℤ}
    {P : Type*} [AddCommGroup P] [Module ℂ P]
    (iP : P →ₗ[ℂ] V) (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ z : P × ℂ, (e z : V) = iP z.1 + z.2 • μ (-2) ω F.vacuum)
    (highest : ∀ p : P, μ 4 ω (iP p) = 0)
    (homega : ω ∈ G.grade 2) (hu : u ∈ G.grade w) (hw : 4 ≤ w)
    (gradeOne : G.grade 1 = ⊥) (gradeZero : G.grade 0 = Submodule.span ℂ {F.vacuum})
    (translate : F.translation = μ 0 ω)
    (vir : ∀ (m n : ℤ) (y : V),
      μ (m + 1) ω (μ (n + 1) ω y) =
        μ (n + 1) ω (μ (m + 1) ω y) +
          ((m - n : ℤ) : ℂ) • μ (m + n + 1) ω y + (central m n : ℂ) • y)
    (γ : V →ₗ[ℂ] ℂ) (norm : γ F.vacuum = 1) :
    (e.symm (G.modeBlock hu 3 3 (e (0, 1)))).2 =
      epsilon w * (-(w - 1 : ℤ) : ℂ) * γ (μ 4 ω (μ (w - 2) ω u)) / 96 +
        epsilon w * (w : ℂ) * γ (μ 3 ω (μ (w - 1) ω u)) / 24 := by
  let v := G.modeBlock hu 3 3 (e (0, 1))
  have v_apply : (v : V) = μ (w - 1) u (μ (-2) ω F.vacuum) := by
    change μ (w + 3 - 3 - 1) u (e (0, 1)) = _
    rw [add_sub_cancel_right, coords]
    simp
  have read (z : P × ℂ) : γ (μ 4 ω (e z)) / 96 = z.2 := by
    rw [coords, map_add, highest, zero_add, map_smul,
      C48PrimaryGradeThree.mode_three_descendant vir, map_smul, map_smul, norm]
    simp only [smul_eq_mul, mul_one]
    ring
  have equality := read (e.symm v)
  rw [LinearEquiv.apply_symm_apply, v_apply] at equality
  exact equality.symm.trans
    (vacuum_descendant_ward_readout homega hu hw gradeOne gradeZero translate vir γ)

end ZeroModes

#print axioms descendantLevel_eq_span_ordered
#print axioms descendantLevel_eq_span_word_family
#print axioms finiteDimensional_descendantLevel
#print axioms virasoro_mode_mem_descendantLevel
#print axioms borcherds_iterate_zero
#print axioms vacuumWord_mode_mem_descendantLevel
#print axioms vacuumWord_zero_mode_on_primary_at
#print axioms vacuumWord_zero_mode_on_primary
#print axioms vacuumWord_trace_grade_three
#print axioms zero_mode_on_vacuum_descendant
#print axioms zero_mode_vacuum_coordinate

run_cmd do
  for name in [``descendant_vacuum_eq_word, ``descendantLevel_eq_span_ordered,
      ``descendantLevel_eq_span_word_family, ``finiteDimensional_descendantLevel,
      ``virasoro_mode_mem_descendantLevel, ``borcherds_iterate_zero,
      ``vacuumWord_mode_mem_descendantLevel, ``vacuumWord_zero_mode_on_primary_at,
      ``vacuumWord_zero_mode_on_primary,
      ``vacuumWord_trace_grade_three, ``zero_mode_on_vacuum_descendant,
      ``zero_mode_vacuum_coordinate] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun axiomName => [``propext, ``Classical.choice, ``Quot.sound].contains axiomName) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end D5.S3.VertexAlgebra.StateField.C48VacuumWard
