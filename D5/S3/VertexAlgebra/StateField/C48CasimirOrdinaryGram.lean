/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Ordinary Casimir crossing and the all-weight lower-product Gram identity at central charge 48. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirVacuumProjection

/-! The Casimir vacuum pairings through weight eight give the ordinary Gram
identity and detect primaries by lower products. The crossing and Gram proofs
are due to lexa-ms, C48CasimirTrace.lean at
`9799aa3c151cac0b3bf51e28dd852ad643a09bce`. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirOrdinaryGram

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open GradeThreeTraceReduction.Grading (finsum_range)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations mode_two_conformal primary)
open C48CasimirTrace (casimir casimir_mem_grade primary_highest primary_mem_grade_three)
open C48CasimirVacuumProjection (primary_commutator translation_mode_of_conformal
  virasoro_casimir vacuumWord_pair_casimir lowerVacuumWords lowerVacuumWord lower_word_valid
  lower_word_weight descendantLevel_lower_eq_word_span vacuumWord_pair_word
  vacuumLevel_nondegenerate_below_twelve vacuum_mode_mem_descendantLevel)
open C48VacuumWard (descendantLevel wardFactor vacuumGram vacuumWord
  vacuum_mode_apply)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
  (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V)
  (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)

/-- Here `h - 1` is the mode on the seed, so `h` includes any shift
between the weights of the two highest-weight vectors. -/
private theorem descendant_zero_mode_pair {u x y : V} {p : ℂ} (h k : ℤ) (hk : 0 < k)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (j : ℤ) (v w : V), form (μ (1 - j) ω v) w = form v (μ (j + 1) ω w))
    (weightX : μ 1 ω x = p • x)
    (highestX : ∀ j > (0 : ℤ), μ (j + 1) ω x = 0)
    (highestY : ∀ j > (0 : ℤ), μ (j + 1) ω y = 0) :
    form (μ (h + k - 1) (μ (1 - k) ω u) x) y =
      (-epsilon (1 - k) * ((h : ℂ) + p * ((k : ℂ) - 1))) *
        form (μ (h - 1) u x) y := by
  let t (i : ℕ) := ((-1 : ℂ) ^ i * integerBinomial (1 - k) i) •
    (μ (1 - k - i) ω (μ (h + k - 1 + i) u x) -
      epsilon (1 - k) • μ (h - i) u (μ i ω x))
  have finite : Function.HasFiniteSupport t := by
    have raw := F.borcherds ω u x 0 (h + k - 1) (1 - k)
    have fin := raw.2.1.sub raw.2.2.1
    change Function.HasFiniteSupport (fun i : ℕ =>
      ((-1 : ℂ)^i * integerBinomial (1 - k) i) •
        μ (0 + (1 - k) - i) ω (μ (h + k - 1 + i) u x) -
      ((-1 : ℂ)^i * integerBinomial (1 - k) i) •
        (epsilon (1 - k) • μ (h + k - 1 + (1 - k) - i) u (μ (0 + i) ω x))) at fin
    simpa only [← smul_sub, zero_add, show h + k - 1 + (1 - k) = h by omega, t] using fin
  have step := C48VacuumWard.borcherds_iterate_zero (F := F) ω u x (h + k - 1) (1 - k)
  change μ (h + k - 1) (μ (1 - k) ω u) x = _ at step
  rw [show h + k - 1 + (1 - k) = h by omega] at step
  change μ (h + k - 1) (μ (1 - k) ω u) x = ∑ᶠ i, t i at step
  have pair (i : ℕ) : form (t i) y =
      ((-1 : ℂ)^i * integerBinomial (1 - k) i) *
        (-epsilon (1 - k) * form (μ (h - i) u (μ i ω x)) y) := by
    have killed : form (μ (1 - k - i) ω (μ (h + k - 1 + i) u x)) y = 0 := by
      rw [show (1 - k - (i : ℤ)) = 1 - (k + i) by omega, virAdj,
        highestY (k + i) (by omega), map_zero]
    simp [t, killed, smul_eq_mul, mul_neg]
  have move : form (μ h u (μ 0 ω x)) y = (h : ℂ) * form (μ (h - 1) u x) y := by
    have cov := congrArg (fun A : Module.End ℂ V => A x) (F.covariance u h)
    change F.translation (μ h u x) - μ h u (F.translation x) =
      -(h : ℂ) • μ (h - 1) u x at cov
    rw [translate] at cov
    have hp := congrArg (fun v : V => form v y) cov
    rw [form.map_sub₂, show (0 : ℤ) = 1 - 1 by decide, virAdj 1,
      highestY 1 (by decide), map_zero, zero_sub, form.map_smul₂, smul_eq_mul] at hp
    norm_num only [Int.reduceSub] at hp
    linear_combination -hp
  have readWeight : form (μ (h - 1) u (μ 1 ω x)) y =
      p * form (μ (h - 1) u x) y := by
    rw [weightX, map_smul, form.map_smul₂, smul_eq_mul]
  rw [step]
  change (form.flip y) (∑ᶠ i, t i) = _
  rw [map_finsum _ finite]
  change (∑ᶠ i, form (t i) y) = _
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pair,
      Nat.cast_zero, Nat.cast_one, sub_zero, pow_zero, pow_one, integerBinomial,
      Ring.choose_zero_right, Ring.choose_one_right, Int.cast_one, mul_one, one_mul,
      move, readWeight]
    push_cast
    ring
  · intro i hi
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun hs => hi ?_)
    change form (t i) y = 0
    rw [pair, show (i : ℤ) = ((i : ℤ) - 1) + 1 by omega,
      highestX ((i : ℤ) - 1) (by omega), map_zero, form.map_zero₂, mul_zero, mul_zero]

private def crossingVacuumWords (j : Fin 9) : List (ℚ × List ℤ) :=
  match j.val with
  | 0 => [(-42987519, [])]
  | 1 => []
  | 2 => [(-42987519 / 8, [2])]
  | 3 => [(-42987519 / 16, [3])]
  | 4 => [(-22642281 / 16, [4]), (-328149, [2, 2])]
  | 5 => [(-7547427 / 8, [5]), (-328149, [3, 2])]
  | 6 => [(-615771, [6]), (-346617 / 2, [4, 2]), (-2625363 / 32, [3, 3]),
      (-52383 / 4, [2, 2, 2])]
  | 7 => [(-1847313 / 4, [7]), (-924255 / 8, [5, 2]), (-1386639 / 16, [4, 3]),
      (-157149 / 8, [3, 2, 2])]
  | _ => [(-1381327 / 4, [8]), (-453509 / 6, [6, 2]), (-5546231 / 96, [5, 3]),
      (-183057 / 8, [4, 4]), (-249551 / 24, [4, 2, 2]), (-29468 / 3, [3, 3, 2]),
      (-27737 / 72, [2, 2, 2, 2])]

private def lowCrossingIndex (j : Fin 9) : Fin 12 := j.castLE (by decide)

private theorem crossing_vacuum_rows (j : Fin 9) (q : Fin (lowerVacuumWords
    (lowCrossingIndex j)).length) :
    ((crossingVacuumWords j).map (fun term =>
      term.1 * (vacuumGram (lowerVacuumWord (lowCrossingIndex j) q) term.2 : ℚ))).sum =
        -42987519 * (wardFactor 3 (5 - (j.val : ℤ))
          (lowerVacuumWord (lowCrossingIndex j) q) : ℚ) := by
  revert j q
  decide +kernel

private theorem crossing_vacuum_word_spec (j : Fin 9) (term : ℚ × List ℤ)
    (hm : term ∈ crossingVacuumWords j) :
    term.2.sum = (j.val : ℤ) ∧ ∀ r ∈ term.2, 1 < r := by
  have checked : ∀ j : Fin 9, ((crossingVacuumWords j).map Prod.snd).all
      (fun rs => decide (rs.sum = (j.val : ℤ)) && rs.all (fun r => decide (1 < r))) =
        true := by decide +kernel
  have h := List.all_eq_true.mp (checked j) _ (List.mem_map_of_mem hm)
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,
    fun r hr => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 r hr)⟩

private def crossingVacuumProjection (F : StateFieldVertexAlgebra V) (ω : V) (j : Fin 9) : V :=
  ((crossingVacuumWords j).map (fun term => (term.1 : ℂ) • vacuumWord F ω term.2)).sum

variable (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
  (dim : Fintype.card ι = 42987519)
  (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ a : P, modesOfStateField F.stateField 1 ω (iP a) = (3 : ℂ) • iP a)
  (pairing : ∀ a d : P, form (iP a) (iP d) = s a d)
  (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
    form x (modesOfStateField F.stateField (r + 1) ω y))
  (adjP : ∀ (a : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP a) x) y =
      -form x (modesOfStateField F.stateField (4 - j) (iP a) y))

include vir grades gradeOne primaryRange translate weightThree in
private theorem crossing_casimirs_vacuum
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8)
    (j : Fin 9) : casimir F j.val iP b hs ∈ descendantLevel F ω F.vacuum j.val := by
  have down (n : ℤ) (hn : 2 ≤ n)
      (mem : casimir F n iP b hs ∈ descendantLevel F ω F.vacuum n) :
      casimir F (n - 1) iP b hs ∈ descendantLevel F ω F.vacuum (n - 1) := by
    have step := vacuum_mode_mem_descendantLevel vir 1 n mem
    rw [virasoro_casimir vir grades gradeOne iP primaryRange b hs translate weightThree
      n 1 (by decide), show n + 2 * 1 - 3 = n - 1 by omega] at step
    have nonzero : ((n - 1 : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (show n - 1 ≠ 0 by omega)
    simpa only [smul_smul, inv_mul_cancel₀ nonzero, one_smul] using Submodule.smul_mem
      (descendantLevel F ω F.vacuum (n - 1)) ((n - 1 : ℤ) : ℂ)⁻¹ step
  have vac0 := casimir_mem_grade iP primaryRange b hs 0
  rw [grades.vacuum_span] at vac0
  have vac0' : casimir F 0 iP b hs ∈ descendantLevel F ω F.vacuum 0 :=
    (Submodule.span_le.mpr (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact Submodule.subset_span ⟨[], by simp, rfl, rfl⟩)) vac0
  have lower (d : ℕ) (hd : d ≤ 7) :
      casimir F (8 - (d : ℤ)) iP b hs ∈ descendantLevel F ω F.vacuum (8 - (d : ℤ)) := by
    induction d with
    | zero => simpa only [Nat.cast_zero, sub_zero] using eight
    | succ d ih =>
      have step := down (8 - (d : ℤ)) (by omega) (ih (by omega))
      rwa [show 8 - (d : ℤ) - 1 = 8 - (d.succ : ℤ) by omega] at step
  by_cases j0 : j.val = 0
  · simpa only [j0, Nat.cast_zero] using vac0'
  · have bound := j.isLt
    have step := lower (8 - j.val) (by omega)
    rwa [show 8 - ((8 - j.val : ℕ) : ℤ) = (j.val : ℤ) by omega] at step

set_option maxHeartbeats 800000 in
-- Comparing a dependent row of the vacuum Gram certificate requires extra elaboration.
include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
private theorem crossing_casimir_projection (j : Fin 9)
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8) :
    casimir F j.val iP b hs = crossingVacuumProjection F ω j := by
  let W := descendantLevel F ω F.vacuum j.val
  let d := casimir F j.val iP b hs - crossingVacuumProjection F ω j
  have pv : crossingVacuumProjection F ω j ∈ W := by
    apply list_sum_mem
    intro x hx
    obtain ⟨term, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨sum, valid⟩ := crossing_vacuum_word_spec j term hm
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨term.2, fun r hr => lt_trans (by decide) (valid r hr), sum,
        C48VacuumWard.descendant_vacuum_eq_word ω term.2⟩)
  have hd : d ∈ W := Submodule.sub_mem _
    (crossing_casimirs_vacuum vir grades gradeOne iP primaryRange b hs translate weightThree
      eight j) pv
  let r := lowCrossingIndex j
  have orth : W ≤ LinearMap.ker (form.flip d) := by
    change descendantLevel F ω F.vacuum (r.val : ℤ) ≤ _
    rw [descendantLevel_lower_eq_word_span vir r]
    apply Submodule.span_le.mpr
    rintro v ⟨q, rfl⟩
    apply LinearMap.mem_ker.mpr
    change form (vacuumWord F ω (lowerVacuumWord r q)) d = 0
    have valid : ∀ t ∈ lowerVacuumWord r q, 0 < t :=
      fun t ht => lt_trans (by decide) (lower_word_valid r q t ht)
    have actual := vacuumWord_pair_casimir vir grades gradeOne iP primaryRange b hs translate
      weightThree pairing virAdj adjP (lowerVacuumWord r q) valid
    rw [lower_word_weight r q, dim] at actual
    change form (vacuumWord F ω (lowerVacuumWord r q)) (casimir F j.val iP b hs) =
      -(42987519 : ℂ) * (wardFactor 3 (5 - (j.val : ℤ)) (lowerVacuumWord r q) : ℂ)
        at actual
    change form (vacuumWord F ω (lowerVacuumWord r q))
      (casimir F j.val iP b hs - crossingVacuumProjection F ω j) = 0
    rw [map_sub, actual, sub_eq_zero]
    unfold crossingVacuumProjection
    rw [map_list_sum, List.map_map]
    have read (term : ℚ × List ℤ) (hm : term ∈ crossingVacuumWords j) :
        form (vacuumWord F ω (lowerVacuumWord r q)) ((term.1 : ℂ) • vacuumWord F ω term.2) =
          ((term.1 * (vacuumGram (lowerVacuumWord r q) term.2 : ℚ) : ℚ) : ℂ) := by
      rw [map_smul, smul_eq_mul, vacuumWord_pair_word vir grades virAdj _ _
        (crossing_vacuum_word_spec j term hm).2, Rat.cast_mul, Rat.cast_intCast]
    have cert := congrArg (fun t : ℚ => (t : ℂ)) (crossing_vacuum_rows j q)
    symm
    calc
      _ = ((crossingVacuumWords j).map (fun term =>
          ((term.1 * (vacuumGram (lowerVacuumWord r q) term.2 : ℚ) : ℚ) : ℂ))).sum :=
        congrArg List.sum (List.map_congr_left read)
      _ = _ := by
        simp only [Rat.cast_list_sum, List.map_map, Rat.cast_neg, Rat.cast_ofNat,
          Rat.cast_mul, Rat.cast_intCast] at cert
        exact cert
  have ndeg := vacuumLevel_nondegenerate_below_twelve vir grades virAdj (j.val : ℤ)
    (by omega) (by have := j.isLt; omega)
  have zero : (⟨d, hd⟩ : W) = 0 := ndeg.2 _ (fun y => LinearMap.mem_ker.mp (orth y.property))
  exact sub_eq_zero.mp (congrArg Subtype.val zero)

private def crossingWordScalar (p : ℂ) : List ℤ → ℂ
  | [] => 1
  | r :: rs => (if r % 2 = 0 then 1 else -1) *
      ((rs.sum : ℂ) + p * ((r : ℂ) - 1)) * crossingWordScalar p rs

include translate virAdj in
private theorem crossing_vacuum_word_pair (p : ℂ) {x y : V}
    (weight : μ 1 ω x = p • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0)
    (rs : List ℤ) (valid : ∀ r ∈ rs, 1 < r) :
    form (μ (rs.sum - 1) (vacuumWord F ω rs) x) y =
      crossingWordScalar p rs * form x y := by
  induction rs with
  | nil =>
    simp only [List.sum_nil, zero_sub, vacuumWord, crossingWordScalar, one_mul]
    simp [vacuum_mode_apply]
  | cons r rs ih =>
    have sign : -epsilon (1 - r) = (if r % 2 = 0 then 1 else -1 : ℂ) := by
      rw [epsilon, neg_one_zpow_eq_ite]
      by_cases even : r % 2 = 0
      · have odd : ¬ Even (1 - r) := by rw [Int.even_iff]; omega
        simp [even, odd]
      · have even' : Even (1 - r) := by rw [Int.even_iff]; omega
        simp [even, even']
    have rpos : 0 < r := lt_trans (by decide) (valid r (by simp))
    rw [List.sum_cons, vacuumWord,
      show r + rs.sum - 1 = rs.sum + r - 1 by omega,
      descendant_zero_mode_pair rs.sum r rpos translate virAdj weight hx hy,
      sign, ih (fun t ht => valid t (by simp [ht])), crossingWordScalar]
    ring

/-- Scalar by which the ordinary weight-`j` vacuum Casimir pairs on
primaries of external weight `p`, for `0 ≤ j ≤ 8`. -/
def crossingVacuumScalar (p : ℂ) (j : Fin 9) : ℂ :=
  ![-42987519, 0, -42987519 * p / 8, 42987519 * p / 8,
    -328149 * p * (16 * p + 239) / 16,
    328149 * p * (4 * p + 27) / 2,
    -57 * p * (3676 * p ^ 2 + 260118 * p + 1129121) / 16,
    171 * p * (1838 * p ^ 2 + 53299 * p + 172125) / 8,
    -p * (55474 * p ^ 3 + 10815462 * p ^ 2 + 187847498 * p + 488105067) / 144] j

private theorem crossing_vacuum_scalar (p : ℂ) (j : Fin 9) :
    ((crossingVacuumWords j).map (fun (a, rs) =>
      (a : ℂ) * crossingWordScalar p rs)).sum = crossingVacuumScalar p j := by
  fin_cases j <;>
    norm_num [crossingVacuumWords, crossingVacuumScalar, crossingWordScalar] <;> ring

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The weight-eight vacuum membership determines all nine ordinary Casimir
matrix elements on highest-weight vectors through its lower Ward descendants. -/
theorem crossing_vacuum_casimir_pair (j : Fin 9)
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8)
    (p : ℂ) {x y : V} (weight : μ 1 ω x = p • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0) :
    form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
      crossingVacuumScalar p j * form x y := by
  rw [crossing_casimir_projection vir grades gradeOne iP primaryRange b hs dim translate
    weightThree pairing virAdj adjP j eight, ← crossing_vacuum_scalar, crossingVacuumProjection]
  let eval := (form.flip y).comp ((μ ((j.val : ℤ) - 1)).flip x)
  change eval _ = _
  rw [map_list_sum, List.map_map, ← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term hm
  obtain ⟨sum, valid⟩ := crossing_vacuum_word_spec j term hm
  change form (μ ((j.val : ℤ) - 1) ((term.1 : ℂ) • vacuumWord F ω term.2) x) y = _
  rw [map_smul, LinearMap.smul_apply, form.map_smul₂, ← sum,
    crossing_vacuum_word_pair translate virAdj p weight hx hy _ valid]
  exact (mul_assoc _ _ _).symm

/-- The fourth symmetric crossing coefficient divided by the external pairing. -/
def fourthCrossingScalar (p : ℂ) : ℂ :=
  -p * (27737 * p ^ 3 - 249633 * p ^ 2 + 749611 * p - 750810) / 72

private theorem crossing_vacuum_fourth (p : ℂ) :
    crossingVacuumScalar p 4 + 4 * crossingVacuumScalar p 5 +
      6 * crossingVacuumScalar p 6 + 4 * crossingVacuumScalar p 7 + crossingVacuumScalar p 8 =
      fourthCrossingScalar p := by
  norm_num [crossingVacuumScalar, fourthCrossingScalar]
  ring

/-- The vacuum fourth coordinate is nonzero at every integral external weight
at least four. -/
theorem fourthCrossingScalar_ne_zero (p : ℕ) (hp : 4 ≤ p) :
    fourthCrossingScalar (p : ℂ) ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  have positive : 0 < (27737 * n ^ 3 + 83211 * n ^ 2 + 83923 * n + 28674 : ℕ) := by positivity
  have nonzero : (27737 * (n : ℂ) ^ 3 + 83211 * (n : ℂ) ^ 2 +
      83923 * (n : ℂ) + 28674) ≠ 0 := by
    exact_mod_cast positive.ne'
  rw [show fourthCrossingScalar ((4 + n : ℕ) : ℂ) =
      -((4 + n : ℕ) : ℂ) *
        (27737 * (n : ℂ) ^ 3 + 83211 * (n : ℂ) ^ 2 + 83923 * (n : ℂ) + 28674) / 72 by
    unfold fourthCrossingScalar
    push_cast
    ring]
  have pnonzero : ((4 + n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 4 + n ≠ 0 by omega)
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr pnonzero) nonzero) (by norm_num)

private theorem signed_choose_neg_three (j : ℕ) :
    (-1 : ℂ) ^ j * integerBinomial (-3) j = ((j + 2).choose 2 : ℂ) := by
  rw [integerBinomial, show (-3 : ℤ) = -(3 : ℕ) by decide, Ring.choose_neg]
  norm_num only [Nat.cast_ofNat, Units.smul_def, zsmul_eq_mul, Int.cast_mul,
    Int.cast_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← mul_assoc, ← mul_pow]
  norm_num only [neg_mul_neg, one_mul, one_pow]
  rw [show (3 : ℤ) + (j : ℤ) - 1 = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
    Ring.choose_natCast, Int.cast_natCast, Nat.choose_symm_add (a := j) (b := 2)]

private theorem choose_successive_sum_sq (j : ℕ) :
    ((j + 2).choose 2 : ℂ) + ((j + 1).choose 2 : ℂ) = ((j : ℂ) + 1) ^ 2 := by
  have twice (n : ℕ) : 2 * ((n + 1).choose 2 : ℂ) = ((n : ℂ) + 1) * (n : ℂ) := by
    have h := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right] at h
    exact_mod_cast (show 2 * (n + 1).choose 2 = (n + 1) * n from
      (Nat.mul_comm _ _).trans h.symm)
  have next := twice (j + 1)
  push_cast at next
  linear_combination (next + twice j) / 2


private def orderedProduct (u v x : V) (k : ℤ) : V :=
  μ (k - 1) u (μ (5 - k) v x)

private theorem sum_dual_swap (L : P →ₗ[ℂ] P →ₗ[ℂ] ℂ)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (symm : s.IsSymm) :
    (∑ i, L (s.dualBasis hs b i) (b i)) = ∑ i, L (b i) (s.dualBasis hs b i) := by
  let d := s.dualBasis hs b
  change (∑ i, L (d i) (b i)) = ∑ i, L (b i) (d i)
  have coeff (i j : ι) : b.repr (d i) j = b.repr (d j) i := by
    have repr (i j : ι) : b.repr (d i) j = s (d i) (d j) := by
      have h := BilinForm.dualBasis_repr_apply hs d (d i) j
      rw [show s.dualBasis hs d = b from BilinForm.dualBasis_dualBasis hs symm b] at h
      exact h
    rw [repr, repr, symm.eq (d i)]
  have left (i : ι) : L (d i) (b i) = ∑ j, b.repr (d i) j • L (b j) (b i) := by
    conv_lhs => rw [← b.sum_repr (d i)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have right (i : ι) : L (b i) (d i) = ∑ j, b.repr (d i) j • L (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr (d i)]
    simp only [map_sum, map_smul]
  simp_rw [left, right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [coeff j i]

include vir grades gradeOne primaryRange translate weightThree in
private theorem primary_product_below_three (p : ℕ) (hp : 4 ≤ p)
    {x : V} (xGrade : x ∈ G.grade p)
    (highest : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (a : P) (j : ℤ) (hj : j < 3) : μ ((p : ℤ) + 2 - j) (iP a) x = 0 := by
  let v (k : ℤ) := μ ((p : ℤ) + 2 - k) (iP a) x
  have grade (k : ℤ) : v k ∈ G.grade k := by
    simpa only [v, show 3 + (p : ℤ) - ((p : ℤ) + 2 - k) - 1 = k by omega] using
      G.mode_mem (primary_mem_grade_three iP primaryRange a) xGrade ((p : ℤ) + 2 - k)
  have ward (k m : ℤ) (hm : 0 < m) :
      μ (m + 1) ω (v k) = ((2 * m + k - (p : ℤ) : ℤ) : ℂ) • v (k - m) := by
    have step := primary_commutator
      (translation_mode_of_conformal translate)
      (show μ 0 ω (iP a) = F.translation (iP a) by rw [translate]) (h := 3)
      (weightThree a) (primary_highest vir grades gradeOne iP primaryRange a)
      m ((p : ℤ) + 2 - k) x
    rw [highest m hm, map_zero, sub_zero,
      show (m + 1) * (3 - 1) - ((p : ℤ) + 2 - k) = 2 * m + k - (p : ℤ) by omega,
      show m + ((p : ℤ) + 2 - k) = (p : ℤ) + 2 - (k - m) by omega] at step
    exact step
  have one : v 1 = 0 := by simpa [gradeOne] using grade 1
  have zero : v 0 = 0 := by
    have h := ward 1 1 (by decide)
    simp only [one, map_zero, show (1 - 1 : ℤ) = 0 by decide] at h
    apply (smul_eq_zero.mp h.symm).resolve_left
    exact_mod_cast (show 2 * (1 : ℤ) + 1 - (p : ℤ) ≠ 0 by omega)
  have two : v 2 = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (grades.conformal_span ▸ grade 2)
    have kill := ward 2 2 (by decide)
    rw [show (2 - 2 : ℤ) = 0 by decide, zero, smul_zero, ← hc, map_smul] at kill
    have paired := congrArg (fun u => form u F.vacuum) kill
    change form (c • μ 3 ω ω) F.vacuum = form 0 F.vacuum at paired
    rw [mode_two_conformal vir, form.map_smul₂, form.map_smul₂, smul_eq_mul, smul_eq_mul,
      grades.vacuum_norm, mul_one, form.map_zero₂] at paired
    rw [(mul_eq_zero.mp paired).resolve_right (by norm_num)] at hc
    simpa using hc.symm
  change v j = 0
  by_cases neg : j < 0
  · simpa [G.negative j neg] using grade j
  · interval_cases j <;> assumption

private def ordinaryProductPair (x y : V) (t : ℤ) : P →ₗ[ℂ] P →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun a d => form (orderedProduct (F := F) (iP a) (iP d) x t) y)
    (by intros; simp [orderedProduct]) (by intros; simp [orderedProduct])
    (by intros; simp [orderedProduct]) (by intros; simp [orderedProduct])

-- The ordinary Borcherds relation at (4, 3, -3) reads the fourth crossing coefficient.
include vir grades gradeOne primaryRange translate weightThree in
private theorem ordinary_product_moment (p : ℕ) (hp : 4 ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (highest : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (symm : s.IsSymm) :
    (∑ j ∈ Finset.range 5, (Nat.choose 4 j : ℂ) *
      form (μ (7 - (j : ℤ)) (casimir F (8 - (j : ℤ)) iP b hs) x) y) =
    ∑ j ∈ Finset.range (p - 3), ((j : ℂ) + 1) ^ 2 *
      ∑ a, ordinaryProductPair (F := F) (form := form) iP x y (2 - (j : ℤ))
        (b a) (s.dualBasis hs b a) := by
  let L := ordinaryProductPair (F := F) (form := form) iP x y
  let A (j : ℕ) : ℂ := ((j + 2).choose 2 : ℂ)
  let B (j : ℕ) : ℂ := ((j + 1).choose 2 : ℂ)
  let N := p - 3
  have below (a : P) (j : ℤ) (hj : (p : ℤ) - 1 - j < 3) :
      μ (3 + j) (iP a) x = 0 := by
    simpa only [show (p : ℤ) + 2 - ((p : ℤ) - 1 - j) = 3 + j by omega] using
      primary_product_below_three vir grades gradeOne iP primaryRange translate weightThree
        p hp xGrade highest a ((p : ℤ) - 1 - j) hj
  have low (j : ℕ) (hj : N ≤ j) (a d : P) :
      L (2 - (j : ℤ)) a d = 0 := by
    have h := below d j (by dsimp only [N] at hj; omega)
    simp [L, ordinaryProductPair, orderedProduct, show 5 - (2 - (j : ℤ)) = 3 + j by omega, h]
  have shifted (j : ℕ) : (1 - (j : ℤ)) = 2 - ((j + 1 : ℕ) : ℤ) := by push_cast; omega
  have raw (a d : P) :
      (∑ j ∈ Finset.range 5, (Nat.choose 4 j : ℂ) *
        form (μ (7 - (j : ℤ)) (μ (-3 + (j : ℤ)) (iP a) (iP d)) x) y) =
      ∑ j ∈ Finset.range N, A j * (L (2 - (j : ℤ)) a d + L (1 - (j : ℤ)) d a) := by
    have h := (F.borcherds (iP a) (iP d) x 4 3 (-3)).2.2.2
    change (∑ᶠ j : ℕ, integerBinomial 4 j •
        μ (7 - (j : ℤ)) (μ (-3 + (j : ℤ)) (iP a) (iP d)) x) =
      ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial (-3) j) •
        (μ (1 - (j : ℤ)) (iP a) (μ (3 + (j : ℤ)) (iP d) x) -
          epsilon (-3) • μ (0 - (j : ℤ)) (iP d) (μ (4 + (j : ℤ)) (iP a) x)) at h
    have chooseFour (j : ℕ) : integerBinomial 4 j = (Nat.choose 4 j : ℂ) := by
      change ((Ring.choose ((4 : ℕ) : ℤ) j : ℤ) : ℂ) = _
      rw [Ring.choose_natCast, Int.cast_natCast]
    have chooseThree (j : ℕ) : (-1 : ℂ) ^ j * integerBinomial (-3) j = A j :=
      signed_choose_neg_three j
    have sign : epsilon (-3) = (-1 : ℂ) := by norm_num [epsilon]
    simp only [chooseFour, chooseThree, sign, neg_one_smul, sub_neg_eq_add] at h
    let f (j : ℕ) : V := (Nat.choose 4 j : ℂ) •
      μ (7 - (j : ℤ)) (μ (-3 + (j : ℤ)) (iP a) (iP d)) x
    let g (j : ℕ) : V := A j •
      (μ (1 - (j : ℤ)) (iP a) (μ (3 + (j : ℤ)) (iP d) x) +
        μ (0 - (j : ℤ)) (iP d) (μ (4 + (j : ℤ)) (iP a) x))
    change (∑ᶠ j, f j) = ∑ᶠ j, g j at h
    have fTail (j : ℕ) (hj : 5 ≤ j) : f j = 0 := by
      simp [f, Nat.choose_eq_zero_of_lt (show 4 < j by omega)]
    have gTail (j : ℕ) (hj : N ≤ j) : g j = 0 := by
      dsimp only [N] at hj
      have next : μ (4 + (j : ℤ)) (iP a) x = 0 := by
        rw [show (4 + (j : ℤ)) = 3 + ((j : ℤ) + 1) by omega]
        exact below a ((j : ℤ) + 1) (by omega)
      dsimp only [g]
      simp only [below d j (by omega), next, map_zero, add_zero, smul_zero]
    rw [finsum_range fTail, finsum_range gTail] at h
    have paired := congrArg (fun v : V => form v y) h
    simpa only [f, g, map_sum, LinearMap.sum_apply, form.map_smul₂, form.map_add₂,
      smul_eq_mul, L, ordinaryProductPair, LinearMap.mk₂_apply, orderedProduct,
      show ∀ j : ℕ, 2 - (j : ℤ) - 1 = 1 - j by intro; omega,
      show ∀ j : ℕ, 1 - (j : ℤ) - 1 = 0 - j by intro; omega,
      show ∀ j : ℕ, 5 - (2 - (j : ℤ)) = 3 + j by intro; omega,
      show ∀ j : ℕ, 5 - (1 - (j : ℤ)) = 4 + j by intro; omega] using paired
  let f (j : ℕ) : ℂ := ∑ a, L (2 - (j : ℤ)) (b a) (s.dualBasis hs b a)
  have fN : f N = 0 := Finset.sum_eq_zero fun a _ => low N le_rfl _ _
  have shift :
      (∑ j ∈ Finset.range N, A j * f (j + 1)) = ∑ j ∈ Finset.range N, B j * f j := by
    have h := Finset.sum_range_succ' (fun j => B j * f j) N
    rw [Finset.sum_range_succ, fN, mul_zero, add_zero] at h
    have b0 : B 0 = 0 := by norm_num [B]
    rw [b0, zero_mul, add_zero] at h
    exact h.symm
  change _ = ∑ j ∈ Finset.range N, ((j : ℂ) + 1) ^ 2 * f j
  calc
    _ = ∑ a, ∑ j ∈ Finset.range 5, (Nat.choose 4 j : ℂ) *
        form (μ (7 - (j : ℤ))
          (μ (-3 + (j : ℤ)) (iP (b a)) (iP (s.dualBasis hs b a))) x) y := by
      unfold casimir
      simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum,
        show ∀ j : ℕ, 5 - (8 - (j : ℤ)) = -3 + j by intro; omega]
      exact Finset.sum_comm
    _ = ∑ a, ∑ j ∈ Finset.range N, A j *
        (L (2 - (j : ℤ)) (b a) (s.dualBasis hs b a) +
          L (1 - (j : ℤ)) (s.dualBasis hs b a) (b a)) :=
      Finset.sum_congr rfl fun a _ => raw _ _
    _ = ∑ j ∈ Finset.range N, A j * (f j + f (j + 1)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_dual_swap _ b hs symm, shifted j]
    _ = ∑ j ∈ Finset.range N, ((j : ℂ) + 1) ^ 2 * f j := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [shift, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← add_mul, show A j + B j = ((j : ℂ) + 1) ^ 2 from choose_successive_sum_sq j]

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The all-weight ordinary Gram on external primaries, expressed by the
invariant pairing of the two lowering modes into each intermediate grade. -/
theorem all_weight_ordinary_gram (p : ℕ) (hp : 4 ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (weight : μ 1 ω x = (p : ℂ) • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0)
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8) :
    (∑ k ∈ Finset.Ico 3 p, ((p : ℂ) - (k : ℂ)) ^ 2 *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) =
      -fourthCrossingScalar (p : ℂ) * form x y := by
  have symm : s.IsSymm := ⟨fun a d => by rw [← pairing, ← pairing, grades.symmetric.eq]⟩
  have raw := ordinary_product_moment vir grades gradeOne iP primaryRange b hs translate
    weightThree p hp xGrade hx symm (y := y)
  have vacuum (j : Fin 9) :
      form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
        crossingVacuumScalar (p : ℂ) j * form x y :=
    crossing_vacuum_casimir_pair vir grades gradeOne iP primaryRange b hs dim translate
      weightThree pairing virAdj adjP j eight p weight hx hy
  have read4 := vacuum 4
  have read5 := vacuum 5
  have read6 := vacuum 6
  have read7 := vacuum 7
  have read8 := vacuum 8
  have readout :
      (∑ j ∈ Finset.range 5, (Nat.choose 4 j : ℂ) *
        form (μ (7 - (j : ℤ)) (casimir F (8 - (j : ℤ)) iP b hs) x) y) =
        fourthCrossingScalar (p : ℂ) * form x y := by
    norm_num [Finset.sum_range_succ, Nat.choose] at read4 read5 read6 read7 read8 ⊢
    rw [read4, read5, read6, read7, read8, ← crossing_vacuum_fourth]
    ring
  rw [readout] at raw
  have product (j : ℕ) (a : ι) :
      ordinaryProductPair (F := F) (form := form) iP x y (2 - (j : ℤ))
        (b a) (s.dualBasis hs b a) =
        -form (μ (3 + (j : ℤ)) (iP (s.dualBasis hs b a)) x)
          (μ (3 + (j : ℤ)) (iP (b a)) y) := by
    change form (μ (2 - (j : ℤ) - 1) (iP (b a))
      (μ (5 - (2 - (j : ℤ))) (iP (s.dualBasis hs b a)) x)) y = _
    rw [adjP, show (5 - (2 - (j : ℤ))) = 3 + j by omega,
      show (4 - (2 - (j : ℤ) - 1)) = 3 + j by omega]
  simp_rw [product, Finset.sum_neg_distrib, mul_neg] at raw
  rw [Finset.sum_neg_distrib] at raw
  have lowered := congrArg Neg.neg raw
  rw [neg_neg, ← neg_mul] at lowered
  rw [Finset.sum_Ico_eq_sum_range]
  rw [← Finset.sum_range_reflect]
  refine Eq.trans ?_ lowered.symm
  apply Finset.sum_congr rfl
  intro j hj
  have bound := Finset.mem_range.mp hj
  have index : ((3 + (p - 3 - 1 - j) : ℕ) : ℤ) = (p : ℤ) - 1 - j := by omega
  have weightIndex : ((3 + (p - 3 - 1 - j) : ℕ) : ℂ) = (p : ℂ) - 1 - (j : ℂ) := by
    exact_mod_cast index
  rw [weightIndex, index, show (p : ℤ) + 2 - ((p : ℤ) - 1 - (j : ℤ)) = 3 + j by omega,
    show (p : ℂ) - ((p : ℂ) - 1 - (j : ℂ)) = (j : ℂ) + 1 by ring]

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- A primary of grade `p` orthogonal to all ordinary products of the
weight-three basis with lower grades is zero. -/
theorem all_weight_lower_product_orthogonal_eq_zero
    (p : ℕ) (hp : 4 ≤ p) (H : Submodule ℂ V)
    (grade : H ≤ G.grade p)
    (weight : ∀ x : H, μ 1 ω (x : V) = (p : ℂ) • (x : V))
    (highest : ∀ (x : H) (r : ℤ), 0 < r → μ (r + 1) ω (x : V) = 0)
    (nondegenerate : (form.restrict H).Nondegenerate)
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8)
    (y : H) (orthogonal : ∀ k ∈ Finset.Ico 3 p, ∀ (a : ι) (w : G.grade k),
      form (μ ((k : ℤ) + 2 - (p : ℤ)) (iP (b a)) (w : V)) (y : V) = 0) :
    y = 0 := by
  apply nondegenerate.2
  intro x
  change form (x : V) (y : V) = 0
  have gram := all_weight_ordinary_gram vir grades gradeOne iP primaryRange b hs dim translate
    weightThree pairing virAdj adjP p hp (grade x.property) (weight x) (highest x) (highest y) eight
  have term (k : ℕ) (hk : k ∈ Finset.Ico 3 p) (a : ι) :
      form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) (x : V))
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) (y : V)) = 0 := by
    let w := μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) (x : V)
    have mem : w ∈ G.grade k := by
      simpa only [w, show 3 + (p : ℤ) - ((p : ℤ) + 2 - (k : ℤ)) - 1 = k by omega] using
        G.mode_mem (primary_mem_grade_three iP primaryRange (s.dualBasis hs b a))
          (grade x.property) ((p : ℤ) + 2 - (k : ℤ))
    have h := orthogonal k hk a ⟨w, mem⟩
    change form (μ ((k : ℤ) + 2 - (p : ℤ)) (iP (b a)) w) (y : V) = 0 at h
    rw [adjP, show 4 - ((k : ℤ) + 2 - (p : ℤ)) = (p : ℤ) + 2 - (k : ℤ) by omega,
      neg_eq_zero] at h
    exact h
  have zero : (∑ k ∈ Finset.Ico 3 p, ((p : ℂ) - (k : ℂ)) ^ 2 *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) (x : V))
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) (y : V))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.sum_eq_zero (fun a _ => term k hk a), mul_zero]
  rw [zero] at gram
  exact (mul_eq_zero.mp gram.symm).resolve_left
    (neg_ne_zero.mpr (fourthCrossingScalar_ne_zero p hp))

#print axioms vacuum_mode_apply
#print axioms mode_two_conformal
#print axioms primary_mem_grade_three
#print axioms finsum_range
#print axioms crossingVacuumScalar
#print axioms crossing_vacuum_casimir_pair
#print axioms fourthCrossingScalar
#print axioms fourthCrossingScalar_ne_zero
#print axioms all_weight_ordinary_gram
#print axioms all_weight_lower_product_orthogonal_eq_zero

run_cmd do
  for name in [``vacuum_mode_apply, ``mode_two_conformal, ``primary_mem_grade_three,
      ``finsum_range, ``crossingVacuumScalar, ``crossing_vacuum_casimir_pair,
      ``fourthCrossingScalar, ``fourthCrossingScalar_ne_zero, ``all_weight_ordinary_gram,
      ``all_weight_lower_product_orthogonal_eq_zero] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"


end

end D5.S3.VertexAlgebra.StateField.C48CasimirOrdinaryGram
