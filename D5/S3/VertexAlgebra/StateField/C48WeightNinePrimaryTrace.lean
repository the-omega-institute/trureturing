/- GID: D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The ordinary cubic trace with one weight-twelve insertion. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirSixthGram
import Batteries.Tactic.OpenPrivate

/-! The ordinary cubic trace on grade three for inputs of weights three, five
and five isolates the weight-twelve iterate of the weight-nine channel. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48CasimirTrace (GradeThreeConformalTraceDesign)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial)
open scoped BigOperators

open private finite_borcherds_commutator modeBlock_apply from
  D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
open private skew_pair from D5.S3.VertexAlgebra.StateField.C48CasimirTrace
open private positiveWord_projection from D5.S3.VertexAlgebra.StateField.C48VacuumWard

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {F : StateFieldVertexAlgebra V}
  {G : Grading F} {a s r : V}
  (ha : a ∈ G.grade 3) (hs : s ∈ G.grade 5) (hr : r ∈ G.grade 5)

local notation "μ" => modesOfStateField F.stateField
local notation "tr[" n "]" => LinearMap.trace ℂ (G.grade n)

/-- The grade-three trace of the ordered cubic expression `a₂ [s₄, r₄]`. -/
def cubicTrace : ℂ :=
  tr[3] ((G.modeBlock ha 3 3).comp (G.modeProduct hs hr 3 3 - G.modeProduct hr hs 3 3))

include hs hr in
private theorem product_mem (j : Fin 5) :
    μ (j.val : ℤ) s r ∈ G.grade (↑(9 - j.val : ℕ) : ℤ) := by
  have hj := j.isLt
  have idx : (5 : ℤ) + 5 - j.val - 1 = ↑(9 - j.val : ℕ) := by omega
  rw [← idx]
  exact G.mode_mem hs hr j.val

include ha hs hr in
private theorem insertion_mem (j : Fin 5) (i : ℕ) :
    μ ((i : ℤ) - 1) a (μ (j.val : ℤ) s r) ∈ G.grade (12 - j.val - i) := by
  have hj := j.isLt
  have idx : (3 : ℤ) + ↑(9 - j.val : ℕ) - ((i : ℤ) - 1) - 1 = 12 - j.val - i := by
    omega
  rw [← idx]
  exact G.mode_mem ha (product_mem hs hr j) _

private theorem commutator :
    G.modeProduct hs hr 3 3 - G.modeProduct hr hs 3 3 =
      ∑ j : Fin 5, (Nat.choose 4 j.val : ℂ) • G.modeBlock (product_mem hs hr j) 3 3 := by
  have expansion := finite_borcherds_commutator G (h := 5) (k := 5) hs hr 3 0
  rw [show ((5 : ℕ) : ℤ) - 1 + 0 = ((4 : ℕ) : ℤ) by decide] at expansion
  simp only [add_zero, sub_zero, integerBinomial, Ring.choose_natCast, Int.cast_natCast]
    at expansion
  rw [← Finset.sum_subset (Finset.range_mono (show 5 ≤ 5 + 5 by decide))
    (fun j _ hj => by
      have hj' : ¬ j < 5 := fun h => hj (Finset.mem_range.mpr h)
      rw [Nat.choose_eq_zero_of_lt (by omega : 4 < j), Nat.cast_zero, zero_smul]),
    ← Fin.sum_univ_eq_sum_range] at expansion
  rw [expansion]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hj := j.isLt
  simp only [Grading.iterateBlock, modeBlock_apply, Nat.cast_add, Nat.cast_one]
  rw [show ((5 : ℕ) : ℤ) + ((5 : ℕ) : ℤ) - ((j.val : ℤ) + 1) + 3 - 3 - 1 =
    ↑(9 - j.val : ℕ) + 3 - 3 - 1 by omega,
    show (j.val : ℤ) + 1 - 1 = j.val by omega]

/-- The unshifted grade-three insertions other than the pair of indices `(0, 0)`.
The readout takes the insertion's weight and state. -/
def lowerUnshifted (a s r : V) (T : ℤ → V → ℂ) : ℂ :=
  ∑ ji ∈ (Finset.univ : Finset (Fin 5 × Fin 3)).erase (0, 0),
    (Nat.choose 4 ji.1.val : ℂ) * (Nat.choose 2 ji.2.val : ℂ) *
      T (12 - ji.1.val - ji.2.val) (μ ((ji.2.val : ℤ) - 1) a (μ (ji.1.val : ℤ) s r))

/-- The shifted torus corrections, with insertion weights `11 - j - k`. -/
def loweringCorrection : ℂ :=
  ∑ j : Fin 5, (Nat.choose 4 j.val : ℂ) *
    (∑ m ∈ Finset.range 3, ∑ d ∈ Finset.range (3 / (m + 1)),
      ∑ k ∈ Finset.range (3 + (9 - j.val)),
        (integerBinomial (3 - 1 + (m + 1 : ℕ)) k -
          integerBinomial (3 - 1 - (m + 1 : ℕ)) k) *
          tr[(↑(3 - (d + 1) * (m + 1) : ℕ) : ℤ)]
            (G.iterateBlock ha (product_mem hs hr j) (k + 1) (↑(3 - (d + 1) * (m + 1) : ℕ))))

/-- Ordinary Borcherds and the torus trace identity isolate `a₋₁(s₀ r)`
with coefficient one. The erased index pair is the only weight-twelve insertion. -/
theorem cubicTrace_eq [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] :
    cubicTrace ha hs hr =
      G.zeroModeTrace 12 (μ (-1) a (μ 0 s r)) +
        lowerUnshifted (F := F) a s r (fun h v => G.zeroModeTrace h v) -
        loweringCorrection ha hs hr := by
  have iterate (j : Fin 5) (i : ℕ) :
      tr[3] (G.iterateBlock ha (product_mem hs hr j) i 3) =
        G.zeroModeTrace (12 - j.val - i) (μ ((i : ℤ) - 1) a (μ (j.val : ℤ) s r)) := by
    rw [G.zeroModeTrace_eq (insertion_mem ha hs hr j i)]
    congr 1
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hj := j.isLt
    simp only [Grading.iterateBlock, modeBlock_apply]
    rw [show (3 : ℤ) + ↑(9 - j.val : ℕ) - i = 12 - j.val - i by omega]
  unfold cubicTrace
  rw [commutator hs hr, ← LinearMap.compRight_apply (S := ℂ),
    map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, LinearMap.compRight_apply]
  have torus (j : Fin 5) :
      tr[3] ((G.modeBlock ha 3 3).comp (G.modeBlock (product_mem hs hr j) 3 3)) = _ :=
    G.two_zero_mode_trace_torus (h := 3) (k := 9 - j.val) (by decide)
      ha (product_mem hs hr j) 3
  simp only [torus, mul_sub, Finset.sum_sub_distrib]
  unfold loweringCorrection
  congr 1
  simp_rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type']
  unfold lowerUnshifted
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : Fin 5 × Fin 3))]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.choose_zero_right, Nat.cast_one,
    Nat.add_one_sub_one, mul_one, Nat.cast_ofNat, tsub_zero, CharP.cast_eq_zero, one_mul,
    Finset.mem_univ, Finset.sum_erase_eq_sub, add_sub_cancel, Int.reduceNeg, zero_sub]
  apply Finset.sum_congr rfl
  intro ji _
  rw [iterate ji.1 ji.2.val]

#print axioms cubicTrace_eq

/-- A grade-three conformal 11-design reduces the unshifted traces to
the vacuum projection and a single weight-twelve trace defect. -/
theorem cubicTrace_eq_of_trace_design [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    {ω : V} (design : GradeThreeConformalTraceDesign G ω 11) :
    let u := μ (-1) a (μ 0 s r)
    cubicTrace ha hs hr =
      G.zeroModeTrace 12 (design.projection u) +
        lowerUnshifted (F := F) a s r (fun h v => G.zeroModeTrace h (design.projection v)) -
        loweringCorrection ha hs hr + G.zeroModeTrace 12 (u - design.projection u) := by
  dsimp only
  have projected :
      lowerUnshifted (F := F) a s r (fun h v => G.zeroModeTrace h v) =
        lowerUnshifted (F := F) a s r (fun h v => G.zeroModeTrace h (design.projection v)) := by
    unfold lowerUnshifted
    apply Finset.sum_congr rfl
    intro ji hji
    have hj := ji.1.isLt
    have hi := ji.2.isLt
    have hne := (Finset.mem_erase.mp hji).1
    have hpos : 0 < ji.1.val + ji.2.val := by
      by_contra! h
      apply hne
      apply Prod.ext <;> apply Fin.ext
      · change ji.1.val = 0
        omega
      · change ji.2.val = 0
        omega
    have hv := insertion_mem ha hs hr ji.1 ji.2.val
    dsimp only
    rw [G.zeroModeTrace_eq hv, G.zeroModeTrace_eq (design.map_grade hv),
      design.trace_eq hv (by omega) (by omega)]
  rw [cubicTrace_eq, projected, map_sub]
  ring

#print axioms cubicTrace_eq_of_trace_design

end

section CasimirReduction

open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary)
open C48CasimirTrace (casimir_mem_vacuum_of_trace_design primary_highest primary_mem_grade_three)
open C48CasimirVacuumProjection (casimirResidualTwelve
  casimirResidualTwelve_primary_of_trace_design primary_commutator translation_mode_of_conformal
  weightTwelve_trace_sub_vacuum)
open C48CasimirSixthGram (casimirResidualTwelve_pair_on_primaries)
open C48VacuumWard (descendant descendantLevel positiveWord positiveWord_on_primary_iterate
  wardFactor central)
open LinearMap (BilinForm)

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
  {form : BilinForm ℂ V} {B : BilinForm ℂ P} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
  (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V)
  (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)
  (b : Module.Basis ι ℂ P) (hB : B.Nondegenerate) (dim : Fintype.card ι = 42987519)
  (hi : Function.Injective iP)
  (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)
  (pairing : ∀ x y : P, form (iP x) (iP y) = B x y)
  (virAdj : ∀ (m : ℤ) (x y : V),
    form (modesOfStateField F.stateField (1 - m) ω x) y =
      form x (modesOfStateField F.stateField (m + 1) ω y))
  (adjP : ∀ (p : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (4 - j) (iP p) y))
  (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)
  (design : GradeThreeConformalTraceDesign G ω 11)

local notation "K" => casimirResidualTwelve F ω b hB iP

include virAdj in
private theorem descendant_adjoint (rs : List ℤ) (x y : V) :
    form (descendant F ω x rs) y = form x (positiveWord F ω rs y) := by
  induction rs generalizing y with
  | nil => rfl
  | cons m rs ih => rw [descendant, virAdj, ih, positiveWord, LinearMap.comp_apply]

include grades virAdj in
private theorem design_projection_orthogonal {n : ℤ} {v : V} (hv : v ∈ G.grade n) :
    ∀ w ∈ descendantLevel F ω F.vacuum n, form w (v - design.projection v) = 0 := by
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have word_grade (rs : List ℤ) (h : ℤ) (x : V) (hx : x ∈ G.grade h) :
      positiveWord F ω rs x ∈ G.grade (h - rs.sum) := by
    induction rs generalizing h x with
    | nil => simpa only [positiveWord, LinearMap.id_apply, List.sum_nil, sub_zero] using hx
    | cons m rs ih =>
      simpa only [positiveWord, LinearMap.comp_apply, List.sum_cons,
        show 2 + h - (m + 1) - 1 - rs.sum = h - (m + rs.sum) by omega] using
        ih _ _ (G.mode_mem homega hx (m + 1))
  change descendantLevel F ω F.vacuum n ≤ LinearMap.ker (form.flip _)
  apply Submodule.span_le.mpr
  rintro _ ⟨rs, positive, level, rfl⟩
  have vacuum := word_grade rs n v hv
  rw [level, sub_self, grades.vacuum_span, Submodule.mem_span_singleton] at vacuum
  obtain ⟨c, hc⟩ := vacuum
  apply LinearMap.mem_ker.mpr
  change form (descendant F ω F.vacuum rs) (v - design.projection v) = 0
  rw [descendant_adjoint virAdj, map_sub,
    positiveWord_projection design.projection design.commute_positive rs positive,
    ← hc, map_smul, design.fix_vacuum, sub_self, map_zero]

private theorem finite_grade_of_nonneg [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (n : ℤ) (hn : 0 ≤ n) :
    FiniteDimensional ℂ (G.grade n) := by
  rw [← Int.toNat_of_nonneg hn]
  infer_instance

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  design in
private theorem casimir_mode_eleven_pair [FiniteDimensional ℂ (G.grade 11)]
    (nondegenerateEleven : (form.restrict (G.grade 11)).Nondegenerate) (a p : P) :
    form (μ 11 (iP a) K) (iP p) =
      (-392718750 / 83156711 : ℂ) * form (iP a) (iP p) := by
  have eleven := casimir_mem_vacuum_of_trace_design vir grades gradeOne iP hi primaryRange
    (h := 11) (by decide) (by decide) b hB pairing translate virAdj adjP
    nondegenerateEleven design
  have skew := skew_pair (F := F) 12 grades.symmetric (a := iP a) (v := K) (z := iP p)
    (fun x => by
      rw [translate, show (0 : ℤ) = 1 - 1 by decide, virAdj 1,
        primary_highest vir grades gradeOne iP primaryRange p 1 (by decide), map_zero])
  calc
    _ = form (iP p) (μ 11 (iP a) K) := grades.symmetric.eq _ _
    _ = form (μ 11 K (iP a)) (iP p) := by
      simpa only [show (12 : ℤ) - 1 = 11 by decide,
        (show Even (12 : ℤ) by decide).neg_one_zpow, one_mul] using skew
    _ = _ := casimirResidualTwelve_pair_on_primaries grades iP primaryRange b hB
      pairing adjP vir gradeOne dim translate weightThree virAdj eleven a p

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  b hB in
omit [DecidableEq ι] in
/-- The trace defect of the sixth derivative insertion on grade-three primaries. -/
theorem weightTwelve_derivative_defect [FiniteDimensional ℂ (G.grade 11)]
    (nondegenerateEleven : (form.restrict (G.grade 11)).Nondegenerate) (a p : P) :
    let v := μ (-7) (iP a) (iP p)
    G.zeroModeTrace 12 v - G.zeroModeTrace 12 (design.projection v) =
      (-392718750 / 83156711 : ℂ) * form (iP a) (iP p) := by
  classical
  dsimp only
  have hv : μ (-7) (iP a) (iP p) ∈ G.grade 12 := by
    simpa only [show (3 : ℤ) + 3 - (-7) - 1 = 12 by decide] using
      G.mode_mem (primary_mem_grade_three iP primaryRange a)
        (primary_mem_grade_three iP primaryRange p) (-7)
  have adj := adjP a 11 K (iP p)
  rw [show (4 : ℤ) - 11 = -7 by decide] at adj
  rw [weightTwelve_trace_sub_vacuum vir grades gradeOne iP primaryRange
    b hB dim hi translate weightThree pairing virAdj adjP hv (design.vacuum_image hv)
    (design_projection_orthogonal grades virAdj design hv), ← adj]
  exact casimir_mode_eleven_pair vir grades gradeOne iP primaryRange b hB dim hi
    translate weightThree pairing virAdj adjP design nondegenerateEleven a p

include vir grades gradeOne primaryRange translate weightThree virAdj in
private theorem pair_primary_mode_descendant {k : V}
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω k = 0)
    (a : P) (j : ℤ) (x : V) (rs : List ℤ) (positive : ∀ m ∈ rs, 0 < m) :
    form (μ j (iP a) k) (descendant F ω x rs) =
      (wardFactor 3 j rs : ℂ) * form (μ (rs.sum + j) (iP a) k) x := by
  have comm (m : ℤ) (_ : 0 < m) (n : ℤ) :=
    primary_commutator (F := F) (h := 3) (translation_mode_of_conformal translate)
      (congrArg (fun t : V →ₗ[ℂ] V => t (iP a)) translate.symm) (weightThree a)
      (primary_highest vir grades gradeOne iP primaryRange a) m n k
  rw [grades.symmetric.eq (μ j (iP a) k), descendant_adjoint virAdj,
    positiveWord_on_primary_iterate comm highest rs positive j, map_smul, smul_eq_mul,
    grades.symmetric.eq x]

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  nondegenerate in
/-- The cubic trace pairs the supplied component with the fifth mode on the
genuine Casimir residual. Each supplied level-six word in the weight-three
family has an explicit Ward coefficient. The remainder retains its pairing. -/
theorem cubicTrace_eq_of_levelSix_decomposition [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    {J : Type*} [Fintype J]
    (a : P) {s r q z : V} (hs : s ∈ G.grade 5) (hr : r ∈ G.grade 5)
    (p : J → P) (c : J → ℂ) (word : J → List ℤ)
    (positive : ∀ j m, m ∈ word j → 0 < m) (level : ∀ j, (word j).sum = 6)
    (split : μ 0 s r = q + (∑ j, c j • descendant F ω (iP (p j)) (word j)) + z) :
    cubicTrace (primary_mem_grade_three iP primaryRange a) hs hr =
      G.zeroModeTrace 12 (design.projection (μ (-1) (iP a) (μ 0 s r))) +
      lowerUnshifted (F := F) (iP a) s r (fun h v => G.zeroModeTrace h (design.projection v)) -
      loweringCorrection (primary_mem_grade_three iP primaryRange a) hs hr +
      form (μ 5 (iP a) K) q +
      (-392718750 / 83156711 : ℂ) *
        (∑ j, c j * (wardFactor 3 5 (word j) : ℂ) * form (iP a) (iP (p j))) +
      form (μ 5 (iP a) K) z := by
  have ha := primary_mem_grade_three iP primaryRange a
  have hv : μ (-1) (iP a) (μ 0 s r) ∈ G.grade 12 := insertion_mem ha hs hr 0 0
  have highest := (casimirResidualTwelve_primary_of_trace_design vir grades gradeOne iP
    primaryRange b hB dim hi translate weightThree pairing virAdj adjP
    (fun n hn _ => finite_grade_of_nonneg (G := G) n (by omega)) nondegenerate design).2.2
  let _ : FiniteDimensional ℂ (G.grade 11) := finite_grade_of_nonneg (G := G) 11 (by decide)
  have scalar := casimir_mode_eleven_pair vir grades gradeOne iP primaryRange b hB dim hi
    translate weightThree pairing virAdj adjP design (nondegenerate 11 (by decide) (by decide)) a
  have words :
      form (μ 5 (iP a) K) (∑ j, c j • descendant F ω (iP (p j)) (word j)) =
        (-392718750 / 83156711 : ℂ) *
          (∑ j, c j * (wardFactor 3 5 (word j) : ℂ) * form (iP a) (iP (p j))) := by
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul,
      pair_primary_mode_descendant vir grades gradeOne iP primaryRange translate
        weightThree virAdj highest a 5 _ (word j) (positive j),
      level j, show (6 + 5 : ℤ) = 11 by decide, scalar]
    ring
  have defect := weightTwelve_trace_sub_vacuum vir grades gradeOne iP primaryRange
    b hB dim hi translate weightThree pairing virAdj adjP hv (design.vacuum_image hv)
    (design_projection_orthogonal grades virAdj design hv)
  have residual :
      -form K (μ (-1) (iP a) (μ 0 s r)) =
        form (μ 5 (iP a) K) q +
        (-392718750 / 83156711 : ℂ) *
          (∑ j, c j * (wardFactor 3 5 (word j) : ℂ) * form (iP a) (iP (p j))) +
        form (μ 5 (iP a) K) z := by
    have adj := adjP a 5 K (μ 0 s r)
    rw [show (4 : ℤ) - 5 = -1 by decide] at adj
    rw [← adj, split, map_add, map_add, words]
  rw [cubicTrace_eq_of_trace_design ha hs hr design, map_sub, defect, residual]
  abel

/- A creation mode stays on the left. Otherwise commute the mode to the
highest-weight vector, where only the zero mode survives with eigenvalue 3. -/
private def primaryThreeAct (m : ℤ) (rs : List ℤ) : List (ℤ × List ℤ) :=
  if m < 0 then [(1, -m :: rs)] else
    match rs with
    | [] => if m = 0 then [(3, [])] else []
    | r :: tail =>
      (primaryThreeAct m tail).map (fun (c, word) => (c, r :: word)) ++
      (primaryThreeAct (m - r) tail).map (fun (c, word) => ((m + r) * c, word)) ++
      (if m = r then [(central m (-r), tail)] else [])

private theorem primaryThreeAct_indices (m : ℤ) (rs : List ℤ)
    (positive : ∀ r ∈ rs, 0 < r) (term : ℤ × List ℤ)
    (ht : term ∈ primaryThreeAct m rs) : ∀ r ∈ term.2, 0 < r := by
  induction rs generalizing m term with
  | nil =>
    rw [primaryThreeAct] at ht
    split at ht
    · simp only [List.mem_singleton] at ht
      subst term
      simp only [List.mem_singleton, forall_eq]
      omega
    · split at ht
      · simp only [List.mem_singleton] at ht
        subst term
        simp
      · simp at ht
  | cons r rs ih =>
    have tail (s : ℤ) (hs : s ∈ rs) := positive s (List.mem_cons_of_mem _ hs)
    rw [primaryThreeAct] at ht
    split at ht
    · simp only [List.mem_singleton] at ht
      subst term
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · exact positive s hs
    · simp only [List.mem_append, List.mem_map] at ht
      rcases ht with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ht
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact positive _ (by simp)
        · exact ih _ tail _ ht s hs
      · exact ih (m - r) tail t ht
      · split at ht
        · simp only [List.mem_singleton] at ht
          subst term
          exact tail
        · simp at ht

include vir in
private theorem primaryThreeAct_sound (x : V) (wt : μ 1 ω x = (3 : ℂ) • x)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0) (m : ℤ) (rs : List ℤ) :
    μ (m + 1) ω (descendant F ω x rs) =
      ((primaryThreeAct m rs).map (fun (c, word) => (c : ℂ) • descendant F ω x word)).sum := by
  induction rs generalizing m with
  | nil =>
    rw [primaryThreeAct]
    split
    · simp [descendant, show 1 - -m = m + 1 by omega]
    · split
      · subst m
        simpa [descendant] using wt
      · simpa [descendant] using highest m (by omega)
  | cons r rs ih =>
    rw [primaryThreeAct]
    split
    · simp [descendant, show 1 - -m = m + 1 by omega]
    · have h := vir m (-r) (descendant F ω x rs)
      rw [show -r + 1 = 1 - r by omega, ← descendant.eq_2,
        show m + -r + 1 = m - r + 1 by omega, sub_neg_eq_add] at h
      rw [h, ih m, ih (m - r)]
      simp only [List.map_append, List.map_map, List.sum_append, map_list_sum]
      congr 2
      · congr 1
        apply List.map_congr_left
        rintro ⟨c, word⟩ -
        exact map_smul (μ (1 - r) ω) (c : ℂ) (descendant F ω x word)
      · rw [List.smul_sum]
        congr 1
        simp only [List.map_map]
        apply List.map_congr_left
        rintro ⟨c, word⟩ -
        change ((m + r : ℤ) : ℂ) • ((c : ℂ) • descendant F ω x word) =
          (((m + r) * c : ℤ) : ℂ) • descendant F ω x word
        rw [smul_smul, Int.cast_mul]
      · by_cases hr : m = r
        · simp [hr]
        · simp [hr, central, show m + -r ≠ 0 by omega]

private def primaryThreeGram (left right : List ℤ) : ℤ :=
  match left with
  | [] => if right.isEmpty then 1 else 0
  | m :: ms => ((primaryThreeAct m right).map
      (fun (c, word) => c * primaryThreeGram ms word)).sum

include vir virAdj grades in
private theorem primaryThreeGram_pair (a x : V)
    (ha : ∀ m > (0 : ℤ), μ (m + 1) ω a = 0)
    (hx : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (wt : μ 1 ω x = (3 : ℂ) • x) (left right : List ℤ)
    (positive : ∀ r ∈ right, 0 < r) :
    form a (positiveWord F ω left (descendant F ω x right)) =
      (primaryThreeGram left right : ℂ) * form a x := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => simp [positiveWord, descendant, primaryThreeGram]
    | cons r rs =>
      rw [positiveWord, LinearMap.id_apply, descendant, grades.symmetric.eq a, virAdj,
        ha r (positive r (by simp))]
      simp [primaryThreeGram]
  | cons m ms ih =>
    rw [positiveWord, LinearMap.comp_apply, primaryThreeAct_sound vir x wt hx,
      map_list_sum, map_list_sum, primaryThreeGram, Int.cast_list_sum]
    simp only [List.map_map, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro term ht
    obtain ⟨c, word⟩ := term
    change form a (positiveWord F ω ms ((c : ℂ) • descendant F ω x word)) =
      ((c * primaryThreeGram ms word : ℤ) : ℂ) * form a x
    rw [map_smul, map_smul, smul_eq_mul, ih _ (primaryThreeAct_indices m right positive _ ht),
      Int.cast_mul, mul_assoc]

/-- The partitions of six in Virasoro creation order, including parts equal to one. -/
def levelSixWord (j : Fin 11) : List ℤ :=
  ![[1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1], [2, 2, 1, 1], [2, 2, 2],
    [3, 1, 1, 1], [3, 2, 1], [3, 3], [4, 1, 1], [4, 2], [5, 1], [6]] j

private theorem levelSixWord_spec (j : Fin 11) :
    (levelSixWord j).sum = 6 ∧ ∀ m ∈ levelSixWord j, 0 < m := by
  fin_cases j <;> norm_num [levelSixWord]

/- The dual coefficients satisfy the Gram equations for the Ward functional
at mode five. Each equation is checked against the recurrence. -/
private def levelSixDual (j : Fin 11) : ℚ :=
  ![-107708234497 / 4866921620640000, 109203326621 / 162230720688000,
    -78589980593 / 33798066810000, 191835434 / 253485501075,
    -2449115696627 / 811153603440000, 429798200287 / 67596133620000,
    -2931743591 / 67596133620000, 686559271331 / 67596133620000,
    -255668471521 / 33798066810000, -115658288039 / 6759613362000,
    766185931 / 64500127500] j

set_option maxRecDepth 4096 in
private theorem levelSixDual_gram (j : Fin 11) :
    (∑ i, levelSixDual i * (primaryThreeGram (levelSixWord i) (levelSixWord j) : ℚ)) =
      (wardFactor 3 5 (levelSixWord j) : ℚ) := by
  simp only [← List.sum_ofFn]
  revert j
  decide +kernel

private theorem levelSixDual_ward :
    (∑ i, levelSixDual i * (wardFactor 5 0 (levelSixWord i) : ℚ)) =
      200616744 / 28165055675 := by
  rw [← List.sum_ofFn]
  decide +kernel

include vir grades gradeOne primaryRange translate weightThree virAdj in
private theorem levelSix_descendant_readout (a : P) {s r q z : V}
    (sWeight : μ 1 ω s = (5 : ℂ) • s)
    (sHighest : ∀ m > (0 : ℤ), μ (m + 1) ω s = 0)
    (rHighest : ∀ m > (0 : ℤ), μ (m + 1) ω r = 0)
    (p : Fin 11 → P)
    (split : μ 0 s r = q + (∑ j, descendant F ω (iP (p j)) (levelSixWord j)) + z)
    (orthogonal : ∀ i, form (descendant F ω (iP a) (levelSixWord i)) (q + z) = 0) :
    (∑ j, (wardFactor 3 5 (levelSixWord j) : ℂ) * form (iP a) (iP (p j))) =
      (200616744 / 28165055675 : ℂ) * form (iP a) (μ 6 s r) := by
  have comm (m : ℤ) (_ : 0 < m) (j : ℤ) :=
    primary_commutator (F := F) (h := 5) (translation_mode_of_conformal translate)
      (congrArg (fun t : V →ₗ[ℂ] V => t s) translate.symm) sWeight sHighest m j r
  have ward (i : Fin 11) :
      form (descendant F ω (iP a) (levelSixWord i)) (μ 0 s r) =
        (wardFactor 5 0 (levelSixWord i) : ℂ) * form (iP a) (μ 6 s r) := by
    rw [descendant_adjoint virAdj,
      positiveWord_on_primary_iterate comm rHighest _ (levelSixWord_spec i).2,
      (levelSixWord_spec i).1, add_zero, map_smul, smul_eq_mul]
  have dual (j : Fin 11) :
      (∑ i, (levelSixDual i : ℂ) *
        (primaryThreeGram (levelSixWord i) (levelSixWord j) : ℂ)) =
        (wardFactor 3 5 (levelSixWord j) : ℂ) := by
    exact_mod_cast levelSixDual_gram j
  have scalar :
      (∑ i, (levelSixDual i : ℂ) * (wardFactor 5 0 (levelSixWord i) : ℂ)) =
        (200616744 / 28165055675 : ℂ) := by
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_ofNat]
      using congrArg (fun x : ℚ => (x : ℂ)) levelSixDual_ward
  let test := ∑ i, (levelSixDual i : ℂ) • descendant F ω (iP a) (levelSixWord i)
  have test_apply (v : V) :
      form test v = ∑ i, (levelSixDual i : ℂ) * form (descendant F ω (iP a) (levelSixWord i)) v := by
    change form.flip v (∑ i, (levelSixDual i : ℂ) • descendant F ω (iP a) (levelSixWord i)) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have highest := primary_highest vir grades gradeOne iP primaryRange
  have gram (i j : Fin 11) :
      form (descendant F ω (iP a) (levelSixWord i))
          (descendant F ω (iP (p j)) (levelSixWord j)) =
        (primaryThreeGram (levelSixWord i) (levelSixWord j) : ℂ) * form (iP a) (iP (p j)) := by
    rw [descendant_adjoint virAdj]
    exact primaryThreeGram_pair vir grades virAdj _ _ (highest a) (highest (p j))
      (weightThree (p j)) _ _ (levelSixWord_spec j).2
  have readout (j : Fin 11) :
      form test (descendant F ω (iP (p j)) (levelSixWord j)) =
        (wardFactor 3 5 (levelSixWord j) : ℂ) * form (iP a) (iP (p j)) := by
    rw [test_apply]
    simp_rw [gram, ← mul_assoc, ← Finset.sum_mul, dual]
  have test_orthogonal : form test (q + z) = 0 := by
    rw [test_apply]
    simp only [orthogonal, mul_zero, Finset.sum_const_zero]
  have readout_sum :
      form test (∑ j, descendant F ω (iP (p j)) (levelSixWord j)) =
        ∑ j, (wardFactor 3 5 (levelSixWord j) : ℂ) * form (iP a) (iP (p j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => readout j)
  calc
    _ = form test (μ 0 s r) := by
      rw [split, map_add, map_add, readout_sum]
      rw [map_add] at test_orthogonal
      linear_combination -test_orthogonal
    _ = (200616744 / 28165055675 : ℂ) * form (iP a) (μ 6 s r) := by
      rw [test_apply]
      simp_rw [ward, ← mul_assoc, ← Finset.sum_mul, scalar]

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  nondegenerate in
/-- For the weight-three family in the weight-nine iterate, the explicit
level-six coefficient multiplies the sphere pairing before the derivative
trace defect. The two other components retain their own Casimir pairings. -/
theorem cubicTrace_eq_of_weightThree_levelSix [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (a : P) {s r q z : V} (hs : s ∈ G.grade 5) (hr : r ∈ G.grade 5)
    (sWeight : μ 1 ω s = (5 : ℂ) • s)
    (sHighest : ∀ m > (0 : ℤ), μ (m + 1) ω s = 0)
    (rHighest : ∀ m > (0 : ℤ), μ (m + 1) ω r = 0)
    (p : Fin 11 → P)
    (split : μ 0 s r = q + (∑ j, descendant F ω (iP (p j)) (levelSixWord j)) + z)
    (orthogonal : ∀ i, form (descendant F ω (iP a) (levelSixWord i)) (q + z) = 0) :
    cubicTrace (primary_mem_grade_three iP primaryRange a) hs hr =
      G.zeroModeTrace 12 (design.projection (μ (-1) (iP a) (μ 0 s r))) +
      lowerUnshifted (F := F) (iP a) s r (fun h v => G.zeroModeTrace h (design.projection v)) -
      loweringCorrection (primary_mem_grade_three iP primaryRange a) hs hr +
      form (μ 5 (iP a) K) q +
      (-392718750 / 83156711 : ℂ) *
        ((200616744 / 28165055675 : ℂ) * form (iP a) (μ 6 s r)) +
      form (μ 5 (iP a) K) z := by
  have trace := cubicTrace_eq_of_levelSix_decomposition vir grades gradeOne iP
    primaryRange b hB dim hi translate weightThree pairing virAdj adjP nondegenerate
    design a hs hr p (fun _ => 1) levelSixWord
    (fun i => (levelSixWord_spec i).2) (fun i => (levelSixWord_spec i).1)
    (by simpa only [one_smul] using split)
  simp only [one_mul] at trace
  rw [levelSix_descendant_readout vir grades gradeOne iP primaryRange translate weightThree
    virAdj a sWeight sHighest rHighest p split orthogonal] at trace
  exact trace

#print axioms weightTwelve_derivative_defect
#print axioms cubicTrace_eq_of_levelSix_decomposition
#print axioms cubicTrace_eq_of_weightThree_levelSix

end CasimirReduction

end D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryTrace
