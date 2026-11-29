/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirTrace
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Even-weight grade-three primary Casimirs pair with the corresponding zero-mode traces. -/

import D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree
import D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace
import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryTrace
import D5.S3.VertexAlgebra.StateField.SkewSymmetry
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! The even-weight Casimir pairing on grade three, including the weight-eight
generation argument and the weight-twelve primary one-point coefficient. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary mem_primary_iff splitOfRange)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField

variable (F) in
/-- The weight-`h` ordinary Casimir built from a grade-three primary basis and its dual. -/
def casimir (h : ℤ) (iP : P →ₗ[ℂ] V) (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) : V :=
  ∑ i, μ (5 - h) (iP (b i)) (iP (s.dualBasis hs b i))

variable (F) in
/-- The ordinary weight-eight Casimir built from a primary basis and its dual. -/
def casimirEight (iP : P →ₗ[ℂ] V) (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) : V :=
  casimir F 8 iP b hs

/-- A homogeneous zero mode on grade three, compressed to the primary summand. -/
def projectedZeroModeAt (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3) {h : ℤ} {v : V} (hv : v ∈ G.grade h) :
    Module.End ℂ P :=
  (LinearMap.fst ℂ P ℂ).comp ((e.symm.conj (G.modeBlock hv 3 3)).comp (LinearMap.inl ℂ P ℂ))

/-- The weight-eight zero mode on grade three, compressed to the primary summand. -/
def projectedZeroMode (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3) {v : V} (hv : v ∈ G.grade 8) :
    Module.End ℂ P :=
  projectedZeroModeAt e hv

private theorem skew_pair_of_even {h : ℤ} (even : Even h) (symm : form.IsSymm) {a v z : V}
    (translation_pair : ∀ x, form (F.translation x) z = 0) :
    form z (μ (h - 1) a v) = form (μ (h - 1) v a) z := by
  let term (j : ℕ) : V :=
    (((-1 : ℂ) ^ (h - 1 + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
      (F.translation ^ j) (μ (h - 1 + j) v a)
  obtain ⟨finite, skew⟩ := (SkewSymmetry.skew_symmetry F a v).1 (h - 1)
  change Function.HasFiniteSupport term at finite
  change μ (h - 1) a v = ∑ᶠ j, term j at skew
  rw [skew]
  change (form z).toAddMonoidHom (∑ᶠ j, term j) = _
  rw [(form z).toAddMonoidHom.map_finsum finite, finsum_eq_single _ 0]
  · simp only [term, Nat.cast_zero, add_zero, sub_add_cancel, even.neg_one_zpow,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Module.End.one_apply, one_smul]
    exact symm.eq z (μ (h - 1) v a)
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    change form z (term k.succ) = 0
    rw [symm.eq z]
    simp only [term, form.map_smul₂, pow_succ', Module.End.mul_apply, translation_pair,
      smul_zero]

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V) (hi : Function.Injective iP)
    (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)

local notation "e" => Subtype.val (splitOfRange vir grades iP hi primaryRange)

include vir grades gradeOne primaryRange in
private theorem primary_highest (p : P) (r : ℤ) (hr : 0 < r) :
    μ (r + 1) ω (iP p) = 0 := by
  obtain ⟨x, hx, hval⟩ := Submodule.mem_map.mp (primaryRange ▸ LinearMap.mem_range_self iP p)
  rw [← hval]
  exact (mem_primary_iff vir grades gradeOne x).mp hx r hr

include gradeOne in
/-- The odd-primary adjoint gives the minus sign. In skew symmetry, all positive
translation powers pair to zero with the dual primary, leaving the even-weight trace diagonal. -/
theorem casimir_pair_eq_neg_trace {h : ℤ} (even : Even h)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (2 * 3 - 2 - j) (iP p) y))
    {v : V} (hv : v ∈ G.grade h) :
    form (casimir F h iP b hs) v = -LinearMap.trace ℂ P (projectedZeroModeAt e hv) := by
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  have descendant_pair (r : ℤ) (hr : 0 < r) (x : V) (p : P) :
      form (μ (1 - r) ω x) (iP p) = 0 := by
    rw [virAdj, primary_highest vir grades gradeOne iP primaryRange p r hr, map_zero]
  have symm : s.IsSymm := ⟨fun x y => by rw [← pairing, ← pairing, grades.symmetric.eq]⟩
  have coordinate (p : P) (i : ι) : s p (s.dualBasis hs b i) = b.repr p i := by
    rw [← BilinForm.dualBasis_repr_apply hs, BilinForm.dualBasis_dualBasis hs symm]
  have project_pair (p q : P) :
      form (μ (h - 1) v (iP p)) (iP q) = s (projectedZeroModeAt e hv p) q := by
    let x := G.modeBlock hv 3 3 (e (p, 0))
    let z := (e).symm x
    have hx : (x : V) = μ (h - 1) v (iP p) := by
      change μ (h + 3 - 3 - 1) v (e (p, 0)) = _
      rw [add_sub_cancel_right, coords]
      simp
    have split : (x : V) = iP z.1 + z.2 • μ (-2) ω F.vacuum :=
      (congrArg Subtype.val ((e).apply_symm_apply x)).symm.trans (coords z)
    have vacuum_pair : form (μ (-2) ω F.vacuum) (iP q) = 0 := by
      simpa only [show (1 - 3 : ℤ) = -2 by decide] using
        descendant_pair 3 (by decide) F.vacuum q
    change form (μ (h - 1) v (iP p)) (iP q) = s z.1 q
    rw [← hx, split, form.map_add₂, form.map_smul₂,
      vacuum_pair, smul_zero, add_zero, pairing]
  rw [casimir, BilinForm.sum_left, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [adjP, show (2 * 3 - 2 - (5 - h) : ℤ) = h - 1 by omega,
    skew_pair_of_even even grades.symmetric (fun x => by
      rw [translate]
      exact descendant_pair 1 (by decide) x _),
    project_pair, coordinate, Matrix.diag_apply, LinearMap.toMatrix_apply]

include gradeOne in
/-- The weight-eight Casimir pairing used in the generation argument. -/
theorem casimirEight_pair_eq_neg_trace (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (2 * 3 - 2 - j) (iP p) y))
    {v : V} (hv : v ∈ G.grade 8) :
    form (casimirEight F iP b hs) v = -LinearMap.trace ℂ P (projectedZeroMode e hv) :=
  casimir_pair_eq_neg_trace vir grades gradeOne iP hi primaryRange ⟨4, by decide⟩
    b hs pairing translate virAdj adjP hv

#print axioms casimir_pair_eq_neg_trace
#print axioms casimirEight_pair_eq_neg_trace

open C48VacuumWard (descendant descendantLevel vacuumWord vacuumWord_mem_grade
  zero_mode_vacuum_coordinate central)

private theorem trace_eq_primary_of_vacuum_diagonal_zero [FiniteDimensional ℂ P]
    (split : (P × ℂ) ≃ₗ[ℂ] G.grade 3) {h : ℤ} {v : V} (hv : v ∈ G.grade h)
    (vacuumZero : (split.symm (G.modeBlock hv 3 3 (split (0, 1)))).2 = 0) :
    LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) =
      LinearMap.trace ℂ P (projectedZeroModeAt split hv) := by
  let T := split.symm.conj (G.modeBlock hv 3 3)
  have vacuumBlock : (LinearMap.snd ℂ P ℂ).comp (T.comp (LinearMap.inr ℂ P ℂ)) = 0 := by
    apply LinearMap.ext_ring
    exact vacuumZero
  have splitId : (LinearMap.inl ℂ P ℂ).comp (LinearMap.fst ℂ P ℂ) +
      (LinearMap.inr ℂ P ℂ).comp (LinearMap.snd ℂ P ℂ) = LinearMap.id := by
    ext x <;> simp
  have traceSplit : LinearMap.trace ℂ (P × ℂ) T =
      LinearMap.trace ℂ P (projectedZeroModeAt split hv) := by
    conv_lhs => rw [← T.comp_id, ← splitId]
    simp only [LinearMap.comp_add, map_add, ← LinearMap.comp_assoc]
    rw [LinearMap.trace_comp_comm' (LinearMap.fst ℂ P ℂ) (T.comp (LinearMap.inl ℂ P ℂ)),
      LinearMap.trace_comp_comm' (LinearMap.snd ℂ P ℂ) (T.comp (LinearMap.inr ℂ P ℂ)),
      vacuumBlock, map_zero, add_zero]
    rfl
  exact (LinearMap.trace_conj' (G.modeBlock hv 3 3) split.symm).symm.trans traceSplit

include vir grades gradeOne hi primaryRange in
private theorem trace_eq_primary_of_highest [FiniteDimensional ℂ P]
    (translate : F.translation = μ 0 ω) {h : ℤ} {v : V} (hv : v ∈ G.grade h) (hh : 4 ≤ h)
    (highest : ∀ r > (0 : ℤ), μ (r + 1) ω v = 0) :
    LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) =
      LinearMap.trace ℂ P (projectedZeroModeAt e hv) := by
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have vacuumZero := zero_mode_vacuum_coordinate iP e
    (splitOfRange vir grades iP hi primaryRange).property
    (fun p => primary_highest vir grades gradeOne iP primaryRange p 3 (by decide))
    homega hv hh gradeOne grades.vacuum_span translate vir (form F.vacuum) grades.vacuum_norm
  have first : μ (h - 2) ω v = 0 := by
    simpa only [show h - 3 + 1 = h - 2 by omega] using highest (h - 3) (by omega)
  have second : μ (h - 1) ω v = 0 := by
    simpa only [show h - 2 + 1 = h - 1 by omega] using highest (h - 2) (by omega)
  simp only [first, second, map_zero, mul_zero, zero_div, add_zero] at vacuumZero
  exact trace_eq_primary_of_vacuum_diagonal_zero e hv vacuumZero

include vir grades gradeOne hi primaryRange in
/-- On a weight-twelve primary, the Casimir pairing is minus the ordinary
grade-three trace, the coefficient at `q` in the c=48 one-point series. -/
theorem casimirTwelve_pair_eq_neg_trace (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (2 * 3 - 2 - j) (iP p) y))
    {v : V} (hv : v ∈ G.grade 12) (highest : ∀ r > (0 : ℤ), μ (r + 1) ω v = 0) :
    form (casimir F 12 iP b hs) v = -LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) := by
  let _ := b.finiteDimensional_of_finite
  rw [trace_eq_primary_of_highest vir grades gradeOne iP hi primaryRange translate hv
    (by decide) highest]
  exact casimir_pair_eq_neg_trace vir grades gradeOne iP hi primaryRange ⟨6, by decide⟩
    b hs pairing translate virAdj adjP hv

#print axioms casimirTwelve_pair_eq_neg_trace

/-- Transport the compression on `L₋₁ P₃` to `P₃`. The upward map is `L₋₁`
and the readout is the primary part of `L₁` divided by the Gram scalar six. -/
def projectedLevelOneZeroMode (split : (P × ℂ) ≃ₗ[ℂ] G.grade 3) (homega : ω ∈ G.grade 2)
    {h : ℤ} {v : V} (hv : v ∈ G.grade h) : Module.End ℂ P :=
  (6 : ℂ)⁻¹ •
    (LinearMap.fst ℂ P ℂ ∘ₗ split.symm.toLinearMap ∘ₗ G.modeBlock homega 4 3 ∘ₗ
      G.modeBlock hv 4 4 ∘ₗ G.modeBlock homega 3 4 ∘ₗ
      split.toLinearMap ∘ₗ LinearMap.inl ℂ P ℂ)

include gradeOne in
/-- Borcherds gives the level-one descendant compression. The translation term
comes from grade two and hence lies on the vacuum line of grade three. -/
theorem projectedLevelOneZeroMode_eq (translate : F.translation = μ 0 ω)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    {h : ℤ} {v : V} (hv : v ∈ G.grade h) (weightV : μ 1 ω v = (h : ℂ) • v)
    (highest : ∀ r > (0 : ℤ), μ (r + 1) ω v = 0) :
    projectedLevelOneZeroMode e (grades.conformal_span ▸ Submodule.mem_span_singleton_self ω) hv =
      (1 + (h : ℂ) * ((h : ℂ) - 1) / 6) • projectedZeroModeAt e hv := by
  let homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  let read : G.grade 3 →ₗ[ℂ] P := LinearMap.fst ℂ P ℂ ∘ₗ (e).symm.toLinearMap
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  have translateOmega : μ 0 ω ω = μ (-2) ω F.vacuum := by
    have create : μ (-1) ω F.vacuum = ω := F.creation ω
    have zeroVac : μ 0 ω F.vacuum = 0 := F.creativity ω 0 (by decide)
    simpa [central, create, zeroVac] using vir (-1) (-2) F.vacuum
  apply LinearMap.ext
  intro p
  let x := e (p, 0)
  have coeX : (x : V) = iP p := by simp [x, coords]
  have highestX : μ 2 ω (iP p) = 0 :=
    primary_highest vir grades gradeOne iP primaryRange p 1 (by decide)
  have memTwo : μ h v (iP p) ∈ G.grade 2 := by
    have memThree : iP p ∈ G.grade 3 := coeX ▸ x.property
    simpa only [show h + 3 - h - 1 = 2 by omega] using G.mode_mem hv memThree h
  rw [grades.conformal_span] at memTwo
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp memTwo
  let output := G.modeBlock homega 4 3 (G.modeBlock hv 4 4 (G.modeBlock homega 3 4 x))
  let base := G.modeBlock hv 3 3 x
  have move := C48MixedPrimaryTrace.levelOne_zeroMode_commute vir translate weightV highest
    (show μ 1 ω (iP p) = ((3 : ℤ) : ℂ) • iP p from weightThree p) highestX
  have splitOutput : output =
      (6 + (h : ℂ) * ((h : ℂ) - 1)) • base + e (0, ((h : ℂ) - 1) * c) := by
    apply Subtype.ext
    change μ 2 ω (μ (h + 4 - 4 - 1) v (μ 0 ω x)) =
      (6 + (h : ℂ) * ((h : ℂ) - 1)) • μ (h + 3 - 3 - 1) v x +
        (e (0, ((h : ℂ) - 1) * c) : V)
    rw [add_sub_cancel_right, add_sub_cancel_right, coeX, move, ← hc, map_smul,
      translateOmega, smul_smul, coords]
    norm_num
  change (6 : ℂ)⁻¹ • read output = (1 + (h : ℂ) * ((h : ℂ) - 1) / 6) • read base
  have readVac : read (e (0, ((h : ℂ) - 1) * c)) = 0 := by simp [read]
  rw [splitOutput, map_add, map_smul, readVac, add_zero]
  module

include gradeOne in
/-- At weight twelve the trace of the compressed descendant zero mode is
twenty-three times the full grade-three one-point trace. -/
theorem projectedLevelOneZeroMode_trace_twelve [FiniteDimensional ℂ P]
    (translate : F.translation = μ 0 ω)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    {v : V} (hv : v ∈ G.grade 12) (weightV : μ 1 ω v = (12 : ℂ) • v)
    (highest : ∀ r > (0 : ℤ), μ (r + 1) ω v = 0) :
    LinearMap.trace ℂ P
      (projectedLevelOneZeroMode e
        (grades.conformal_span ▸ Submodule.mem_span_singleton_self ω) hv) =
      23 * LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) := by
  rw [projectedLevelOneZeroMode_eq vir grades gradeOne iP hi primaryRange translate
    weightThree hv (by exact weightV) highest, map_smul,
    trace_eq_primary_of_highest vir grades gradeOne iP hi primaryRange translate hv
      (by decide) highest]
  norm_num [smul_eq_mul]

#print axioms projectedLevelOneZeroMode_eq
#print axioms projectedLevelOneZeroMode_trace_twelve

include vir grades gradeOne hi primaryRange in
/-- Höhn's trace-design vanishing on the orthogonal complement of the vacuum
descendants places the Casimir in their span when the grade-eight form is nondegenerate. -/
theorem casimirEight_mem_vacuum [FiniteDimensional ℂ (G.grade 8)]
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (2 * 3 - 2 - j) (iP p) y))
    (gradeNondegenerate : (form.restrict (G.grade 8)).Nondegenerate)
    (traceDesign : ∀ {v : V} (hv : v ∈ G.grade 8),
      (∀ w ∈ descendantLevel F ω F.vacuum 8, form w v = 0) →
      LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) = 0) :
    casimirEight F iP b hs ∈ descendantLevel F ω F.vacuum 8 := by
  let _ := b.finiteDimensional_of_finite
  let vacuum := descendantLevel F ω F.vacuum 8
  let W := vacuum.comap (G.grade 8).subtype
  let B := form.restrict (G.grade 8)
  have Bsymm : B.IsSymm := ⟨fun x y => grades.symmetric.eq x y⟩
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have hvac : F.vacuum ∈ G.grade 0 :=
    grades.vacuum_span ▸ Submodule.mem_span_singleton_self F.vacuum
  have word_eq (rs : List ℤ) : descendant F ω F.vacuum rs = vacuumWord F ω rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [descendant, vacuumWord, ih]
  have vacuumGrade : vacuum ≤ G.grade 8 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨rs, _, hsum, rfl⟩
    rw [word_eq, ← hsum]
    exact vacuumWord_mem_grade G homega hvac rs
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  have hP (p : P) : iP p ∈ G.grade 3 := by
    have h := (e (p, 0)).property
    simpa only [coords, zero_smul, add_zero] using h
  have hCasimir : casimirEight F iP b hs ∈ G.grade 8 := by
    unfold casimirEight casimir
    refine Submodule.sum_mem _ fun i _ => ?_
    exact G.mode_mem (hP (b i)) (hP (s.dualBasis hs b i)) (-3)
  let casimir : G.grade 8 := ⟨casimirEight F iP b hs, hCasimir⟩
  change casimir ∈ W
  rw [← B.orthogonal_orthogonal gradeNondegenerate Bsymm.isRefl W]
  intro v hv
  change form (v : V) (casimirEight F iP b hs) = 0
  rw [grades.symmetric.eq (v : V), casimirEight_pair_eq_neg_trace vir grades gradeOne iP hi
    primaryRange b hs pairing translate virAdj adjP v.property, neg_eq_zero]
  have orthogonal (w : V) (hw : w ∈ vacuum) : form w v = 0 :=
    hv ⟨w, vacuumGrade hw⟩ hw
  have ward (r t : ℤ) (hr : 0 < r) (ht : 0 < t) (hweight : r + t = 8) :
      form F.vacuum (μ (t + 1) ω (μ (r + 1) ω v)) = 0 := by
    have wordMem : descendant F ω F.vacuum [r, t] ∈ vacuum :=
      Submodule.subset_span ⟨[r, t], by simp [hr, ht], by simpa using hweight, rfl⟩
    have vanish := orthogonal _ wordMem
    rwa [descendant, descendant, descendant, virAdj r, virAdj t] at vanish
  have vacuumZero := zero_mode_vacuum_coordinate iP e coords
    (fun p => primary_highest vir grades gradeOne iP primaryRange p 3 (by decide))
    homega v.property (by decide) gradeOne grades.vacuum_span translate vir
    (form F.vacuum) grades.vacuum_norm
  have rowOne := ward 5 3 (by decide) (by decide) (by decide)
  have rowTwo := ward 6 2 (by decide) (by decide) (by decide)
  norm_num only at rowOne rowTwo
  norm_num [rowOne, rowTwo] at vacuumZero
  change LinearMap.trace ℂ P (projectedZeroModeAt e v.property) = 0
  rw [← trace_eq_primary_of_vacuum_diagonal_zero e v.property vacuumZero]
  exact traceDesign v.property orthogonal

#print axioms casimirEight_mem_vacuum

end

end D5.S3.VertexAlgebra.StateField.C48CasimirTrace
