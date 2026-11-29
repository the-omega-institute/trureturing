/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirTrace
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Even-weight grade-three primary Casimirs pair with the corresponding zero-mode traces. -/

import D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree
import D5.S3.VertexAlgebra.StateField.C48CrossingCoefficients
import D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace
import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryTrace
import D5.S3.VertexAlgebra.StateField.SkewSymmetry
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Batteries.Tactic.OpenPrivate

/-! The even-weight Casimir pairing on grade three, the trace-design vacuum
span, and the weight-twelve primary one-point coefficient. -/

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

private theorem skew_pair (h : ℤ) (symm : form.IsSymm) {a v z : V}
    (translation_pair : ∀ x, form (F.translation x) z = 0) :
    form z (μ (h - 1) a v) = (-1 : ℂ) ^ h * form (μ (h - 1) v a) z := by
  let term (j : ℕ) : V :=
    (((-1 : ℂ) ^ (h - 1 + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
      (F.translation ^ j) (μ (h - 1 + j) v a)
  obtain ⟨finite, skew⟩ := (SkewSymmetry.skew_symmetry F a v).1 (h - 1)
  change Function.HasFiniteSupport term at finite
  change μ (h - 1) a v = ∑ᶠ j, term j at skew
  rw [skew]
  change (form z).toAddMonoidHom (∑ᶠ j, term j) = _
  rw [(form z).toAddMonoidHom.map_finsum finite, finsum_eq_single _ 0]
  · simp only [term, Nat.cast_zero, add_zero, sub_add_cancel, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, Module.End.one_apply]
    change form z ((-1 : ℂ) ^ h • μ (h - 1) v a) = _
    rw [map_smul, smul_eq_mul, symm.eq z]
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

include vir grades gradeOne hi primaryRange in
private theorem projectedZeroModeAt_pair {h : ℤ} {v : V}
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (hv : v ∈ G.grade h) (p q : P) :
    form (μ (h - 1) v (iP p)) (iP q) = s (projectedZeroModeAt e hv p) q := by
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  let x := G.modeBlock hv 3 3 (e (p, 0))
  let z := (e).symm x
  have hx : (x : V) = μ (h - 1) v (iP p) := by
    change μ (h + 3 - 3 - 1) v (e (p, 0)) = _
    rw [add_sub_cancel_right, coords]
    simp
  have split : (x : V) = iP z.1 + z.2 • μ (-2) ω F.vacuum :=
    (congrArg Subtype.val ((e).apply_symm_apply x)).symm.trans (coords z)
  have vacuum_pair : form (μ (-2) ω F.vacuum) (iP q) = 0 := by
    rw [show (-2 : ℤ) = 1 - 3 by decide, virAdj,
      primary_highest vir grades gradeOne iP primaryRange q 3 (by decide), map_zero]
  change form (μ (h - 1) v (iP p)) (iP q) = s z.1 q
  rw [← hx, split, form.map_add₂, form.map_smul₂,
    vacuum_pair, smul_zero, add_zero, pairing]

include gradeOne in
/-- The odd-primary adjoint gives the minus sign. In skew symmetry, all positive
translation powers pair to zero with the dual primary. The trace diagonal
carries the parity sign. -/
theorem casimir_pair_eq_signed_trace {h : ℤ}
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (2 * 3 - 2 - j) (iP p) y))
    {v : V} (hv : v ∈ G.grade h) :
    form (casimir F h iP b hs) v =
      -((-1 : ℂ) ^ h) * LinearMap.trace ℂ P (projectedZeroModeAt e hv) := by
  have descendant_pair (r : ℤ) (hr : 0 < r) (x : V) (p : P) :
      form (μ (1 - r) ω x) (iP p) = 0 := by
    rw [virAdj, primary_highest vir grades gradeOne iP primaryRange p r hr, map_zero]
  have symm : s.IsSymm := ⟨fun x y => by rw [← pairing, ← pairing, grades.symmetric.eq]⟩
  have coordinate (p : P) (i : ι) : s p (s.dualBasis hs b i) = b.repr p i := by
    rw [← BilinForm.dualBasis_repr_apply hs, BilinForm.dualBasis_dualBasis hs symm]
  rw [casimir, BilinForm.sum_left, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [adjP, show (2 * 3 - 2 - (5 - h) : ℤ) = h - 1 by omega,
    skew_pair h grades.symmetric (fun x => by
      rw [translate]
      exact descendant_pair 1 (by decide) x _),
    projectedZeroModeAt_pair vir grades gradeOne iP hi primaryRange pairing virAdj hv,
    coordinate, Matrix.diag_apply, LinearMap.toMatrix_apply, neg_mul]

include gradeOne in
/-- For an even-weight state, the signed pairing is minus the primary trace. -/
theorem casimir_pair_eq_neg_trace {h : ℤ} (even : Even h)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (2 * 3 - 2 - j) (iP p) y))
    {v : V} (hv : v ∈ G.grade h) :
    form (casimir F h iP b hs) v = -LinearMap.trace ℂ P (projectedZeroModeAt e hv) := by
  simpa only [even.neg_one_zpow, neg_one_mul] using
    casimir_pair_eq_signed_trace vir grades gradeOne iP hi primaryRange
      b hs pairing translate virAdj adjP hv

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

#print axioms casimir_pair_eq_signed_trace
#print axioms casimir_pair_eq_neg_trace
#print axioms casimirEight_pair_eq_neg_trace

open C48VacuumWard (descendant descendantLevel vacuumWord vacuumWord_mem_grade
  zero_mode_vacuum_coordinate descendant_vacuum_eq_word central)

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
/-- For a primary of weight at least four, the vacuum-descendant diagonal
entry vanishes, so the grade-three trace equals the compressed primary trace. -/
theorem trace_eq_primary_of_highest [FiniteDimensional ℂ P]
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

include primaryRange in
private theorem primary_mem_grade_three (p : P) : iP p ∈ G.grade 3 := by
  obtain ⟨x, _, hx⟩ := Submodule.mem_map.mp (primaryRange ▸ LinearMap.mem_range_self iP p)
  rw [← hx]
  exact x.property

include primaryRange in
/-- The ordinary Casimir is homogeneous, including at the top vacuum mode. -/
theorem casimir_mem_grade (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (n : ℤ) :
    casimir F n iP b hs ∈ G.grade n := by
  unfold casimir
  refine Submodule.sum_mem _ fun i _ => ?_
  simpa only [show 3 + 3 - (5 - n) - 1 = n by omega] using
    G.mode_mem (primary_mem_grade_three iP primaryRange (b i))
      (primary_mem_grade_three iP primaryRange (s.dualBasis hs b i)) (5 - n)

/-- The ordinary conformal trace-design identity on grade three and the
graded Virasoro projection onto the vacuum module. -/
structure GradeThreeConformalTraceDesign (G : Grading F) (ω : V) (t : ℤ) where
  projection : V →ₗ[ℂ] V
  map_grade : ∀ {h : ℤ} {v : V}, v ∈ G.grade h → projection v ∈ G.grade h
  vacuum_image : ∀ {h : ℤ} {v : V}, v ∈ G.grade h →
    projection v ∈ descendantLevel F ω F.vacuum h
  fix_vacuum : projection F.vacuum = F.vacuum
  idempotent : ∀ v, projection (projection v) = projection v
  commute_positive : ∀ r > (0 : ℤ), ∀ v, μ (r + 1) ω (projection v) = projection (μ (r + 1) ω v)
  trace_eq : ∀ {h : ℤ} {v : V} (hv : v ∈ G.grade h), 0 ≤ h → h ≤ t →
    LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) =
      LinearMap.trace ℂ (G.grade 3) (G.modeBlock (map_grade hv) 3 3)

include grades in
private theorem trace_zero_of_orthogonal {t h : ℤ}
    (design : GradeThreeConformalTraceDesign G ω t)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (nondegenerate : (form.restrict (G.grade h)).Nondegenerate)
    {v : V} (hv : v ∈ G.grade h) (h0 : 0 ≤ h) (ht : h ≤ t)
    (orthogonal : ∀ w ∈ descendantLevel F ω F.vacuum h, form w v = 0) :
    LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) = 0 := by
  let π := design.projection
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have word (rs : List ℤ) (positive : ∀ r ∈ rs, 0 < r)
      (x : V) (hx : x ∈ G.grade rs.sum) (hker : π x = 0) :
      form (descendant F ω F.vacuum rs) x = 0 := by
    induction rs generalizing x with
    | nil =>
      rw [List.sum_nil, grades.vacuum_span] at hx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
      rw [← hc, map_smul, show π F.vacuum = F.vacuum from design.fix_vacuum, hc] at hker
      rw [hker, map_zero]
    | cons r rs ih =>
      rw [descendant, virAdj]
      apply ih (fun j hj => positive j (List.mem_cons_of_mem _ hj))
      · simpa only [List.sum_cons, show 2 + (r + rs.sum) - (r + 1) - 1 = rs.sum by omega]
          using G.mode_mem homega hx (r + 1)
      · exact (design.commute_positive r (positive r (by simp)) x).symm.trans
          (by rw [hker, map_zero])
  have kernelOrthogonal {x : V} (hx : x ∈ G.grade h) (hker : π x = 0) :
      ∀ w ∈ descendantLevel F ω F.vacuum h, form w x = 0 := by
    change descendantLevel F ω F.vacuum h ≤ LinearMap.ker (form.flip x)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨rs, hp, hw, rfl⟩
    exact word rs hp x (hw ▸ hx) hker
  have subKer (x : V) : π (x - π x) = 0 := by
    rw [map_sub, show π (π x) = π x from design.idempotent x, sub_self]
  let y : G.grade h := ⟨π v, design.map_grade hv⟩
  have hy : y = 0 := by
    apply nondegenerate.1
    intro u
    change form (π v) (u : V) = 0
    have readU := kernelOrthogonal ((G.grade h).sub_mem u.property (design.map_grade u.property))
      (subKer u) _ (design.vacuum_image hv)
    have readV := kernelOrthogonal ((G.grade h).sub_mem hv (design.map_grade hv))
      (subKer v) _ (design.vacuum_image u.property)
    simp only [map_sub, sub_eq_zero] at readU readV
    rw [readU, grades.symmetric.eq (π v), ← readV, orthogonal _ (design.vacuum_image u.property)]
  have hvzero : π v = 0 := congrArg Subtype.val hy
  rw [design.trace_eq hv h0 ht, ← G.zeroModeTrace_eq (design.map_grade hv)]
  change G.zeroModeTrace h (π v) = 0
  rw [hvzero, map_zero]

include vir grades gradeOne hi primaryRange in
private theorem trace_eq_primary_of_vacuum_orthogonal [FiniteDimensional ℂ P]
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    {h : ℤ} {v : V} (hv : v ∈ G.grade h) (hh : 4 ≤ h)
    (orthogonal : ∀ w ∈ descendantLevel F ω F.vacuum h, form w v = 0) :
    LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) =
      LinearMap.trace ℂ P (projectedZeroModeAt e hv) := by
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have ward (r t : ℤ) (hr : 0 < r) (ht : 0 < t) (hweight : r + t = h) :
      form F.vacuum (μ (t + 1) ω (μ (r + 1) ω v)) = 0 := by
    have wordMem : descendant F ω F.vacuum [r, t] ∈ descendantLevel F ω F.vacuum h :=
      Submodule.subset_span ⟨[r, t], by simp [hr, ht], by simpa using hweight, rfl⟩
    have vanish := orthogonal _ wordMem
    rwa [descendant, descendant, descendant, virAdj r, virAdj t] at vanish
  have vacuumZero := zero_mode_vacuum_coordinate iP e (splitOfRange vir grades iP hi primaryRange).property
    (fun p => primary_highest vir grades gradeOne iP primaryRange p 3 (by decide))
    homega hv hh gradeOne grades.vacuum_span translate vir
    (form F.vacuum) grades.vacuum_norm
  have rowOne : form F.vacuum (μ 4 ω (μ (h - 2) ω v)) = 0 := by
    simpa only [show h - 3 + 1 = h - 2 by omega, show (3 : ℤ) + 1 = 4 by decide] using
      ward (h - 3) 3 (by omega) (by decide) (by omega)
  have rowTwo : form F.vacuum (μ 3 ω (μ (h - 1) ω v)) = 0 := by
    simpa only [show h - 2 + 1 = h - 1 by omega, show (2 : ℤ) + 1 = 3 by decide] using
      ward (h - 2) 2 (by omega) (by decide) (by omega)
  simp only [rowOne, rowTwo, mul_zero, zero_div, add_zero] at vacuumZero
  exact trace_eq_primary_of_vacuum_diagonal_zero e hv vacuumZero

include vir grades gradeOne hi primaryRange in
/-- Höhn's trace-design vanishing on the orthogonal complement of the vacuum
descendants places the Casimir in their span. -/
theorem casimir_mem_vacuum_of_trace_vanishing {h : ℤ} [FiniteDimensional ℂ (G.grade h)]
    (hh : 4 ≤ h)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (2 * 3 - 2 - j) (iP p) y))
    (gradeNondegenerate : (form.restrict (G.grade h)).Nondegenerate)
    (traceDesign : ∀ {v : V} (hv : v ∈ G.grade h),
      (∀ w ∈ descendantLevel F ω F.vacuum h, form w v = 0) →
      LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) = 0) :
    casimir F h iP b hs ∈ descendantLevel F ω F.vacuum h := by
  let _ := b.finiteDimensional_of_finite
  let vacuum := descendantLevel F ω F.vacuum h
  let W := vacuum.comap (G.grade h).subtype
  let B := form.restrict (G.grade h)
  have Bsymm : B.IsSymm := ⟨fun x y => grades.symmetric.eq x y⟩
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have hvac : F.vacuum ∈ G.grade 0 :=
    grades.vacuum_span ▸ Submodule.mem_span_singleton_self F.vacuum
  have vacuumGrade : vacuum ≤ G.grade h := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨rs, _, hsum, rfl⟩
    rw [descendant_vacuum_eq_word, ← hsum]
    exact vacuumWord_mem_grade G homega hvac rs
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  let k : G.grade h := ⟨casimir F h iP b hs, casimir_mem_grade iP primaryRange b hs h⟩
  change k ∈ W
  rw [← B.orthogonal_orthogonal gradeNondegenerate Bsymm.isRefl W]
  intro v hv
  change form (v : V) (casimir F h iP b hs) = 0
  rw [grades.symmetric.eq (v : V),
    casimir_pair_eq_signed_trace vir grades gradeOne iP hi primaryRange b hs pairing
      translate virAdj adjP v.property, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (zpow_ne_zero _ (by norm_num)))]
  have orthogonal (w : V) (hw : w ∈ vacuum) : form w v = 0 :=
    hv ⟨w, vacuumGrade hw⟩ hw
  change LinearMap.trace ℂ P (projectedZeroModeAt e v.property) = 0
  rw [← trace_eq_primary_of_vacuum_orthogonal vir grades gradeOne iP hi primaryRange
    translate virAdj v.property hh orthogonal]
  exact traceDesign v.property orthogonal

include vir grades gradeOne hi primaryRange in
/-- Conformal trace design puts each tested Casimir of weight at least four
in the Virasoro vacuum module. -/
theorem casimir_mem_vacuum_of_trace_design {h t : ℤ} [FiniteDimensional ℂ (G.grade h)]
    (hh : 4 ≤ h) (ht : h ≤ t)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (2 * 3 - 2 - j) (iP p) y))
    (nondegenerate : (form.restrict (G.grade h)).Nondegenerate)
    (design : GradeThreeConformalTraceDesign G ω t) :
    casimir F h iP b hs ∈ descendantLevel F ω F.vacuum h :=
  casimir_mem_vacuum_of_trace_vanishing vir grades gradeOne iP hi primaryRange hh b hs
    pairing translate virAdj adjP nondegenerate
    (fun hv => trace_zero_of_orthogonal grades design virAdj nondegenerate hv (by omega) ht)

include vir grades gradeOne hi primaryRange in
/-- The trace-design vacuum-span argument at weight eight. -/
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
    casimirEight F iP b hs ∈ descendantLevel F ω F.vacuum 8 :=
  casimir_mem_vacuum_of_trace_vanishing vir grades gradeOne iP hi primaryRange
    (by decide) b hs pairing translate virAdj adjP gradeNondegenerate traceDesign

#print axioms casimir_mem_vacuum_of_trace_vanishing
#print axioms casimir_mem_vacuum_of_trace_design
#print axioms casimirEight_mem_vacuum

section Ward

open C48VacuumWard (positiveWord wardFactor vacuumGram)
open C48MixedPrimaryTrace (primary_commutator translation_mode_of_conformal)

variable (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)

variable (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)

include vir grades gradeOne primaryRange translate weightThree in
/-- A positive Virasoro mode lowers the ordinary Casimir with its Ward coefficient. -/
theorem virasoro_casimir (n m : ℤ) (hm : 0 < m) :
    μ (m + 1) ω (casimir F n iP b hs) =
      ((n + 2 * m - 3 : ℤ) : ℂ) • casimir F (n - m) iP b hs := by
  unfold casimir
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have step := primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω (iP (b i)) = F.translation (iP (b i)) by rw [translate])
    (h := 3) (weightThree (b i))
    (primary_highest vir grades gradeOne iP primaryRange (b i)) m (5 - n)
    (iP (s.dualBasis hs b i))
  rw [primary_highest vir grades gradeOne iP primaryRange _ m hm, map_zero, sub_zero,
    show (m + 1) * (3 - 1) - (5 - n) = n + 2 * m - 3 by omega,
    show m + (5 - n) = 5 - (n - m) by omega] at step
  exact step

include vir grades gradeOne primaryRange translate weightThree in
private theorem casimir_weight (n : ℤ) :
    μ 1 ω (casimir F n iP b hs) = (n : ℂ) • casimir F n iP b hs := by
  unfold casimir
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have step := primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω (iP (b i)) = F.translation (iP (b i)) by rw [translate])
    (h := 3) (weightThree (b i))
    (primary_highest vir grades gradeOne iP primaryRange (b i)) 0 (5 - n)
    (iP (s.dualBasis hs b i))
  rw [zero_add, zero_add, weightThree, map_smul] at step
  rw [show 1 * (3 - 1) - (5 - n) = n - 3 by omega, Int.cast_sub] at step
  rw [sub_eq_iff_eq_add] at step
  rw [step]
  push_cast
  module

variable (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
  (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
    form x (modesOfStateField F.stateField (r + 1) ω y))
  (adjP : ∀ (p : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (2 * 3 - 2 - j) (iP p) y))

include grades primaryRange pairing adjP in
/-- The odd primary adjoint and creation fix the sign of the vacuum Casimir. -/
theorem casimir_zero :
    casimir F 0 iP b hs = -(Fintype.card ι : ℂ) • F.vacuum := by
  have h := casimir_mem_grade iP primaryRange b hs 0
  rw [grades.vacuum_span] at h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have creation (p : P) : μ (-1) (iP p) F.vacuum = iP p := F.creation _
  have top : form (casimir F 0 iP b hs) F.vacuum = -(Fintype.card ι : ℂ) := by
    rw [casimir, BilinForm.sum_left]
    simp only [adjP, show (2 * 3 - 2 - (5 - 0) : ℤ) = -1 by decide, creation, pairing,
      BilinForm.apply_dualBasis_left, ite_true, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← ha, form.map_smul₂, smul_eq_mul, grades.vacuum_norm, mul_one] at top
  rw [← ha, top]

include virAdj in
private theorem vacuumWord_adjoint (rs : List ℤ) (v : V) :
    form (vacuumWord F ω rs) v = form F.vacuum (positiveWord F ω rs v) := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih => rw [vacuumWord, virAdj, ih, positiveWord, LinearMap.comp_apply]

include vir grades gradeOne primaryRange translate weightThree in
private theorem positiveWord_casimir (rs : List ℤ) (valid : ∀ r ∈ rs, 0 < r) (n : ℤ) :
    positiveWord F ω rs (casimir F n iP b hs) =
      (wardFactor 3 (5 - n) rs : ℂ) • casimir F (n - rs.sum) iP b hs := by
  induction rs generalizing n with
  | nil => simp [positiveWord, wardFactor]
  | cons r rs ih =>
    rw [positiveWord, LinearMap.comp_apply,
      virasoro_casimir vir grades gradeOne iP primaryRange b hs translate weightThree
        n r (valid r (by simp)),
      map_smul, ih (fun t ht => valid t (by simp [ht])), wardFactor, List.sum_cons,
      Int.cast_mul, smul_smul]
    rw [show 5 - (n - r) = r + (5 - n) by omega,
      show n - r - rs.sum = n - (r + rs.sum) by omega,
      show (r + 1) * (3 - 1) - (5 - n) = n + 2 * r - 3 by omega]

include vir grades gradeOne primaryRange translate weightThree pairing virAdj adjP in
/-- The Gram right-hand side is the actual pairing with an adjoint vacuum word. -/
theorem vacuumWord_pair_casimir (rs : List ℤ) (valid : ∀ r ∈ rs, 0 < r) :
    form (vacuumWord F ω rs) (casimir F rs.sum iP b hs) =
      -(Fintype.card ι : ℂ) * (wardFactor 3 (5 - rs.sum) rs : ℂ) := by
  rw [vacuumWord_adjoint virAdj,
    positiveWord_casimir vir grades gradeOne iP primaryRange b hs translate weightThree rs valid,
    sub_self, casimir_zero grades iP primaryRange b hs pairing adjP, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, grades.vacuum_norm, mul_one, mul_comm]

#print axioms virasoro_casimir
#print axioms casimir_zero
#print axioms vacuumWord_pair_casimir

end Ward

section Projection

open C48VacuumWard (vacuumGram wardFactor)

/-- The ordered weight-twelve vacuum words, indexed by descending partitions
with parts at least two. -/
def vacuumWordTwelve (i : Fin 21) : List ℤ :=
  ![[12], [10, 2], [9, 3], [8, 4], [8, 2, 2], [7, 5], [7, 3, 2],
    [6, 6], [6, 4, 2], [6, 3, 3], [6, 2, 2, 2], [5, 5, 2], [5, 4, 3],
    [5, 3, 2, 2], [4, 4, 4], [4, 4, 2, 2], [4, 3, 3, 2], [4, 2, 2, 2, 2],
    [3, 3, 3, 3], [3, 3, 2, 2, 2], [2, 2, 2, 2, 2, 2]] i

/-- Rational coordinates of the vacuum component of the ordinary Casimir. -/
def vacuumCoeffTwelve (i : Fin 21) : ℚ :=
  ![-3379349881324 / 22679103, -53104744751083 / 1995761064,
    -401430148423331 / 23949132768, -29799374953967 / 2661014752,
    -5092659362315 / 1995761064, -75433169521 / 7559701, -13600617500425 / 3991522128,
    -2170806179479 / 498940266, -199979602430 / 83156711, -4535279999113 / 3991522128,
    -267609986495 / 1496820798, -813679879731 / 665253688, -305236407493 / 166313422,
    -101925877684 / 249470133, -1292483490081 / 5322029504, -432573460675 / 2661014752,
    -815894967213 / 2661014752, -51635152757 / 4354387776, -577003615237 / 23949132768,
    -534724767395 / 23949132768, -30575327857 / 179618495760] i

private def wardTwelve (i : Fin 21) : ℤ :=
  -42987519 * wardFactor 3 (-7) (vacuumWordTwelve i)

private theorem word_twelve_weight : ∀ i : Fin 21, (vacuumWordTwelve i).sum = 12 := by
  decide +kernel

private theorem word_twelve_valid (i : Fin 21) : ∀ r ∈ vacuumWordTwelve i, 1 < r := by
  have check : ∀ j : Fin 21, (vacuumWordTwelve j).all (fun r => decide (1 < r)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using check i

include vir in
/-- The twenty-one listed words span the full Virasoro vacuum level at weight twelve. -/
theorem descendantLevel_twelve_eq_word_span :
    descendantLevel F ω F.vacuum 12 = Submodule.span ℂ
      (Set.range fun i => vacuumWord F ω (vacuumWordTwelve i)) := by
  apply C48VacuumWard.descendantLevel_eq_span_word_family vir vacuumWordTwelve
    word_twelve_valid word_twelve_weight
  intro rs hp ho hs
  have mem := C48VacuumWard.mem_vacuumCompositions_of_sum 6 rs hp (by omega)
  rw [hs] at mem
  have cert : (C48VacuumWard.vacuumCompositions 6 12).all
      (fun ts => !decide (ts.Pairwise (· ≥ ·)) ||
        (List.ofFn vacuumWordTwelve).contains ts) = true := by
    decide +kernel
  have covered := List.all_eq_true.mp cert rs mem
  simpa only [ho, decide_true, Bool.not_true, Bool.false_or, List.contains_iff_mem,
    List.mem_ofFn'] using covered

private def lowerVacuumWords (n : Fin 12) : List (List ℤ) :=
  (C48VacuumWard.vacuumCompositions 5 n.val).filter
    (fun rs => decide (rs.Pairwise (· ≥ ·)))

private def lowerVacuumWord (n : Fin 12) (i : Fin (lowerVacuumWords n).length) : List ℤ :=
  (lowerVacuumWords n).get i

private theorem lower_word_valid (n : Fin 12) (i : Fin (lowerVacuumWords n).length) :
    ∀ r ∈ lowerVacuumWord n i, 1 < r := by
  have check : ∀ (k : Fin 12) (j : Fin (lowerVacuumWords k).length),
      (lowerVacuumWord k j).all (fun r => decide (1 < r)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using check n i

private theorem lower_word_weight : ∀ (n : Fin 12) (i : Fin (lowerVacuumWords n).length),
    (lowerVacuumWord n i).sum = (n.val : ℤ) := by
  decide +kernel

include vir in
private theorem descendantLevel_lower_eq_word_span (n : Fin 12) :
    descendantLevel F ω F.vacuum (n.val : ℤ) = Submodule.span ℂ
      (Set.range fun i => vacuumWord F ω (lowerVacuumWord n i)) := by
  apply C48VacuumWard.descendantLevel_eq_span_word_family vir (lowerVacuumWord n)
    (lower_word_valid n) (lower_word_weight n)
  intro rs hp ho hs
  have mem := C48VacuumWard.mem_vacuumCompositions_of_sum 5 rs hp (by have := n.isLt; omega)
  rw [hs, Int.toNat_natCast] at mem
  exact List.get_of_mem (List.mem_filter.mpr ⟨mem, decide_eq_true ho⟩)

/-- Eliminate the first column below its pivot, then keep the trailing block. -/
private def gramSchur {n : ℕ} (a : Vector (Vector ℚ (n + 1)) (n + 1)) :
    Vector (Vector ℚ n) n :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (a.get i.succ).get j.succ - (a.get i.succ).get 0 / (a.get 0).get 0 *
      (a.get 0).get j.succ

private theorem vector_get_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

private def gramPivotsNonzero : {n : ℕ} → Vector (Vector ℚ n) n → Bool
  | 0, _ => true
  | _ + 1, a =>
    decide ((a.get 0).get 0 ≠ 0) && gramPivotsNonzero (gramSchur a)

/-- Nonzero rational pivots certify that the matrix has trivial kernel over ℂ. -/
private theorem gramPivotsNonzero_sound {n : ℕ} (a : Vector (Vector ℚ n) n)
    (pivots : gramPivotsNonzero a = true) (x : Fin n → ℂ)
    (hx : ∀ i, (∑ j, ((a.get i).get j : ℂ) * x j) = 0) : x = 0 := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    have h := Bool.and_eq_true_iff.mp pivots
    have hp : ((a.get 0).get 0 : ℂ) ≠ 0 := by
      exact_mod_cast (of_decide_eq_true h.1 : (a.get 0).get 0 ≠ 0)
    have head := hx 0
    rw [Fin.sum_univ_succ] at head
    have tail : (fun j : Fin n => x j.succ) = 0 := by
      apply ih (gramSchur a) h.2
      intro i
      have row := hx i.succ
      rw [Fin.sum_univ_succ] at row
      simp only [gramSchur, vector_get_ofFn, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
        sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      let factor : ℂ := ((a.get i.succ).get 0 : ℂ) / ((a.get 0).get 0 : ℂ)
      have cancel : factor * ((a.get 0).get 0 : ℂ) = ((a.get i.succ).get 0 : ℂ) :=
        div_mul_cancel₀ _ hp
      linear_combination row - factor * head + x 0 * cancel
    have htail (j : Fin n) : x j.succ = 0 := congrFun tail j
    simp only [htail, mul_zero, Finset.sum_const_zero, add_zero] at head
    funext j
    exact Fin.cases ((mul_eq_zero.mp head).resolve_left hp) htail j

open C48VacuumWard (primaryWords primaryGram)

/-- The rational Gram block on all descending positive words at level `d`. -/
def primaryGramBlock (h d : ℕ) :
    Vector (Vector ℚ (primaryWords d).length) (primaryWords d).length :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (primaryGram (h : ℤ) ((primaryWords d).get i) ((primaryWords d).get j) : ℚ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
-- Evaluate the integer word recurrences and all rational Schur pivots in the kernel.
private theorem primary_gram_certificate :
    ∀ h d : Fin 9, h.val + d.val ≤ 8 →
      gramPivotsNonzero (primaryGramBlock (3 + h.val) d.val) = true := by
  decide +kernel

/-- Every c=48 primary Gram block for `3 ≤ h` and `h + d ≤ 11` has
trivial kernel over `ℂ`. The pivots are evaluated over the rationals. -/
theorem primaryGramBlock_trivial_kernel (h d : ℕ) (hh : 3 ≤ h) (hd : h + d ≤ 11)
    (a : Fin (primaryWords d).length → ℂ)
    (row : ∀ i, (∑ j, (primaryGram (h : ℤ)
      ((primaryWords d).get i) ((primaryWords d).get j) : ℂ) * a j) = 0) :
    a = 0 := by
  let k : Fin 9 := ⟨h - 3, by omega⟩
  let l : Fin 9 := ⟨d, by omega⟩
  have cert := primary_gram_certificate k l (by dsimp [k, l]; omega)
  have hval : 3 + k.val = h := by dsimp [k]; omega
  rw [hval] at cert
  refine gramPivotsNonzero_sound (primaryGramBlock h d) cert a ?_
  simpa only [primaryGramBlock, vector_get_ofFn, Rat.cast_intCast] using row

#print axioms primary_gram_certificate
#print axioms primaryGramBlock_trivial_kernel

private def lowerVacuumGram (n : Fin 12) :
    Vector (Vector ℚ (lowerVacuumWords n).length) (lowerVacuumWords n).length :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (vacuumGram (lowerVacuumWord n i) (lowerVacuumWord n j) : ℚ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel reduction computes the Gram entries and the rational pivots of each block.
private theorem lower_vacuum_gram_certificate :
    ∀ n : Fin 12, gramPivotsNonzero (lowerVacuumGram n) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel reduction evaluates all 441 entries of the Virasoro Gram matrix.
private theorem gram_twelve_certificate :
    ∀ i : Fin 21, (∑ j : Fin 21,
      (vacuumGram (vacuumWordTwelve i) (vacuumWordTwelve j) : ℚ) * vacuumCoeffTwelve j) =
      (wardTwelve i : ℚ) := by
  decide +kernel

private theorem square_twelve_certificate :
    (∑ i : Fin 21, vacuumCoeffTwelve i * (wardTwelve i : ℚ)) =
      4863602296470227101155 / 3685616 := by
  decide +kernel

variable (F ω) in
/-- The actual vacuum component represented by the checked Gram coordinates. -/
def vacuumProjectionTwelve : V :=
  ∑ i : Fin 21, (vacuumCoeffTwelve i : ℂ) • vacuumWord F ω (vacuumWordTwelve i)

variable (F ω) in
/-- The component of the weight-twelve Casimir orthogonal to the vacuum words. -/
def casimirResidualTwelve (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (iP : P →ₗ[ℂ] V) : V :=
  casimir F 12 iP b hs - vacuumProjectionTwelve F ω

private theorem vacuumProjectionTwelve_mem_span :
    vacuumProjectionTwelve F ω ∈
      Submodule.span ℂ (Set.range fun i => vacuumWord F ω (vacuumWordTwelve i)) := by
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

include grades in
private theorem vacuumProjectionTwelve_mem_grade : vacuumProjectionTwelve F ω ∈ G.grade 12 := by
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have hvac : F.vacuum ∈ G.grade 0 :=
    grades.vacuum_span ▸ Submodule.mem_span_singleton_self F.vacuum
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rw [← word_twelve_weight i]
  exact vacuumWord_mem_grade G homega hvac _

variable (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
  (dim : Fintype.card ι = 42987519)
  (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)
  (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
  (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
    form x (modesOfStateField F.stateField (r + 1) ω y))
  (adjP : ∀ (p : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (2 * 3 - 2 - j) (iP p) y))

include vir grades virAdj in
/-- The invariant form is nondegenerate on every vacuum level below weight twelve. -/
theorem vacuumLevel_nondegenerate_below_twelve (n : ℤ) (h0 : 0 ≤ n) (h12 : n < 12) :
    (form.restrict (descendantLevel F ω F.vacuum n)).Nondegenerate := by
  let k : Fin 12 := ⟨n.toNat, by omega⟩
  have hk : (k.val : ℤ) = n := Int.toNat_of_nonneg h0
  rw [← hk, descendantLevel_lower_eq_word_span vir k]
  let v (i : Fin (lowerVacuumWords k).length) := vacuumWord F ω (lowerVacuumWord k i)
  let S := Submodule.span ℂ (Set.range v)
  have adj (r : ℤ) (x : V) :
      form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x := by
    rw [grades.symmetric.eq F.vacuum, virAdj, grades.symmetric.eq x]
  have trivial (x : S) (orth : ∀ y : S, form (y : V) x = 0) : x = 0 := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp x.property
    have row (i : Fin (lowerVacuumWords k).length) : (∑ j,
        (((lowerVacuumGram k).get i).get j : ℂ) * c j) = 0 := by
      have h := orth ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
      change form (v i) (x : V) = 0 at h
      rw [← hc, map_sum] at h
      simp only [map_smul, smul_eq_mul, v] at h
      simp_rw [vacuumWord_adjoint virAdj, C48VacuumWard.vacuumGram_eq_pairing
        grades.vacuum_norm adj vir _ _ (lower_word_valid k _)] at h
      simpa only [lowerVacuumGram, vector_get_ofFn, Rat.cast_intCast, mul_comm] using h
    have hz := gramPivotsNonzero_sound _ (lower_vacuum_gram_certificate k) c row
    apply Subtype.ext
    simpa [hz] using hc.symm
  change (form.restrict S).Nondegenerate
  exact ⟨fun x h => trivial x (fun y => (grades.symmetric.eq (y : V) x).trans (h y)),
    trivial⟩

/-- The level-`d` descendants of the states in a submodule of heads. -/
noncomputable def primaryDescendantBlock (F : StateFieldVertexAlgebra V) (ω : V)
    (U : Submodule ℂ V) (d : ℕ) : Submodule ℂ V :=
  ⨆ b : U, descendantLevel F ω (b : V) d

private noncomputable def descendantMap (F : StateFieldVertexAlgebra V) (ω : V) :
    List ℤ → V →ₗ[ℂ] V
  | [] => LinearMap.id
  | r :: rs => (modesOfStateField F.stateField (1 - r) ω).comp (descendantMap F ω rs)

@[simp] private theorem descendantMap_apply (rs : List ℤ) (x : V) :
    descendantMap F ω rs x = descendant F ω x rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [descendantMap, descendant, ih]

include vir in
/-- Nondegeneracy of the form on a subspace of weight-`h` primaries propagates
to its entire level-`d` descendant block through grade eleven. -/
theorem primaryDescendantBlock_nondegenerate {U : Submodule ℂ V}
    (h d : ℕ) (hh : 3 ≤ h) (hd : h + d ≤ 11)
    (symm : form.IsSymm) (heads : (form.restrict U).Nondegenerate)
    (highest : ∀ x ∈ U, ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (energy : ∀ x ∈ U, μ 1 ω x = (h : ℂ) • x)
    (adj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    : (form.restrict (primaryDescendantBlock F ω U d)).Nondegenerate := by
  classical
  let ι := Fin (primaryWords d).length
  let w (j : ι) : List ℤ := (primaryWords d).get j
  let Φ : (ι → U) →ₗ[ℂ] V :=
    ∑ j : ι, (descendantMap F ω (w j)).comp (U.subtype.comp (LinearMap.proj j))
  have Φ_apply (a : ι → U) : Φ a = ∑ j : ι, descendant F ω (a j : V) (w j) := by
    simp [Φ, LinearMap.sum_apply]
  have span_le : primaryDescendantBlock F ω U d ≤ LinearMap.range Φ := by
    refine iSup_le fun b => ?_
    rw [C48VacuumWard.descendantLevel_eq_primaryWords_span vir]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j b, ?_⟩
    change Φ (Pi.single j b) = descendant F ω (b : V) (w j)
    rw [Φ_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      rw [Pi.single_eq_of_ne hne]
      simpa only [Submodule.coe_zero, descendantMap_apply] using map_zero (descendantMap F ω (w i))
    · simp
  let S := primaryDescendantBlock F ω U d
  have trivial (v : S) (orth : ∀ y : S, form (y : V) v = 0) : v = 0 := by
    obtain ⟨a, ha⟩ := span_le v.property
    rw [Φ_apply] at ha
    have vanishes (b : U) (i : ι) : (∑ j : ι, (primaryGram (h : ℤ) (w i) (w j) : ℂ) *
        form (b : V) (a j : V)) = 0 := by
      have mem : descendant F ω (b : V) (w i) ∈ S :=
        Submodule.mem_iSup_of_mem b (by
          rw [C48VacuumWard.descendantLevel_eq_primaryWords_span vir]
          exact Submodule.subset_span ⟨i, rfl⟩)
      have pair := orth ⟨_, mem⟩
      change form (descendant F ω (b : V) (w i)) (v : V) = 0 at pair
      rw [← ha, map_sum] at pair
      convert pair using 1
      apply Finset.sum_congr rfl
      intro j _
      have valid : ∀ t ∈ w j, 0 < t :=
        ((C48VacuumWard.mem_primaryWords_iff d (w j)).mp (List.get_mem ..)).1
      have weight : μ 1 ω (a j : V) = ((h : ℤ) : ℂ) • (a j : V) := by
        simpa using energy (a j) (a j).property
      exact (C48VacuumWard.descendant_pair_eq_primaryGram vir adj
        (highest b b.property) (highest (a j) (a j).property) weight _ _ valid).symm
    have coeff (j : ι) (b : U) : form (b : V) (a j : V) = 0 :=
      congrFun (primaryGramBlock_trivial_kernel h d hh hd _ (vanishes b)) j
    have zero (j : ι) : a j = 0 := heads.2 _ fun b => coeff j b
    apply Subtype.ext
    simpa only [zero, Submodule.coe_zero, ← descendantMap_apply, map_zero,
      Finset.sum_const_zero] using ha.symm
  change (form.restrict S).Nondegenerate
  exact ⟨fun v orth => trivial v fun y => (symm.eq (y : V) v).trans (orth y), trivial⟩

#print axioms primaryDescendantBlock_nondegenerate

include vir in
/-- Descendant spans of highest-weight heads of distinct weights are orthogonal. -/
theorem descendantLevels_orthogonal {a b : V} {g h : ℤ}
    (adj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (ha : ∀ m > (0 : ℤ), μ (m + 1) ω a = 0)
    (hb : ∀ m > (0 : ℤ), μ (m + 1) ω b = 0)
    (wa : μ 1 ω a = (g : ℂ) • a) (wb : μ 1 ω b = (h : ℂ) • b) (hne : g ≠ h)
    (leftLevel rightLevel : ℤ) :
    descendantLevel F ω b rightLevel ≤ form.orthogonal (descendantLevel F ω a leftLevel) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨ts, valid, _, rfl⟩
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro x hx
  suffices x ∈ (form.flip (descendant F ω b ts)).ker from this
  exact (Submodule.span_le.mpr (by
    rintro _ ⟨rs, _, _, rfl⟩
    exact LinearMap.mem_ker.mpr
      (C48VacuumWard.descendant_pair_zero_of_ne_head_weights vir adj
        ha hb wa wb hne rs ts valid))) hx

include vir grades virAdj in
private theorem vacuumWord_pair_projectionTwelve (i : Fin 21) :
    form (vacuumWord F ω (vacuumWordTwelve i)) (vacuumProjectionTwelve F ω) =
      (wardTwelve i : ℂ) := by
  have adj (r : ℤ) (x : V) :
      form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x := by
    rw [grades.symmetric.eq F.vacuum, virAdj, grades.symmetric.eq x]
  rw [vacuumProjectionTwelve, map_sum]
  simp_rw [map_smul, smul_eq_mul, vacuumWord_adjoint virAdj,
    C48VacuumWard.vacuumGram_eq_pairing grades.vacuum_norm adj vir _
      (vacuumWordTwelve _) (word_twelve_valid _), mul_comm (vacuumCoeffTwelve _ : ℂ)]
  exact_mod_cast gram_twelve_certificate i

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The checked coordinates give a vacuum vector whose difference from the
actual Casimir is orthogonal to the entire span of the listed words. -/
theorem casimirTwelve_vacuumProjection :
    vacuumProjectionTwelve F ω ∈
      Submodule.span ℂ (Set.range fun i => vacuumWord F ω (vacuumWordTwelve i)) ∧
    ∀ w ∈ Submodule.span ℂ (Set.range fun i => vacuumWord F ω (vacuumWordTwelve i)),
      form w (casimirResidualTwelve F ω b hs iP) = 0 := by
  refine ⟨vacuumProjectionTwelve_mem_span, ?_⟩
  change _ ≤ LinearMap.ker (form.flip (casimirResidualTwelve F ω b hs iP))
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change form (vacuumWord F ω (vacuumWordTwelve i)) (casimirResidualTwelve F ω b hs iP) = 0
  have hc := vacuumWord_pair_casimir vir grades gradeOne iP primaryRange b hs translate
    weightThree pairing virAdj adjP (vacuumWordTwelve i) (fun r hr => by
      have := word_twelve_valid i r hr
      omega)
  rw [word_twelve_weight i, dim] at hc
  rw [casimirResidualTwelve, map_sub, hc, vacuumWord_pair_projectionTwelve vir grades virAdj]
  norm_num [wardTwelve, Int.cast_mul]

include vir grades virAdj in
/-- The invariant bilinear square of the actual vacuum component of the Casimir. -/
theorem vacuumProjectionTwelve_square :
    form (vacuumProjectionTwelve F ω) (vacuumProjectionTwelve F ω) =
      4863602296470227101155 / 3685616 := by
  conv_lhs => arg 1; rw [vacuumProjectionTwelve]
  rw [BilinForm.sum_left]
  simp_rw [form.map_smul₂, smul_eq_mul, vacuumWord_pair_projectionTwelve vir grades virAdj]
  have cast := congrArg (fun x : ℚ => (x : ℂ)) square_twelve_certificate
  push_cast at cast
  exact cast

#print axioms casimirTwelve_vacuumProjection
#print axioms vacuumProjectionTwelve_square

local notation "W" => descendantLevel F ω F.vacuum
local notation "K₁₂" => casimirResidualTwelve F ω b hs iP

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP in
/-- The weight-twelve trace defect is the negative residual Casimir pairing,
using the actual orthogonal difference from any vacuum representative. -/
theorem weightTwelve_trace_sub_vacuum {x v : V} (hx : x ∈ G.grade 12)
    (hv : v ∈ W 12) (orthogonal : ∀ w ∈ W 12, form w (x - v) = 0) :
    G.zeroModeTrace 12 x - G.zeroModeTrace 12 v = -form K₁₂ x := by
  let _ := b.finiteDimensional_of_finite
  let _ : FiniteDimensional ℂ (G.grade 3) :=
    FiniteDimensional.of_surjective (e).toLinearMap (e).surjective
  have proj := casimirTwelve_vacuumProjection vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP
  rw [← descendantLevel_twelve_eq_word_span vir] at proj
  have vp : form K₁₂ v = 0 := (grades.symmetric.eq _ _).trans (proj.2 v hv)
  have hp : form (vacuumProjectionTwelve F ω) (x - v) = 0 := orthogonal _ proj.1
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have hvac : F.vacuum ∈ G.grade 0 :=
    grades.vacuum_span ▸ Submodule.mem_span_singleton_self F.vacuum
  have hvg : v ∈ G.grade 12 := by
    simpa only [zero_add] using C48VacuumWard.descendantLevel_le_grade homega hvac 12 hv
  have hsub := (G.grade 12).sub_mem hx hvg
  have pair : form (casimir F 12 iP b hs) (x - v) = form K₁₂ x := by
    rw [← sub_zero (form (casimir F 12 iP b hs) (x - v)), ← hp, ← form.map_sub₂]
    change form K₁₂ (x - v) = _
    rw [map_sub, vp, sub_zero]
  rw [← map_sub, G.zeroModeTrace_eq hsub,
    trace_eq_primary_of_vacuum_orthogonal vir grades gradeOne iP hi primaryRange
      translate virAdj hsub (by decide) orthogonal]
  rw [← pair, casimir_pair_eq_neg_trace vir grades gradeOne iP hi primaryRange
    (show Even (12 : ℤ) by decide) b hs pairing translate virAdj adjP hsub, neg_neg]

#print axioms weightTwelve_trace_sub_vacuum

variable (spanning : Submodule.span ℂ
    (Set.range fun i => vacuumWord F ω (vacuumWordTwelve i)) = descendantLevel F ω F.vacuum 12)

include grades primaryRange in
private theorem casimirResidualTwelve_mem_grade : K₁₂ ∈ G.grade 12 :=
  Submodule.sub_mem _ (casimir_mem_grade iP primaryRange b hs 12)
    (vacuumProjectionTwelve_mem_grade grades)

include vir in
private theorem vacuumWord_weight (rs : List ℤ) :
    μ 1 ω (vacuumWord F ω rs) = (rs.sum : ℂ) • vacuumWord F ω rs := by
  induction rs with
  | nil =>
    rw [vacuumWord, List.sum_nil, Int.cast_zero, zero_smul]
    exact F.creativity ω 1 (by decide)
  | cons r rs ih =>
    have h := vir 0 (-r) (vacuumWord F ω rs)
    have hz : central 0 (-r) = 0 := by simp [central]
    simp only [zero_add, zero_sub, neg_neg, hz, Int.cast_zero, zero_smul, add_zero,
      show -r + 1 = 1 - r by omega] at h
    rw [ih, map_smul, ← add_smul] at h
    rw [vacuumWord, List.sum_cons, Int.cast_add, add_comm, h]

include vir grades gradeOne primaryRange translate weightThree in
/-- The residual has Virasoro eigenweight twelve in addition to its graded
membership and positive-mode annihilation. -/
theorem casimirResidualTwelve_weight :
    μ 1 ω K₁₂ = (12 : ℂ) • K₁₂ := by
  have vacuumWeight :
      μ 1 ω (vacuumProjectionTwelve F ω) = (12 : ℂ) • vacuumProjectionTwelve F ω := by
    rw [vacuumProjectionTwelve, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, vacuumWord_weight vir, word_twelve_weight i, smul_comm]
    rfl
  rw [casimirResidualTwelve, map_sub, casimir_weight vir grades gradeOne iP primaryRange
    b hs translate weightThree, vacuumWeight, smul_sub]
  rfl

include vir grades gradeOne primaryRange translate weightThree in
/-- The vacuum memberships from weights four through eleven extend down to
weight zero. Weight three follows by applying `L₁` at weight four. -/
private theorem casimir_mem_vacuum_below_twelve_of_high
    (high : ∀ n, 4 ≤ n → n < 12 → casimir F n iP b hs ∈ W n)
    (n : ℤ) (h0 : 0 ≤ n) (h12 : n < 12) :
    casimir F n iP b hs ∈ W n := by
  by_cases h4 : 4 ≤ n
  · exact high n h4 h12
  have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases small with rfl | rfl | rfl | rfl
  · have hg := casimir_mem_grade iP primaryRange b hs 0
    rw [grades.vacuum_span, Submodule.mem_span_singleton] at hg
    obtain ⟨c, hc⟩ := hg
    rw [← hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp, rfl, rfl⟩)
  · have hg := casimir_mem_grade iP primaryRange b hs 1
    rw [gradeOne, Submodule.mem_bot] at hg
    rw [hg]
    exact Submodule.zero_mem _
  · have hg := casimir_mem_grade iP primaryRange b hs 2
    rw [grades.conformal_span, Submodule.mem_span_singleton] at hg
    obtain ⟨c, hc⟩ := hg
    rw [← hc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨[2], by simp, by decide, F.creation ω⟩)
  · have desc := C48VacuumWard.virasoro_mode_mem_descendantLevel vir (h := 0)
      (fun r hr => F.creativity ω (r + 1) (by omega))
      (show μ 1 ω F.vacuum = ((0 : ℤ) : ℂ) • F.vacuum by
        rw [Int.cast_zero, zero_smul]
        exact F.creativity ω 1 (by decide))
      1 4 (high 4 (by decide) (by decide))
    rw [virasoro_casimir vir grades gradeOne iP primaryRange b hs translate weightThree
      4 1 (by decide)] at desc
    have scaled := Submodule.smul_mem (W 3) (3 : ℂ)⁻¹
      (show (3 : ℂ) • casimir F 3 iP b hs ∈ W 3 by norm_num at desc ⊢; exact desc)
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_smul] using scaled

include vir grades gradeOne hi primaryRange translate weightThree pairing virAdj adjP in
/-- On a conformal 11-design, all lower Casimirs belong to the corresponding
Virasoro vacuum levels. -/
theorem casimir_mem_vacuum_below_twelve
    (finite : ∀ n, 4 ≤ n → n < 12 → FiniteDimensional ℂ (G.grade n))
    (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)
    (design : GradeThreeConformalTraceDesign G ω 11)
    (n : ℤ) (h0 : 0 ≤ n) (h12 : n < 12) :
    casimir F n iP b hs ∈ W n := by
  refine casimir_mem_vacuum_below_twelve_of_high vir grades gradeOne iP primaryRange
    b hs translate weightThree ?_ n h0 h12
  intro j h4 hj
  let _ := finite j h4 hj
  exact casimir_mem_vacuum_of_trace_design vir grades gradeOne iP hi primaryRange
    h4 (by omega) b hs pairing translate virAdj adjP (nondegenerate j h4 hj) design

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP spanning in
/-- When the lower Casimirs lie in the nondegenerate vacuum levels, subtracting
the Gram projection kills every positive Virasoro mode. -/
theorem casimirResidualTwelve_primary
    (lower : ∀ n, 0 ≤ n → n < 12 → casimir F n iP b hs ∈ W n)
    (nondegenerate : ∀ n, 0 ≤ n → n < 12 → (form.restrict (W n)).Nondegenerate) :
    K₁₂ ∈ G.grade 12 ∧ ∀ m > (0 : ℤ), μ (m + 1) ω K₁₂ = 0 := by
  have hgrade := casimirResidualTwelve_mem_grade grades iP primaryRange b hs
  refine ⟨hgrade, fun m hm => ?_⟩
  by_cases hm12 : m ≤ 12
  · have projection := casimirTwelve_vacuumProjection vir grades gradeOne iP primaryRange
      b hs dim translate weightThree pairing virAdj adjP
    rw [spanning] at projection
    have step := C48VacuumWard.virasoro_mode_mem_descendantLevel vir (h := 0)
      (fun r hr => F.creativity ω (r + 1) (by omega))
      (show μ 1 ω F.vacuum = ((0 : ℤ) : ℂ) • F.vacuum by
        rw [Int.cast_zero, zero_smul]
        exact F.creativity ω 1 (by decide))
    have mem : μ (m + 1) ω K₁₂ ∈ W (12 - m) := by
      rw [casimirResidualTwelve, map_sub, virasoro_casimir vir grades gradeOne iP primaryRange
        b hs translate weightThree 12 m hm]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (lower _ (by omega) (by omega)))
        (step m 12 projection.1)
    let x : W (12 - m) := ⟨μ (m + 1) ω K₁₂, mem⟩
    have zero : x = 0 := by
      apply (nondegenerate (12 - m) (by omega) (by omega)).1
      intro w
      change form (x : V) (w : V) = 0
      rw [grades.symmetric.eq, show (x : V) = μ (m + 1) ω K₁₂ from rfl, ← virAdj m]
      refine projection.2 _ ?_
      simpa only [show -m + 1 = 1 - m by omega, show 12 - m - -m = 12 by omega] using
        step (-m) (12 - m) w.property
    exact congrArg Subtype.val zero
  · have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
    have h := G.mode_mem homega hgrade (m + 1)
    rw [G.negative _ (by omega), Submodule.mem_bot] at h
    exact h

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- Orthogonality gives the Pythagorean identity for the invariant bilinear square. -/
theorem casimirResidualTwelve_square_sub :
    form K₁₂ K₁₂ = form (casimir F 12 iP b hs) (casimir F 12 iP b hs) -
      4863602296470227101155 / 3685616 := by
  have projection := casimirTwelve_vacuumProjection vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP
  have orth := projection.2 _ projection.1
  have cross : form K₁₂ (vacuumProjectionTwelve F ω) = 0 := by
    rw [grades.symmetric.eq, orth]
  have decompose : casimir F 12 iP b hs = K₁₂ + vacuumProjectionTwelve F ω := by
    rw [casimirResidualTwelve, sub_add_cancel]
  conv_rhs => rw [decompose]
  rw [map_add, form.map_add₂, form.map_add₂, cross, orth, add_zero, zero_add,
    vacuumProjectionTwelve_square vir grades virAdj, add_sub_cancel_right]

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The genus-zero crossing value, supplied as an input, forces the exact
nonzero square of the weight-twelve residual. -/
private theorem casimirResidualTwelve_square_of_square
    (crossing : form (casimir F 12 iP b hs) (casimir F 12 iP b hs) =
      21113878579659405 / 16) :
    form K₁₂ K₁₂ = 46764556031250 / 230351 ∧ K₁₂ ≠ 0 := by
  have square : form K₁₂ K₁₂ = (46764556031250 / 230351 : ℂ) := by
    rw [casimirResidualTwelve_square_sub vir grades gradeOne iP primaryRange
      b hs dim translate weightThree pairing virAdj adjP, crossing]
    norm_num
  refine ⟨square, fun h => ?_⟩
  rw [h, map_zero] at square
  exact (by norm_num : (46764556031250 / 230351 : ℂ) ≠ 0) square.symm

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP in
/-- For a primary residual, the ordinary grade-three trace is minus its
invariant square. This trace is the first possible cusp coefficient at c=48. -/
theorem casimirResidualTwelve_square_eq_neg_trace
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω K₁₂ = 0) :
    form K₁₂ K₁₂ = -G.zeroModeTrace 12 K₁₂ := by
  have projection := casimirTwelve_vacuumProjection vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP
  have hgrade := casimirResidualTwelve_mem_grade grades iP primaryRange b hs
  rw [G.zeroModeTrace_eq hgrade, ← casimirTwelve_pair_eq_neg_trace vir grades gradeOne iP hi
    primaryRange b hs pairing translate virAdj adjP hgrade highest]
  conv_lhs => arg 1; rw [casimirResidualTwelve]
  rw [map_sub, LinearMap.sub_apply, projection.2 _ projection.1, sub_zero]

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP in
/-- The genus-one input is the coefficient at `q` of the residual's one-point
function, expressed as its ordinary grade-three zero-mode trace. -/
theorem casimirResidualTwelve_square_of_genusOne
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω K₁₂ = 0)
    (coefficient : G.zeroModeTrace 12 K₁₂ = -46764556031250 / 230351) :
    form K₁₂ K₁₂ = 46764556031250 / 230351 ∧ K₁₂ ≠ 0 := by
  have square : form K₁₂ K₁₂ = (46764556031250 / 230351 : ℂ) := by
    rw [casimirResidualTwelve_square_eq_neg_trace vir grades gradeOne iP hi primaryRange
      b hs dim translate weightThree pairing virAdj adjP highest, coefficient]
    ring
  refine ⟨square, fun h => ?_⟩
  rw [h, map_zero] at square
  exact (by norm_num : (46764556031250 / 230351 : ℂ) ≠ 0) square.symm

#print axioms casimir_mem_vacuum_below_twelve
#print axioms casimirResidualTwelve_primary
#print axioms casimirResidualTwelve_weight
#print axioms casimirResidualTwelve_square_eq_neg_trace
#print axioms casimirResidualTwelve_square_of_genusOne

end Projection

section Crossing

open StateFieldResidueReconstruction (integerBinomial epsilon)

/-- The coefficient of `ζ^n` in the iterate expansion of the shared numerator
of Tuite–Van (41), with `x/y = 1 + ζ` and lowest weight three. -/
def crossingCoefficient (A : Fin 13 → ℂ) (n : ℕ) : ℂ :=
  ∑ i : Fin 13, A i * integerBinomial (6 - (i.val : ℤ)) n

private theorem gradeThree_mode_zero {u v : V}
    (hu : u ∈ G.grade 3) (hv : v ∈ G.grade 3) {j : ℤ} (hj : 5 < j) :
    μ j u v = 0 := by
  have mem := G.mode_mem hu hv j
  rwa [G.negative _ (by omega), Submodule.mem_bot] at mem

private theorem crossingBinomial_six (j : ℕ) :
    integerBinomial 6 j = (Nat.choose 6 j : ℂ) := by
  change ((Ring.choose ((6 : ℕ) : ℤ) j : ℤ) : ℂ) = _
  rw [Ring.choose_natCast, Int.cast_natCast]

private def orderedProduct (u v x : V) (k : ℤ) : V :=
  μ (k - 1) u (μ (5 - k) v x)

private def clearProduct {E : Type*} [AddCommGroup E] [Module ℂ E]
    (p : ℤ → E) (k : ℤ) : E :=
  ∑ j ∈ Finset.range 7, ((-1 : ℂ) ^ j * (Nat.choose 6 j : ℂ)) • p (k - j)

private theorem clearProduct_reverse {u v x : V}
    (hu : u ∈ G.grade 3) (hv : v ∈ G.grade 3) (k : ℤ) :
    clearProduct (orderedProduct (F := F) u v x) k =
      clearProduct (orderedProduct (F := F) v u x) (12 - k) := by
  have raw := (F.borcherds u v x (k - 7) (5 - k) 6).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial (k - 7) j •
      μ (k - 7 + (5 - k) - j) (μ (6 + j) u v) x) =
    ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial 6 j) •
      (μ (k - 7 + 6 - j) u (μ (5 - k + j) v x) -
        epsilon 6 • μ (5 - k + 6 - j) v (μ (k - 7 + j) u x)) at raw
  have vanish (j : ℕ) : μ (6 + j) u v = 0 := gradeThree_mode_zero hu hv (by omega)
  have sign : epsilon 6 = 1 := by norm_num [epsilon]
  simp only [vanish, map_zero, LinearMap.zero_apply, smul_zero, finsum_zero,
    sign, one_smul, crossingBinomial_six] at raw
  have cutoff : (∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * (Nat.choose 6 j : ℂ)) •
      (μ (k - 7 + 6 - j) u (μ (5 - k + j) v x) -
        μ (5 - k + 6 - j) v (μ (k - 7 + j) u x))) =
      ∑ j ∈ Finset.range 7, ((-1 : ℂ) ^ j * (Nat.choose 6 j : ℂ)) •
      (μ (k - 7 + 6 - j) u (μ (5 - k + j) v x) -
        μ (5 - k + 6 - j) v (μ (k - 7 + j) u x)) := by
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra outside
    have bound : 7 ≤ j := by simpa using outside
    exact hj (by simp [Nat.choose_eq_zero_of_lt (show 6 < j by omega)])
  rw [cutoff] at raw
  have forward (j : ℕ) : k - 7 + 6 - (j : ℤ) = k - j - 1 := by omega
  have forwardInner (j : ℕ) : 5 - k + (j : ℤ) = 5 - (k - j) := by omega
  have reverse (j : ℕ) : 5 - k + 6 - (j : ℤ) = 12 - k - j - 1 := by omega
  have reverseInner (j : ℕ) : k - 7 + (j : ℤ) = 5 - (12 - k - j) := by omega
  rw [← sub_eq_zero]
  simpa only [clearProduct, orderedProduct, smul_sub, Finset.sum_sub_distrib,
    forward, forwardInner, reverse, reverseInner] using raw.symm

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

variable (hP : ∀ p : P, iP p ∈ G.grade 3)
variable (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)

private def crossingProduct (p q : P) (k : ℤ) : ℂ :=
  ∑ i, form (orderedProduct (F := F) (iP (b i)) (iP (s.dualBasis hs b i)) (iP q) k) (iP p)

include hP in
private theorem crossingProduct_negative (p q : P) {k : ℤ} (hk : k < 0) :
    crossingProduct (F := F) (form := form) iP b hs p q k = 0 := by
  unfold crossingProduct orderedProduct
  apply Finset.sum_eq_zero
  intro i _
  rw [gradeThree_mode_zero (hP (s.dualBasis hs b i))
    (hP q) (show 5 < 5 - k by omega)]
  simp

include hP in
private theorem crossingNumerator_symmetric (symm : s.IsSymm) (p q : P) (k : ℤ) :
    clearProduct (crossingProduct (F := F) (form := form) iP b hs p q) k =
      clearProduct (crossingProduct (F := F) (form := form) iP b hs p q) (12 - k) := by
  let L (t : ℤ) : P →ₗ[ℂ] P →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun u v => form (orderedProduct (F := F) (iP u) (iP v) (iP q) t) (iP p))
      (by intros; simp [orderedProduct]) (by intros; simp [orderedProduct])
      (by intros; simp [orderedProduct]) (by intros; simp [orderedProduct])
  have read (u v : P) (t : ℤ) :
      (∑ j ∈ Finset.range 7, ((-1 : ℂ) ^ j * (Nat.choose 6 j : ℂ)) • L (t - j) u v) =
      form (clearProduct (orderedProduct (F := F) (iP u) (iP v) (iP q)) t) (iP p) := by
    simp only [clearProduct, map_sum, LinearMap.sum_apply, form.map_smul₂]
    rfl
  unfold clearProduct crossingProduct
  change (∑ j ∈ Finset.range 7, _ • ∑ i, L (k - j) (b i) (s.dualBasis hs b i)) =
    ∑ j ∈ Finset.range 7, _ • ∑ i, L (12 - k - j) (b i) (s.dualBasis hs b i)
  have swap (t : ℤ) :
      (∑ j ∈ Finset.range 7, ((-1 : ℂ) ^ j * (Nat.choose 6 j : ℂ)) •
        ∑ i, L (t - j) (s.dualBasis hs b i) (b i)) =
      ∑ j ∈ Finset.range 7, ((-1 : ℂ) ^ j * (Nat.choose 6 j : ℂ)) •
        ∑ i, L (t - j) (b i) (s.dualBasis hs b i) := by
    simp only [sum_dual_swap (L _) b hs symm]
  rw [← swap (12 - k)]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range 7)]
  simp only [read]
  apply Finset.sum_congr rfl
  intro i _
  rw [clearProduct_reverse (hP (b i))
    (hP (s.dualBasis hs b i)) k]

private def crossingNumerator (p q : P) (i : Fin 13) : ℂ :=
  clearProduct (crossingProduct (F := F) (form := form) iP b hs p q) i.val

include hP in
private theorem crossingNumerator_rev (symm : s.IsSymm) (p q : P) (i : Fin 13) :
    crossingNumerator (F := F) (form := form) iP b hs p q i.rev =
      crossingNumerator (F := F) (form := form) iP b hs p q i := by
  have index : ∀ i : Fin 13, (i.rev.val : ℤ) = 12 - (i.val : ℤ) := by decide +kernel
  unfold crossingNumerator
  rw [index i]
  exact (crossingNumerator_symmetric iP hP b hs symm p q (i.val : ℤ)).symm

private theorem crossing_finsum_range {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (N : ℕ) (tail : ∀ j ≥ N, f j = 0) :
    (∑ᶠ j, f j) = ∑ j ∈ Finset.range N, f j := by
  apply finsum_eq_sum_of_support_subset
  intro j hj
  by_contra outside
  exact hj (tail j (by simpa using outside))

private theorem gradeThree_iterate_convolution {u v x : V}
    (hu : u ∈ G.grade 3) (hv : v ∈ G.grade 3) (hx : x ∈ G.grade 3) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (Nat.choose 6 j : ℂ) •
      μ ((n : ℤ) - j - 1) (μ (5 - ((n : ℤ) - j)) u v) x) =
    ∑ j ∈ Finset.range 13, ((-1 : ℂ) ^ j * integerBinomial (5 - n) j) •
      orderedProduct (F := F) u v x (12 - n - j) := by
  have raw := (F.borcherds u v x 6 ((n : ℤ) - 7) (5 - n)).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial 6 j •
      μ (6 + ((n : ℤ) - 7) - j) (μ (5 - n + j) u v) x) =
    ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial (5 - n) j) •
      (μ (6 + (5 - n) - j) u (μ ((n : ℤ) - 7 + j) v x) -
        epsilon (5 - n) • μ ((n : ℤ) - 7 + (5 - n) - j) v (μ (6 + j) u x)) at raw
  have reverseZero (j : ℕ) : μ (6 + j) u x = 0 := gradeThree_mode_zero hu hx (by omega)
  have outerLeft (j : ℕ) : 6 + ((n : ℤ) - 7) - j = (n : ℤ) - j - 1 := by omega
  have innerLeft (j : ℕ) : 5 - (n : ℤ) + j = 5 - ((n : ℤ) - j) := by omega
  have outerRight (j : ℕ) : 6 + (5 - (n : ℤ)) - j = 12 - n - j - 1 := by omega
  have innerRight (j : ℕ) : (n : ℤ) - 7 + j = 5 - (12 - n - j) := by omega
  simp only [reverseZero, map_zero, smul_zero, sub_zero, crossingBinomial_six,
    outerLeft, innerLeft, outerRight, innerRight] at raw
  change _ = ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial (5 - n) j) •
    orderedProduct (F := F) u v x (12 - n - j) at raw
  have leftTail (j : ℕ) (hj : n + 1 ≤ j) :
      (Nat.choose 6 j : ℂ) • μ ((n : ℤ) - j - 1) (μ (5 - ((n : ℤ) - j)) u v) x = 0 := by
    simp [gradeThree_mode_zero hu hv (show 5 < 5 - ((n : ℤ) - j) by omega)]
  have rightTail (j : ℕ) (hj : 13 ≤ j) :
      ((-1 : ℂ) ^ j * integerBinomial (5 - n) j) •
        orderedProduct (F := F) u v x (12 - n - j) = 0 := by
    simp [orderedProduct, gradeThree_mode_zero hv hx
      (show 5 < 5 - (12 - (n : ℤ) - j) by omega)]
  simpa only [crossing_finsum_range _ _ leftTail, crossing_finsum_range _ _ rightTail] using raw

private def crossingIterate (p q : P) (n : ℕ) : ℂ :=
  form (μ ((n : ℤ) - 1) (casimir F n iP b hs) (iP q)) (iP p)

include hP in
private theorem crossingIterate_convolution (p q : P) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (Nat.choose 6 j : ℂ) *
      crossingIterate (F := F) (form := form) iP b hs p q (n - j)) =
    ∑ j ∈ Finset.range 13, ((-1 : ℂ) ^ j * integerBinomial (5 - n) j) *
      crossingProduct (F := F) (form := form) iP b hs p q (12 - n - j) := by
  unfold crossingIterate crossingProduct casimir
  simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm (t := Finset.univ), Finset.sum_comm (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  have raw := congrArg (fun w : V => form w (iP p))
    (gradeThree_iterate_convolution (hP (b i))
      (hP (s.dualBasis hs b i))
      (hP q) n)
  simp only [map_sum, LinearMap.sum_apply, form.map_smul₂, smul_eq_mul] at raw
  rw [← raw]
  apply Finset.sum_congr rfl
  intro j hj
  have cast : ((n - j : ℕ) : ℤ) = (n : ℤ) - j := Int.ofNat_sub (by
    have := Finset.mem_range.mp hj
    omega)
  rw [cast]

private def crossingMoment (A : Fin 13 → ℂ) (n : ℕ) : ℂ :=
  ∑ i : Fin 13, A i * (Nat.choose (12 - i.val) n : ℂ)

private def productWindow (P₀ : Fin 13 → ℂ) (k : ℤ) : ℂ :=
  ∑ s : Fin 13, if (s.val : ℤ) = k then P₀ s else 0

private theorem productWindow_eq (p : ℤ → ℂ) (neg : ∀ k < 0, p k = 0)
    (k : ℤ) (hk : k ≤ 12) : productWindow (fun i => p i.val) k = p k := by
  by_cases h : k < 0
  · rw [neg k h]
    exact Finset.sum_eq_zero fun s _ => ite_eq_right (by have := s.isLt; omega)
  · have cast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    unfold productWindow
    rw [Finset.sum_eq_single (⟨k.toNat, by omega⟩ : Fin 13)]
    · simp [cast]
    · intro s _ hs
      refine ite_eq_right fun he => hs (Fin.ext ?_)
      change s.val = k.toNat
      omega
    · simp

-- The kernel checks all 169 coefficients, each with a finite double sum.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem crossingMoment_integer (n s : Fin 13) :
    (∑ i : Fin 13, ∑ j ∈ Finset.range 7,
      if (s.val : ℤ) = (i.val : ℤ) - j then
        (-1 : ℤ) ^ j * (Nat.choose 6 j : ℤ) * (Nat.choose (12 - i.val) n.val : ℤ)
      else 0) =
    ∑ j ∈ Finset.range 13, if (s.val : ℤ) = 12 - (n.val : ℤ) - j then
      (-1 : ℤ) ^ j * Ring.choose (5 - (n.val : ℤ)) j else 0 := by
  revert n s
  decide +kernel

private theorem crossingMoment_fromProduct (p : ℤ → ℂ) (neg : ∀ k < 0, p k = 0) (n : ℕ) :
    crossingMoment (fun i => clearProduct p i.val) n =
      ∑ j ∈ Finset.range 13, ((-1 : ℂ) ^ j * integerBinomial (5 - n) j) *
        p (12 - n - j) := by
  by_cases hn : n < 13
  · let N : Fin 13 := ⟨n, hn⟩
    let P₀ : Fin 13 → ℂ := fun s => p s.val
    have w (k : ℤ) (h : k ≤ 12) : productWindow P₀ k = p k := productWindow_eq p neg k h
    have coefficient (s : Fin 13) :
        (∑ i : Fin 13, ∑ j ∈ Finset.range 7,
          if (s.val : ℤ) = (i.val : ℤ) - j then
            (-1 : ℂ) ^ j * (Nat.choose 6 j : ℂ) * (Nat.choose (12 - i.val) n : ℂ)
          else 0) =
        ∑ j ∈ Finset.range 13, if (s.val : ℤ) = 12 - (n : ℤ) - j then
          (-1 : ℂ) ^ j * integerBinomial (5 - n) j else 0 := by
      have h := congrArg (fun z : ℤ => (z : ℂ)) (crossingMoment_integer N s)
      simp only [Int.cast_sum, apply_ite (fun z : ℤ => (z : ℂ)), Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_natCast, N] at h
      simpa only [integerBinomial] using h
    have weighted (a : ℂ) (k : ℤ) (hk : k ≤ 12) :
        a * p k = ∑ s : Fin 13, (if (s.val : ℤ) = k then a else 0) * P₀ s := by
      rw [← w k hk, productWindow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split <;> simp
    have left (i : Fin 13) (j : ℕ) :
        (((-1 : ℂ) ^ j * (Nat.choose 6 j : ℂ)) * p ((i.val : ℤ) - j)) *
          (Nat.choose (12 - i.val) n : ℂ) =
        ∑ s : Fin 13, (if (s.val : ℤ) = (i.val : ℤ) - j then
          (-1 : ℂ) ^ j * (Nat.choose 6 j : ℂ) * (Nat.choose (12 - i.val) n : ℂ)
          else 0) * P₀ s := by
      rw [mul_right_comm]
      exact weighted _ _ (by have := i.isLt; omega)
    unfold crossingMoment clearProduct
    simp only [smul_eq_mul, Finset.sum_mul]
    have right (j : ℕ) := weighted ((-1 : ℂ) ^ j * integerBinomial (5 - n) j)
      (12 - n - j) (by omega)
    simp_rw [left, right]
    simp_rw [Finset.sum_comm (s := Finset.range 7) (t := Finset.univ)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
      Finset.sum_comm (s := Finset.range 13) (t := Finset.univ)]
    apply Finset.sum_congr rfl
    intro s _
    simp_rw [← Finset.sum_mul, coefficient]
  · unfold crossingMoment
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro j _
      rw [neg _ (by omega), mul_zero]
    · intro i _
      rw [Nat.choose_eq_zero_of_lt (show 12 - i.val < n by omega), Nat.cast_zero, mul_zero]

private theorem crossingConvolution_integer (i : Fin 13) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (Nat.choose 6 j : ℤ) *
      Ring.choose (6 - (i.val : ℤ)) (n - j)) = (Nat.choose (12 - i.val) n : ℤ) := by
  by_cases hn : n < 13
  · have finite : ∀ i n : Fin 13,
        (∑ j ∈ Finset.range (n.val + 1), (Nat.choose 6 j : ℤ) *
          Ring.choose (6 - (i.val : ℤ)) (n.val - j)) =
        (Nat.choose (12 - i.val) n.val : ℤ) := by decide +kernel
    exact finite i ⟨n, hn⟩
  · have h := Ring.add_choose_eq (r := (6 : ℤ)) (s := 6 - (i.val : ℤ)) n (Commute.all _ _)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => Ring.choose (6 : ℤ) j * Ring.choose (6 - (i.val : ℤ)) k)] at h
    have bound := i.isLt
    have index : (6 : ℤ) + (6 - (i.val : ℤ)) = ((12 - i.val : ℕ) : ℤ) := by omega
    have six (j : ℕ) : Ring.choose (6 : ℤ) j = (Nat.choose 6 j : ℤ) :=
      Ring.choose_natCast 6 j
    simpa only [index, Ring.choose_natCast, six] using h.symm

private theorem crossingCoefficient_convolution (A : Fin 13 → ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (Nat.choose 6 j : ℂ) * crossingCoefficient A (n - j)) =
      crossingMoment A n := by
  simp only [crossingCoefficient, crossingMoment, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun z : ℤ => (z : ℂ)) (crossingConvolution_integer i n)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
  rw [← h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integerBinomial, mul_left_comm]

include hP in
private theorem crossingIterate_eq (p q : P) (n : ℕ) :
    crossingCoefficient (fun i => clearProduct
      (crossingProduct (F := F) (form := form) iP b hs p q) i.val) n =
      crossingIterate (F := F) (form := form) iP b hs p q n := by
  let product := crossingProduct (F := F) (form := form) iP b hs p q
  let A : Fin 13 → ℂ := fun i => clearProduct product i.val
  let B := crossingIterate (F := F) (form := form) iP b hs p q
  change crossingCoefficient A n = B n
  have system (m : ℕ) :
      (∑ j ∈ Finset.range (m + 1), (Nat.choose 6 j : ℂ) * crossingCoefficient A (m - j)) =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose 6 j : ℂ) * B (m - j) := by
    rw [crossingCoefficient_convolution, crossingIterate_convolution iP hP b hs]
    exact crossingMoment_fromProduct product
      (fun k hk => crossingProduct_negative iP hP b hs p q hk) m
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := system n
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at h
    have tail : (∑ j ∈ Finset.range n,
        (Nat.choose 6 (j + 1) : ℂ) * crossingCoefficient A (n - (j + 1))) =
        ∑ j ∈ Finset.range n, (Nat.choose 6 (j + 1) : ℂ) * B (n - (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih _ (by have := Finset.mem_range.mp hj; omega)]
    exact add_left_cancel (tail ▸ h)

private def crossingBinomial (i : Fin 7) (n : ℕ) : ℤ :=
  Ring.choose (6 - (i.val : ℤ)) n +
    if i.val = 6 then 0 else Ring.choose ((i.val : ℤ) - 6) n

private theorem crossingCoefficient_paired (A : Fin 13 → ℂ)
    (symmetric : ∀ i, A i.rev = A i) (n : ℕ) :
    crossingCoefficient A n =
      ∑ i : Fin 7, A (Fin.castLE (by decide : 7 ≤ 13) i) * (crossingBinomial i n : ℂ) := by
  have a0 : A 12 = A 0 := symmetric 0
  have a1 : A 11 = A 1 := symmetric 1
  have a2 : A 10 = A 2 := symmetric 2
  have a3 : A 9 = A 3 := symmetric 3
  have a4 : A 8 = A 4 := symmetric 4
  have a5 : A 7 = A 5 := symmetric 5
  simp only [crossingCoefficient, crossingBinomial, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty]
  change
    A 0 * integerBinomial 6 n + (A 1 * integerBinomial 5 n +
    (A 2 * integerBinomial 4 n + (A 3 * integerBinomial 3 n +
    (A 4 * integerBinomial 2 n + (A 5 * integerBinomial 1 n +
    (A 6 * integerBinomial 0 n + (A 7 * integerBinomial (-1) n +
    (A 8 * integerBinomial (-2) n + (A 9 * integerBinomial (-3) n +
    (A 10 * integerBinomial (-4) n + (A 11 * integerBinomial (-5) n +
    (A 12 * integerBinomial (-6) n + 0)))))))))))) = _
  rw [a0, a1, a2, a3, a4, a5]
  simp only [integerBinomial, Fin.val_zero, Fin.val_succ, Int.cast_add]
  norm_num
  ring

private theorem crossing_rows (A : Fin 13 → ℂ) (symmetric : ∀ i, A i.rev = A i) :
    crossingCoefficient A 0 = 2 * A 0 + 2 * A 1 + 2 * A 2 + 2 * A 3 + 2 * A 4 +
      2 * A 5 + A 6 ∧
    crossingCoefficient A 2 = 36 * A 0 + 25 * A 1 + 16 * A 2 + 9 * A 3 + 4 * A 4 + A 5 ∧
    crossingCoefficient A 4 = 141 * A 0 + 75 * A 1 + 36 * A 2 + 15 * A 3 + 5 * A 4 + A 5 ∧
    crossingCoefficient A 6 = 463 * A 0 + 210 * A 1 + 84 * A 2 + 28 * A 3 + 7 * A 4 + A 5 ∧
    crossingCoefficient A 12 = 6188 * A 0 + 1820 * A 1 + 455 * A 2 + 91 * A 3 + 13 * A 4 +
      A 5 := by
  have rows : ∀ i : Fin 7, crossingBinomial i 0 = ![2, 2, 2, 2, 2, 2, 1] i ∧
      crossingBinomial i 2 = ![36, 25, 16, 9, 4, 1, 0] i ∧
      crossingBinomial i 4 = ![141, 75, 36, 15, 5, 1, 0] i ∧
      crossingBinomial i 6 = ![463, 210, 84, 28, 7, 1, 0] i ∧
      crossingBinomial i 12 = ![6188, 1820, 455, 91, 13, 1, 0] i := by
    decide +kernel
  simp_rw [crossingCoefficient_paired A symmetric, fun i => (rows i).1,
    fun i => (rows i).2.1, fun i => (rows i).2.2.1, fun i => (rows i).2.2.2.1,
    fun i => (rows i).2.2.2.2, Fin.sum_univ_succ]
  norm_num
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- The four low even iterate coefficients determine the remaining half of the
symmetric numerator and its weight-twelve coefficient. The scale is the
pairing of the two external primaries, which may be zero. -/
theorem crossing_numerator_determination (A : Fin 13 → ℂ) (c : ℂ)
    (symmetric : ∀ i, A i.rev = A i)
    (a0 : A 0 = -c) (a1 : A 1 = 6 * c) (a2 : A 2 = -123 / 8 * c)
    (b0 : crossingCoefficient A 0 = -42987519 * c)
    (b2 : crossingCoefficient A 2 = -128962557 / 8 * c)
    (b4 : crossingCoefficient A 4 = -282536289 / 16 * c)
    (b6 : crossingCoefficient A 6 = -332177589 / 16 * c) :
    A 3 = -209275 / 8 * c ∧ A 4 = -22098075 / 16 * c ∧
    A 5 = -20720469 / 2 * c ∧ A 6 = -155619609 / 8 * c ∧
    crossingCoefficient A 12 = -491162995 / 16 * c := by
  obtain ⟨r0, r2, r4, r6, r12⟩ := crossing_rows A symmetric
  rw [r0, a0, a1, a2] at b0
  rw [r2, a0, a1, a2] at b2
  rw [r4, a0, a1, a2] at b4
  rw [r6, a0, a1, a2] at b6
  have h3 : A 3 = -209275 / 8 * c := by
    linear_combination b6 - 3 * b4 + 2 * b2
  have h4 : A 4 = -22098075 / 16 * c := by
    linear_combination b4 - b2 - 6 * h3
  have h5 : A 5 = -20720469 / 2 * c := by
    linear_combination b2 - 9 * h3 - 4 * h4
  have h6 : A 6 = -155619609 / 8 * c := by
    linear_combination b0 - 2 * h3 - 2 * h4 - 2 * h5
  refine ⟨h3, h4, h5, h6, ?_⟩
  rw [r12, a0, a1, a2, h3, h4, h5]
  ring

#print axioms crossing_numerator_determination

open C48VacuumWard (positiveWord vacuumGram wardFactor)
open C48VacuumWard (primaryEigenvalue vacuumWord_zero_mode_on_primary)

variable
  (dim : Fintype.card ι = 42987519)
  (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)
  (pairing : ∀ p q : P, form (iP p) (iP q) = s p q)
  (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
    form x (modesOfStateField F.stateField (r + 1) ω y))
  (adjP : ∀ (p : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (2 * 3 - 2 - j) (iP p) y))

private def lowWords (k : Fin 4) : List (List ℤ) :=
  ![[[]], [[2]], C48VacuumWard.words 0, C48VacuumWard.words 2] k

private def lowWord (k : Fin 4) (j : Fin (lowWords k).length) : List ℤ :=
  (lowWords k).get j

private def lowDual (k : Fin 4) (j : Fin (lowWords k).length) : ℚ :=
  let d : List ℚ := ![[1], [1 / 8], List.ofFn (C48VacuumWard.primaryDual 0),
    List.ofFn (C48VacuumWard.primaryDual 2)] k
  d[j.val]?.getD 0

private def lowScalar (k : Fin 4) : ℚ :=
  ![-42987519, -128962557 / 8, -282536289 / 16, -332177589 / 16] k

private theorem low_word_weight (k : Fin 4) (j : Fin (lowWords k).length) :
    (lowWord k j).sum = 2 * (k.val : ℤ) := by
  revert k j
  decide +kernel

private theorem low_word_valid (k : Fin 4) (j : Fin (lowWords k).length) :
    ∀ r ∈ lowWord k j, 1 < r := by
  have valid : ∀ (k : Fin 4) (j : Fin (lowWords k).length),
      (lowWord k j).all (fun r => decide (1 < r)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using valid k j

private theorem low_dual_certificate (k : Fin 4) (j : Fin (lowWords k).length) :
    (∑ i, lowDual k i * (vacuumGram (lowWord k i) (lowWord k j) : ℚ)) =
      (primaryEigenvalue (lowWord k j) : ℚ) := by
  revert k j
  decide +kernel

private theorem low_scalar_certificate (k : Fin 4) :
    (∑ i, lowDual k i * (-42987519 * (wardFactor 3 (5 - 2 * (k.val : ℤ))
      (lowWord k i) : ℚ))) = lowScalar k := by
  revert k
  decide +kernel

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
private theorem casimir_low_zero_mode (k : Fin 4)
    (mem : casimir F (2 * (k.val : ℤ)) iP b hs ∈
      Submodule.span ℂ (Set.range fun j => vacuumWord F ω (lowWord k j))) (q : P) :
    μ (2 * (k.val : ℤ) - 1) (casimir F (2 * (k.val : ℤ)) iP b hs) (iP q) =
      (lowScalar k : ℂ) • iP q := by
  let read : V →ₗ[ℂ] ℂ := ∑ j, (lowDual k j : ℂ) •
    (form F.vacuum).comp (positiveWord F ω (lowWord k j))
  have adj (r : ℤ) (x : V) :
      form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x := by
    rw [grades.symmetric.eq F.vacuum, virAdj, grades.symmetric.eq x]
  have read_word (j : Fin (lowWords k).length) :
      read (vacuumWord F ω (lowWord k j)) = (primaryEigenvalue (lowWord k j) : ℂ) := by
    dsimp only [read]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul,
      C48VacuumWard.vacuumGram_eq_pairing grades.vacuum_norm adj vir _ _ (low_word_valid k j)]
    exact_mod_cast low_dual_certificate k j
  have word_read (j : Fin (lowWords k).length) :
      μ (2 * (k.val : ℤ) - 1) (vacuumWord F ω (lowWord k j)) (iP q) =
        read (vacuumWord F ω (lowWord k j)) • iP q := by
    rw [read_word, ← low_word_weight k j]
    exact vacuumWord_zero_mode_on_primary vir translate
      (primary_highest vir grades gradeOne iP primaryRange q) (weightThree q) _
      (low_word_valid k j)
  have agreement : Submodule.span ℂ (Set.range fun j => vacuumWord F ω (lowWord k j)) ≤
      LinearMap.ker ((μ (2 * (k.val : ℤ) - 1)).flip (iP q) - read.smulRight (iP q)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr (word_read j)
  have ward (j : Fin (lowWords k).length) :
      form F.vacuum (positiveWord F ω (lowWord k j)
        (casimir F (2 * (k.val : ℤ)) iP b hs)) =
        -42987519 * (wardFactor 3 (5 - 2 * (k.val : ℤ)) (lowWord k j) : ℂ) := by
    rw [← vacuumWord_adjoint virAdj (lowWord k j) (casimir F (2 * (k.val : ℤ)) iP b hs)]
    have h := vacuumWord_pair_casimir vir grades gradeOne iP primaryRange b hs translate
      weightThree pairing virAdj adjP (lowWord k j) (fun r hr =>
        lt_trans (by decide) (low_word_valid k j r hr))
    simpa only [low_word_weight k j, dim, Nat.cast_ofNat] using h
  have read_casimir : read (casimir F (2 * (k.val : ℤ)) iP b hs) = (lowScalar k : ℂ) := by
    dsimp only [read]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, ward]
    exact_mod_cast low_scalar_certificate k
  have h := agreement mem
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.smulRight_apply, sub_eq_zero, read_casimir] using h

include grades primaryRange in
private theorem casimir_low_vacuum_span
    (span4 : casimir F 4 iP b hs ∈ Submodule.span ℂ
      (Set.range fun j => vacuumWord F ω (C48VacuumWard.word 0 j)))
    (span6 : casimir F 6 iP b hs ∈ Submodule.span ℂ
      (Set.range fun j => vacuumWord F ω (C48VacuumWard.word 2 j))) (k : Fin 4) :
    casimir F (2 * (k.val : ℤ)) iP b hs ∈
      Submodule.span ℂ (Set.range fun j => vacuumWord F ω (lowWord k j)) := by
  fin_cases k
  · have h := casimir_mem_grade iP primaryRange b hs 0
    rw [grades.vacuum_span] at h
    refine (Submodule.span_le.mpr ?_) h
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩
  · have h := casimir_mem_grade iP primaryRange b hs 2
    rw [grades.conformal_span] at h
    refine (Submodule.span_le.mpr ?_) h
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact Submodule.subset_span ⟨⟨0, by decide⟩, F.creation ω⟩
  · exact span4
  · exact span6

/-- The two coefficient readouts of one symmetric homogeneous numerator in
Tuite–Van (41)–(43), specialized to lowest weight three. The first readout
is truncated at degree two in `ξ = -y/(x-y)`. The second identifies the
iterate coefficients in `ζ = (x-y)/y` with actual ordinary modes. -/
structure GenusZeroCrossing (F : StateFieldVertexAlgebra V) (iP : P →ₗ[ℂ] V)
    (form : BilinForm ℂ V) (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) where
  numerator : P → P → Fin 13 → ℂ
  symmetric : ∀ p q i, numerator p q i.rev = numerator p q i
  direct : ∀ p q (n : Fin 3),
    let A := numerator p q
    ![A 0, -6 * A 0 - A 1, 15 * A 0 + 5 * A 1 + A 2] n =
      ∑ i, form (modesOfStateField F.stateField ((n.val : ℤ) - 1) (iP (b i))
        (modesOfStateField F.stateField (5 - (n.val : ℤ)) (iP q) (iP (s.dualBasis hs b i)))) (iP p)
  iterate : ∀ p q (n : ℕ), crossingCoefficient (numerator p q) n =
    form (modesOfStateField F.stateField ((n : ℤ) - 1) (casimir F n iP b hs) (iP q)) (iP p)

private theorem gradeThree_mode_four (h₁ : G.grade 1 = ⊥) {u v : V}
    (hu : u ∈ G.grade 3) (hv : v ∈ G.grade 3) : μ 4 u v = 0 := by
  have mem := G.mode_mem hu hv 4
  change μ 4 u v ∈ G.grade 1 at mem
  rwa [h₁, Submodule.mem_bot] at mem

private theorem gradeThree_mode_skew (h₀ : G.grade 0 = Submodule.span ℂ {F.vacuum})
    (h₁ : G.grade 1 = ⊥) {u v : V} (hu : u ∈ G.grade 3) (hv : v ∈ G.grade 3)
    (m : ℤ) (hm : m = 3 ∨ m = 5) : μ m u v = μ m v u := by
  have skew := ((SkewSymmetry.skew_symmetry F u v).1 m).2
  change μ m u v = ∑ᶠ j : ℕ,
    (((-1 : ℂ) ^ (m + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
      (F.translation ^ j) (μ (m + j) v u) at skew
  rw [skew, finsum_eq_single _ 0]
  · rcases hm with rfl | rfl <;> norm_num
  · intro j hj
    have hT : F.translation (μ (m + j) v u) = 0 := by
      by_cases high : 5 < m + (j : ℤ)
      · simp [gradeThree_mode_zero hv hu high]
      · by_cases four : m + (j : ℤ) = 4
        · simp [four, gradeThree_mode_four h₁ hv hu]
        · have five : m + (j : ℤ) = 5 := by omega
          have mem := G.mode_mem hv hu 5
          change μ 5 v u ∈ G.grade 0 at mem
          rw [h₀] at mem
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
          rw [five, ← hc, map_smul, F.translation_vacuum, smul_zero]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp only [pow_succ, Module.End.mul_apply, hT, map_zero, smul_zero]

include hP in
private theorem crossingDirect_ofGrading (h₀ : G.grade 0 = Submodule.span ℂ {F.vacuum})
    (h₁ : G.grade 1 = ⊥) (p q : P) (n : Fin 3) :
    let A : Fin 13 → ℂ := fun i =>
      clearProduct (crossingProduct (F := F) (form := form) iP b hs p q) i.val
    ![A 0, -6 * A 0 - A 1, 15 * A 0 + 5 * A 1 + A 2] n =
      ∑ i, form (μ ((n.val : ℤ) - 1) (iP (b i))
        (μ (5 - (n.val : ℤ)) (iP q) (iP (s.dualBasis hs b i)))) (iP p) := by
  let product := crossingProduct (F := F) (form := form) iP b hs p q
  let A : Fin 13 → ℂ := fun i => clearProduct product i.val
  change ![A 0, -6 * A 0 - A 1, 15 * A 0 + 5 * A 1 + A 2] n = _
  have swap (i : ι) :
      μ (5 - (n.val : ℤ)) (iP q) (iP (s.dualBasis hs b i)) =
      μ (5 - (n.val : ℤ)) (iP (s.dualBasis hs b i)) (iP q) := by
    fin_cases n
    · exact gradeThree_mode_skew h₀ h₁ (hP _) (hP _) 5 (Or.inr rfl)
    · change μ 4 (iP q) (iP (s.dualBasis hs b i)) =
        μ 4 (iP (s.dualBasis hs b i)) (iP q)
      rw [gradeThree_mode_four h₁ (hP _) (hP _), gradeThree_mode_four h₁ (hP _) (hP _)]
    · exact gradeThree_mode_skew h₀ h₁ (hP _) (hP _) 3 (Or.inl rfl)
  simp_rw [swap]
  change ![A 0, -6 * A 0 - A 1, 15 * A 0 + 5 * A 1 + A 2] n = product n.val
  have one : product 1 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change form (μ 0 (iP (b i)) (μ 4 (iP (s.dualBasis hs b i)) (iP q))) (iP p) = 0
    rw [gradeThree_mode_four h₁ (hP _) (hP _)]
    simp
  have neg (k : ℤ) (hk : k < 0) : product k = 0 :=
    crossingProduct_negative iP hP b hs p q hk
  have a₀ : A 0 = product 0 := by
    norm_num [A, clearProduct, Finset.sum_range_succ, smul_eq_mul, neg]
  have a₁ : A 1 = -6 * product 0 := by
    norm_num [A, clearProduct, Finset.sum_range_succ, smul_eq_mul, neg, one]
  have a₂ : A 2 = 15 * product 0 + product 2 := by
    norm_num [A, clearProduct, Finset.sum_range_succ, smul_eq_mul, neg, one,
      show Nat.choose 6 2 = 15 by decide]
    ring
  fin_cases n <;> simp [a₀, a₁, a₂, one] <;> ring

include hP in
/-- Ordinary Borcherds gives the common genus-zero numerator and its two mode readouts. -/
def genusZeroCrossingOfGrading (symm : s.IsSymm)
    (h₀ : G.grade 0 = Submodule.span ℂ {F.vacuum}) (h₁ : G.grade 1 = ⊥) :
    GenusZeroCrossing F iP form b hs where
  numerator := crossingNumerator (F := F) (form := form) iP b hs
  symmetric := crossingNumerator_rev iP hP b hs symm
  direct := crossingDirect_ofGrading iP hP b hs h₀ h₁
  iterate := crossingIterate_eq iP hP b hs

open C48MixedPrimaryTrace (primary_commutator translation_mode_of_conformal)

private theorem creation_mode (v : V) : μ (-1) v F.vacuum = v :=
  F.creation v

include grades primaryRange pairing adjP in
private theorem primary_top_product (q r : P) :
    μ 5 (iP q) (iP r) = (-s r q) • F.vacuum := by
  have h := G.mode_mem (primary_mem_grade_three iP primaryRange q)
    (primary_mem_grade_three iP primaryRange r) 5
  change μ 5 (iP q) (iP r) ∈ G.grade 0 at h
  rw [grades.vacuum_span] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have adj := adjP q 5 (iP r) F.vacuum
  change form (μ 5 (iP q) (iP r)) F.vacuum = -form (iP r) (μ (-1) (iP q) F.vacuum) at adj
  rw [← hc, creation_mode, pairing, form.map_smul₂, smul_eq_mul, grades.vacuum_norm, mul_one] at adj
  rw [← hc, adj]

include vir grades gradeOne primaryRange translate weightThree pairing virAdj adjP in
private theorem primary_conformal_product (q r : P) :
    μ 3 (iP q) (iP r) = (-s r q / 8) • ω := by
  have h := G.mode_mem (primary_mem_grade_three iP primaryRange q)
    (primary_mem_grade_three iP primaryRange r) 3
  change μ 3 (iP q) (iP r) ∈ G.grade 2 at h
  rw [grades.conformal_span] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have ward := primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω (iP q) = F.translation (iP q) by rw [translate])
    (h := 3) (weightThree q) (primary_highest vir grades gradeOne iP primaryRange q)
    2 3 (iP r)
  change μ 3 ω (μ 3 (iP q) (iP r)) - μ 3 (iP q) (μ 3 ω (iP r)) =
    (3 : ℂ) • μ 5 (iP q) (iP r) at ward
  have highest : μ 3 ω (iP r) = 0 :=
    primary_highest vir grades gradeOne iP primaryRange r 2 (by decide)
  rw [highest,
    map_zero, sub_zero, primary_top_product grades iP primaryRange pairing adjP] at ward
  have eq := congrArg (fun v : V => form v F.vacuum) ward
  have read (v : V) : form (μ 3 ω v) F.vacuum = form v ω := by
    have move := virAdj 2 F.vacuum v
    change form (μ (-1) ω F.vacuum) v = form F.vacuum (μ 3 ω v) at move
    rw [creation_mode] at move
    rw [grades.symmetric.eq (μ 3 ω v), ← move, grades.symmetric.eq ω]
  rw [read, ← hc, form.map_smul₂, smul_eq_mul, grades.conformal_norm, smul_smul,
    form.map_smul₂, grades.vacuum_norm, smul_eq_mul, mul_one] at eq
  rw [← hc, show c = -s r q / 8 by linear_combination eq / 24]

include vir grades gradeOne primaryRange translate weightThree in
private theorem primary_mode_on_conformal (q : P) :
    μ 1 (iP q) ω = (3 : ℂ) • iP q := by
  have ward := primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω (iP q) = F.translation (iP q) by rw [translate])
    (h := 3) (weightThree q) (primary_highest vir grades gradeOne iP primaryRange q)
    (-2) 1 F.vacuum
  norm_num only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.cast_neg,
    Int.cast_ofNat] at ward
  have zero : μ 1 (iP q) F.vacuum = 0 := F.creativity _ _ (by decide)
  rw [zero, map_zero, zero_sub, creation_mode ω, creation_mode (iP q), neg_smul] at ward
  exact neg_injective ward

include vir grades gradeOne primaryRange translate weightThree pairing virAdj adjP in
private theorem crossing_direct_coefficients (crossing : GenusZeroCrossing F iP form b hs) (p q : P) :
    crossing.numerator p q 0 = -s q p ∧ crossing.numerator p q 1 = 6 * s q p ∧
      crossing.numerator p q 2 = -123 / 8 * s q p := by
  have symm : s.IsSymm := ⟨fun x y => by rw [← pairing, ← pairing, grades.symmetric.eq]⟩
  have coordinate (i : ι) : s (s.dualBasis hs b i) q = b.repr q i := by
    rw [symm.eq, ← BilinForm.dualBasis_repr_apply hs, BilinForm.dualBasis_dualBasis hs symm]
  have expansion : (∑ i, s (s.dualBasis hs b i) q • iP (b i)) = iP q := by
    simp_rw [coordinate, ← map_smul]
    rw [← map_sum, b.sum_repr]
  have contract (z : ℂ) :
      (∑ i, form ((z * s (s.dualBasis hs b i) q) • iP (b i)) (iP p)) = z * s q p := by
    simp_rw [mul_smul]
    rw [← BilinForm.sum_left, ← Finset.smul_sum, expansion, form.map_smul₂, smul_eq_mul, pairing]
  have a0 := crossing.direct p q 0
  change crossing.numerator p q 0 =
    ∑ i, form (μ (-1) (iP (b i)) (μ 5 (iP q) (iP (s.dualBasis hs b i)))) (iP p) at a0
  have top (i : ι) :
      μ (-1) (iP (b i)) (μ 5 (iP q) (iP (s.dualBasis hs b i))) =
        ((-1 : ℂ) * s (s.dualBasis hs b i) q) • iP (b i) := by
    rw [primary_top_product grades iP primaryRange pairing adjP,
      map_smul, creation_mode, neg_one_mul]
  simp_rw [top] at a0
  rw [contract, neg_one_mul] at a0
  have a1 := crossing.direct p q 1
  change -6 * crossing.numerator p q 0 - crossing.numerator p q 1 =
    ∑ i, form (μ 0 (iP (b i)) (μ 4 (iP q) (iP (s.dualBasis hs b i)))) (iP p) at a1
  have vanish (r : P) : μ 4 (iP q) (iP r) = 0 := by
    have h := G.mode_mem (primary_mem_grade_three iP primaryRange q)
      (primary_mem_grade_three iP primaryRange r) 4
    change μ 4 (iP q) (iP r) ∈ G.grade 1 at h
    rwa [gradeOne, Submodule.mem_bot] at h
  simp only [vanish, map_zero, LinearMap.zero_apply, Finset.sum_const_zero] at a1
  have a1' : crossing.numerator p q 1 = 6 * s q p := by linear_combination -a1 - 6 * a0
  have a2 := crossing.direct p q 2
  change 15 * crossing.numerator p q 0 + 5 * crossing.numerator p q 1 + crossing.numerator p q 2 =
    ∑ i, form (μ 1 (iP (b i)) (μ 3 (iP q) (iP (s.dualBasis hs b i)))) (iP p) at a2
  have coeff (z : ℂ) : -z / 8 * 3 = -3 / 8 * z := by ring
  have conformal (i : ι) :
      μ 1 (iP (b i)) (μ 3 (iP q) (iP (s.dualBasis hs b i))) =
        ((-3 / 8 : ℂ) * s (s.dualBasis hs b i) q) • iP (b i) := by
    rw [primary_conformal_product vir grades gradeOne iP primaryRange translate weightThree
      pairing virAdj adjP, map_smul, primary_mode_on_conformal vir grades gradeOne iP primaryRange
      translate weightThree, smul_smul, coeff]
  simp_rw [conformal] at a2
  rw [contract] at a2
  exact ⟨a0, a1', by linear_combination a2 - 15 * a0 - 5 * a1'⟩

variable (span4 : casimir F 4 iP b hs ∈ Submodule.span ℂ
    (Set.range fun j => vacuumWord F ω (C48VacuumWard.word 0 j)))
  (span6 : casimir F 6 iP b hs ∈ Submodule.span ℂ
    (Set.range fun j => vacuumWord F ω (C48VacuumWard.word 2 j)))

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP
  span4 span6 in
/-- The shared genus-zero numerator and the low vacuum Ward data force the
ordinary weight-twelve zero mode compressed to the grade-three primaries. -/
theorem casimirTwelve_projectedZeroMode_of_crossing (crossing : GenusZeroCrossing F iP form b hs) :
    projectedZeroModeAt e (casimir_mem_grade iP primaryRange b hs 12) =
      (-491162995 / 16 : ℂ) • LinearMap.id := by
  ext q
  change projectedZeroModeAt e (casimir_mem_grade iP primaryRange b hs 12) q =
    (-491162995 / 16 : ℂ) • q
  apply sub_eq_zero.mp
  apply hs.1
  intro p
  have ⟨a0, a1, a2⟩ := crossing_direct_coefficients vir grades gradeOne iP primaryRange b hs
    translate weightThree pairing virAdj adjP crossing p q
  have low (k : Fin 4) :
      crossingCoefficient (crossing.numerator p q) (2 * k.val) = (lowScalar k : ℂ) * s q p := by
    rw [crossing.iterate]
    push_cast
    rw [casimir_low_zero_mode vir grades gradeOne iP primaryRange b hs dim translate weightThree
      pairing virAdj adjP k (casimir_low_vacuum_span grades iP primaryRange b hs span4 span6 k) q,
      form.map_smul₂, smul_eq_mul, pairing]
  have h := (crossing_numerator_determination (crossing.numerator p q) (s q p)
    (crossing.symmetric p q) a0 a1 a2
    (by simpa [lowScalar] using low 0) (by simpa [lowScalar] using low 1)
    (by simpa [lowScalar] using low 2) (by simpa [lowScalar] using low 3)).2.2.2.2
  rw [crossing.iterate] at h
  change form (μ (12 - 1) (casimir F 12 iP b hs) (iP q)) (iP p) = _ at h
  rw [projectedZeroModeAt_pair vir grades gradeOne iP hi primaryRange pairing virAdj
    (casimir_mem_grade iP primaryRange b hs 12)] at h
  rw [BilinForm.sub_left, h, s.map_smul₂, smul_eq_mul, sub_self]

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP
  span4 span6 in
/-- The ordinary invariant square follows from the compressed zero mode and
the signed trace, and subtraction of the vacuum projection gives the nonzero
weight-twelve residual. -/
theorem casimirResidualTwelve_square_of_crossing
    (crossing : GenusZeroCrossing F iP form b hs) :
    form (casimir F 12 iP b hs) (casimir F 12 iP b hs) = 21113878579659405 / 16 ∧
    form (casimirResidualTwelve F ω b hs iP) (casimirResidualTwelve F ω b hs iP) =
      46764556031250 / 230351 ∧ casimirResidualTwelve F ω b hs iP ≠ 0 := by
  let _ := b.finiteDimensional_of_finite
  have square : form (casimir F 12 iP b hs) (casimir F 12 iP b hs) = 21113878579659405 / 16 := by
    rw [casimir_pair_eq_neg_trace vir grades gradeOne iP hi primaryRange ⟨6, by decide⟩
      b hs pairing translate virAdj adjP (casimir_mem_grade iP primaryRange b hs 12),
      casimirTwelve_projectedZeroMode_of_crossing vir grades gradeOne iP hi primaryRange
        b hs dim translate weightThree pairing virAdj adjP span4 span6 crossing,
      map_smul, LinearMap.trace_id, Module.finrank_eq_card_basis b, dim, smul_eq_mul]
    norm_num
  exact ⟨square, casimirResidualTwelve_square_of_square vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP square⟩

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP
  span4 span6 in
/-- Ordinary modes and the low vacuum Ward data force the nonzero weight-twelve residual. -/
theorem casimirResidualTwelve_square :
    form (casimir F 12 iP b hs) (casimir F 12 iP b hs) = 21113878579659405 / 16 ∧
    form (casimirResidualTwelve F ω b hs iP) (casimirResidualTwelve F ω b hs iP) =
      46764556031250 / 230351 ∧ casimirResidualTwelve F ω b hs iP ≠ 0 := by
  have symm : s.IsSymm := ⟨fun x y => by rw [← pairing, ← pairing, grades.symmetric.eq]⟩
  exact casimirResidualTwelve_square_of_crossing vir grades gradeOne iP hi primaryRange b hs
    dim translate weightThree pairing virAdj adjP span4 span6
    (genusZeroCrossingOfGrading iP (primary_mem_grade_three iP primaryRange) b hs symm
      grades.vacuum_span gradeOne)

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP in
private theorem casimirResidualTwelve_square_of_vacuum_casimirs
    (vacuum4 : casimir F 4 iP b hs ∈ descendantLevel F ω F.vacuum 4)
    (vacuum6 : casimir F 6 iP b hs ∈ descendantLevel F ω F.vacuum 6) :
    form (casimir F 12 iP b hs) (casimir F 12 iP b hs) = 21113878579659405 / 16 ∧
    form (casimirResidualTwelve F ω b hs iP) (casimirResidualTwelve F ω b hs iP) =
      46764556031250 / 230351 ∧ casimirResidualTwelve F ω b hs iP ≠ 0 := by
  have span4 : casimir F 4 iP b hs ∈ Submodule.span ℂ
      (Set.range fun j => vacuumWord F ω (C48VacuumWard.word 0 j)) := by
    rw [← C48VacuumWard.descendantLevel_eq_word_span vir 0]
    exact vacuum4
  have span6 : casimir F 6 iP b hs ∈ Submodule.span ℂ
      (Set.range fun j => vacuumWord F ω (C48VacuumWard.word 2 j)) := by
    rw [← C48VacuumWard.descendantLevel_eq_word_span vir 2]
    exact vacuum6
  exact casimirResidualTwelve_square vir grades gradeOne iP hi primaryRange b hs dim translate
    weightThree pairing virAdj adjP span4 span6

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP in
/-- The conformal 11-design of grade three supplies both lower vacuum spans
needed for the nonzero weight-twelve residual square. -/
theorem casimirResidualTwelve_square_of_trace_design
    [FiniteDimensional ℂ (G.grade 4)] [FiniteDimensional ℂ (G.grade 6)]
    (nondegenerate4 : (form.restrict (G.grade 4)).Nondegenerate)
    (nondegenerate6 : (form.restrict (G.grade 6)).Nondegenerate)
    (design : GradeThreeConformalTraceDesign G ω 11) :
    form (casimir F 12 iP b hs) (casimir F 12 iP b hs) = 21113878579659405 / 16 ∧
    form (casimirResidualTwelve F ω b hs iP) (casimirResidualTwelve F ω b hs iP) =
      46764556031250 / 230351 ∧ casimirResidualTwelve F ω b hs iP ≠ 0 := by
  apply casimirResidualTwelve_square_of_vacuum_casimirs vir grades gradeOne iP hi
    primaryRange b hs dim translate weightThree pairing virAdj adjP
  · exact casimir_mem_vacuum_of_trace_design vir grades gradeOne iP hi primaryRange
      (by decide) (by decide) b hs pairing translate virAdj adjP nondegenerate4 design
  · exact casimir_mem_vacuum_of_trace_design vir grades gradeOne iP hi primaryRange
      (by decide) (by decide) b hs pairing translate virAdj adjP nondegenerate6 design

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP in
/-- Vacuum membership of the lower Casimirs gives primarity by the Gram
projection and the nonzero square by genus-zero crossing. -/
theorem casimirResidualTwelve_primary_of_vacuum_casimirs
    (high : ∀ n, 4 ≤ n → n < 12 → casimir F n iP b hs ∈ descendantLevel F ω F.vacuum n) :
    casimirResidualTwelve F ω b hs iP ∈ G.grade 12 ∧
    μ 1 ω (casimirResidualTwelve F ω b hs iP) =
      (12 : ℂ) • casimirResidualTwelve F ω b hs iP ∧
    (∀ m > (0 : ℤ), μ (m + 1) ω (casimirResidualTwelve F ω b hs iP) = 0) ∧
    form (casimirResidualTwelve F ω b hs iP) (casimirResidualTwelve F ω b hs iP) =
      46764556031250 / 230351 ∧ casimirResidualTwelve F ω b hs iP ≠ 0 := by
  have lower := casimir_mem_vacuum_below_twelve_of_high vir grades gradeOne iP primaryRange
    b hs translate weightThree high
  obtain ⟨grade, highest⟩ := casimirResidualTwelve_primary vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP
    (descendantLevel_twelve_eq_word_span vir).symm lower
    (vacuumLevel_nondegenerate_below_twelve vir grades virAdj)
  obtain ⟨_, square, nonzero⟩ := casimirResidualTwelve_square_of_vacuum_casimirs vir grades
    gradeOne iP hi primaryRange b hs dim translate weightThree pairing virAdj adjP
    (high 4 (by decide) (by decide)) (high 6 (by decide) (by decide))
  exact ⟨grade, casimirResidualTwelve_weight vir grades gradeOne iP primaryRange
    b hs translate weightThree, highest, square, nonzero⟩

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP in
/-- Under the grade-three conformal 11-design hypotheses, the weight-twelve
Casimir residual is a nonzero Virasoro primary of the stated invariant square. -/
theorem casimirResidualTwelve_primary_of_trace_design
    (finite : ∀ n, 4 ≤ n → n < 12 → FiniteDimensional ℂ (G.grade n))
    (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)
    (design : GradeThreeConformalTraceDesign G ω 11) :
    casimirResidualTwelve F ω b hs iP ∈ G.grade 12 ∧
    μ 1 ω (casimirResidualTwelve F ω b hs iP) =
      (12 : ℂ) • casimirResidualTwelve F ω b hs iP ∧
    (∀ m > (0 : ℤ), μ (m + 1) ω (casimirResidualTwelve F ω b hs iP) = 0) ∧
    form (casimirResidualTwelve F ω b hs iP) (casimirResidualTwelve F ω b hs iP) =
      46764556031250 / 230351 ∧ casimirResidualTwelve F ω b hs iP ≠ 0 :=
  casimirResidualTwelve_primary_of_vacuum_casimirs vir grades gradeOne iP hi primaryRange b hs
    dim translate weightThree pairing virAdj adjP
    (fun n h4 h12 => casimir_mem_vacuum_below_twelve vir grades gradeOne iP hi primaryRange
      b hs translate weightThree pairing virAdj adjP finite nondegenerate design n (by omega) h12)

#print axioms casimirResidualTwelve_square_of_trace_design
#print axioms casimirResidualTwelve_primary_of_trace_design
#print axioms descendantLevel_twelve_eq_word_span
#print axioms vacuumLevel_nondegenerate_below_twelve

run_cmd do
  for name in [``descendantLevel_twelve_eq_word_span, ``lower_vacuum_gram_certificate,
      ``vacuumLevel_nondegenerate_below_twelve, ``casimirResidualTwelve_primary_of_trace_design] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

#print axioms genusZeroCrossingOfGrading
#print axioms casimirResidualTwelve_square

#print axioms casimirTwelve_projectedZeroMode_of_crossing
#print axioms casimirResidualTwelve_square_of_crossing

end Crossing

section MixedMatrixElement

open StateFieldResidueReconstruction (integerBinomial epsilon)
open C48MixedPrimaryTrace (primary_commutator translation_mode_of_conformal)

/-- The ordinary Borcherds commutator with nonnegative first mode index. -/
theorem nonnegative_mode_commutator (a r x : V) (m : ℕ) (n : ℤ) :
    μ m a (μ n r x) - μ n r (μ m a x) =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) •
        μ ((m : ℤ) + n - j) (μ j a r) x := by
  have raw := (F.borcherds a r x m n 0).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial m j • μ ((m : ℤ) + n - j) (μ (0 + j) a r) x) =
    ∑ᶠ j : ℕ, ((-1 : ℂ)^j * integerBinomial 0 j) •
      (μ ((m : ℤ) + 0 - j) a (μ (n + j) r x) -
        epsilon 0 • μ (n + 0 - j) r (μ ((m : ℤ) + j) a x)) at raw
  have choose (j : ℕ) : integerBinomial m j = (m.choose j : ℂ) := by
    simp [integerBinomial, Ring.choose_natCast]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (m + 1)),
    finsum_eq_single _ 0] at raw
  · simp only [choose, zero_add] at raw
    simpa [integerBinomial, epsilon] using raw.symm
  · intro j hj
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)]
  · intro j hj
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun h => hj ?_)
    simp [choose, Nat.choose_eq_zero_of_lt (by omega : m < j)]

include gradeOne in
/-- Compression of the ordinary (3,5) commutator to the actual grade-three
primary summand. The weight-five zero mode annihilates the vacuum line and
preserves its orthogonal complement, so the vacuum terms drop out. -/
theorem projected_mixed_commutator
    (hn : s.Nondegenerate)
    (pairing : ∀ p q : P, form (iP p) (iP q) = s p q)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (j : ℤ) (x y : V), form (μ (1 - j) ω x) y = form x (μ (j + 1) ω y))
    {a r : V} (ha : a ∈ G.grade 3) (hr : r ∈ G.grade 5)
    (weightR : μ 1 ω r = (5 : ℂ) • r)
    (highestR : ∀ j > (0 : ℤ), μ (j + 1) ω r = 0)
    (adjR : ∀ x y : V, form (μ 4 r x) y = -form x (μ 4 r y)) :
    projectedZeroModeAt e ha * projectedZeroModeAt e hr -
      projectedZeroModeAt e hr * projectedZeroModeAt e ha =
      projectedZeroModeAt e (G.mode_mem ha hr 2) +
        (2 : ℂ) • projectedZeroModeAt e (G.mode_mem ha hr 1) +
        projectedZeroModeAt e (G.mode_mem ha hr 0) := by
  let d := μ (-2) ω F.vacuum
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  have split_mode {h : ℤ} {v : V} (hv : v ∈ G.grade h) (p : P) :
      ∃ c : ℂ, μ (h - 1) v (iP p) = iP (projectedZeroModeAt e hv p) + c • d := by
    let z := (e).symm (G.modeBlock hv 3 3 (e (p, 0)))
    refine ⟨z.2, ?_⟩
    have hz := congrArg Subtype.val ((e).apply_symm_apply (G.modeBlock hv 3 3 (e (p, 0))))
    change (e z : V) = μ (h + 3 - 3 - 1) v (e (p, 0) : V) at hz
    rw [coords z, add_sub_cancel_right, coords (p, 0), zero_smul, add_zero] at hz
    exact hz.symm
  have kill : μ 4 r d = 0 := by
    have law := primary_commutator (translation_mode_of_conformal translate)
      (show μ 0 ω r = F.translation r by rw [translate]) (h := 5) weightR highestR (-3) 4 F.vacuum
    have c4 : μ 4 r F.vacuum = 0 := F.creativity _ _ (by decide)
    have c1 : μ 1 r F.vacuum = 0 := F.creativity _ _ (by decide)
    norm_num only [Int.reduceAdd] at law
    rw [c4, c1, map_zero, smul_zero, zero_sub, neg_eq_zero] at law
    exact law
  have vac_pair (p : P) : form d (iP p) = 0 := by
    change form (μ (1 - 3) ω F.vacuum) (iP p) = 0
    rw [virAdj, primary_highest vir grades gradeOne iP primaryRange p 3 (by decide), map_zero]
  have vac_norm : form d d = 96 := by
    change form (μ (1 - 3) ω F.vacuum) d = _
    rw [virAdj 3, show (3 : ℤ) + 1 = 4 by decide]
    change form F.vacuum (μ 4 ω (μ (-2) ω F.vacuum)) = _
    rw [C48PrimaryGradeThree.mode_three_descendant vir, map_smul, smul_eq_mul,
      grades.vacuum_norm, mul_one]
  have r_preserves (p : P) : μ 4 r (iP p) = iP (projectedZeroModeAt e hr p) := by
    obtain ⟨c, hc⟩ := split_mode hr p
    change μ 4 r (iP p) = _ at hc
    have z := adjR (iP p) d
    rw [kill, map_zero, neg_zero, hc, form.map_add₂, form.map_smul₂,
      grades.symmetric.eq (iP _), vac_pair, vac_norm, zero_add, smul_eq_mul] at z
    have cz : c = 0 := (mul_eq_zero.mp z).resolve_right (by norm_num)
    rw [hc, cz, zero_smul, add_zero]
  have a_then_r (p : P) : μ 4 r (μ 2 a (iP p)) =
      μ 4 r (iP (projectedZeroModeAt e ha p)) := by
    obtain ⟨c, hc⟩ := split_mode ha p
    change μ 2 a (iP p) = _ at hc
    rw [hc, map_add, map_smul, kill, smul_zero, add_zero]
  apply LinearMap.ext
  intro p
  apply sub_eq_zero.mp
  apply hn.1
  intro q
  rw [s.map_sub₂, sub_eq_zero, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    s.map_sub₂]
  simp only [s.map_add₂, s.map_smul₂, smul_eq_mul]
  rw [← projectedZeroModeAt_pair vir grades gradeOne iP hi primaryRange pairing virAdj ha,
    ← projectedZeroModeAt_pair vir grades gradeOne iP hi primaryRange pairing virAdj hr,
    ← projectedZeroModeAt_pair vir grades gradeOne iP hi primaryRange pairing virAdj
      (G.mode_mem ha hr 2),
    ← projectedZeroModeAt_pair vir grades gradeOne iP hi primaryRange pairing virAdj
      (G.mode_mem ha hr 1),
    ← projectedZeroModeAt_pair vir grades gradeOne iP hi primaryRange pairing virAdj
      (G.mode_mem ha hr 0)]
  change form (μ 2 a (iP (projectedZeroModeAt e hr p))) (iP q) -
    form (μ 4 r (iP (projectedZeroModeAt e ha p))) (iP q) =
    form (μ 4 (μ 2 a r) (iP p)) (iP q) +
      2 * form (μ 5 (μ 1 a r) (iP p)) (iP q) + form (μ 6 (μ 0 a r) (iP p)) (iP q)
  rw [← r_preserves p, ← a_then_r p, ← form.map_sub₂]
  have ordinary := nonnegative_mode_commutator (F := F) a r (iP p) 2 4
  norm_num [Finset.sum_range_succ, Nat.choose] at ordinary
  rw [ordinary, form.map_add₂, form.map_add₂, form.map_smul₂, smul_eq_mul]
  ring

#print axioms nonnegative_mode_commutator
#print axioms projected_mixed_commutator

/-- Here `h - 1` is the mode on the seed, so `h` includes any shift
between the weights of the two highest-weight vectors. -/
private theorem descendant_mode_pair {u x y : V} {p : ℂ} (h k : ℤ) (hk : 0 < k)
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

/-- A negative Virasoro mode on an insertion has an explicit zero-mode
pairing between highest-weight vectors. The insertion may be a descendant. -/
theorem descendant_zero_mode_pair {u x y : V} {p : ℂ} (h k : ℤ) (hk : 0 < k)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (j : ℤ) (v w : V), form (μ (1 - j) ω v) w = form v (μ (j + 1) ω w))
    (weightX : μ 1 ω x = p • x)
    (highestX : ∀ j > (0 : ℤ), μ (j + 1) ω x = 0)
    (highestY : ∀ j > (0 : ℤ), μ (j + 1) ω y = 0) :
    form (μ (h + k - 1) (μ (1 - k) ω u) x) y =
      (-epsilon (1 - k) * ((h : ℂ) + p * ((k : ℂ) - 1))) *
        form (μ (h - 1) u x) y :=
  descendant_mode_pair h k hk translate virAdj weightX highestX highestY

include gradeOne in
/-- The weight-three primary component of the ordinary mixed iterate `a₄r`
is the negative of the weight-five zero mode on `a`, by skew symmetry. -/
theorem mixed_mode_four_primary_coordinate (hn : s.Nondegenerate)
    (pairing : ∀ p q : P, form (iP p) (iP q) = s p q)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (j : ℤ) (v w : V), form (μ (1 - j) ω v) w = form v (μ (j + 1) ω w))
    (p : P) {r : V} (hr : r ∈ G.grade 5) :
    ((e).symm (⟨μ 4 (iP p) r,
      G.mode_mem (primary_mem_grade_three iP primaryRange p) hr 4⟩ : G.grade 3)).1 =
      -projectedZeroModeAt e hr p := by
  let x : G.grade 3 := ⟨μ 4 (iP p) r,
    G.mode_mem (primary_mem_grade_three iP primaryRange p) hr 4⟩
  let z := (e).symm x
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  have split : μ 4 (iP p) r = iP z.1 + z.2 • μ (-2) ω F.vacuum :=
    (congrArg Subtype.val ((e).apply_symm_apply x)).symm.trans (coords z)
  change z.1 = -projectedZeroModeAt e hr p
  apply sub_eq_zero.mp
  apply hn.1
  intro q
  have vac_pair : form (μ (-2) ω F.vacuum) (iP q) = 0 := by
    rw [show (-2 : ℤ) = 1 - 3 by decide, virAdj,
      primary_highest vir grades gradeOne iP primaryRange q 3 (by decide), map_zero]
  have coord_pair : form (μ 4 (iP p) r) (iP q) = s z.1 q := by
    rw [split, form.map_add₂, form.map_smul₂, vac_pair, smul_zero, add_zero, pairing]
  have translation_pair (v : V) : form (F.translation v) (iP q) = 0 := by
    rw [translate, show (0 : ℤ) = 1 - 1 by decide, virAdj,
      primary_highest vir grades gradeOne iP primaryRange q 1 (by decide), map_zero]
  have skew := skew_pair 5 grades.symmetric (a := iP p) (v := r) (z := iP q) translation_pair
  change form (iP q) (μ 4 (iP p) r) = (-1 : ℂ)^ (5 : ℤ) * form (μ 4 r (iP p)) (iP q) at skew
  rw [grades.symmetric.eq (iP q), coord_pair] at skew
  rw [show form (μ 4 r (iP p)) (iP q) = s (projectedZeroModeAt e hr p) q from
    projectedZeroModeAt_pair vir grades gradeOne iP hi primaryRange pairing virAdj hr p q] at skew
  norm_num at skew
  rw [s.map_sub₂, map_neg, LinearMap.neg_apply, skew, sub_self]

#print axioms descendant_zero_mode_pair
#print axioms mixed_mode_four_primary_coordinate

section MixedChannels

open C48VacuumWard (descendant)

local notation "L" => fun (n : ℤ) => μ (n + 1) ω

/-- The zero-mode pairing of a negative-mode word, normalized by the pairing
of its seed. The weight increases by the sum of the remaining indices. -/
def descendantPairFactor (h : ℤ) : List ℤ → ℂ
  | [] => 1
  | k :: ks => (-epsilon (1 - k) * ((h + ks.sum : ℤ) + 3 * ((k : ℂ) - 1))) *
      descendantPairFactor h ks

theorem descendant_word_zero_mode_pair {u x y : V} (h : ℤ) (ks : List ℤ)
    (valid : ∀ k ∈ ks, 0 < k)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (j : ℤ) (v w : V), form (μ (1 - j) ω v) w = form v (L j w))
    (weightX : L 0 x = (3 : ℂ) • x)
    (highestX : ∀ j > (0 : ℤ), L j x = 0)
    (highestY : ∀ j > (0 : ℤ), L j y = 0) :
    form (μ (h + ks.sum - 1) (descendant F ω u ks) x) y =
      descendantPairFactor h ks * form (μ (h - 1) u x) y := by
  induction ks with
  | nil => simp [descendant, descendantPairFactor]
  | cons k ks ih =>
    rw [List.sum_cons, descendant, show h + (k + ks.sum) - 1 = h + ks.sum + k - 1 by omega,
      descendant_zero_mode_pair _ _ (valid k (by simp)) translate virAdj weightX highestX highestY,
      ih (fun j hj => valid j (List.mem_cons_of_mem _ hj)), descendantPairFactor]
    ring

/-- The mixed iterate has its Ward coefficient at every positive mode, with
`j` indexing the weight of the iterate. -/
theorem mixed_iterate_ward {a r : V} (j n : ℤ) (hn : 0 < n)
    (translate : F.translation = μ 0 ω) (weightA : L 0 a = (3 : ℂ) • a)
    (highestA : ∀ m > (0 : ℤ), L m a = 0) (highestR : ∀ m > (0 : ℤ), L m r = 0) :
    L n (μ (7 - j) a r) = ((2 * n + j - 5 : ℤ) : ℂ) • μ (7 - (j - n)) a r := by
  have step := primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω a = F.translation a by rw [translate]) (h := 3) weightA highestA n (7 - j) r
  rw [highestR n hn, map_zero, sub_zero,
    show (n + 1) * (3 - 1) - (7 - j) = 2 * n + j - 5 by omega,
    show n + (7 - j) = 7 - (j - n) by omega] at step
  exact step

private theorem mixed_iterate_weight {a r : V} (j : ℤ)
    (translate : F.translation = μ 0 ω) (weightA : L 0 a = (3 : ℂ) • a)
    (highestA : ∀ m > (0 : ℤ), L m a = 0) (weightR : L 0 r = (5 : ℂ) • r) :
    L 0 (μ (7 - j) a r) = (j : ℂ) • μ (7 - j) a r := by
  have step := primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω a = F.translation a by rw [translate]) (h := 3) weightA highestA 0 (7 - j) r
  change μ 1 ω r = _ at weightR
  simp only [zero_add, weightR, map_smul, sub_eq_iff_eq_add,
    show (1 : ℤ) * (3 - 1) - (7 - j) = j - 5 by omega] at step
  change μ 1 ω (μ (7 - j) a r) = _
  rw [step]
  push_cast
  module

private theorem highest_of_one_two {u : V} (vir : VirasoroRelations F ω)
    (one : L 1 u = 0) (two : L 2 u = 0) : ∀ n > (0 : ℤ), L n u = 0 := by
  have step (n : ℕ) : L ((n : ℤ) + 2) u = 0 := by
    induction n with
    | zero => simpa using two
    | succ n ih =>
      have h := vir 1 ((n : ℤ) + 2) u
      rw [one, ih, map_zero, map_zero, zero_add, central, ite_eq_right (by omega),
        Int.cast_zero, zero_smul, add_zero] at h
      have scalar : ((1 - ((n : ℤ) + 2) : ℤ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (1 - ((n : ℤ) + 2) : ℤ) ≠ 0 by omega)
      have hz := (smul_eq_zero.mp h.symm).resolve_left scalar
      rwa [show (1 + ((n : ℤ) + 2) + 1 : ℤ) = (n.succ : ℤ) + 2 + 1 by omega] at hz
  intro n hn
  by_cases h : n = 1
  · simpa [h] using one
  · have hn' : (((n - 2).toNat : ℕ) : ℤ) + 2 = n := by omega
    simpa only [hn'] using step (n - 2).toNat

open C48VacuumWard (primaryWordAction primaryWordAction_sound)

/-- Each row lists ordered Virasoro words and exact rational coefficients.
The first index is the seed weight and the second is the output weight. -/
private def mixedChannelWords (h j : ℤ) : List (ℚ × List ℤ) :=
  if h = j then [(1, [])] else
    match h, j with
    | 3, 4 => [(1/6, [1])]
    | 3, 5 => [(1/9, [2])]
    | 3, 6 => [(7/120, [3]), (1/60, [2, 1]), (-1/480, [1, 1, 1])]
    | 3, 7 => [(8021/251340, [4]), (13981/1508040, [3, 1]), (76/12567, [2, 2]),
        (-361/754020, [2, 1, 1]), (-3467/18096480, [1, 1, 1, 1])]
    | 4, 5 => [(1/4, [1])]
    | 4, 6 => [(1/9, [2]), (5/216, [1, 1])]
    | 4, 7 => [(203/3537, [3]), (95/3537, [2, 1]), (17/42444, [1, 1, 1])]
    | 5, 6 => [(3/10, [1])]
    | 5, 7 => [(48/439, [2]), (87/2195, [1, 1])]
    | 6, 7 => [(1/3, [1])]
    | _, _ => []

/-- The weight-`j` descendant in the mixed channel seeded at weight `h`. -/
def mixedChannel (F : StateFieldVertexAlgebra V) (ω : V) (h j : ℤ) (u : V) : V :=
  ((mixedChannelWords h j).map fun (c, w) => (c : ℂ) • descendant F ω u w).sum

private theorem mixedChannel_self (h : ℤ) (u : V) : mixedChannel F ω h h u = u := by
  simp [mixedChannel, mixedChannelWords, descendant]

private theorem descendant_one_two (vir : VirasoroRelations F ω) (u : V) :
    descendant F ω u [1, 2] = descendant F ω u [2, 1] + descendant F ω u [3] := by
  simpa [descendant, central] using vir (-1) (-2) u

set_option maxHeartbeats 1600000 in
-- The finite check expands every word in the ten nontrivial channel rows.
private theorem mixedChannel_ward {u : V} {h j : ℤ} (vir : VirasoroRelations F ω)
    (weight : L 0 u = (h : ℂ) • u) (highest : ∀ n > (0 : ℤ), L n u = 0)
    (hh : 3 ≤ h) (hj : h < j) (upper : j ≤ 7) (n : ℤ) (hn : n = 1 ∨ n = 2) :
    L n (mixedChannel F ω h j u) =
      ((2 * n + j - 5 : ℤ) : ℂ) • mixedChannel F ω h (j - n) u := by
  simp only [mixedChannel, map_list_sum, List.map_map]
  have action : ((L n) ∘ (fun p : ℚ × List ℤ => (p.1 : ℂ) • descendant F ω u p.2)) =
      (fun (c, w) => (c : ℂ) •
        ((primaryWordAction h n w).map fun (d, z) => (d : ℂ) • descendant F ω u z).sum) := by
    funext p
    obtain ⟨c, w⟩ := p
    change L n ((c : ℂ) • descendant F ω u w) = _
    rw [map_smul, primaryWordAction_sound vir weight highest]
  rw [action]
  have hh7 : h ≤ 7 := by omega
  have hj3 : 3 ≤ j := by omega
  rcases hn with rfl | rfl <;> interval_cases h <;> interval_cases j <;>
    norm_num [mixedChannelWords, primaryWordAction, central, smul_add, smul_smul,
      Rat.cast_div, descendant_one_two vir, Function.comp_def] <;> module

private theorem mixedChannel_below {h j : ℤ} (hj : j < h) (u : V) :
    mixedChannel F ω h j u = 0 := by
  unfold mixedChannel mixedChannelWords
  rw [ite_eq_right (ne_of_gt hj)]
  split <;> first | omega | simp

private theorem mixedChannel_word_spec {h j : ℤ} (hh : 3 ≤ h) (hj : h ≤ j) (hu : j ≤ 7)
    {t : ℚ × List ℤ} (ht : t ∈ mixedChannelWords h j) :
    (∀ k ∈ t.2, 0 < k) ∧ h + t.2.sum = j := by
  have hh7 : h ≤ 7 := by omega
  have hj3 : 3 ≤ j := by omega
  have cert : (mixedChannelWords h j).all (fun s =>
      s.2.all (fun k => decide (0 < k)) && decide (h + s.2.sum = j)) = true := by
    interval_cases h <;> interval_cases j <;> decide +kernel
  have spec := List.all_eq_true.mp cert t ht
  simpa only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using spec

private theorem descendant_weight {h : ℤ} {u : V} (vir : VirasoroRelations F ω)
    (weight : L 0 u = (h : ℂ) • u) (ks : List ℤ) :
    L 0 (descendant F ω u ks) = ((h + ks.sum : ℤ) : ℂ) • descendant F ω u ks := by
  induction ks with
  | nil => simpa [descendant] using weight
  | cons k ks ih =>
    change μ 1 ω (descendant F ω u (k :: ks)) = _
    change μ 1 ω (descendant F ω u ks) = _ at ih
    have step := vir 0 (-k) (descendant F ω u ks)
    have hc : central 0 (-k) = 0 := by simp [central]
    simp only [show -k + 1 = 1 - k by omega, ← descendant.eq_2, zero_add,
      zero_sub, neg_neg, hc, Int.cast_zero, zero_smul, add_zero] at step
    rw [List.sum_cons, step, ih, map_smul, ← descendant.eq_2,
      ← add_smul]
    push_cast
    ring_nf

private theorem mixedChannel_weight {h j : ℤ} {u : V} (vir : VirasoroRelations F ω)
    (weight : L 0 u = (h : ℂ) • u) (hh : 3 ≤ h) (hj : h ≤ j) (hu : j ≤ 7) :
    L 0 (mixedChannel F ω h j u) = (j : ℂ) • mixedChannel F ω h j u := by
  simp only [mixedChannel, map_list_sum, List.smul_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨c, w⟩ hw
  have ws := (mixedChannel_word_spec hh hj hu hw).2
  change L 0 ((c : ℂ) • descendant F ω u w) = (j : ℂ) • ((c : ℂ) • descendant F ω u w)
  rw [map_smul, descendant_weight vir weight, ws, smul_comm]

private theorem mixedChannel_mem_grade {h j : ℤ} {u : V} (homega : ω ∈ G.grade 2)
    (grade : u ∈ G.grade h) (hh : 3 ≤ h) (hj : h ≤ j) (hu : j ≤ 7) :
    mixedChannel F ω h j u ∈ G.grade j := by
  have word_grade (w : List ℤ) : descendant F ω u w ∈ G.grade (h + w.sum) := by
    induction w with
    | nil => simpa [descendant] using grade
    | cons k w ih =>
      simpa only [descendant, List.sum_cons,
        show 2 + (h + w.sum) - (1 - k) - 1 = h + (k + w.sum) by omega] using
        G.mode_mem homega ih (1 - k)
  unfold mixedChannel
  apply list_sum_mem
  intro x hx
  obtain ⟨⟨c, w⟩, hw, rfl⟩ := List.mem_map.mp hx
  exact (G.grade j).smul_mem _ ((mixedChannel_word_spec hh hj hu hw).2 ▸ word_grade w)

private theorem grade_two_zero_of_L2_zero (vir : VirasoroRelations F ω)
    (grades : LowerGrades G ω form) {v : V} (mem : v ∈ G.grade 2) (kill : L 2 v = 0) :
    v = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (grades.conformal_span ▸ mem)
  have conformal : L 2 ω = (24 : ℂ) • F.vacuum :=
    C48PrimaryGradeThree.mode_two_conformal vir
  rw [← hc, map_smul, conformal, smul_smul] at kill
  have vac : F.vacuum ≠ 0 := by
    intro hz
    have norm := grades.vacuum_norm
    rw [hz, map_zero] at norm
    norm_num at norm
  have cz : c = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp kill).resolve_right vac)).resolve_right
    (by norm_num)
  rw [← hc, cz, zero_smul]

private theorem mixed_iterate_below_three (vir : VirasoroRelations F ω)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    {a r : V} (ha : a ∈ G.grade 3) (hr : r ∈ G.grade 5)
    (translate : F.translation = μ 0 ω) (weightA : L 0 a = (3 : ℂ) • a)
    (highestA : ∀ m > (0 : ℤ), L m a = 0) (highestR : ∀ m > (0 : ℤ), L m r = 0)
    (j : ℤ) (hj : j < 3) : μ (7 - j) a r = 0 := by
  let v (k : ℤ) := μ (7 - k) a r
  have grade (k : ℤ) : v k ∈ G.grade k := by
    simpa only [v, show 3 + 5 - (7 - k) - 1 = k by omega] using G.mode_mem ha hr (7 - k)
  have one : v 1 = 0 := by simpa [gradeOne] using grade 1
  have zero : v 0 = 0 := by
    have ward := mixed_iterate_ward 1 1 (by decide) translate weightA highestA highestR
    norm_num at ward
    change L 1 (v 1) = -((2 : ℂ) • v 0) at ward
    rw [one, map_zero] at ward
    exact (smul_eq_zero.mp (neg_eq_zero.mp ward.symm)).resolve_left (by norm_num)
  have two : v 2 = 0 := by
    have ward := mixed_iterate_ward 2 2 (by decide) translate weightA highestA highestR
    norm_num at ward
    change L 2 (v 2) = v 0 at ward
    exact grade_two_zero_of_L2_zero vir grades (grade 2) (ward.trans zero)
  change v j = 0
  by_cases neg : j < 0
  · simpa [G.negative j neg] using grade j
  · interval_cases j <;> assumption

private def mixedPrimarySeed (F : StateFieldVertexAlgebra V) (ω : V) (v : ℤ → V) (j : ℤ) : V :=
  v j - ∑ h ∈ Finset.Ico 3 j, mixedChannel F ω h j
    (if 3 ≤ h ∧ h < j then mixedPrimarySeed F ω v h else 0)
termination_by (j - 3).toNat
decreasing_by omega

private theorem mixedPrimarySeed_eq (v : ℤ → V) (j : ℤ) :
    mixedPrimarySeed F ω v j = v j - ∑ h ∈ Finset.Ico 3 j, mixedChannel F ω h j
      (mixedPrimarySeed F ω v h) := by
  rw [mixedPrimarySeed]
  congr 1
  exact Finset.sum_congr rfl fun h hh => by rw [ite_eq_left (Finset.mem_Ico.mp hh)]

private theorem mixedPrimarySeed_decomp (v : ℤ → V) {j : ℤ} (hj : 3 ≤ j) :
    v j = ∑ h ∈ Finset.Icc 3 j, mixedChannel F ω h j (mixedPrimarySeed F ω v h) := by
  rw [← Finset.Ico_insert_right hj, Finset.sum_insert Finset.right_notMem_Ico,
    mixedChannel_self, mixedPrimarySeed_eq, sub_add_cancel]

variable (F) in
/-- The weight-`j` component obtained by removing the lower Virasoro channels
from the ordinary mixed iterate `a₍₇₋ⱼ₎r`. -/
def mixedPrimaryComponent (ω a r : V) (j : ℤ) : V :=
  mixedPrimarySeed F ω (fun j => μ (7 - j) a r) j

private theorem mixedPrimaryComponent_spec (vir : VirasoroRelations F ω)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    {a r : V} (ha : a ∈ G.grade 3) (hr : r ∈ G.grade 5)
    (translate : F.translation = μ 0 ω) (weightA : L 0 a = (3 : ℂ) • a)
    (weightR : L 0 r = (5 : ℂ) • r) (highestA : ∀ m > (0 : ℤ), L m a = 0)
    (highestR : ∀ m > (0 : ℤ), L m r = 0) :
    let H := mixedPrimaryComponent F ω a r
    ∀ j, 3 ≤ j → j ≤ 7 →
      H j ∈ G.grade j ∧ L 0 (H j) = (j : ℂ) • H j ∧
      (∀ n > (0 : ℤ), L n (H j) = 0) ∧
      μ (7 - j) a r = ∑ h ∈ Finset.Icc 3 j, mixedChannel F ω h j (H h) := by
  let v (j : ℤ) := μ (7 - j) a r
  let H := mixedPrimaryComponent F ω a r
  have decomp (j : ℤ) : v j = ∑ h ∈ Finset.Icc 3 j, mixedChannel F ω h j (H h) := by
    by_cases hj : 3 ≤ j
    · exact mixedPrimarySeed_decomp v hj
    · rw [Finset.Icc_eq_empty_of_lt (by omega : j < 3), Finset.sum_empty]
      exact mixed_iterate_below_three vir grades gradeOne ha hr translate weightA highestA
        highestR j (by omega)
  have hg (j : ℤ) : v j ∈ G.grade j := by
    simpa only [v, show 3 + 5 - (7 - j) - 1 = j by omega] using G.mode_mem ha hr (7 - j)
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have seeds (j : ℤ) : 3 ≤ j → j ≤ 7 →
      H j ∈ G.grade j ∧ L 0 (H j) = (j : ℂ) • H j ∧ (∀ n > (0 : ℤ), L n (H j) = 0) := by
    induction hjn : (j - 3).toNat using Nat.strong_induction_on generalizing j with
    | h d ih =>
      intro hj hu
      have earlier (h : ℤ) (hh : h ∈ Finset.Ico 3 j) := by
        have bounds := Finset.mem_Ico.mp hh
        exact ih (h - 3).toNat (by omega) h rfl bounds.1 (by omega)
      have residual : H j = v j - ∑ h ∈ Finset.Ico 3 j, mixedChannel F ω h j (H h) :=
        mixedPrimarySeed_eq v j
      constructor
      · rw [residual]
        exact (G.grade j).sub_mem (hg j) (Submodule.sum_mem _ fun h hh =>
          mixedChannel_mem_grade homega (earlier h hh).1 (Finset.mem_Ico.mp hh).1
            (Finset.mem_Ico.mp hh).2.le hu)
      constructor
      · rw [residual, map_sub, map_sum]
        rw [show L 0 (v j) = (j : ℂ) • v j from
          mixed_iterate_weight j translate weightA highestA weightR, smul_sub, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun h hh => mixedChannel_weight vir (earlier h hh).2.1
          (Finset.mem_Ico.mp hh).1 (Finset.mem_Ico.mp hh).2.le hu
      have killed (n : ℤ) (hn : n = 1 ∨ n = 2) : L n (H j) = 0 := by
        have hpos : 0 < n := by omega
        have ward : L n (v j) = ((2 * n + j - 5 : ℤ) : ℂ) • v (j - n) :=
          mixed_iterate_ward j n hpos translate weightA highestA highestR
        rw [residual, map_sub, map_sum, ward]
        apply sub_eq_zero.mpr
        have terms : (∑ h ∈ Finset.Ico 3 j, L n (mixedChannel F ω h j (H h))) =
            ∑ h ∈ Finset.Ico 3 j, ((2 * n + j - 5 : ℤ) : ℂ) •
              mixedChannel F ω h (j - n) (H h) :=
          Finset.sum_congr rfl fun h hh => mixedChannel_ward vir (earlier h hh).2.1
            (earlier h hh).2.2 (Finset.mem_Ico.mp hh).1 (Finset.mem_Ico.mp hh).2 hu n hn
        rw [terms, ← Finset.smul_sum]
        congr 1
        rw [decomp (j - n)]
        apply Finset.sum_subset (Finset.Icc_subset_Ico_right (by omega))
        intro h hh hex
        apply mixedChannel_below
        have low := (Finset.mem_Ico.mp hh).1
        exact lt_of_not_ge fun le => hex (Finset.mem_Icc.mpr ⟨low, le⟩)
      exact highest_of_one_two vir (killed 1 (Or.inl rfl)) (killed 2 (Or.inr rfl))
  exact fun j hj hu => ⟨(seeds j hj hu).1, (seeds j hj hu).2.1,
    (seeds j hj hu).2.2, decomp j⟩

/-- For the actual mixed iterate `Vⱼ = a₍₇₋ⱼ₎r`, each residual after
subtracting the lower channels is a homogeneous Virasoro primary. -/
theorem mixed_iterate_primary_decomposition (vir : VirasoroRelations F ω)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    {a r : V} (ha : a ∈ G.grade 3) (hr : r ∈ G.grade 5)
    (translate : F.translation = μ 0 ω) (weightA : L 0 a = (3 : ℂ) • a)
    (weightR : L 0 r = (5 : ℂ) • r) (highestA : ∀ m > (0 : ℤ), L m a = 0)
    (highestR : ∀ m > (0 : ℤ), L m r = 0) :
    ∃ H : ℤ → V, ∀ j, 3 ≤ j → j ≤ 7 →
      H j ∈ G.grade j ∧ L 0 (H j) = (j : ℂ) • H j ∧
      (∀ n > (0 : ℤ), L n (H j) = 0) ∧
      μ (7 - j) a r = ∑ h ∈ Finset.Icc 3 j, mixedChannel F ω h j (H h) :=
  ⟨mixedPrimaryComponent F ω a r, mixedPrimaryComponent_spec vir grades gradeOne ha hr translate
    weightA weightR highestA highestR⟩

section PrimaryProducts

open C48VacuumWard (vacuumWord actOnWord actOnWord_sound)

local notation "w₂" => (-(1 / 8) : ℂ) • vacuumWord F ω [2]
local notation "w₃" => (-(1 / 16) : ℂ) • vacuumWord F ω [3]
local notation "w₄" => (-(69 / 2096) : ℂ) • vacuumWord F ω [4] -
  (1 / 131 : ℂ) • vacuumWord F ω [2, 2]
local notation "w₅" => (-(23 / 1048) : ℂ) • vacuumWord F ω [5] -
  (1 / 131 : ℂ) • vacuumWord F ω [3, 2]

variable (F ω form) in
/-- The weight-three residual of the mode-two product. -/
def primaryProductThree : V →ₗ[ℂ] V →ₗ[ℂ] V :=
  μ 2 - form.compr₂ ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight w₃)

variable (F ω form) in
/-- The weight-four residual after subtracting the weight-three and vacuum channels. -/
def primaryProductFour : V →ₗ[ℂ] V →ₗ[ℂ] V :=
  μ 1 - (1 / 2 : ℂ) • (primaryProductThree F ω form).compr₂ (L (-1)) -
    form.compr₂ ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight w₄)

variable (F ω form) in
/-- The weight-five residual after subtracting the weight-three, weight-four
and vacuum channels. -/
def primaryProductFive : V →ₗ[ℂ] V →ₗ[ℂ] V :=
  μ 0 - (1 / 2 : ℂ) • (primaryProductFour F ω form).compr₂ (L (-1)) -
    (8 / 75 : ℂ) • (primaryProductThree F ω form).compr₂ (L (-2)) -
    (3 / 25 : ℂ) • (primaryProductThree F ω form).compr₂ ((L (-1)).comp (L (-1))) -
    form.compr₂ ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight w₅)

private theorem primaryProductThree_apply (a b : V) :
    primaryProductThree F ω form a b = μ 2 a b - form a b • w₃ := rfl

private theorem primaryProductFour_apply (a b : V) :
    primaryProductFour F ω form a b =
      μ 1 a b - (1 / 2 : ℂ) • L (-1) (primaryProductThree F ω form a b) - form a b • w₄ := rfl

private theorem primaryProductFive_apply (a b : V) :
    primaryProductFive F ω form a b =
      μ 0 a b - (1 / 2 : ℂ) • L (-1) (primaryProductFour F ω form a b) -
      (8 / 75 : ℂ) • L (-2) (primaryProductThree F ω form a b) -
      (3 / 25 : ℂ) • L (-1) (L (-1) (primaryProductThree F ω form a b)) -
      form a b • w₅ := rfl

private theorem gradeThree_mode_five {a b : V} (grades : LowerGrades G ω form)
    (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 3)
    (topAdj : form (μ 5 a b) F.vacuum = -form b (μ (-1) a F.vacuum)) :
    μ 5 a b = (-form a b) • F.vacuum := by
  have mem := G.mode_mem ha hb 5
  change μ 5 a b ∈ G.grade 0 at mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (grades.vacuum_span ▸ mem)
  have create : μ (-1) a F.vacuum = a := F.creation a
  rw [create, grades.symmetric.eq b a, ← hc, form.map_smul₂, smul_eq_mul,
    grades.vacuum_norm, mul_one] at topAdj
  rw [← hc, topAdj]

private theorem primaryProduct_ward {a b : V}
    (translate : F.translation = μ 0 ω) (weightA : L 0 a = (3 : ℂ) • a)
    (highestA : ∀ n > (0 : ℤ), L n a = 0) (highestB : ∀ n > (0 : ℤ), L n b = 0)
    (j n : ℤ) (hn : 0 < n) :
    L n (μ j a b) = (((n + 1) * 2 - j : ℤ) : ℂ) • μ (n + j) a b := by
  have step := primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω a = F.translation a by rw [translate]) (h := 3) weightA highestA n j b
  rw [highestB n hn, map_zero, sub_zero] at step
  exact step

private theorem gradeThree_mode_three (vir : VirasoroRelations F ω)
    (grades : LowerGrades G ω form) {a b : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 3)
    (translate : F.translation = μ 0 ω) (weightA : L 0 a = (3 : ℂ) • a)
    (highestA : ∀ n > (0 : ℤ), L n a = 0) (highestB : ∀ n > (0 : ℤ), L n b = 0)
    (topAdj : form (μ 5 a b) F.vacuum = -form b (μ (-1) a F.vacuum)) :
    μ 3 a b = form a b • w₂ := by
  have mem := G.mode_mem ha hb 3
  change μ 3 a b ∈ G.grade 2 at mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (grades.conformal_span ▸ mem)
  have ward := primaryProduct_ward translate weightA highestA highestB 3 2 (by decide)
  norm_num at ward
  rw [gradeThree_mode_five grades ha hb topAdj, ← hc, map_smul,
    C48PrimaryGradeThree.mode_two_conformal vir, smul_smul, smul_smul] at ward
  have scalar := congrArg (form F.vacuum) ward
  simp only [map_smul, smul_eq_mul, grades.vacuum_norm, mul_one] at scalar
  norm_num at scalar
  have coeff : c = form a b * (-(1 / 8) : ℂ) := by linear_combination scalar / 24
  rw [← hc, coeff, ← smul_smul]
  change _ = form a b • ((-(1 / 8) : ℂ) • μ (-1) ω F.vacuum)
  rw [show μ (-1) ω F.vacuum = ω from F.creation ω]

private theorem primaryProduct_vacuum_ward (vir : VirasoroRelations F ω) :
    L 1 w₃ = (2 : ℂ) • w₂ ∧ L 2 w₃ = 0 ∧
    L 1 w₄ = (3 : ℂ) • w₃ ∧ L 2 w₄ = (5 : ℂ) • w₂ ∧
    L 1 w₅ = (4 : ℂ) • w₄ ∧ L 2 w₅ = (6 : ℂ) • w₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [map_sub, map_smul, actOnWord_sound vir] <;>
    norm_num [actOnWord, C48VacuumWard.central] <;> module

/-- The actual products at modes 2, 1 and 0 have primary residuals of weights
3, 4 and 5. The grading-to-L₀ law relates the homogeneous grades to eigenweights. -/
theorem primaryProduct_decomposition (vir : VirasoroRelations F ω)
    (grades : LowerGrades G ω form) {a b : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 3)
    (translate : F.translation = μ 0 ω) (weightA : L 0 a = (3 : ℂ) • a)
    (highestA : ∀ n > (0 : ℤ), L n a = 0) (highestB : ∀ n > (0 : ℤ), L n b = 0)
    (topAdj : form (μ 5 a b) F.vacuum = -form b (μ (-1) a F.vacuum))
    (gradeOne : G.grade 1 = ⊥)
    (gradedWeight : ∀ {h : ℤ} {u : V}, u ∈ G.grade h → L 0 u = (h : ℂ) • u) :
    let B := primaryProductThree F ω form a b
    let E := primaryProductFour F ω form a b
    let D := primaryProductFive F ω form a b
    (B ∈ G.grade 3 ∧ L 0 B = (3 : ℂ) • B ∧ (∀ n > (0 : ℤ), L n B = 0)) ∧
    (E ∈ G.grade 4 ∧ L 0 E = (4 : ℂ) • E ∧ (∀ n > (0 : ℤ), L n E = 0)) ∧
    (D ∈ G.grade 5 ∧ L 0 D = (5 : ℂ) • D ∧ (∀ n > (0 : ℤ), L n D = 0)) ∧
    μ 2 a b = B - (form a b / 16) • vacuumWord F ω [3] ∧
    μ 1 a b = E + (1 / 2 : ℂ) • F.translation B + form a b • w₄ ∧
    μ 0 a b = D + (1 / 2 : ℂ) • F.translation E + (8 / 75 : ℂ) • L (-2) B +
      (3 / 25 : ℂ) • F.translation (F.translation B) + form a b • w₅ := by
  let B := primaryProductThree F ω form a b
  let E := primaryProductFour F ω form a b
  let D := primaryProductFive F ω form a b
  have bDef := primaryProductThree_apply (F := F) (ω := ω) (form := form) a b
  have eDef := primaryProductFour_apply (F := F) (ω := ω) (form := form) a b
  have dDef := primaryProductFive_apply (F := F) (ω := ω) (form := form) a b
  change B = _ at bDef
  change E = μ 1 a b - (1 / 2 : ℂ) • L (-1) B - form a b • w₄ at eDef
  change D = μ 0 a b - (1 / 2 : ℂ) • L (-1) E - (8 / 75 : ℂ) • L (-2) B -
    (3 / 25 : ℂ) • L (-1) (L (-1) B) - form a b • w₅ at dDef
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have vac (rs : List ℤ) :
      vacuumWord F ω rs ∈ G.grade rs.sum :=
    C48VacuumWard.vacuumWord_mem_grade G homega
      (grades.vacuum_span ▸ Submodule.mem_span_singleton_self F.vacuum) rs
  have bg : B ∈ G.grade 3 := by
    rw [bDef]
    exact (G.grade 3).sub_mem (G.mode_mem ha hb 2)
      ((G.grade 3).smul_mem _ ((G.grade 3).smul_mem _ (vac [3])))
  have eg : E ∈ G.grade 4 := by
    rw [eDef]
    exact (G.grade 4).sub_mem
      ((G.grade 4).sub_mem (G.mode_mem ha hb 1)
        ((G.grade 4).smul_mem _ (G.mode_mem homega bg 0)))
      ((G.grade 4).smul_mem _ ((G.grade 4).sub_mem
        ((G.grade 4).smul_mem _ (vac [4])) ((G.grade 4).smul_mem _ (vac [2, 2]))))
  have bg₂ : L (-2) B ∈ G.grade 5 := by
    have h := G.mode_mem homega bg (-1)
    norm_num at h ⊢
    exact h
  have dg : D ∈ G.grade 5 := by
    rw [dDef]
    exact (G.grade 5).sub_mem
      ((G.grade 5).sub_mem ((G.grade 5).sub_mem ((G.grade 5).sub_mem (G.mode_mem ha hb 0)
        ((G.grade 5).smul_mem _ (G.mode_mem homega eg 0)))
        ((G.grade 5).smul_mem _ bg₂))
        ((G.grade 5).smul_mem _ (G.mode_mem homega (G.mode_mem homega bg 0) 0)))
      ((G.grade 5).smul_mem _ ((G.grade 5).sub_mem
        ((G.grade 5).smul_mem _ (vac [5])) ((G.grade 5).smul_mem _ (vac [3, 2]))))
  have bw := gradedWeight bg
  have ew := gradedWeight eg
  have dw := gradedWeight dg
  have ward (j n : ℤ) (hn : 0 < n) :=
    primaryProduct_ward translate weightA highestA highestB j n hn
  have ward21 := ward 2 1 (by decide)
  have ward22 := ward 2 2 (by decide)
  have ward11 := ward 1 1 (by decide)
  have ward12 := ward 1 2 (by decide)
  have ward01 := ward 0 1 (by decide)
  have ward02 := ward 0 2 (by decide)
  norm_num at ward21 ward22 ward11 ward12 ward01 ward02
  change L 1 (μ 2 a b) = (2 : ℂ) • μ 3 a b at ward21
  change L 2 (μ 2 a b) = (4 : ℂ) • μ 4 a b at ward22
  change L 1 (μ 1 a b) = (3 : ℂ) • μ 2 a b at ward11
  change L 2 (μ 1 a b) = (5 : ℂ) • μ 3 a b at ward12
  change L 1 (μ 0 a b) = (4 : ℂ) • μ 1 a b at ward01
  change L 2 (μ 0 a b) = (6 : ℂ) • μ 2 a b at ward02
  have three := gradeThree_mode_three vir grades ha hb translate weightA highestA highestB topAdj
  have four := gradeThree_mode_four gradeOne ha hb
  obtain ⟨v31, v32, v41, v42, v51, v52⟩ := primaryProduct_vacuum_ward vir
  have bh : ∀ n > (0 : ℤ), L n B = 0 := by
    apply highest_of_one_two vir
    · rw [bDef, map_sub, map_smul, v31, ward21, three]
      norm_num
      module
    · rw [bDef, map_sub, map_smul, v32, ward22, four]
      simp
  have b11 : L 1 (L (-1) B) = (6 : ℂ) • B := by
    simpa [descendant, primaryWordAction, C48VacuumWard.central] using
      primaryWordAction_sound vir bw bh 1 [1]
  have b21 : L 2 (L (-1) B) = 0 := by
    simpa [descendant, primaryWordAction, C48VacuumWard.central] using
      primaryWordAction_sound vir bw bh 2 [1]
  have eh : ∀ n > (0 : ℤ), L n E = 0 := by
    apply highest_of_one_two vir
    · rw [eDef, map_sub, map_sub, map_smul, map_smul, b11, v41, ward11, bDef]
      norm_num
      module
    · rw [eDef, map_sub, map_sub, map_smul, map_smul, b21, v42, ward12, three]
      norm_num
      module
  have e11 : L 1 (L (-1) E) = (8 : ℂ) • E := by
    simpa [descendant, primaryWordAction, C48VacuumWard.central] using
      primaryWordAction_sound vir ew eh 1 [1]
  have e21 : L 2 (L (-1) E) = 0 := by
    simpa [descendant, primaryWordAction, C48VacuumWard.central] using
      primaryWordAction_sound vir ew eh 2 [1]
  have b12 : L 1 (L (-2) B) = (3 : ℂ) • L (-1) B := by
    simpa [descendant, primaryWordAction, C48VacuumWard.central] using
      primaryWordAction_sound vir bw bh 1 [2]
  have b22 : L 2 (L (-2) B) = (36 : ℂ) • B := by
    have h := primaryWordAction_sound vir bw bh 2 [2]
    norm_num [descendant, primaryWordAction, C48VacuumWard.central] at h ⊢
    rw [h]
    module
  have b111 : L 1 (L (-1) (L (-1) B)) = (14 : ℂ) • L (-1) B := by
    have h := primaryWordAction_sound vir bw bh 1 [1, 1]
    norm_num [descendant, primaryWordAction, C48VacuumWard.central, map_smul] at h ⊢
    rw [h]
    module
  have b211 : L 2 (L (-1) (L (-1) B)) = (18 : ℂ) • B := by
    simpa [descendant, primaryWordAction, C48VacuumWard.central] using
      primaryWordAction_sound vir bw bh 2 [1, 1]
  have dh : ∀ n > (0 : ℤ), L n D = 0 := by
    apply highest_of_one_two vir
    · rw [dDef, map_sub, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
        e11, b12, b111, v51, ward01, eDef]
      module
    · rw [dDef, map_sub, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
        e21, b22, b211, v52, ward02, bDef]
      module
  have translateL : F.translation = L (-1) := translate
  refine ⟨⟨bg, bw, bh⟩, ⟨eg, ew, eh⟩, ⟨dg, dw, dh⟩, ?_, ?_, ?_⟩
  · change μ 2 a b = B - (form a b / 16) • vacuumWord F ω [3]
    rw [bDef]
    module
  · change μ 1 a b = E + (1 / 2 : ℂ) • F.translation B + form a b • w₄
    rw [translateL, eDef]
    module
  · change μ 0 a b = D + (1 / 2 : ℂ) • F.translation E + (8 / 75 : ℂ) • L (-2) B +
      (3 / 25 : ℂ) • F.translation (F.translation B) + form a b • w₅
    rw [translateL, dDef]
    module

#print axioms primaryProduct_decomposition

private theorem primaryProduct_skew {a b : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 3)
    (m : ℤ) (hm : m ≤ 5) :
    μ m a b = ∑ j ∈ Finset.range (6 - m).toNat,
      (((-1 : ℂ) ^ (m + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
        (F.translation ^ j) (μ (m + (j : ℤ)) b a) := by
  let term (j : ℕ) := (((-1 : ℂ) ^ (m + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
    (F.translation ^ j) (μ (m + (j : ℤ)) b a)
  have skew := ((SkewSymmetry.skew_symmetry F a b).1 m).2
  change μ m a b = ∑ᶠ j, term j at skew
  rw [skew]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  by_contra hs
  have notInRange : ¬ j < (6 - m).toNat := fun h => hs (Finset.mem_range.mpr h)
  have high : (5 : ℤ) < m + (j : ℤ) := by omega
  exact hj (by simp [term, gradeThree_mode_zero hb ha high])

private theorem primaryProduct_vacuum_translation (vir : VirasoroRelations F ω) :
    L (-1) w₂ = (2 : ℂ) • w₃ ∧
    L (-1) w₄ - (1 / 6 : ℂ) • L (-1) (L (-1) w₃) = (2 : ℂ) • w₅ := by
  have h2 := actOnWord_sound vir (-1) [2]
  have h3 := actOnWord_sound vir (-1) [3]
  have h4 := actOnWord_sound vir (-1) [4]
  have h22 := actOnWord_sound vir (-1) [2, 2]
  norm_num [actOnWord, C48VacuumWard.central] at h2 h3 h4 h22
  change L (-1) (vacuumWord F ω [2]) = vacuumWord F ω [3] at h2
  change L (-1) (vacuumWord F ω [3]) = (2 : ℂ) • vacuumWord F ω [4] at h3
  change L (-1) (vacuumWord F ω [4]) = (3 : ℂ) • vacuumWord F ω [5] at h4
  change L (-1) (vacuumWord F ω [2, 2]) =
    vacuumWord F ω [2, 3] + vacuumWord F ω [3, 2] at h22
  have comm := vir (-2) (-3) F.vacuum
  norm_num [C48VacuumWard.central] at comm
  change vacuumWord F ω [2, 3] = vacuumWord F ω [3, 2] + vacuumWord F ω [5] at comm
  constructor
  · rw [map_smul, h2]
    module
  · rw [map_sub, map_smul, map_smul, h4, h22, comm, map_smul, h3, map_smul, map_smul, h4]
    module

/-- The three primary products have odd, even and odd exchange parity.
Skew symmetry cancels the lower channels including the translated vacuum words. -/
theorem primaryProduct_swap (vir : VirasoroRelations F ω)
    (grades : LowerGrades G ω form) {a b : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 3)
    (translate : F.translation = μ 0 ω) (gradeOne : G.grade 1 = ⊥)
    (weightB : L 0 b = (3 : ℂ) • b)
    (highestA : ∀ n > (0 : ℤ), L n a = 0) (highestB : ∀ n > (0 : ℤ), L n b = 0)
    (topAdj : form (μ 5 b a) F.vacuum = -form a (μ (-1) b F.vacuum)) :
    primaryProductThree F ω form a b = -primaryProductThree F ω form b a ∧
    primaryProductFour F ω form a b = primaryProductFour F ω form b a ∧
    primaryProductFive F ω form a b = -primaryProductFive F ω form b a := by
  let g := form b a
  let B := primaryProductThree F ω form b a
  let E := primaryProductFour F ω form b a
  let D := primaryProductFive F ω form b a
  have bDef : B = μ 2 b a - g • w₃ := primaryProductThree_apply b a
  have eDef : E = μ 1 b a - (1 / 2 : ℂ) • L (-1) B - g • w₄ :=
    primaryProductFour_apply b a
  have dDef : D = μ 0 b a - (1 / 2 : ℂ) • L (-1) E - (8 / 75 : ℂ) • L (-2) B -
      (3 / 25 : ℂ) • L (-1) (L (-1) B) - g • w₅ := primaryProductFive_apply b a
  have bMode : μ 2 b a = B + g • w₃ := by rw [bDef]; module
  have eMode : μ 1 b a = E + (1 / 2 : ℂ) • L (-1) B + g • w₄ := by rw [eDef]; module
  have dMode : μ 0 b a = D + (1 / 2 : ℂ) • L (-1) E + (8 / 75 : ℂ) • L (-2) B +
      (3 / 25 : ℂ) • L (-1) (L (-1) B) + g • w₅ := by rw [dDef]; module
  have three : μ 3 b a = g • w₂ :=
    gradeThree_mode_three vir grades hb ha translate weightB highestB highestA topAdj
  have four := gradeThree_mode_four gradeOne hb ha
  have five := gradeThree_mode_five grades hb ha topAdj
  have s₂ := primaryProduct_skew ha hb 2 (by decide)
  have s₁ := primaryProduct_skew ha hb 1 (by decide)
  have s₀ := primaryProduct_skew ha hb 0 (by decide)
  norm_num [Finset.sum_range_succ, pow_succ', four, five, map_smul, F.translation_vacuum]
    at s₂ s₁ s₀
  have translateL : F.translation = L (-1) := translate
  obtain ⟨t₂, t₄⟩ := primaryProduct_vacuum_translation vir
  have bSwap : primaryProductThree F ω form a b = -B := by
    rw [primaryProductThree_apply, grades.symmetric.eq a b, s₂, bMode, three, translateL]
    change _ - g • w₃ = _
    simp only [map_smul, t₂]
    module
  have eSwap : primaryProductFour F ω form a b = E := by
    rw [primaryProductFour_apply, grades.symmetric.eq a b, bSwap, s₁, eMode, bMode, three,
      translateL]
    change _ - g • w₄ = _
    simp only [map_add, map_neg, map_smul, t₂]
    module
  refine ⟨bSwap, eSwap, ?_⟩
  rw [primaryProductFive_apply, grades.symmetric.eq a b, bSwap, eSwap, s₀, dMode, eMode,
    bMode, three, translateL]
  change _ - g • w₅ = _
  simp only [map_add, map_neg, map_smul, t₂]
  have h : L (-1) w₄ = (2 : ℂ) • w₅ + (1 / 6 : ℂ) • L (-1) (L (-1) w₃) := by
    rw [← t₄]
    module
  simp only [h, map_smul]
  module

#print axioms primaryProduct_swap

end PrimaryProducts

private theorem mixed_mode_two_split (a r : V) :
    μ 2 a r = mixedPrimaryComponent F ω a r 5 +
      (1 / 4 : ℂ) • L (-1) (mixedPrimaryComponent F ω a r 4) +
      (1 / 9 : ℂ) • L (-2) (mixedPrimaryComponent F ω a r 3) := by
  let H := mixedPrimaryComponent F ω a r
  have split : μ (7 - 5) a r = ∑ h ∈ Finset.Icc 3 5, mixedChannel F ω h 5 (H h) :=
    mixedPrimarySeed_decomp (fun j => μ (7 - j) a r) (by decide)
  rw [show Finset.Icc (3 : ℤ) 5 = {3, 4, 5} by decide +kernel] at split
  norm_num [Finset.sum_insert, mixedChannel, mixedChannelWords, descendant, Rat.cast_div] at split
  change μ 2 a r = H 5 + (1 / 4 : ℂ) • L (-1) (H 4) + (1 / 9 : ℂ) • L (-2) (H 3)
  rw [split]
  norm_num only [Int.reduceNeg, Int.reduceAdd]
  abel

private theorem mixed_mode_two_pair {x : V} (a r : V)
    (virAdj : ∀ (n : ℤ) (v w : V), form (L (-n) v) w = form v (L n w))
    (highestX : ∀ n > (0 : ℤ), L n x = 0) :
    form (μ 2 a r) x = form (mixedPrimaryComponent F ω a r 5) x := by
  rw [mixed_mode_two_split (ω := ω), form.map_add₂, form.map_add₂,
    form.map_smul₂, form.map_smul₂, virAdj 1, virAdj 2,
    highestX 1 (by decide), highestX 2 (by decide)]
  simp

private theorem mixed_mode_two_gram (vir : VirasoroRelations F ω) (formSymm : form.IsSymm)
    (virAdj : ∀ (n : ℤ) (v w : V), form (L (-n) v) w = form v (L n w))
    {a b r s : V}
    (specA : let H := mixedPrimaryComponent F ω a r
      ∀ j, 3 ≤ j → j ≤ 5 → L 0 (H j) = (j : ℂ) • H j ∧
        (∀ n > (0 : ℤ), L n (H j) = 0))
    (specB : let H := mixedPrimaryComponent F ω b s
      ∀ j, 3 ≤ j → j ≤ 5 → L 0 (H j) = (j : ℂ) • H j ∧
        (∀ n > (0 : ℤ), L n (H j) = 0)) :
    let X := mixedPrimaryComponent F ω a r
    let Y := mixedPrimaryComponent F ω b s
    form (μ 2 a r) (μ 2 b s) =
      form (X 5) (Y 5) + (1 / 2 : ℂ) * form (X 4) (Y 4) +
        (4 / 9 : ℂ) * form (X 3) (Y 3) := by
  let X := mixedPrimaryComponent F ω a r
  let Y := mixedPrimaryComponent F ω b s
  change form (μ 2 a r) (μ 2 b s) =
    form (X 5) (Y 5) + (1 / 2 : ℂ) * form (X 4) (Y 4) +
      (4 / 9 : ℂ) * form (X 3) (Y 3)
  have x5 := specA 5 (by decide) (by decide)
  have y3 := specB 3 (by decide) (by decide)
  have y4 := specB 4 (by decide) (by decide)
  have y5 := specB 5 (by decide) (by decide)
  have gram4 : L 1 (L (-1) (Y 4)) = (8 : ℂ) • Y 4 := by
    have h := vir 1 (-1) (Y 4)
    rw [y4.2 1 (by decide), map_zero, zero_add] at h
    norm_num [central] at h
    rw [show μ 1 ω (Y 4) = (4 : ℂ) • Y 4 by exact_mod_cast y4.1, smul_smul] at h
    norm_num at h
    exact h
  have gram3 : L 2 (L (-2) (Y 3)) = (36 : ℂ) • Y 3 := by
    have h := vir 2 (-2) (Y 3)
    rw [y3.2 2 (by decide), map_zero, zero_add] at h
    norm_num [central] at h
    rw [show μ 1 ω (Y 3) = (3 : ℂ) • Y 3 by exact_mod_cast y3.1, smul_smul,
      ← add_smul] at h
    norm_num at h
    exact h
  have cross13 : L 1 (L (-2) (Y 3)) = (3 : ℂ) • L (-1) (Y 3) := by
    have h := vir 1 (-2) (Y 3)
    rw [y3.2 1 (by decide), map_zero, zero_add] at h
    simpa [central] using h
  have cross21 : L 2 (L (-1) (Y 4)) = 0 := by
    have h := vir 2 (-1) (Y 4)
    rw [y4.2 2 (by decide), map_zero, zero_add] at h
    norm_num [central] at h
    rw [show μ 2 ω (Y 4) = 0 from y4.2 1 (by decide), smul_zero] at h
    exact h
  have prim_desc (n : ℤ) (hn : 0 < n) (v : V) : form (X 5) (L (-n) v) = 0 := by
    rw [formSymm.eq, virAdj, x5.2 n hn, map_zero]
  have desc_prim (n : ℤ) (hn : 0 < n) (v : V) : form (L (-n) v) (Y 5) = 0 := by
    rw [virAdj, y5.2 n hn, map_zero]
  have cross (x4 : L 1 (X 4) = 0) : form (X 4) (L (-1) (Y 3)) = 0 := by
    rw [formSymm.eq, virAdj 1, x4, map_zero]
  rw [mixed_mode_two_split (ω := ω) a r, mixed_mode_two_split (ω := ω) b s]
  change form (X 5 + (1 / 4 : ℂ) • L (-1) (X 4) + (1 / 9 : ℂ) • L (-2) (X 3))
    (Y 5 + (1 / 4 : ℂ) • L (-1) (Y 4) + (1 / 9 : ℂ) • L (-2) (Y 3)) = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    prim_desc 1 (by decide), prim_desc 2 (by decide),
    desc_prim 1 (by decide), desc_prim 2 (by decide), virAdj 1, virAdj 2,
    gram4, gram3, cross13, cross21,
    cross ((specA 4 (by decide) (by decide)).2 1 (by decide)),
    map_zero]
  ring

/-- The ordinary commutator of two weight-three zero modes, paired on
weight-five primaries. Its two lower channels contribute their Virasoro
Gram coefficients to the commutator of the weight-five components. -/
theorem primary_commutator_five_left_pair (vir : VirasoroRelations F ω)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    {a b r s : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 3)
    (hr : r ∈ G.grade 5) (hs : s ∈ G.grade 5)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (L (-n) v) w = form v (L n w))
    (wa : L 0 a = (3 : ℂ) • a) (wb : L 0 b = (3 : ℂ) • b)
    (wr : L 0 r = (5 : ℂ) • r) (ws : L 0 s = (5 : ℂ) • s)
    (pa : ∀ n > (0 : ℤ), L n a = 0) (pb : ∀ n > (0 : ℤ), L n b = 0)
    (pr : ∀ n > (0 : ℤ), L n r = 0) (ps : ∀ n > (0 : ℤ), L n s = 0)
    (adjA : ∀ x y, form (μ 2 a x) y = -form x (μ 2 a y))
    (adjB : ∀ x y, form (μ 2 b x) y = -form x (μ 2 b y)) :
    let H := mixedPrimaryComponent F ω
    form (μ 2 a (μ 2 b r) - μ 2 b (μ 2 a r)) s =
      form (H a (H b r 5) 5 - H b (H a r 5) 5) s +
      (1 / 2 : ℂ) * (form (H a r 4) (H b s 4) - form (H b r 4) (H a s 4)) +
      (4 / 9 : ℂ) * (form (H a r 3) (H b s 3) - form (H b r 3) (H a s 3)) := by
  let H := mixedPrimaryComponent F ω
  have channels {u v : V} (hu : u ∈ G.grade 3) (hv : v ∈ G.grade 5)
      (wu : L 0 u = (3 : ℂ) • u) (wv : L 0 v = (5 : ℂ) • v)
      (pu : ∀ n > (0 : ℤ), L n u = 0) (pv : ∀ n > (0 : ℤ), L n v = 0)
      (j : ℤ) (lo : 3 ≤ j) (hi : j ≤ 5) :
      L 0 (H u v j) = (j : ℂ) • H u v j ∧ (∀ n > (0 : ℤ), L n (H u v j) = 0) :=
    let h := mixedPrimaryComponent_spec vir grades gradeOne hu hv translate wu wv pu pv j lo
      (by omega)
    ⟨h.2.1, h.2.2.1⟩
  have ab := mixed_mode_two_gram vir grades.symmetric virAdj
    (channels ha hr wa wr pa pr) (channels hb hs wb ws pb ps)
  have ba := mixed_mode_two_gram vir grades.symmetric virAdj
    (channels hb hr wb wr pb pr) (channels ha hs wa ws pa ps)
  have left : form (H a (H b r 5) 5) s = -form (H b r 5) (H a s 5) := by
    rw [← mixed_mode_two_pair a (H b r 5) virAdj ps, adjA, grades.symmetric.eq (H b r 5),
      mixed_mode_two_pair a s virAdj ((channels hb hr wb wr pb pr 5 (by decide) (by decide)).2),
      grades.symmetric.eq (H a s 5)]
  have right : form (H b (H a r 5) 5) s = -form (H a r 5) (H b s 5) := by
    rw [← mixed_mode_two_pair b (H a r 5) virAdj ps, adjB, grades.symmetric.eq (H a r 5),
      mixed_mode_two_pair b s virAdj ((channels ha hr wa wr pa pr 5 (by decide) (by decide)).2),
      grades.symmetric.eq (H b s 5)]
  dsimp only
  rw [form.map_sub₂, form.map_sub₂, adjA (μ 2 b r) s, adjB (μ 2 a r) s,
    ab, ba, left, right]
  ring

#print axioms primary_commutator_five_left_pair

open C48MixedPrimaryOPE (LocalOPE wedge) in
/-- The ordinary (3,3) Borcherds commutator on weight-five highest-weight
vectors. Translation cancels the weight-four channel and antisymmetrization
cancels the vacuum contribution. -/
private theorem primary_commutator_five_borcherds_pair
    {Q R : Type*} [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
    (ope : LocalOPE (Q := Q) F s B D) (formP : s.IsSymm)
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (a b : P) {r v : V}
    (wr : L 0 r = (5 : ℂ) • r) (pr : ∀ n > (0 : ℤ), L n r = 0)
    (pv : ∀ n > (0 : ℤ), L n v = 0) :
    form (μ 2 (ope.iP a) (μ 2 (ope.iP b) r) -
      μ 2 (ope.iP b) (μ 2 (ope.iP a) r)) v =
      form (μ 4 (ope.iR (D (wedge a b))) r) v +
        (22 / 75 : ℂ) * form (μ 2 (ope.iP (B (wedge a b))) r) v := by
  let z (n : ℤ) (u : V) := form (μ n u r) v
  have shift (n : ℤ) (u : V) :
      z n (F.translation u) = -(n : ℂ) * z (n - 1) u := by
    simp [z, ope.translation_mode, smul_eq_mul]
  have levelTwo (u : V) : z 4 (μ (-1) ω u) = 8 * z 2 u := by
    have h := descendant_zero_mode_pair (u := u) (form := form) 3 2 (by decide)
      translate virAdj wr pr pv
    norm_num [epsilon] at h
    exact h
  let vac4 := (-(69 / 2096) : ℂ) • μ (-3) ω F.vacuum -
    (1 / 131 : ℂ) • μ (-1) ω (μ (-1) ω F.vacuum)
  let vac5 := (-(23 / 1048) : ℂ) • μ (-4) ω F.vacuum -
    (1 / 131 : ℂ) • μ (-2) ω (μ (-1) ω F.vacuum)
  have z_add (n : ℤ) (u w : V) : z n (u + w) = z n u + z n w := by
    simp [z]
  have z_sub (n : ℤ) (u w : V) : z n (u - w) = z n u - z n w := by
    simp [z]
  have z_smul (n : ℤ) (c : ℂ) (u : V) : z n (c • u) = c * z n u := by
    simp [z, smul_eq_mul]
  have ordered (a b : P) :
      form (μ 2 (ope.iP a) (μ 2 (ope.iP b) r) -
        μ 2 (ope.iP b) (μ 2 (ope.iP a) r)) v =
        z 4 (ope.iR (D (wedge a b))) + (22 / 75 : ℂ) * z 2 (ope.iP (B (wedge a b))) +
          s a b * (z 4 vac5 + 2 * z 3 vac4 - z 2 (μ (-2) ω F.vacuum) / 16) := by
    have h := nonnegative_mode_commutator (F := F) (ope.iP a) (ope.iP b) r 2 2
    norm_num [Finset.sum_range_succ, Nat.choose] at h
    rw [h, form.map_add₂, form.map_add₂, form.map_smul₂, smul_eq_mul]
    change z 4 (μ 0 (ope.iP a) (ope.iP b)) + 2 * z 3 (μ 1 (ope.iP a) (ope.iP b)) +
      z 2 (μ 2 (ope.iP a) (ope.iP b)) = _
    rw [ope.ope_zero, ope.ope_one, ope.ope_two, conformal]
    refold_let vac4 vac5
    simp only [z_add, z_sub, z_smul, shift, levelTwo]
    norm_num
    ring
  have ab := ordered a b
  have ba := ordered b a
  rw [LocalOPE.wedge_swap a b, formP.eq b a] at ba
  simp only [map_neg, z, LinearMap.neg_apply, form.map_sub₂] at ab ba
  rw [form.map_sub₂]
  linear_combination (ab - ba) / 2

open C48MixedPrimaryOPE (LocalOPE wedge) in
/-- The uncontracted c=48 (3,3,5,5) Borcherds identity on the primary
summands, including the weight-four and weight-three Gram corrections. -/
theorem primary_commutator_five_pair
    {Q R : Type*} [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
    (ope : LocalOPE (Q := Q) F s B D) (formP : s.IsSymm) (conformal : ope.conformal = ω)
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (gradeP : ∀ a, ope.iP a ∈ G.grade 3)
    (weightP : ∀ a, L 0 (ope.iP a) = (3 : ℂ) • ope.iP a)
    (highestP : ∀ a n, 0 < n → L n (ope.iP a) = 0)
    (adjP : ∀ a x y, form (μ 2 (ope.iP a) x) y = -form x (μ 2 (ope.iP a) y))
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (L n y))
    (a b : P) {r v : V} (hr : r ∈ G.grade 5) (hv : v ∈ G.grade 5)
    (wr : L 0 r = (5 : ℂ) • r) (wv : L 0 v = (5 : ℂ) • v)
    (pr : ∀ n > (0 : ℤ), L n r = 0) (pv : ∀ n > (0 : ℤ), L n v = 0) :
    let H := mixedPrimaryComponent F ω
    let x := ope.iP a
    let y := ope.iP b
    form (H x (H y r 5) 5 - H y (H x r 5) 5) v +
      (1 / 2 : ℂ) * (form (H x r 4) (H y v 4) - form (H y r 4) (H x v 4)) +
      (4 / 9 : ℂ) * (form (H x r 3) (H y v 3) - form (H y r 3) (H x v 3)) =
      form (μ 4 (ope.iR (D (wedge a b))) r) v +
        (22 / 75 : ℂ) * form (H (ope.iP (B (wedge a b))) r 5) v := by
  have adj (n : ℤ) (x y : V) : form (L (-n) x) y = form x (L n y) := by
    change form (μ (-n + 1) ω x) y = _
    rw [show -n + 1 = 1 - n by omega, virAdj]
  dsimp only
  rw [← primary_commutator_five_left_pair vir grades gradeOne (gradeP a) (gradeP b)
    hr hv translate adj (weightP a) (weightP b) wr wv (highestP a) (highestP b)
    pr pv (adjP a) (adjP b)]
  rw [primary_commutator_five_borcherds_pair ope formP conformal translate virAdj a b wr pr pv,
    mixed_mode_two_pair _ _ adj pv]

#print axioms primary_commutator_five_pair

open C48MixedPrimaryOPE (LocalOPE wedge) in
/-- The iterate side of the weight-five to weight-three compression of
the ordinary commutator `[a₃,b₃]`. The Ward input is the three self-OPE
decompositions in `LocalOPE.ope_zero`, `LocalOPE.ope_one`, and `LocalOPE.ope_two`. -/
theorem primary_commutator_three_borcherds_pair
    {Q R : Type*} [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
    (ope : LocalOPE (Q := Q) F s B D) (formP : s.IsSymm)
    (grades : LowerGrades G ω form) (gradeP : ∀ a, ope.iP a ∈ G.grade 3)
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (a b : P) {r v : V}
    (wr : L 0 r = (5 : ℂ) • r) (pr : ∀ n > (0 : ℤ), L n r = 0)
    (pv : ∀ n > (0 : ℤ), L n v = 0) :
    form (μ 3 (ope.iP a) (μ 3 (ope.iP b) r) -
      μ 3 (ope.iP b) (μ 3 (ope.iP a) r)) v =
      form (μ 6 (ope.iR (D (wedge a b))) r) v +
        (1 / 6 : ℂ) * form (μ 4 (ope.iP (B (wedge a b))) r) v := by
  let z (n : ℤ) (u : V) := form (μ n u r) v
  have shift (n : ℤ) (u : V) : z n (F.translation u) = -(n : ℂ) * z (n - 1) u := by
    simp [z, ope.translation_mode, smul_eq_mul]
  have levelTwo (u : V) : z 6 (μ (-1) ω u) = 10 * z 4 u := by
    have h := descendant_mode_pair (u := u) (form := form) 5 2 (by decide)
      translate virAdj wr pr pv
    norm_num [epsilon] at h
    exact h
  have top (a b : P) : z 3 (μ 3 (ope.iP a) (ope.iP b)) = 0 := by
    have mem : μ 3 (ope.iP a) (ope.iP b) ∈ G.grade 2 := G.mode_mem (gradeP a) (gradeP b) 3
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (grades.conformal_span ▸ mem)
    rw [← hk]
    simp [z, show μ 3 ω r = 0 from pr 2 (by decide)]
  let vac4 := (-(69 / 2096) : ℂ) • μ (-3) ω F.vacuum -
    (1 / 131 : ℂ) • μ (-1) ω (μ (-1) ω F.vacuum)
  let vac5 := (-(23 / 1048) : ℂ) • μ (-4) ω F.vacuum -
    (1 / 131 : ℂ) • μ (-2) ω (μ (-1) ω F.vacuum)
  have z_add (n : ℤ) (u w : V) : z n (u + w) = z n u + z n w := by simp [z]
  have z_sub (n : ℤ) (u w : V) : z n (u - w) = z n u - z n w := by simp [z]
  have z_smul (n : ℤ) (c : ℂ) (u : V) : z n (c • u) = c * z n u := by
    simp [z, smul_eq_mul]
  have ordered (a b : P) :
      form (μ 3 (ope.iP a) (μ 3 (ope.iP b) r) -
        μ 3 (ope.iP b) (μ 3 (ope.iP a) r)) v =
        z 6 (ope.iR (D (wedge a b))) + (1 / 6 : ℂ) * z 4 (ope.iP (B (wedge a b))) +
          s a b * (z 6 vac5 + 3 * z 5 vac4 - 3 * z 4 (μ (-2) ω F.vacuum) / 16) := by
    have h := nonnegative_mode_commutator (F := F) (ope.iP a) (ope.iP b) r 3 3
    norm_num [Finset.sum_range_succ, Nat.choose] at h
    rw [h]
    simp only [form.map_add₂, form.map_smul₂, smul_eq_mul]
    change z 6 (μ 0 (ope.iP a) (ope.iP b)) + 3 * z 5 (μ 1 (ope.iP a) (ope.iP b)) +
      3 * z 4 (μ 2 (ope.iP a) (ope.iP b)) + z 3 (μ 3 (ope.iP a) (ope.iP b)) = _
    rw [top, ope.ope_zero, ope.ope_one, ope.ope_two, conformal]
    refold_let vac4 vac5
    simp only [z_add, z_sub, z_smul, shift, levelTwo]
    norm_num
    ring
  have ab := ordered a b
  have ba := ordered b a
  rw [LocalOPE.wedge_swap a b, formP.eq b a] at ba
  simp only [map_neg, z, LinearMap.neg_apply, form.map_sub₂] at ab ba
  rw [form.map_sub₂]
  linear_combination (ab - ba) / 2

#print axioms primary_commutator_three_borcherds_pair

private def mixedChannelFactor (h j : ℤ) : ℂ :=
  ((mixedChannelWords h j).map fun (c, w) => (c : ℂ) * descendantPairFactor h w).sum

private theorem mixedChannel_pair {u x y : V} {h j : ℤ}
    (hh : 3 ≤ h) (hj : h ≤ j) (hu : j ≤ 7)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (weightX : L 0 x = (3 : ℂ) • x)
    (highestX : ∀ n > (0 : ℤ), L n x = 0) (highestY : ∀ n > (0 : ℤ), L n y = 0) :
    form (μ (j - 1) (mixedChannel F ω h j u) x) y =
      mixedChannelFactor h j * form (μ (h - 1) u x) y := by
  let z : V →ₗ[ℂ] ℂ := (form.flip y).comp ((μ (j - 1)).flip x)
  change z (mixedChannel F ω h j u) = _
  rw [mixedChannel, map_list_sum, mixedChannelFactor, ← List.sum_map_mul_right]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨c, w⟩ hw
  obtain ⟨valid, ws⟩ := mixedChannel_word_spec hh hj hu hw
  change z ((c : ℂ) • descendant F ω u w) = _
  rw [map_smul]
  change (c : ℂ) * form (μ (j - 1) (descendant F ω u w) x) y =
    ((c : ℂ) * descendantPairFactor h w) * form (μ (h - 1) u x) y
  rw [← ws, descendant_word_zero_mode_pair h w valid translate virAdj weightX highestX highestY,
    mul_assoc]

private theorem mixed_channel_combined_pair {a r x y : V} (H : ℤ → V)
    (decomp : ∀ j, 3 ≤ j → j ≤ 7 →
      μ (7 - j) a r = ∑ h ∈ Finset.Icc 3 j, mixedChannel F ω h j (H h))
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (weightX : L 0 x = (3 : ℂ) • x)
    (highestX : ∀ n > (0 : ℤ), L n x = 0) (highestY : ∀ n > (0 : ℤ), L n y = 0) :
    form (μ 4 (μ 2 a r) x) y + 2 * form (μ 5 (μ 1 a r) x) y + form (μ 6 (μ 0 a r) x) y =
      (13/4189 : ℂ) * form (μ 2 (H 3) x) y +
        (28/439 : ℂ) * form (μ 4 (H 5) x) y + form (μ 6 (H 7) x) y := by
  let z (h : ℤ) := form (μ (h - 1) (H h) x) y
  have read (j : ℤ) (hj : 3 ≤ j) (hu : j ≤ 7) :
      form (μ (j - 1) (μ (7 - j) a r) x) y =
        ∑ h ∈ Finset.Icc 3 j, mixedChannelFactor h j * z h := by
    let f : V →ₗ[ℂ] ℂ := (form.flip y).comp ((μ (j - 1)).flip x)
    change f (μ (7 - j) a r) = _
    rw [decomp j hj hu, map_sum]
    exact Finset.sum_congr rfl fun h hh => mixedChannel_pair (Finset.mem_Icc.mp hh).1
      (Finset.mem_Icc.mp hh).2 hu translate virAdj weightX highestX highestY
  change form (μ (5 - 1) (μ (7 - 5) a r) x) y +
    2 * form (μ (6 - 1) (μ (7 - 6) a r) x) y +
    form (μ (7 - 1) (μ (7 - 7) a r) x) y =
      (13/4189 : ℂ) * z 3 + (28/439 : ℂ) * z 5 + z 7
  rw [read 5 (by decide) (by decide), read 6 (by decide) (by decide),
    read 7 (by decide) (by decide)]
  have e5 : Finset.Icc (3 : ℤ) 5 = {3, 4, 5} := by decide +kernel
  have e6 : Finset.Icc (3 : ℤ) 6 = {3, 4, 5, 6} := by decide +kernel
  have e7 : Finset.Icc (3 : ℤ) 7 = {3, 4, 5, 6, 7} := by decide +kernel
  rw [e5, e6, e7]
  norm_num [Finset.sum_insert, mixedChannelFactor, mixedChannelWords, descendantPairFactor,
    epsilon, Rat.cast_div]
  ring

include gradeOne in
/-- The actual projected mixed commutator has precisely the weight-three,
weight-five, and weight-seven primary zero modes with their Ward coefficients. -/
theorem projected_mixed_commutator_channels
    (hn : s.Nondegenerate)
    (pairing : ∀ p q : P, form (iP p) (iP q) = s p q)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (L n y))
    (weightThree : ∀ p : P, L 0 (iP p) = (3 : ℂ) • iP p)
    (a : P) {r : V} (hr : r ∈ G.grade 5)
    (weightR : L 0 r = (5 : ℂ) • r) (highestR : ∀ n > (0 : ℤ), L n r = 0)
    (adjR : ∀ x y : V, form (μ 4 r x) y = -form x (μ 4 r y)) :
    ∃ (H : ℤ → V) (hH : ∀ j, 3 ≤ j → j ≤ 7 → H j ∈ G.grade j),
      (∀ j, 3 ≤ j → j ≤ 7 → L 0 (H j) = (j : ℂ) • H j ∧ (∀ n > (0 : ℤ), L n (H j) = 0) ∧
        μ (7 - j) (iP a) r = ∑ h ∈ Finset.Icc 3 j, mixedChannel F ω h j (H h)) ∧
      projectedZeroModeAt e (primary_mem_grade_three iP primaryRange a) *
        projectedZeroModeAt e hr -
        projectedZeroModeAt e hr *
          projectedZeroModeAt e (primary_mem_grade_three iP primaryRange a) =
      (13/4189 : ℂ) • projectedZeroModeAt e (hH 3 (by decide) (by decide)) +
        (28/439 : ℂ) • projectedZeroModeAt e (hH 5 (by decide) (by decide)) +
        projectedZeroModeAt e (hH 7 (by decide) (by decide)) := by
  have ha := primary_mem_grade_three iP primaryRange a
  have highest := primary_highest vir grades gradeOne iP primaryRange
  obtain ⟨H, hH⟩ := mixed_iterate_primary_decomposition vir grades gradeOne ha hr translate
    (weightThree a) weightR (highest a) highestR
  let hg (j : ℤ) (hj : 3 ≤ j) (hu : j ≤ 7) := (hH j hj hu).1
  refine ⟨H, hg, fun j hj hu => (hH j hj hu).2, ?_⟩
  rw [projected_mixed_commutator vir grades gradeOne iP hi primaryRange hn pairing translate
    virAdj ha hr weightR highestR adjR]
  apply LinearMap.ext
  intro p
  apply sub_eq_zero.mp
  apply hn.1
  intro q
  simp only [s.map_sub₂, sub_eq_zero, LinearMap.add_apply,
    LinearMap.smul_apply, s.map_add₂, s.map_smul₂, smul_eq_mul]
  simp only [← projectedZeroModeAt_pair vir grades gradeOne iP hi primaryRange pairing virAdj]
  exact mixed_channel_combined_pair H (fun j hj hu => (hH j hj hu).2.2.2) translate virAdj
    (weightThree p) (highest p) (highest q)

#print axioms descendant_word_zero_mode_pair
#print axioms mixed_iterate_primary_decomposition
#print axioms projected_mixed_commutator_channels

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``descendant_word_zero_mode_pair, ``mixed_iterate_ward,
      ``mixed_iterate_primary_decomposition, ``projected_mixed_commutator_channels,
      ``primary_commutator_five_left_pair, ``primary_commutator_five_pair] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end MixedChannels

private theorem iterate_coefficient (t j : ℕ) :
    (-1 : ℂ) ^ j * integerBinomial (-(t : ℤ) - 1) j = (Nat.choose (j + t) t : ℂ) := by
  have reflection := Ring.choose_neg ((t : ℂ) + 1) j
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] at reflection
  have castChoose : integerBinomial (-(t : ℤ) - 1) j =
      Ring.choose (-((t : ℂ) + 1)) j := by
    change Int.castRingHom ℂ (Ring.choose (-(t : ℤ) - 1) j) = _
    rw [Ring.map_choose]
    change Ring.choose ((-(t : ℤ) - 1 : ℤ) : ℂ) j = _
    congr 1
    push_cast
    ring
  rw [castChoose, reflection, ← mul_assoc, ← mul_pow]
  norm_num only [neg_mul_neg, one_mul, one_pow]
  rw [show (t : ℂ) + 1 + (j : ℂ) - 1 = ((j + t : ℕ) : ℂ) by push_cast; ring,
    Ring.choose_natCast, Nat.choose_symm_of_eq_add (a := j) (b := t) rfl]

private theorem odd_iterate_of_mode_cutoff (u v x : V) (t N : ℕ)
    (sign : epsilon (-(t : ℤ) - 1) = -1)
    (tailU : ∀ j : ℕ, N ≤ j → μ j u x = 0) (tailV : ∀ j : ℕ, N ≤ j → μ j v x = 0) :
    μ ((t : ℤ) + 3) (μ (-(t : ℤ) - 1) u v) x = ∑ j ∈ Finset.range N,
      (Nat.choose (j + t) t : ℂ) •
        (μ (2 - ((t : ℤ) + 3 + j)) u (μ ((t : ℤ) + 3 + j) v x) +
          μ (2 - (j : ℤ)) v (μ j u x)) := by
  rw [C48VacuumWard.borcherds_iterate_zero, crossing_finsum_range _ N]
  · simp only [sign, neg_one_smul, sub_neg_eq_add, iterate_coefficient,
      show ∀ j : ℕ, -(t : ℤ) - 1 - j = 2 - ((t : ℤ) + 3 + j) by intros; omega,
      show (t : ℤ) + 3 + (-(t : ℤ) - 1) = 2 by omega]
  · intro j hj
    have forward : μ ((t : ℤ) + 3 + j) v x = 0 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using tailV (t + 3 + j) (by omega)
    simp only [forward, tailU j hj, map_zero, smul_zero, sub_zero]

private theorem iterate_mode_nine {u v x : V}
    (hu : u ∈ G.grade 3) (hv : v ∈ G.grade 3) (hx : x ∈ G.grade 5) :
    μ 9 (μ (-7) u v) x = ∑ j ∈ Finset.range 8,
      (Nat.choose (j + 6) 6 : ℂ) • μ (2 - (j : ℤ)) v (μ j u x) := by
  have forward (j : ℕ) : μ (9 + (j : ℤ)) v x = 0 := by
    have mem := G.mode_mem hv hx (9 + (j : ℤ))
    rwa [G.negative _ (by omega), Submodule.mem_bot] at mem
  have tail (j : ℕ) (hj : 8 ≤ j) : μ j u x = 0 := by
    have mem := G.mode_mem hu hx (j : ℤ)
    rwa [G.negative _ (by omega), Submodule.mem_bot] at mem
  have tailV (j : ℕ) (hj : 8 ≤ j) : μ j v x = 0 := by
    have mem := G.mode_mem hv hx (j : ℤ)
    rwa [G.negative _ (by omega), Submodule.mem_bot] at mem
  simpa only [show ((6 : ℕ) : ℤ) + 3 = 9 by decide,
    show -((6 : ℕ) : ℤ) - 1 = -7 by decide, forward, map_zero, zero_add] using
    odd_iterate_of_mode_cutoff u v x 6 8 (by norm_num [epsilon]) tail tailV

include primaryRange in
/-- The ordinary mode of the weight-twelve Casimir on grade five has the
eight Borcherds iterate terms allowed by the nonnegative grading. -/
theorem casimirTwelve_mode_nine (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    {x : V} (hx : x ∈ G.grade 5) :
    μ 9 (casimir F 12 iP b hs) x = ∑ i, ∑ j ∈ Finset.range 8,
      (Nat.choose (j + 6) 6 : ℂ) •
        μ (2 - (j : ℤ)) (iP (s.dualBasis hs b i)) (μ j (iP (b i)) x) := by
  rw [casimir, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact iterate_mode_nine (primary_mem_grade_three iP primaryRange (b i))
    (primary_mem_grade_three iP primaryRange (s.dualBasis hs b i)) hx

#print axioms casimirTwelve_mode_nine

private theorem vacuum_target_mode_zero (grades : LowerGrades G ω form)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (a z : V), form (μ (1 - r) ω a) z = form a (μ (r + 1) ω z))
    {a z : V} (adj : ∀ (j : ℤ) (v w : V), form (μ j a v) w = -form v (μ (4 - j) a w))
    (highest : μ 2 ω z = 0) {j : ℤ} (hj : 5 < j) (mem : μ j a z ∈ G.grade 0) :
    μ j a z = 0 := by
  have cov := congrArg (fun t : Module.End ℂ V => t F.vacuum) (F.covariance a (5 - j))
  change F.translation (μ (5 - j) a F.vacuum) - μ (5 - j) a (F.translation F.vacuum) =
    (-((5 - j : ℤ) : ℂ)) • μ (5 - j - 1) a F.vacuum at cov
  rw [F.translation_vacuum, map_zero, sub_zero, translate] at cov
  have pair := congrArg (fun v => form v z) cov
  change form (μ 0 ω (μ (5 - j) a F.vacuum)) z =
    form ((-((5 - j : ℤ) : ℂ)) • μ (5 - j - 1) a F.vacuum) z at pair
  rw [show (0 : ℤ) = 1 - 1 by decide, virAdj 1, show (1 + 1 : ℤ) = 2 by decide,
    highest, map_zero, form.map_smul₂] at pair
  have scalar : -((5 - j : ℤ) : ℂ) ≠ 0 := by
    exact neg_ne_zero.mpr (by exact_mod_cast (show (5 - j : ℤ) ≠ 0 by omega))
  have orthogonal := (smul_eq_zero.mp pair.symm).resolve_left scalar
  have vacuumPair : form (μ j a z) F.vacuum = 0 := by
    rw [adj, grades.symmetric.eq z, show 4 - j = 5 - j - 1 by omega, orthogonal, neg_zero]
  rw [grades.vacuum_span] at mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
  rw [← hc, form.map_smul₂, smul_eq_mul, grades.vacuum_norm, mul_one] at vacuumPair
  rw [← hc, vacuumPair, zero_smul]

include vir grades gradeOne primaryRange in
private theorem primary_three_mode_on_five_zero
    (translate : F.translation = μ 0 ω)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    (virAdj : ∀ (r : ℤ) (a z : V), form (μ (1 - r) ω a) z = form a (μ (r + 1) ω z))
    (adjP : ∀ (p : P) (j : ℤ) (a z : V), form (μ j (iP p) a) z = -form a (μ (4 - j) (iP p) z))
    {x : V} (hx : x ∈ G.grade 5) (xHighest : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (p : P) (j : ℤ) (hj : 5 ≤ j) : μ j (iP p) x = 0 := by
  have grade (k : ℤ) : μ k (iP p) x ∈ G.grade (7 - k) := by
    simpa only [show (3 + 5 - k - 1 : ℤ) = 7 - k by omega] using
      G.mode_mem (primary_mem_grade_three iP primaryRange p) hx k
  have zero : μ 7 (iP p) x = 0 :=
    vacuum_target_mode_zero grades translate virAdj (adjP p) (xHighest 1 (by decide))
      (by decide) (grade 7)
  by_cases hneg : 7 < j
  · simpa [G.negative _ (by omega : 7 - j < 0)] using grade j
  interval_cases j
  · apply grade_two_zero_of_L2_zero vir grades (grade 5)
    have ward := mixed_iterate_ward 2 2 (by decide) translate (weightThree p)
      (primary_highest vir grades gradeOne iP primaryRange p) xHighest
    simpa only [show (2 * 2 + 2 - 5 : ℤ) = 1 by decide, Int.cast_one, one_smul,
      show (7 - 2 : ℤ) = 5 by decide, show (7 - (2 - 2) : ℤ) = 7 by decide, zero] using ward
  · simpa [gradeOne] using grade 6
  · exact zero

include vir in
private theorem vacuum_descendant_mode_pair_zero
    (virAdj : ∀ (r : ℤ) (a z : V), form (μ (1 - r) ω a) z = form a (μ (r + 1) ω z))
    {x y v : V} (xHighest : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (xWeight : μ 1 ω x = (5 : ℂ) • x)
    (yHighest : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0)
    {n : ℤ} (hv : v ∈ descendantLevel F ω F.vacuum n) :
    form (μ (n - 3) v x) y = 0 := by
  let W := descendantLevel F ω x
  let linear : V →ₗ[ℂ] V :=
    { toFun := fun a => μ (n - 3) a x
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have seed : x ∈ W 0 := Submodule.subset_span ⟨[], by simp, rfl, rfl⟩
  have mem : μ (n - 3) v x ∈ W 2 := by
    refine (Submodule.span_le.mpr ?_ :
      descendantLevel F ω F.vacuum n ≤ (W 2).comap linear) hv
    rintro _ ⟨rs, _, hn, rfl⟩
    change μ (n - 3) (descendant F ω F.vacuum rs) x ∈ W 2
    rw [C48VacuumWard.descendant_vacuum_eq_word]
    have word := C48VacuumWard.vacuumWord_mode_mem_descendantLevel vir xHighest
      (h := 5) xWeight rs 0 (n - 3) seed
    rwa [hn, show 0 + n - (n - 3) - 1 = 2 by omega] at word
  refine (Submodule.span_le.mpr ?_ : W 2 ≤ LinearMap.ker (form.flip y)) mem
  rintro _ ⟨rs, valid, weight, rfl⟩
  cases rs with
  | nil => simp at weight
  | cons r rs =>
    change form (μ (1 - r) ω (C48VacuumWard.descendant F ω x rs)) y = 0
    rw [virAdj, yHighest r (valid r (by simp)), map_zero]

include vir in
private theorem vacuum_projection_pair_zero
    (virAdj : ∀ (r : ℤ) (a z : V), form (μ (1 - r) ω a) z = form a (μ (r + 1) ω z))
    {x y : V} (xHighest : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (xWeight : μ 1 ω x = (5 : ℂ) • x)
    (yHighest : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0) :
    form (μ 9 (vacuumProjectionTwelve F ω) x) y = 0 := by
  apply vacuum_descendant_mode_pair_zero vir virAdj xHighest xWeight yHighest (n := 12)
  rw [descendantLevel_twelve_eq_word_span vir]
  exact vacuumProjectionTwelve_mem_span

include vir grades gradeOne primaryRange in
/-- The grade-seven primary pairing of the Casimir residual on a grade-five
primary is a sum of five ordinary mode pairings in grades seven down to three. -/
theorem casimirResidualTwelve_mode_nine_pair
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (translate : F.translation = μ 0 ω)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    (virAdj : ∀ (r : ℤ) (a z : V), form (μ (1 - r) ω a) z = form a (μ (r + 1) ω z))
    (adjP : ∀ (p : P) (j : ℤ) (a z : V), form (μ j (iP p) a) z = -form a (μ (4 - j) (iP p) z))
    {x y : V} (hx : x ∈ G.grade 5) (hy : y ∈ G.grade 7)
    (xWeight : μ 1 ω x = (5 : ℂ) • x)
    (xHighest : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (yHighest : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0) :
    form y (μ 9 (casimirResidualTwelve F ω b hs iP) x) = -∑ i,
      (form (μ 2 (iP (s.dualBasis hs b i)) y) (μ 0 (iP (b i)) x) +
        7 * form (μ 3 (iP (s.dualBasis hs b i)) y) (μ 1 (iP (b i)) x) +
        28 * form (μ 4 (iP (s.dualBasis hs b i)) y) (μ 2 (iP (b i)) x) +
        84 * form (μ 5 (iP (s.dualBasis hs b i)) y) (μ 3 (iP (b i)) x) +
        210 * form (μ 6 (iP (s.dualBasis hs b i)) y) (μ 4 (iP (b i)) x)) := by
  have lowGrades (p : P) (j : ℤ) : μ j (iP p) x ∈ G.grade (7 - j) := by
    simpa only [show (3 + 5 - j - 1 : ℤ) = 7 - j by omega] using
      G.mode_mem (primary_mem_grade_three iP primaryRange p) hx j
  have yOne : μ 2 ω y = 0 := yHighest 1 (by decide)
  have xOne : μ 2 ω x = 0 := xHighest 1 (by decide)
  have gradeTwo (p q : P) : form (μ 7 (iP q) y) (μ 5 (iP p) x) = 0 := by
    have memZero : μ 9 (iP q) y ∈ G.grade 0 :=
      G.mode_mem (primary_mem_grade_three iP primaryRange q) hy 9
    have zeroNine := vacuum_target_mode_zero grades translate virAdj (adjP q) yOne
      (by decide : (5 : ℤ) < 9) memZero
    have comm := C48MixedPrimaryTrace.primary_commutator
      (C48MixedPrimaryTrace.translation_mode_of_conformal translate)
      (show μ 0 ω (iP q) = F.translation (iP q) by rw [translate])
      (h := 3) (weightThree q) (primary_highest vir grades gradeOne iP primaryRange q) 2 7 y
    rw [yHighest 2 (by decide), map_zero, sub_zero] at comm
    have lowers : μ 3 ω (μ 7 (iP q) y) = 0 := by
      simpa only [show (2 + 1 : ℤ) = 3 by decide, show (2 + 7 : ℤ) = 9 by decide,
        zeroNine, smul_zero] using comm
    have memTwo : μ 5 (iP p) x ∈ Submodule.span ℂ {ω} :=
      grades.conformal_span ▸ lowGrades p 5
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp memTwo
    have createOmega : μ (-1) ω F.vacuum = ω := F.creation ω
    have adjOmega := virAdj 2 F.vacuum (μ 7 (iP q) y)
    rw [show (1 - 2 : ℤ) = -1 by decide, createOmega, show (2 + 1 : ℤ) = 3 by decide,
      lowers, map_zero] at adjOmega
    rw [← hc, map_smul, grades.symmetric.eq (μ 7 (iP q) y) ω, adjOmega, smul_zero]
  have gradeOneZero (p : P) : μ 6 (iP p) x = 0 := by
    have mem : μ 6 (iP p) x ∈ G.grade 1 := lowGrades p 6
    rwa [gradeOne, Submodule.mem_bot] at mem
  have gradeZero (p : P) : μ 7 (iP p) x = 0 :=
    vacuum_target_mode_zero grades translate virAdj (adjP p) xOne
      (by decide : (5 : ℤ) < 7) (lowGrades p 7)
  rw [casimirResidualTwelve, map_sub, LinearMap.sub_apply, map_sub,
    grades.symmetric.eq y (μ 9 (vacuumProjectionTwelve F ω) x),
    vacuum_projection_pair_zero vir virAdj xHighest xWeight yHighest, sub_zero,
    casimirTwelve_mode_nine iP primaryRange b hs hx, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let p := b i
  let q := s.dualBasis hs b i
  let channel (j : ℕ) := (Nat.choose (j + 6) 6 : ℂ) *
    form (μ ((j : ℤ) + 2) (iP q) y) (μ j (iP p) x)
  have move (j : ℕ) :
      form y ((Nat.choose (j + 6) 6 : ℂ) • μ (2 - (j : ℤ)) (iP q) (μ j (iP p) x)) =
        -channel j := by
    rw [map_smul, grades.symmetric.eq y, adjP,
      show 4 - (2 - (j : ℤ)) = (j : ℤ) + 2 by omega, grades.symmetric.eq (μ j (iP p) x)]
    simp [channel, smul_eq_mul]
  rw [map_sum]
  trans -(∑ j ∈ Finset.range 8, channel j)
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => move j)
  rw [neg_inj]
  have truncate : (∑ j ∈ Finset.range 5, channel j) = ∑ j ∈ Finset.range 8, channel j := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by decide))
    intro j hj hsmall
    have upper := Finset.mem_range.mp hj
    have lower : 5 ≤ j := Nat.le_of_not_lt (fun h => hsmall (Finset.mem_range.mpr h))
    interval_cases j
    · simp [channel, gradeTwo]
    · simp [channel, gradeOneZero]
    · simp [channel, gradeZero]
  rw [← truncate]
  norm_num [channel, p, q, Finset.sum_range_succ, Nat.choose]

#print axioms casimirResidualTwelve_mode_nine_pair

include vir grades gradeOne primaryRange in
/-- The grade-five to grade-seven primary pairing reduces to the channel
through grade three. The lower Casimirs determine all five product channels. -/
theorem casimirResidualTwelve_mode_nine_pair_reduction
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (symm : s.IsSymm)
    (translate : F.translation = μ 0 ω)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    (virAdj : ∀ (r : ℤ) (a z : V), form (μ (1 - r) ω a) z = form a (μ (r + 1) ω z))
    (adjP : ∀ (p : P) (j : ℤ) (a z : V), form (μ j (iP p) a) z = -form a (μ (4 - j) (iP p) z))
    (lower : ∀ n ∈ ({3, 4, 5, 6, 8, 10} : Finset ℤ),
      casimir F n iP b hs ∈ descendantLevel F ω F.vacuum n)
    {x y : V} (hx : x ∈ G.grade 5) (hy : y ∈ G.grade 7)
    (xWeight : μ 1 ω x = (5 : ℂ) • x)
    (xHighest : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (yHighest : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0) :
    let A (j : ℤ) := form (∑ i,
      μ (2 - j) (iP (s.dualBasis hs b i)) (μ j (iP (b i)) x)) y
    form (μ 9 (casimirResidualTwelve F ω b hs iP) x) y = A 4 ∧
      A 0 = 15 * A 4 ∧ A 1 = -20 * A 4 ∧ A 2 = 15 * A 4 ∧ A 3 = -6 * A 4 := by
  let d := s.dualBasis hs b
  let product (j : ℤ) : P →ₗ[ℂ] P →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun u v => form (μ (2 - j) (iP u) (μ j (iP v) x)) y)
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  let A (j : ℤ) := ∑ i, product j (d i) (b i)
  have swap (j : ℤ) : A j = ∑ i, product j (b i) (d i) :=
    sum_dual_swap (product j) b hs symm
  have high := primary_three_mode_on_five_zero vir grades gradeOne iP primaryRange
    translate weightThree virAdj adjP hx xHighest
  have channel_zero (j : ℤ) (hj : 5 ≤ j) : A j = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change form (μ (2 - j) (iP (d i)) (μ j (iP (b i)) x)) y = 0
    rw [high (b i) j hj, map_zero, map_zero, LinearMap.zero_apply]
  have vacuum_zero (n mode : ℤ) (index : mode = n - 3)
      (hn : n ∈ ({3, 4, 5, 6, 8, 10} : Finset ℤ)) :
      form (μ mode (casimir F n iP b hs) x) y = 0 := by
    rw [index]
    exact vacuum_descendant_mode_pair_zero vir virAdj xHighest xWeight yHighest (lower n hn)
  have comm : A 0 - A 2 =
      form (μ 2 (casimir F 5 iP b hs) x) y +
        2 * form (μ 1 (casimir F 4 iP b hs) x) y + form (μ 0 (casimir F 3 iP b hs) x) y := by
    rw [swap 0]
    change (∑ i, product 0 (b i) (d i)) - (∑ i, product 2 (d i) (b i)) = _
    rw [← Finset.sum_sub_distrib]
    simp only [casimir, map_sum, LinearMap.sum_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change form (μ 2 (iP (b i)) (μ 0 (iP (d i)) x)) y -
        form (μ 0 (iP (d i)) (μ 2 (iP (b i)) x)) y = _
    rw [← form.map_sub₂]
    have ordinary := nonnegative_mode_commutator (F := F) (iP (b i)) (iP (d i)) x 2 0
    norm_num [Finset.sum_range_succ, Nat.choose] at ordinary
    rw [ordinary]
    norm_num only [d, form.map_add₂, form.map_smul₂, smul_eq_mul, sub_self, Int.reduceSub]
  have h02 : A 0 = A 2 := by
    apply sub_eq_zero.mp
    rw [comm, vacuum_zero 5 2 (by decide) (by decide), vacuum_zero 4 1 (by decide) (by decide),
      vacuum_zero 3 0 (by decide) (by decide)]
    ring
  have iterate (t : ℕ) (sign : epsilon (-(t : ℤ) - 1) = -1) :
      form (μ ((t : ℤ) + 3) (casimir F ((t : ℤ) + 6) iP b hs) x) y =
        ∑ j ∈ Finset.range 5, (Nat.choose (j + t) t : ℂ) * (A ((t : ℤ) + 3 + j) + A j) := by
    calc
      _ = ∑ i, ∑ j ∈ Finset.range 5, (Nat.choose (j + t) t : ℂ) *
          (product ((t : ℤ) + 3 + j) (b i) (d i) + product j (d i) (b i)) := by
        simp only [casimir, map_sum, LinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [show 5 - ((t : ℤ) + 6) = -(t : ℤ) - 1 by omega]
        rw [odd_iterate_of_mode_cutoff (iP (b i)) (iP (d i)) x t 5 sign
          (fun j hj => high (b i) j (by exact_mod_cast hj))
          (fun j hj => high (d i) j (by exact_mod_cast hj))]
        simp only [map_sum, LinearMap.sum_apply, form.map_smul₂, smul_eq_mul, form.map_add₂]
        rfl
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum, Finset.sum_add_distrib, swap ((t : ℤ) + 3 + j)]
  have e6 : A 0 + A 1 + A 2 + 2 * A 3 + 2 * A 4 = 0 := by
    have row := iterate 0 (by norm_num [epsilon])
    norm_num [Finset.sum_range_succ, Nat.choose] at row
    rw [vacuum_zero 6 3 (by decide) (by decide), channel_zero 5 (by decide),
      channel_zero 6 (by decide), channel_zero 7 (by decide)] at row
    linear_combination -row
  have e8 : A 0 + 3 * A 1 + 6 * A 2 + 10 * A 3 + 15 * A 4 = 0 := by
    have row := iterate 2 (by norm_num [epsilon])
    norm_num [Finset.sum_range_succ, Nat.choose] at row
    rw [vacuum_zero 8 5 (by decide) (by decide), channel_zero 5 (by decide), channel_zero 6 (by decide),
      channel_zero 7 (by decide), channel_zero 8 (by decide), channel_zero 9 (by decide)] at row
    linear_combination -row
  have e10 : A 0 + 5 * A 1 + 15 * A 2 + 35 * A 3 + 70 * A 4 = 0 := by
    have row := iterate 4 (by norm_num [epsilon])
    norm_num [Finset.sum_range_succ, Nat.choose] at row
    rw [vacuum_zero 10 7 (by decide) (by decide), channel_zero 7 (by decide), channel_zero 8 (by decide),
      channel_zero 9 (by decide), channel_zero 10 (by decide), channel_zero 11 (by decide)] at row
    linear_combination -row
  have e8' : A 2 + 4 * A 3 + 9 * A 4 = 0 := by
    linear_combination e8 - 3 * e6 + 2 * h02
  have e10' : 6 * A 2 + 25 * A 3 + 60 * A 4 = 0 := by
    linear_combination e10 - 5 * e6 + 4 * h02
  have h3 : A 3 = -6 * A 4 := by linear_combination e10' - 6 * e8'
  have h2 : A 2 = 15 * A 4 := by linear_combination e8' - 4 * h3
  have h0 := h02.trans h2
  have h1 : A 1 = -20 * A 4 := by linear_combination e6 - h0 - h2 - 2 * h3
  have residual := casimirResidualTwelve_mode_nine_pair vir grades gradeOne iP primaryRange
    b hs translate weightThree virAdj adjP hx hy xWeight xHighest yHighest
  rw [grades.symmetric.eq y] at residual
  have signed (j : ℤ) (i : ι) :
      product j (d i) (b i) = -form (μ (j + 2) (iP (d i)) y) (μ j (iP (b i)) x) := by
    change form (μ (2 - j) (iP (d i)) (μ j (iP (b i)) x)) y = _
    rw [adjP, grades.symmetric.eq (μ j (iP (b i)) x),
      show 4 - (2 - j) = j + 2 by omega]
  have weighted : form (μ 9 (casimirResidualTwelve F ω b hs iP) x) y =
      A 0 + 7 * A 1 + 28 * A 2 + 84 * A 3 + 210 * A 4 := by
    rw [residual]
    unfold A
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [signed 0 i, signed 1 i, signed 2 i, signed 3 i, signed 4 i]
    norm_num
    ring
  dsimp only
  simp only [map_sum, LinearMap.sum_apply]
  change _ = A 4 ∧ A 0 = 15 * A 4 ∧ A 1 = -20 * A 4 ∧ A 2 = 15 * A 4 ∧ A 3 = -6 * A 4
  refine ⟨?_, h0, h1, h2, h3⟩
  rw [weighted, h0, h1, h2, h3]
  ring

#print axioms casimirResidualTwelve_mode_nine_pair_reduction

run_cmd do
  let name := ``casimirResidualTwelve_mode_nine_pair_reduction
  let axioms ← Lean.collectAxioms name
  unless axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "Unexpected axiom closure for {name}: {axioms}"

end MixedMatrixElement

section MixedTrace

open C48LowerPairTrace (OddPrimaryModes high_odd_primary_lower_traces)
open C48MixedPrimaryTrace (onePoint lowerPairTrace primary_commutator translation_mode_of_conformal)
open C48VacuumWard (positiveWord projected_vacuum_pairing_of_top weight words word word_weight
  wardCoefficient certificate_wordTrace descendantLevel_eq_word_span projected_iterate_trace_of_top)

private theorem oddPrimaryModes {h : ℤ} {u : V}
    (translate : F.translation = μ 0 ω)
    (weight : μ 1 ω u = (h : ℂ) • u)
    (highest : ∀ n > (0 : ℤ), μ (n + 1) ω u = 0)
    (adjoint : ∀ (j : ℤ) (x y : V), form (μ j u x) y = -form x (μ (2 * h - 2 - j) u y)) :
    OddPrimaryModes F ω form h u :=
  ⟨fun m j => primary_commutator (translation_mode_of_conformal translate) (by rw [translate])
      weight highest m j F.vacuum, adjoint⟩

include vir grades gradeOne hi primaryRange in
private theorem trace_product_eq_compressed [FiniteDimensional ℂ P]
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (μ (n + 1) ω y))
    {h : ℤ} {u v : V} (hu : u ∈ G.grade h) (hv : v ∈ G.grade 5)
    (highest : ∀ n > (0 : ℤ), μ (n + 1) ω v = 0)
    (adjoint : ∀ x y : V, form (μ 4 v x) y = -form x (μ 4 v y)) :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct hu hv 3 3) =
      LinearMap.trace ℂ P (projectedZeroModeAt e hu * projectedZeroModeAt e hv) := by
  let d := μ (-2) ω F.vacuum
  let A := (e).symm.conj (G.modeBlock hu 3 3)
  let B := (e).symm.conj (G.modeBlock hv 3 3)
  let i := LinearMap.inl ℂ P ℂ
  let p := LinearMap.fst ℂ P ℂ
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have kill : μ 4 v d = 0 := by
    have read := C48VacuumWard.zero_mode_on_vacuum_descendant homega hv (by decide)
      gradeOne grades.vacuum_span
    have h3 : μ 3 ω v = 0 := highest 2 (by decide)
    have h4 : μ 4 ω v = 0 := highest 3 (by decide)
    simpa only [show (5 : ℤ) - 1 = 4 by decide, show (5 : ℤ) - 2 = 3 by decide,
      h3, h4, map_zero, smul_zero, add_zero] using read
  have orthogonal (a : P) : form (iP a) d = 0 := by
    rw [grades.symmetric.eq, show d = μ (1 - 3) ω F.vacuum by rfl, virAdj,
      primary_highest vir grades gradeOne iP primaryRange a 3 (by decide), map_zero]
  have norm : form d d = 96 := by
    change form (μ (1 - 3) ω F.vacuum) d = _
    rw [virAdj 3, show (3 : ℤ) + 1 = 4 by decide]
    change form F.vacuum (μ 4 ω (μ (-2) ω F.vacuum)) = _
    rw [C48PrimaryGradeThree.mode_three_descendant vir, map_smul, smul_eq_mul,
      grades.vacuum_norm, mul_one]
  have block (x : P × ℂ) : B x = (projectedZeroModeAt e hv x.1, 0) := by
    have read := congrArg Subtype.val ((e).apply_symm_apply (G.modeBlock hv 3 3 (e x)))
    change (e (B x) : V) = μ 4 v (e x) at read
    rw [coords (B x), coords x, map_add, map_smul, kill, smul_zero, add_zero] at read
    have orth := adjoint (iP x.1) d
    rw [kill, map_zero, neg_zero, ← read, form.map_add₂, form.map_smul₂,
      orthogonal, norm, zero_add, smul_eq_mul] at orth
    have hzero : (B x).2 = 0 := (mul_eq_zero.mp orth).resolve_right (by norm_num)
    have hfst : (B x).1 = projectedZeroModeAt e hv x.1 := by
      have read' := (congrArg Subtype.val ((e).apply_symm_apply
        (G.modeBlock hv 3 3 (e (x.1, 0)))))
      change (e (B (x.1, 0)) : V) = μ 4 v (e (x.1, 0)) at read'
      rw [coords (x.1, 0), zero_smul, add_zero] at read'
      exact congrArg Prod.fst ((e).injective (Subtype.ext
        ((coords (B x)).trans (read.trans read'.symm))))
    exact Prod.ext hfst hzero
  have bmap : B = i.comp ((projectedZeroModeAt e hv).comp p) := by
    apply LinearMap.ext
    intro x
    exact block x
  have conjugated : (e).symm.conj (G.modeProduct hu hv 3 3) = A.comp B := by
    apply LinearMap.ext
    intro x
    change (e).symm (G.modeBlock hu 3 3 (G.modeBlock hv 3 3 (e x))) =
      (e).symm (G.modeBlock hu 3 3 (e ((e).symm (G.modeBlock hv 3 3 (e x)))))
    rw [LinearEquiv.apply_symm_apply]
  rw [← LinearMap.trace_conj' _ (e).symm, conjugated, bmap]
  change LinearMap.trace ℂ (P × ℂ) (((A.comp i).comp (projectedZeroModeAt e hv)).comp p) = _
  rw [LinearMap.trace_comp_comm' p]
  rfl

private theorem onePoint_eq_zeroModeTrace {h k : ℤ} {u v : V}
    (hu : u ∈ G.grade h) (hv : v ∈ G.grade k) (i : ℕ) :
    onePoint G hu hv i = G.zeroModeTrace (h + k - i) (μ ((i : ℤ) - 1) u v) := by
  have mem : μ ((i : ℤ) - 1) u v ∈ G.grade (h + k - i) := by
    simpa only [show h + k - ((i : ℤ) - 1) - 1 = h + k - i by omega] using
      G.mode_mem hu hv ((i : ℤ) - 1)
  rw [G.zeroModeTrace_eq mem]
  rfl

include vir grades gradeOne hi primaryRange in
/-- For the actual weight-seven and weight-five primary modes, the grade-three
product trace equals the weight-twelve Casimir matrix element. -/
theorem projected_seven_five_trace_eq_casimir
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (pairing : ∀ p q : P, form (iP p) (iP q) = s p q)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (μ (n + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (4 - j) (iP p) y))
    (design : GradeThreeConformalTraceDesign G ω 11)
    (nondegenerate : ∀ n, 6 ≤ n → n ≤ 11 → (form.restrict (G.grade n)).Nondegenerate)
    (residualHighest : ∀ n > (0 : ℤ), μ (n + 1) ω (casimirResidualTwelve F ω b hs iP) = 0)
    {u v : V} (hu : u ∈ G.grade 7) (hv : v ∈ G.grade 5)
    (weightU : μ 1 ω u = (7 : ℂ) • u) (weightV : μ 1 ω v = (5 : ℂ) • v)
    (highestU : ∀ n > (0 : ℤ), μ (n + 1) ω u = 0)
    (highestV : ∀ n > (0 : ℤ), μ (n + 1) ω v = 0)
    (adjU : ∀ (j : ℤ) (x y : V), form (μ j u x) y = -form x (μ (12 - j) u y))
    (adjV : ∀ (j : ℤ) (x y : V), form (μ j v x) y = -form x (μ (8 - j) v y)) :
    LinearMap.trace ℂ P (projectedZeroModeAt e hu * projectedZeroModeAt e hv) =
      form u (μ 9 (casimirResidualTwelve F ω b hs iP) v) := by
  let _ := b.finiteDimensional_of_finite
  let _ : FiniteDimensional ℂ (G.grade 3) :=
    FiniteDimensional.of_surjective (e).toLinearMap (e).surjective
  let _ : FiniteDimensional ℂ (G.grade 0) :=
    grades.vacuum_span ▸ FiniteDimensional.span_singleton ℂ F.vacuum
  let _ : FiniteDimensional ℂ (G.grade 2) :=
    grades.conformal_span ▸ FiniteDimensional.span_singleton ℂ ω
  let K := casimirResidualTwelve F ω b hs iP
  have modesU := oddPrimaryModes translate weightU highestU adjU
  have modesV := oddPrimaryModes translate weightV highestV adjV
  have commU (r j : ℤ) := primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω u = F.translation u by rw [translate]) weightU highestU r j v
  have top : form (μ (7 + 5 - 1) u v) F.vacuum = 0 := by
    have kill : μ 1 u F.vacuum = 0 := F.creativity u 1 (by decide)
    rw [adjU, show (12 : ℤ) - (7 + 5 - 1) = 1 by decide,
      kill, map_zero, neg_zero]
  have read (rs : List ℤ) (positive : ∀ r ∈ rs, 0 < r) (j : ℤ)
      (total : rs.sum + j = 7 + 5 - 1) :
      form F.vacuum (positiveWord F ω rs (μ j u v)) = 0 := by
    simpa only [LinearMap.id_apply, mul_zero] using
      projected_vacuum_pairing_of_top grades hu hv top (fun r _ j => commU r j) highestV
        LinearMap.id rfl (fun _ _ _ => rfl) rs positive j total
  have orthogonal (j : ℤ) :
      ∀ w ∈ descendantLevel F ω F.vacuum (7 + 5 - j - 1), form w (μ j u v) = 0 := by
    change descendantLevel F ω F.vacuum _ ≤ LinearMap.ker (form.flip (μ j u v))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨rs, positive, total, rfl⟩
    change form (descendant F ω F.vacuum rs) (μ j u v) = 0
    rw [descendant_vacuum_eq_word, vacuumWord_adjoint virAdj]
    exact read rs positive j (by omega)
  have lower (i : ℕ) (hi₀ : 0 < i) (hi₇ : i < 7) : onePoint G hu hv i = 0 := by
    have mem : μ ((i : ℤ) - 1) u v ∈ G.grade (7 + 5 - i) := by
      simpa only [show (7 : ℤ) + 5 - ((i : ℤ) - 1) - 1 = 7 + 5 - i by omega] using
        G.mode_mem hu hv ((i : ℤ) - 1)
    rw [onePoint_eq_zeroModeTrace, G.zeroModeTrace_eq mem]
    exact trace_zero_of_orthogonal grades design virAdj (nondegenerate _ (by omega) (by omega))
      mem (by omega) (by omega) (by
        simpa only [show (7 : ℤ) + 5 - ((i : ℤ) - 1) - 1 = 7 + 5 - i by omega] using
          orthogonal ((i : ℤ) - 1))
  obtain ⟨lowerTwo, lowerZero⟩ := high_odd_primary_lower_traces grades hu hv
    (by decide) (by decide) modesU modesV
  have reduce : LinearMap.trace ℂ (G.grade 3) (G.modeProduct hu hv 3 3) =
      onePoint G hu hv 0 := by
    have calcTrace := G.two_zero_mode_trace_grade_three (h := 7) (by decide) hu hv gradeOne
    change _ = (∑ i ∈ Finset.range 7, ((6 : ℕ).choose i : ℂ) * onePoint G hu hv i) -
      lowerPairTrace G hu hv 2 - lowerPairTrace G hu hv 0 at calcTrace
    rw [calcTrace, lowerTwo, lowerZero, sub_zero, sub_zero,
      Finset.sum_eq_single 0]
    · simp
    · intro i hi hn
      rw [lower i (Nat.pos_of_ne_zero hn) (Finset.mem_range.mp hi), mul_zero]
    · simp
  have mem : μ (-1) u v ∈ G.grade 12 := by
    simpa only [show (7 : ℤ) + 5 - (-1) - 1 = 12 by decide] using G.mode_mem hu hv (-1)
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have vacuumZero := zero_mode_vacuum_coordinate iP e
    (splitOfRange vir grades iP hi primaryRange).property
    (fun p => primary_highest vir grades gradeOne iP primaryRange p 3 (by decide))
    homega mem (by decide) gradeOne grades.vacuum_span translate vir
    (form F.vacuum) grades.vacuum_norm
  have first := read [9, 3] (by decide) (-1) (by decide)
  have second := read [10, 2] (by decide) (-1) (by decide)
  change form F.vacuum (μ 4 ω (μ 10 ω (μ (-1) u v))) = 0 at first
  change form F.vacuum (μ 3 ω (μ 11 ω (μ (-1) u v))) = 0 at second
  rw [show (12 : ℤ) - 2 = 10 by decide, show (12 : ℤ) - 1 = 11 by decide,
    first, second, mul_zero, mul_zero, zero_div, zero_div, add_zero] at vacuumZero
  have vacPair : form (vacuumProjectionTwelve F ω) (μ (-1) u v) = 0 := by
    apply orthogonal (-1)
    rw [show (7 : ℤ) + 5 - (-1) - 1 = 12 by decide, descendantLevel_twelve_eq_word_span vir]
    exact vacuumProjectionTwelve_mem_span
  have translationPair {x : V} (highest : ∀ n > (0 : ℤ), μ (n + 1) ω x = 0) (y : V) :
      form (F.translation y) x = 0 := by
    rw [translate, show (0 : ℤ) = 1 - 1 by decide, virAdj 1, highest 1 (by decide), map_zero]
  have swapProduct := skew_pair 0 grades.symmetric (a := u) (v := v) (z := K)
    (translationPair residualHighest)
  have swapResidual := skew_pair 10 grades.symmetric (a := v) (v := K) (z := u)
    (translationPair highestU)
  change form K (μ (-1) u v) = (-1 : ℂ) ^ (0 : ℤ) * form (μ (-1) v u) K at swapProduct
  change form u (μ 9 v K) = (-1 : ℂ) ^ (10 : ℤ) * form (μ 9 K v) u at swapResidual
  norm_num at swapProduct swapResidual
  have transfer : form K (μ (-1) u v) = -form u (μ 9 K v) := by
    rw [swapProduct, adjV, show (8 : ℤ) - (-1) = 9 by decide,
      show form u (μ 9 v K) = form u (μ 9 K v) by
        simpa only [grades.symmetric.eq (μ 9 K v) u] using swapResidual]
  rw [← trace_product_eq_compressed vir grades gradeOne iP hi primaryRange virAdj hu hv
    highestV (by simpa using adjV 4), reduce, onePoint_eq_zeroModeTrace]
  change G.zeroModeTrace 12 (μ (-1) u v) = _
  rw [G.zeroModeTrace_eq mem, trace_eq_primary_of_vacuum_diagonal_zero e mem vacuumZero]
  have sign := casimir_pair_eq_neg_trace vir grades gradeOne iP hi primaryRange
    (show Even (12 : ℤ) by decide) b hs pairing translate virAdj adjP mem
  have resPair : form K (μ (-1) u v) =
      -LinearMap.trace ℂ P (projectedZeroModeAt e mem) := by
    simpa only [K, casimirResidualTwelve, form.map_sub₂, vacPair, sub_zero] using sign
  simpa only [neg_inj] using resPair.symm.trans transfer

#print axioms projected_seven_five_trace_eq_casimir

private theorem iterate_pairs_vacuum_zero {h k j : ℤ} {u v : V}
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (μ (n + 1) ω y))
    (comm : ∀ r > (0 : ℤ), ∀ m, μ (r + 1) ω (μ m u v) - μ m u (μ (r + 1) ω v) =
      (((r + 1) * (h - 1) - m : ℤ) : ℂ) • μ (r + m) u v)
    (highest : ∀ r > (0 : ℤ), μ (r + 1) ω v = 0)
    (top : form F.vacuum (μ (h + k - 1) u v) = 0) :
    ∀ w ∈ descendantLevel F ω F.vacuum (h + k - j - 1), form w (μ j u v) = 0 := by
  change descendantLevel F ω F.vacuum _ ≤ LinearMap.ker (form.flip (μ j u v))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨rs, positive, total, rfl⟩
  change form (descendant F ω F.vacuum rs) (μ j u v) = 0
  rw [descendant_vacuum_eq_word, vacuumWord_adjoint virAdj,
    C48VacuumWard.positiveWord_on_primary_iterate comm highest rs positive j,
    show rs.sum + j = h + k - 1 by omega, map_smul, top, smul_zero]

include vir grades gradeOne hi primaryRange in
private theorem projected_three_five_trace_zero [FiniteDimensional ℂ P]
    [FiniteDimensional ℂ (G.grade 3)]
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (μ (n + 1) ω y))
    (design : GradeThreeConformalTraceDesign G ω 11)
    (nondegenerate : ∀ n, 6 ≤ n → n ≤ 8 → (form.restrict (G.grade n)).Nondegenerate)
    {u v : V} (hu : u ∈ G.grade 3) (hv : v ∈ G.grade 5)
    (weightU : μ 1 ω u = (3 : ℂ) • u) (weightV : μ 1 ω v = (5 : ℂ) • v)
    (highestU : ∀ n > (0 : ℤ), μ (n + 1) ω u = 0)
    (highestV : ∀ n > (0 : ℤ), μ (n + 1) ω v = 0)
    (adjU : ∀ (j : ℤ) (x y : V), form (μ j u x) y = -form x (μ (4 - j) u y))
    (adjV : ∀ (j : ℤ) (x y : V), form (μ j v x) y = -form x (μ (8 - j) v y)) :
    LinearMap.trace ℂ P (projectedZeroModeAt e hu * projectedZeroModeAt e hv) = 0 := by
  have modesU := oddPrimaryModes translate weightU highestU adjU
  have modesV := oddPrimaryModes translate weightV highestV adjV
  have comm (r j : ℤ) := primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω u = F.translation u by rw [translate]) weightU highestU r j v
  have translationPair (x : V) : form (F.translation x) F.vacuum = 0 := by
    have vac : μ 2 ω F.vacuum = 0 := F.creativity ω 2 (by decide)
    rw [translate, show (0 : ℤ) = 1 - 1 by decide, virAdj 1,
      show (1 : ℤ) + 1 = 2 by decide, vac, map_zero]
  have top : form F.vacuum (μ (3 + 5 - 1) u v) = 0 := by
    have swap := skew_pair 8 grades.symmetric (a := u) (v := v) (z := F.vacuum) translationPair
    have kill : μ 1 v F.vacuum = 0 := F.creativity v 1 (by decide)
    change form F.vacuum (μ (3 + 5 - 1) u v) =
      (-1 : ℂ) ^ (8 : ℤ) * form (μ 7 v u) F.vacuum at swap
    rw [swap, adjV, show (8 : ℤ) - 7 = 1 by decide, kill, map_zero, neg_zero, mul_zero]
  rw [← trace_product_eq_compressed vir grades gradeOne iP hi primaryRange virAdj hu hv
    highestV (by simpa using adjV 4)]
  apply C48MixedPrimaryTrace.trace_mixed_pair G hu hv gradeOne grades modesU modesV
  intro i hi₃
  have mem : μ ((i : ℤ) - 1) u v ∈ G.grade (3 + 5 - i) := by
    simpa only [show (3 : ℤ) + 5 - ((i : ℤ) - 1) - 1 = 3 + 5 - i by omega] using
      G.mode_mem hu hv ((i : ℤ) - 1)
  rw [onePoint_eq_zeroModeTrace, G.zeroModeTrace_eq mem]
  apply trace_zero_of_orthogonal grades design virAdj (nondegenerate _ (by omega) (by omega))
    mem (by omega) (by omega)
  simpa only [show (3 : ℤ) + 5 - ((i : ℤ) - 1) - 1 = 3 + 5 - i by omega] using
    iterate_pairs_vacuum_zero (h := 3) (k := 5) (j := (i : ℤ) - 1) virAdj
      (fun r _ j => comm r j) highestV top

include vir grades gradeOne hi primaryRange in
private theorem projected_five_five_trace [FiniteDimensional ℂ P]
    [FiniteDimensional ℂ (G.grade 3)] (dim : Module.finrank ℂ P = 42987519)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (μ (n + 1) ω y))
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    (design : GradeThreeConformalTraceDesign G ω 11)
    {u v : V} (hu : u ∈ G.grade 5) (hv : v ∈ G.grade 5)
    (weightU : μ 1 ω u = (5 : ℂ) • u) (weightV : μ 1 ω v = (5 : ℂ) • v)
    (highestU : ∀ n > (0 : ℤ), μ (n + 1) ω u = 0)
    (highestV : ∀ n > (0 : ℤ), μ (n + 1) ω v = 0)
    (adjU : ∀ (j : ℤ) (x y : V), form (μ j u x) y = -form x (μ (8 - j) u y))
    (adjV : ∀ (j : ℤ) (x y : V), form (μ j v x) y = -form x (μ (8 - j) v y)) :
    LinearMap.trace ℂ P (projectedZeroModeAt e hu * projectedZeroModeAt e hv) =
      -82 * form u v := by
  have row (block : Fin 7) (i : ℕ) (hw : weight block = 5 + 5 - i) :
      onePoint G hu hv i = (wardCoefficient block 5 ((i : ℤ) - 1) : ℂ) * form u v := by
    have mem : μ ((i : ℤ) - 1) u v ∈ G.grade (weight block) := by
      simpa only [show (5 : ℤ) + 5 - ((i : ℤ) - 1) - 1 = weight block by omega] using
        G.mode_mem hu hv ((i : ℤ) - 1)
    have vacAdj (r : ℤ) (x : V) :
        form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x := by
      rw [grades.symmetric.eq F.vacuum, virAdj, grades.symmetric.eq x]
    have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
    have hvac : F.vacuum ∈ G.grade 0 := grades.vacuum_span ▸ Submodule.mem_span_singleton_self _
    have top : form (μ (5 + 5 - 1) u v) F.vacuum = -form u v := by
      have create : μ (-1) u F.vacuum = u := F.creation u
      rw [adjU, show (8 : ℤ) - (5 + 5 - 1) = -1 by decide, create, grades.symmetric.eq v u]
    have comm (r j : ℤ) := primary_commutator (translation_mode_of_conformal translate)
      (show μ 0 ω u = F.translation u by rw [translate]) weightU highestU r j v
    have wordTrace (q : Fin (words block).length) := by
      have hwmem := vacuumWord_mem_grade G homega hvac (word block q)
      have fact := certificate_wordTrace iP e (splitOfRange vir grades iP hi primaryRange).property
        dim vir translate (primary_highest vir grades gradeOne iP primaryRange) weightThree
        homega gradeOne grades.vacuum_span (form F.vacuum) grades.vacuum_norm block q hwmem
      rw [← G.zeroModeTrace_eq hwmem, word_weight block q] at fact
      exact fact
    have proj := design.vacuum_image mem
    rw [descendantLevel_eq_word_span vir block] at proj
    obtain ⟨coeff, projected⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp proj
    rw [onePoint_eq_zeroModeTrace, ← hw]
    have scalar := projected_iterate_trace_of_top grades hu hv top
      (fun r _ j => comm r j) highestV vacAdj vir design.projection design.fix_vacuum
      design.commute_positive block ((i : ℤ) - 1) (by omega) (G.zeroModeTrace (weight block))
      (by
        rw [G.zeroModeTrace_eq mem, G.zeroModeTrace_eq (design.map_grade mem)]
        exact design.trace_eq mem (by have := block.isLt; unfold weight; omega)
          (by have := block.isLt; unfold weight; omega))
      ⟨coeff, projected.symm⟩ wordTrace
    simpa only [neg_mul_neg] using scalar
  obtain ⟨_, _, _, d₀, d₁, d₂, d₃, d₄⟩ := C48VacuumWard.one_point_scalar_table
  rw [← trace_product_eq_compressed vir grades gradeOne iP hi primaryRange virAdj hu hv
    highestV (by simpa using adjV 4)]
  apply C48MixedPrimaryTrace.trace_weightFive_pair G hu hv gradeOne grades
    (oddPrimaryModes translate weightU highestU adjU) (oddPrimaryModes translate weightV highestV adjV)
  · simpa [d₀] using row 6 0 (by decide)
  · simpa [d₁] using row 5 1 (by decide)
  · simpa [d₂] using row 4 2 (by decide)
  · simpa [d₃] using row 3 3 (by decide)
  · simpa [d₄] using row 2 4 (by decide)

include vir grades gradeOne hi primaryRange in
/-- The trace of the actual mixed commutator against a weight-five primary
has a weight-five pairing and the weight-twelve Casimir matrix element. -/
theorem projected_mixed_commutator_trace_casimir
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (dim : Module.finrank ℂ P = 42987519)
    (pairing : ∀ p q : P, form (iP p) (iP q) = s p q)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (μ (n + 1) ω y))
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (4 - j) (iP p) y))
    (adjFive : ∀ {u : V}, u ∈ G.grade 5 → (∀ n > (0 : ℤ), μ (n + 1) ω u = 0) →
      ∀ (j : ℤ) (x y : V), form (μ j u x) y = -form x (μ (8 - j) u y))
    (adjSeven : ∀ {u : V}, u ∈ G.grade 7 → (∀ n > (0 : ℤ), μ (n + 1) ω u = 0) →
      ∀ (j : ℤ) (x y : V), form (μ j u x) y = -form x (μ (12 - j) u y))
    (finite : ∀ n, 4 ≤ n → n < 12 → FiniteDimensional ℂ (G.grade n))
    (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)
    (design : GradeThreeConformalTraceDesign G ω 11)
    (a : P) {r v : V} (hr : r ∈ G.grade 5) (hv : v ∈ G.grade 5)
    (weightR : μ 1 ω r = (5 : ℂ) • r) (weightV : μ 1 ω v = (5 : ℂ) • v)
    (highestR : ∀ n > (0 : ℤ), μ (n + 1) ω r = 0)
    (highestV : ∀ n > (0 : ℤ), μ (n + 1) ω v = 0) :
    ∃ (H : ℤ → V),
      (∀ j, 3 ≤ j → j ≤ 7 → H j ∈ G.grade j ∧
        μ 1 ω (H j) = (j : ℂ) • H j ∧ (∀ n > (0 : ℤ), μ (n + 1) ω (H j) = 0) ∧
        μ (7 - j) (iP a) r = ∑ h ∈ Finset.Icc 3 j, mixedChannel F ω h j (H h)) ∧
      LinearMap.trace ℂ P
        ((projectedZeroModeAt e (primary_mem_grade_three iP primaryRange a) *
            projectedZeroModeAt e hr -
          projectedZeroModeAt e hr *
            projectedZeroModeAt e (primary_mem_grade_three iP primaryRange a)) *
          projectedZeroModeAt e hv) =
        -(2296/439 : ℂ) * form (H 5) v +
          form (H 7) (μ 9 (casimirResidualTwelve F ω b hs iP) v) := by
  let _ := b.finiteDimensional_of_finite
  let _ : FiniteDimensional ℂ (G.grade 3) :=
    FiniteDimensional.of_surjective (e).toLinearMap (e).surjective
  obtain ⟨H, hg, hH, comm⟩ := projected_mixed_commutator_channels vir grades gradeOne iP hi
    primaryRange hs pairing translate virAdj weightThree a hr weightR highestR
    (by simpa using adjFive hr highestR 4)
  refine ⟨H, fun j hj hu => ⟨hg j hj hu, hH j hj hu⟩, ?_⟩
  have h3 := hH 3 (by decide) (by decide)
  have h5 := hH 5 (by decide) (by decide)
  have h7 := hH 7 (by decide) (by decide)
  have g3 := hg 3 (by decide) (by decide)
  have g5 := hg 5 (by decide) (by decide)
  have g7 := hg 7 (by decide) (by decide)
  have h3Range : H 3 ∈ LinearMap.range iP := by
    rw [primaryRange]
    exact Submodule.mem_map.mpr
      ⟨⟨H 3, g3⟩, (mem_primary_iff vir grades gradeOne ⟨H 3, g3⟩).mpr h3.2.1, rfl⟩
  obtain ⟨p, hp⟩ := h3Range
  have adjThree : ∀ (j : ℤ) (x y : V), form (μ j (H 3) x) y = -form x (μ (4 - j) (H 3) y) := by
    rw [← hp]
    exact adjP p
  have adjV := adjFive hv highestV
  have trace3 := projected_three_five_trace_zero vir grades gradeOne iP hi primaryRange translate
    virAdj design (fun n hn hm => nondegenerate n (by omega) (by omega)) g3 hv
    (by simpa using h3.1) weightV h3.2.1 highestV adjThree adjV
  have trace5 := projected_five_five_trace vir grades gradeOne iP hi primaryRange dim translate
    virAdj weightThree design g5 hv (by simpa using h5.1) weightV h5.2.1 highestV
    (adjFive g5 h5.2.1) adjV
  have card : Fintype.card ι = 42987519 := (Module.finrank_eq_card_basis b).symm.trans dim
  have residual := (casimirResidualTwelve_primary_of_trace_design vir grades gradeOne iP hi
    primaryRange b hs card translate weightThree pairing virAdj adjP finite nondegenerate
    design).2.2.1
  have trace7 := projected_seven_five_trace_eq_casimir vir grades gradeOne iP hi primaryRange
    b hs pairing translate virAdj adjP design (fun n hn hm => nondegenerate n (by omega) (by omega))
    residual g7 hv (by simpa using h7.1) weightV h7.2.1 highestV (adjSeven g7 h7.2.1) adjV
  rw [comm]
  simp only [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, trace3, trace5, trace7,
    mul_zero, zero_add]
  ring

#print axioms projected_mixed_commutator_trace_casimir

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``projected_seven_five_trace_eq_casimir, ``projected_mixed_commutator_trace_casimir] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Unexpected axiom closure for {name}: {axioms}"


open C48MixedPrimaryOPE (LocalOPE wedge wedge_ext W W_wedge_apply exteriorSquareLift
  exteriorSquareLift_wedge)
open C48MixedPrimaryOPE (ModePairings WardContractions exteriorAdjoint mode_factorizations)

local notation "L" => fun (n : ℤ) => μ (n + 1) ω

private theorem mixed_mode_four_eq (a r : V) :
    mixedPrimaryComponent F ω a r 3 = μ 4 a r := by
  rw [mixedPrimaryComponent, mixedPrimarySeed_eq, Finset.Ico_self, Finset.sum_empty, sub_zero]
  rfl

private theorem mixed_mode_three_split (a r : V) :
    μ 3 a r = mixedPrimaryComponent F ω a r 4 +
      (1 / 6 : ℂ) • L (-1) (mixedPrimaryComponent F ω a r 3) := by
  let H := mixedPrimaryComponent F ω a r
  have split : μ (7 - 4) a r = ∑ h ∈ Finset.Icc 3 4, mixedChannel F ω h 4 (H h) :=
    mixedPrimarySeed_decomp (fun j => μ (7 - j) a r) (by decide)
  rw [show Finset.Icc (3 : ℤ) 4 = {3, 4} by decide +kernel] at split
  norm_num [Finset.sum_insert, mixedChannel, mixedChannelWords, C48VacuumWard.descendant,
    Rat.cast_div] at split
  exact split.trans (add_comm _ _)

/-- The weight-four mixed channel, with its level-one descendant removed. -/
def mixedFourAction (ω : V) (iP : P →ₗ[ℂ] V) : P →ₗ[ℂ] Module.End ℂ V :=
  (μ 3).comp iP - (1 / 6 : ℂ) • ((LinearMap.llcomp ℂ V V V (μ 0 ω)).comp ((μ 4).comp iP))

private def mixedFiveAction (ω : V) (iP : P →ₗ[ℂ] V) : P →ₗ[ℂ] Module.End ℂ V :=
  (μ 2).comp iP -
    (1 / 4 : ℂ) • ((LinearMap.llcomp ℂ V V V (μ 0 ω)).comp (mixedFourAction (F := F) ω iP)) -
    (1 / 9 : ℂ) • ((LinearMap.llcomp ℂ V V V (μ (-1) ω)).comp ((μ 4).comp iP))

private theorem mixedFourAction_apply (a : P) (r : V) :
    mixedFourAction (F := F) ω iP a r = mixedPrimaryComponent F ω (iP a) r 4 := by
  change μ 3 (iP a) r - (1 / 6 : ℂ) • L (-1) (μ 4 (iP a) r) = _
  rw [← mixed_mode_four_eq (ω := ω), mixed_mode_three_split (ω := ω), add_sub_cancel_right]

private theorem mixedFiveAction_apply (a : P) (r : V) :
    mixedFiveAction (F := F) ω iP a r = mixedPrimaryComponent F ω (iP a) r 5 := by
  change μ 2 (iP a) r - (1 / 4 : ℂ) • L (-1) (mixedFourAction (F := F) ω iP a r) -
    (1 / 9 : ℂ) • L (-2) (μ 4 (iP a) r) = _
  rw [mixedFourAction_apply, ← mixed_mode_four_eq (ω := ω), mixed_mode_two_split (ω := ω)]
  abel

variable (F) in
/-- Pair the commutator of the weight-five primary channels and the
weight-four Gram correction against two weight-five primaries. -/
def mixedPrimaryLowPair (ω : V) (form : BilinForm ℂ V) (iP : P →ₗ[ℂ] V) (r v : V) :
    (⋀[ℂ]^2 P) →ₗ[ℂ] ℂ :=
  let A := mixedFiveAction (F := F) ω iP
  let U := mixedFourAction (F := F) ω iP
  let read := (form.flip v).comp ((LinearMap.applyₗ (R := ℂ)) r)
  let compPair := ((LinearMap.llcomp ℂ V V V).compl₁₂ A A).compr₂ read
  let gramPair := form.compl₁₂ (((LinearMap.applyₗ (R := ℂ)) r).comp U)
    (((LinearMap.applyₗ (R := ℂ)) v).comp U)
  let pair := compPair + (1 / 2 : ℂ) • gramPair
  exteriorSquareLift (pair - pair.flip) (by intro a; exact sub_self (pair a a))

set_option backward.isDefEq.respectTransparency false in
private theorem mixedPrimaryLowPair_wedge (a b : P) (r v : V) :
    let H := mixedPrimaryComponent F ω
    let x := iP a
    let y := iP b
    mixedPrimaryLowPair F ω form iP r v (wedge a b) =
      form (H x (H y r 5) 5 - H y (H x r 5) 5) v +
        (1 / 2 : ℂ) * (form (H x r 4) (H y v 4) - form (H y r 4) (H x v 4)) := by
  dsimp only
  rw [mixedPrimaryLowPair, exteriorSquareLift_wedge]
  simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearMap.llcomp_apply', LinearMap.applyₗ_apply_apply, mixedFiveAction_apply, mixedFourAction_apply,
    LinearMap.BilinForm.flip_apply, form.map_sub₂, smul_eq_mul]
  ring

variable {Q R : Type*} [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
variable {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
variable (ope : LocalOPE (Q := Q) F s B D)

private theorem ope_zeroModeAt (conformal : ope.conformal = ω)
    (sameInclusion : ope.iP = iP) {j : ℤ} {u : V} (hu : u ∈ G.grade j) (a : P) :
    ope.π (μ (j - 1) u (ope.iP a)) = projectedZeroModeAt e hu a := by
  let w := (e).symm (G.modeBlock hu 3 3 (e (a, 0)))
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  have eqn := congrArg Subtype.val ((e).apply_symm_apply (G.modeBlock hu 3 3 (e (a, 0))))
  change (e w : V) = μ (j + 3 - 3 - 1) u (e (a, 0) : V) at eqn
  rw [coords, coords, zero_smul, add_zero, add_sub_cancel_right, ← sameInclusion] at eqn
  change ope.π (μ (j - 1) u (ope.iP a)) = w.1
  rw [← eqn, map_add, map_smul, ope.project_primary, ← conformal, ope.project_vacuum,
    smul_zero, add_zero]

include vir grades gradeOne hi primaryRange in
private theorem mixed_three_eq_neg_action (conformal : ope.conformal = ω)
    (sameInclusion : ope.iP = iP) (hn : s.Nondegenerate)
    (pairing : ∀ a b, form (iP a) (iP b) = s a b)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (L n y))
    (gradeR : ∀ r, ope.iR r ∈ G.grade 5) (weightP : ∀ a, L 0 (iP a) = (3 : ℂ) • iP a)
    (weightR : ∀ r, L 0 (ope.iR r) = (5 : ℂ) • ope.iR r)
    (highestR : ∀ r n, 0 < n → L n (ope.iR r) = 0) (a : P) (r : R) :
    mixedPrimaryComponent F ω (iP a) (ope.iR r) 3 = iP (-ope.weightFiveAction r a) := by
  have h := mixedPrimaryComponent_spec vir grades gradeOne
    (primary_mem_grade_three iP primaryRange a) (gradeR r) translate (weightP a) (weightR r) (primary_highest vir grades gradeOne iP
      primaryRange a) (highestR r) 3 (by decide) (by decide)
  have range : mixedPrimaryComponent F ω (iP a) (ope.iR r) 3 ∈ LinearMap.range iP := by
    rw [primaryRange]
    exact Submodule.mem_map.mpr ⟨⟨_, h.1⟩,
      (mem_primary_iff vir grades gradeOne ⟨_, h.1⟩).mpr h.2.2.1, rfl⟩
  obtain ⟨c, hc⟩ := range
  have Z : ope.weightFiveAction r = projectedZeroModeAt e (gradeR r) := by
    ext x
    exact ope_zeroModeAt vir grades iP hi primaryRange ope conformal sameInclusion (gradeR r) x
  rw [← hc, Z]
  congr 1
  apply sub_eq_zero.mp
  apply hn.1
  intro b
  have trans_pair (u : V) : form (F.translation u) (iP b) = 0 := by
    rw [translate, show (0 : ℤ) = 1 - 1 by decide, virAdj 1,
      primary_highest vir grades gradeOne iP primaryRange b 1 (by decide), map_zero]
  have skew := skew_pair (F := F) 5 grades.symmetric (a := iP a) (v := ope.iR r)
    (z := iP b) trans_pair
  norm_num at skew
  have read : form (μ 4 (ope.iR r) (iP a)) (iP b) =
      s (projectedZeroModeAt e (gradeR r) a) b :=
    projectedZeroModeAt_pair vir grades gradeOne iP hi primaryRange pairing virAdj (gradeR r) a b
  rw [grades.symmetric.eq (iP b), ← mixed_mode_four_eq (ω := ω), ← hc, pairing, read] at skew
  rw [s.map_sub₂, map_neg, LinearMap.neg_apply, skew, sub_self]

section SecondCompression

variable [FiniteDimensional ℂ P] {t : BilinForm ℂ R}

/-- The adjoint into the nondegenerate weight-three summand, using the
ambient form on the images of weight-four channels. -/
def primaryPairAdjoint (hn : s.Nondegenerate) (f : P →ₗ[ℂ] V) : V →ₗ[ℂ] P :=
  (s.toDual hn).symm.toLinearMap.comp (f.dualMap.comp form)

private theorem primaryPairAdjoint_pair (hn : s.Nondegenerate) (f : P →ₗ[ℂ] V) (x : V) (a : P) :
    s (primaryPairAdjoint (form := form) hn f x) a = form x (f a) :=
  LinearMap.congr_fun ((s.toDual hn).apply_symm_apply (f.dualMap (form x))) a

variable [FiniteDimensional ℂ R]

/-- The weight-five projection of the ordinary mixed mode `c₂r`, defined
by its pairing with the included weight-five primaries. -/
def mixedFiveCompression (ht : t.Nondegenerate) (c : P) : R →ₗ[ℂ] R :=
  (t.toDual ht).symm.toLinearMap.comp
    (ope.iR.dualMap.comp
      (LinearMap.comp form ((μ 2 (ope.iP c)).comp ope.iR)))

private theorem mixedFiveCompression_pair (ht : t.Nondegenerate) (c : P) (r d : R) :
    t (mixedFiveCompression (form := form) ope ht c r) d =
      form (μ 2 (ope.iP c) (ope.iR r)) (ope.iR d) :=
  LinearMap.congr_fun ((t.toDual ht).apply_symm_apply
    (ope.iR.dualMap (form (μ 2 (ope.iP c) (ope.iR r))))) d

include vir grades gradeOne hi primaryRange in
/-- Pairing the actual weight-drop commutator with a weight-three primary
yields the second Borcherds identity on the weight-three operators. Here
`T` and `E` take values in the ambient space via the weight-four inclusion. -/
theorem second_borcherds_compression
    (conformal : ope.conformal = ω) (sameInclusion : ope.iP = iP)
    (hn : s.Nondegenerate) (ht : t.Nondegenerate)
    (formP : s.IsSymm) (modePairings : ModePairings ope t)
    (pairing : ∀ a b, form (iP a) (iP b) = s a b)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (L n y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V), form (μ j (ope.iP p) x) y =
      -form x (μ (4 - j) (ope.iP p) y))
    (adjR : ∀ (r : R) (x y : V), form (μ 6 (ope.iR r) x) y =
      -form x (μ 2 (ope.iR r) y))
    (gradeR : ∀ r, ope.iR r ∈ G.grade 5) (weightP : ∀ a, L 0 (iP a) = (3 : ℂ) • iP a)
    (weightR : ∀ r, L 0 (ope.iR r) = (5 : ℂ) • ope.iR r)
    (highestR : ∀ r n, 0 < n → L n (ope.iR r) = 0) (c : P) (r : R) :
    let T := (LinearMap.applyₗ (R := ℂ) (ope.iR r)).comp (mixedFourAction (F := F) ω ope.iP)
    let E := ope.iQ.comp (ope.C c)
    let Z := ope.weightFiveAction
    let B₃ := ope.primaryAction
    Z (mixedFiveCompression (form := form) ope ht c r) =
      (primaryPairAdjoint (form := form) hn T).comp E -
        (primaryPairAdjoint (form := form) hn E).comp T -
        (1 / 2 : ℂ) • (Z r * B₃ c - B₃ c * Z r) + (1 / 6 : ℂ) • B₃ (Z r c) := by
  let T := (LinearMap.applyₗ (R := ℂ) (ope.iR r)).comp (mixedFourAction (F := F) ω ope.iP)
  let E := ope.iQ.comp (ope.C c)
  let Z := ope.weightFiveAction
  let B₃ := ope.primaryAction
  have ga (a : P) : ope.iP a ∈ G.grade 3 := by
    rw [sameInclusion]
    exact primary_mem_grade_three iP primaryRange a
  have pa (a : P) (n : ℤ) (hn : 0 < n) : L n (ope.iP a) = 0 := by
    rw [sameInclusion]
    exact primary_highest vir grades gradeOne iP primaryRange a n hn
  have trans_primary {y : V} (py : L 1 y = 0) (x : V) :
      form (F.translation x) y = 0 := by
    rw [translate, show (0 : ℤ) = 1 - 1 by decide, virAdj 1, py, map_zero]
  have primT (b : P) (n : ℤ) (hn : 0 < n) : L n (T b) = 0 := by
    change L n (mixedFourAction (F := F) ω ope.iP b (ope.iR r)) = 0
    rw [mixedFourAction_apply]
    have wb : L 0 (ope.iP b) = (3 : ℂ) • ope.iP b := by
      rw [sameInclusion]
      exact weightP b
    exact (mixedPrimaryComponent_spec vir grades gradeOne (ga b) (gradeR r)
      translate wb (weightR r) (pa b) (highestR r) 4 (by decide) (by decide)).2.2.1 n hn
  have descB (u a : P) : form (μ 2 (ope.iP u) (ope.iP a)) (ope.iP c) =
      s (B₃ u a) c := by
    rw [ope.ope_two, conformal, form.map_sub₂, form.map_smul₂,
      show (-2 : ℤ) = 1 - 3 by decide, virAdj 3, pa c 3 (by decide), map_zero, smul_zero,
      sub_zero, LocalOPE.primaryAction_apply, sameInclusion, pairing]
  have mixedB (b : P) : μ 4 (ope.iP b) (ope.iR r) = ope.iP (-Z r b) := by
    simp only [sameInclusion]
    rw [← mixed_mode_four_eq (ω := ω)]
    exact mixed_three_eq_neg_action vir grades gradeOne iP hi primaryRange ope
      conformal sameInclusion hn pairing translate virAdj gradeR weightP weightR highestR b r
  have insertE (a b : P) : form (μ 3 (ope.iP a) (T b)) (ope.iP c) = -form (T b) (E a) := by
    have vacuum₁ : form (μ (-3) ω F.vacuum) (T b) = 0 := by
      rw [show (-3 : ℤ) = 1 - 4 by decide, virAdj 4, primT b 4 (by decide), map_zero]
    have vacuum₂ : form (μ (-1) ω (μ (-1) ω F.vacuum)) (T b) = 0 := by
      rw [show (-1 : ℤ) = 1 - 2 by decide, virAdj 2, primT b 2 (by decide), map_zero]
    have skew := skew_pair 2 grades.symmetric (a := ope.iP a) (v := ope.iP c)
      (z := T b) (trans_primary (primT b 1 (by decide)))
    norm_num at skew
    rw [adjP a 3, show (4 : ℤ) - 3 = 1 by decide, skew, ope.ope_one, conformal]
    simp only [form.map_add₂, form.map_sub₂, form.map_smul₂, vacuum₁, vacuum₂,
      trans_primary (primT b 1 (by decide)), smul_zero, add_zero, sub_zero, grades.symmetric.eq (T b)]
    rfl
  have composition (a b : P) :
      form (μ 3 (ope.iP a) (μ 3 (ope.iP b) (ope.iR r))) (ope.iP c) =
        -form (T b) (E a) - (1 / 2 : ℂ) * s (B₃ a (Z r b)) c := by
    have split : μ 3 (ope.iP b) (ope.iR r) =
        T b + (1 / 6 : ℂ) • F.translation (μ 4 (ope.iP b) (ope.iR r)) := by
      rw [translate, ← mixed_mode_four_eq (ω := ω), mixed_mode_three_split (ω := ω)]
      congr 1
      exact (mixedFourAction_apply (F := F) (ω := ω) ope.iP b (ope.iR r)).symm
    have move (x : V) :
        form (μ 3 (ope.iP a) (F.translation x)) (ope.iP c) =
          (3 : ℂ) * form (μ 2 (ope.iP a) x) (ope.iP c) := by
      have cov := congrArg (fun M : Module.End ℂ V => form (M x) (ope.iP c))
        (F.covariance (ope.iP a) 3)
      change form (F.translation (μ 3 (ope.iP a) x) - μ 3 (ope.iP a) (F.translation x))
        (ope.iP c) = form ((-3 : ℂ) • μ 2 (ope.iP a) x) (ope.iP c) at cov
      rw [form.map_sub₂, trans_primary (pa c 1 (by decide)), zero_sub,
        form.map_smul₂, smul_eq_mul] at cov
      linear_combination -cov
    rw [split, map_add, form.map_add₂, map_smul, form.map_smul₂, smul_eq_mul, insertE,
      move, mixedB]
    simp only [map_neg, LinearMap.neg_apply, descB]
    ring
  have readD (d : R) : form (μ 6 (ope.iR d) (ope.iR r)) (ope.iP c) =
      -t (mixedFiveCompression (form := form) ope ht c r) d := by
    have skew := skew_pair 3 grades.symmetric (a := ope.iR d) (v := ope.iP c)
      (z := ope.iR r) (trans_primary (highestR r 1 (by decide)))
    norm_num at skew
    rw [adjR d, skew, neg_neg, adjP c 2, show (4 : ℤ) - 2 = 2 by decide,
      grades.symmetric.eq (ope.iR d),
      mixedFiveCompression_pair]
  have skewZ (a b : P) : s (Z r a) b = -s a (Z r b) := by
    rw [formP.eq a, modePairings.weightFive, modePairings.weightFive,
      LocalOPE.wedge_swap a b, map_neg, map_neg, neg_neg]
  have cyc (a x y : P) : s (B₃ a x) y = s (B₃ y a) x := by
    calc
      s (B₃ a x) y = s a (B₃ x y) := by
        rw [modePairings.bracket, LocalOPE.primaryAction_apply]
      _ = s (B₃ x y) a := formP.eq _ _
      _ = s x (B₃ y a) := by rw [modePairings.bracket, LocalOPE.primaryAction_apply]
      _ = s (B₃ y a) x := formP.eq _ _
  have commute := primary_commutator_three_borcherds_pair ope formP grades ga conformal
    translate virAdj (r := ope.iR r) (v := ope.iP c)
  change Z (mixedFiveCompression (form := form) ope ht c r) = _
  apply LinearMap.ext
  intro a
  apply (s.toDual hn).injective
  apply LinearMap.ext
  intro b
  change s (Z (mixedFiveCompression (form := form) ope ht c r) a) b =
    s (((primaryPairAdjoint (form := form) hn T).comp E -
      (primaryPairAdjoint (form := form) hn E).comp T -
      (1 / 2 : ℂ) • (Z r * B₃ c - B₃ c * Z r) + (1 / 6 : ℂ) • B₃ (Z r c)) a) b
  have h := commute a b (weightR r) (highestR r) (pa c)
  have k₁ : s (B₃ a (Z r b)) c = -s (Z r (B₃ c a)) b := by
    rw [cyc a (Z r b) c, skewZ (B₃ c a) b, neg_neg]
  have k₂ : s (B₃ b (Z r a)) c = -s (B₃ c (Z r a)) b := by
    rw [cyc b (Z r a) c, modePairings.bracket c b, modePairings.bracket c (Z r a) b,
      LocalOPE.wedge_swap b (Z r a), map_neg, map_neg, neg_neg]
  have k₃ : s (Z r (B (wedge a b))) c = -s (B₃ (Z r c) a) b := by
    rw [skewZ, formP.eq (B (wedge a b)), ← modePairings.bracket]
  rw [form.map_sub₂, composition a b, composition b a, readD, mixedB] at h
  simp only [map_neg, LinearMap.neg_apply, sameInclusion, pairing, k₁, k₂, k₃] at h
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, Module.End.mul_apply,
    LinearMap.smul_apply, s.map_add₂, s.map_sub₂, s.map_smul₂, smul_eq_mul, primaryPairAdjoint_pair]
  rw [modePairings.weightFive]
  rw [grades.symmetric.eq (E a) (T b)]
  linear_combination h

#print axioms second_borcherds_compression

private theorem trace_of_pair_adjoint (hn : s.Nondegenerate) {X Y : Module.End ℂ P}
    (adj : ∀ a b, s (Y a) b = s a (X b)) :
    LinearMap.trace ℂ P Y = LinearMap.trace ℂ P X := by
  have h : (s.toDual hn).conj Y = X.dualMap := by
    apply LinearMap.ext
    intro q
    obtain ⟨a, rfl⟩ := (s.toDual hn).surjective q
    apply LinearMap.ext
    intro b
    change s (Y ((s.toDual hn).symm ((s.toDual hn) a))) b = s a (X b)
    rw [LinearEquiv.symm_apply_apply]
    exact adj a b
  rw [← LinearMap.trace_conj' Y (s.toDual hn), h]
  exact LinearMap.trace_transpose' X

include vir grades gradeOne hi primaryRange in
/-- Contract the second Borcherds identity against the weight-three zero mode
of `d`. The `325/8` coefficient comes from the action of the exterior-square
commutator on the weight-five channel. -/
theorem second_borcherds_trace
    (conformal : ope.conformal = ω) (sameInclusion : ope.iP = iP)
    (hn : s.Nondegenerate) (ht : t.Nondegenerate)
    (formP : s.IsSymm) (modePairings : ModePairings ope t)
    (ward : WardContractions B D hn t)
    (pairing : ∀ a b, form (iP a) (iP b) = s a b)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (L n y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V), form (μ j (ope.iP p) x) y =
      -form x (μ (4 - j) (ope.iP p) y))
    (adjR : ∀ (r : R) (x y : V), form (μ 6 (ope.iR r) x) y =
      -form x (μ 2 (ope.iR r) y))
    (gradeR : ∀ r, ope.iR r ∈ G.grade 5) (weightP : ∀ a, L 0 (iP a) = (3 : ℂ) • iP a)
    (weightR : ∀ r, L 0 (ope.iR r) = (5 : ℂ) • ope.iR r)
    (highestR : ∀ r n, 0 < n → L n (ope.iR r) = 0) (c d : P) (r : R) :
    let T := (LinearMap.applyₗ (R := ℂ) (ope.iR r)).comp (mixedFourAction (F := F) ω ope.iP)
    let E := ope.iQ.comp (ope.C c)
    LinearMap.trace ℂ P (((primaryPairAdjoint (form := form) hn T).comp E) * ope.primaryAction d) =
      (51875 / 24 : ℂ) * t r (D (wedge c d)) := by
  let T := (LinearMap.applyₗ (R := ℂ) (ope.iR r)).comp (mixedFourAction (F := F) ω ope.iP)
  let E := ope.iQ.comp (ope.C c)
  let X := (primaryPairAdjoint (form := form) hn T).comp E
  let Y := (primaryPairAdjoint (form := form) hn E).comp T
  let Z := ope.weightFiveAction
  let B₃ := ope.primaryAction
  let tr := LinearMap.trace ℂ P
  let M := C48MixedPrimaryOPE.mixedOperator hn t B D
  obtain ⟨hB, hZ⟩ := mode_factorizations ope hn t modePairings
  have traceW (u v : ⋀[ℂ]^2 P) :
      tr ((-W s) u * (-W s) v) = -2 * s.exteriorPower 2 v u := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_mul_neg]
    change LinearMap.trace ℂ P ((W s u).comp (W s v)) = _
    exact C48MixedPrimaryTrace.trace_W_comp_W formP u v
  have traceBZ (a : P) (j : R) : tr (Z j * B₃ a) = 0 := by
    change tr (ope.weightFiveAction j * ope.primaryAction a) = 0
    rw [LinearMap.trace_mul_comm ℂ (ope.weightFiveAction j) (ope.primaryAction a), hB, hZ]
    simp only [LinearMap.comp_apply]
    rw [traceW, C48MixedPrimaryOPE.exteriorAdjoint_pairing]
    rw [show D (exteriorAdjoint hn s B a) = 0 from LinearMap.congr_fun ward.mixed a,
      map_zero, mul_zero]
  have traceBB (a : P) : tr (B₃ a * B₃ d) = (-104725 / 4 : ℂ) * s a d := by
    change tr (ope.primaryAction a * ope.primaryAction d) = _
    rw [hB]
    simp only [LinearMap.comp_apply, traceW, C48MixedPrimaryOPE.exteriorAdjoint_pairing]
    rw [show B (exteriorAdjoint hn s B a) = (104725 / 8 : ℂ) • a from
      LinearMap.congr_fun ward.bracket a, map_smul, smul_eq_mul, formP.eq d a]
    ring
  have hDM (u : ⋀[ℂ]^2 P) : D (M u) = (325 / 8 : ℂ) • D u := by
    have cross : D (exteriorAdjoint hn s B (B u)) = 0 := LinearMap.congr_fun ward.mixed (B u)
    have five : D (exteriorAdjoint hn t D (D u)) = (41 : ℂ) • D u :=
      LinearMap.congr_fun ward.weightFive (D u)
    simp only [M, C48MixedPrimaryOPE.mixedOperator, C48MixedPrimaryOPE.bracketGram,
      C48MixedPrimaryOPE.weightFiveGram, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.id_apply, map_add, map_smul, cross, five, smul_zero, zero_add]
    module
  have traceComm : tr ((Z r * B₃ c - B₃ c * Z r) * B₃ d) =
      (-325 / 4 : ℂ) * t r (D (wedge c d)) := by
    have cycle (X Y K : Module.End ℂ P) : tr ((X * Y) * K) = tr ((Y * K) * X) := by
      rw [mul_assoc, LinearMap.trace_mul_comm ℂ X (Y * K)]
    have hcycle : tr ((Z r * B₃ c - B₃ c * Z r) * B₃ d) =
        tr ((B₃ c * B₃ d - B₃ d * B₃ c) * Z r) := by
      simp only [sub_mul, map_sub]
      rw [cycle (Z r) (B₃ c) (B₃ d), cycle (B₃ c) (Z r) (B₃ d),
        cycle (Z r) (B₃ d) (B₃ c)]
    have h := LinearMap.congr_fun
      (C48MixedPrimaryOPE.operator_factorizations ope hn t formP modePairings).1 (wedge c d)
    rw [C48MixedPrimaryOPE.commutator_wedge] at h
    change B₃ c * B₃ d - B₃ d * B₃ c = (-W s) (M (wedge c d)) at h
    rw [hcycle, h]
    change tr ((-W s) (M (wedge c d)) * ope.weightFiveAction r) = _
    rw [hZ]
    simp only [LinearMap.comp_apply, traceW, C48MixedPrimaryOPE.exteriorAdjoint_pairing,
      hDM, map_smul, smul_eq_mul]
    ring
  have skewB (a b : P) : s (B₃ d a) b = -s a (B₃ d b) := by
    rw [formP.eq a, modePairings.bracket, modePairings.bracket,
      LocalOPE.wedge_swap a b, map_neg, map_neg, neg_neg]
  have traceY : tr (Y * B₃ d) = -tr (X * B₃ d) := by
    have h := trace_of_pair_adjoint hn (X := X * B₃ d) (Y := -(B₃ d * Y)) (by
      intro a b
      simp only [LinearMap.neg_apply, Module.End.mul_apply, map_neg]
      rw [skewB, neg_neg, formP.eq a]
      simp only [X, Y, LinearMap.comp_apply, primaryPairAdjoint_pair, grades.symmetric.eq (T a)])
    change tr (-(B₃ d * Y)) = tr (X * B₃ d) at h
    rw [map_neg, LinearMap.trace_mul_comm ℂ (B₃ d) Y] at h
    linear_combination -h
  have h := second_borcherds_compression vir grades gradeOne iP hi primaryRange ope
    conformal sameInclusion hn ht formP modePairings pairing translate virAdj adjP adjR
    gradeR weightP weightR highestR c r
  change Z (mixedFiveCompression (form := form) ope ht c r) =
    X - Y - (1 / 2 : ℂ) • (Z r * B₃ c - B₃ c * Z r) + (1 / 6 : ℂ) • B₃ (Z r c) at h
  have contracted := congrArg (fun U : Module.End ℂ P => tr (U * B₃ d)) h
  change tr (Z _ * B₃ d) =
    tr ((X - Y - (1 / 2 : ℂ) • (Z r * B₃ c - B₃ c * Z r) +
      (1 / 6 : ℂ) • B₃ (Z r c)) * B₃ d) at contracted
  rw [traceBZ, add_mul, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc,
    map_add, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    traceY, traceComm, traceBB, modePairings.weightFive] at contracted
  change tr (X * B₃ d) = _
  linear_combination -contracted / 2

#print axioms second_borcherds_trace

/-- The alternating lower tensor with value `E_c B_d - E_d B_c`. -/
def lowerTensorAlternating :
    (⋀[ℂ]^2 P) →ₗ[ℂ] (P →ₗ[ℂ] Q) :=
  let f := (LinearMap.llcomp ℂ P P Q).compl₁₂ ope.C ope.primaryAction
  exteriorSquareLift (f - f.flip) (fun a => sub_self (f a a))

set_option backward.isDefEq.respectTransparency false in
private theorem lowerTensorAlternating_wedge (c d : P) :
    lowerTensorAlternating ope (wedge c d) =
      (ope.C c).comp (ope.primaryAction d) - (ope.C d).comp (ope.primaryAction c) := by
  rw [lowerTensorAlternating, exteriorSquareLift_wedge]
  rfl

include vir grades gradeOne hi primaryRange in
/-- The trace pairing with the mixed four channel is nondegenerate on the
image of the weight-five exterior adjoint. In particular the rank of
`lowerTensorAlternating ∘ D*` is the dimension of the weight-five primaries. -/
theorem second_borcherds_lower_tensor_rank
    (conformal : ope.conformal = ω) (sameInclusion : ope.iP = iP)
    (hn : s.Nondegenerate) (ht : t.Nondegenerate)
    (formP : s.IsSymm) (modePairings : ModePairings ope t)
    (ward : WardContractions B D hn t)
    (pairing : ∀ a b, form (iP a) (iP b) = s a b)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (L n y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V), form (μ j (ope.iP p) x) y =
      -form x (μ (4 - j) (ope.iP p) y))
    (adjR : ∀ (r : R) (x y : V), form (μ 6 (ope.iR r) x) y =
      -form x (μ 2 (ope.iR r) y))
    (gradeR : ∀ r, ope.iR r ∈ G.grade 5) (weightP : ∀ a, L 0 (iP a) = (3 : ℂ) • iP a)
    (weightR : ∀ r, L 0 (ope.iR r) = (5 : ℂ) • ope.iR r)
    (highestR : ∀ r n, 0 < n → L n (ope.iR r) = 0) :
    let T (r : R) :=
      (LinearMap.applyₗ (R := ℂ) (ope.iR r)).comp (mixedFourAction (F := F) ω ope.iP)
    let GD := (lowerTensorAlternating ope).comp (exteriorAdjoint hn t D)
    (∀ r v : R, LinearMap.trace ℂ P ((primaryPairAdjoint (form := form) hn (T r)).comp
        (ope.iQ.comp (GD v))) = (2126875 / 12 : ℂ) * t r v) ∧
      Function.Injective GD ∧
      Module.finrank ℂ (LinearMap.range GD) = Module.finrank ℂ R := by
  let T (r : R) :=
    (LinearMap.applyₗ (R := ℂ) (ope.iR r)).comp (mixedFourAction (F := F) ω ope.iP)
  let GD := (lowerTensorAlternating ope).comp (exteriorAdjoint hn t D)
  let tr := LinearMap.trace ℂ P
  let read (r : R) : (P →ₗ[ℂ] Q) →ₗ[ℂ] ℂ :=
    tr.comp ((LinearMap.llcomp ℂ P V P (primaryPairAdjoint (form := form) hn (T r))).comp
      (LinearMap.llcomp ℂ P Q V ope.iQ))
  have traceG (r : R) :
      (read r).comp (lowerTensorAlternating ope) = (51875 / 12 : ℂ) • (t r).comp D := by
    apply wedge_ext
    intro c d
    have h₁ := second_borcherds_trace vir grades gradeOne iP hi primaryRange ope conformal
      sameInclusion hn ht formP modePairings ward pairing translate virAdj adjP adjR
      gradeR weightP weightR highestR c d r
    have h₂ := second_borcherds_trace vir grades gradeOne iP hi primaryRange ope conformal
      sameInclusion hn ht formP modePairings ward pairing translate virAdj adjP adjR
      gradeR weightP weightR highestR d c r
    change tr ((primaryPairAdjoint (form := form) hn (T r)).comp
      (ope.iQ.comp ((ope.C c).comp (ope.primaryAction d)))) = _ at h₁
    change tr ((primaryPairAdjoint (form := form) hn (T r)).comp
      (ope.iQ.comp ((ope.C d).comp (ope.primaryAction c)))) = _ at h₂
    rw [LocalOPE.wedge_swap, map_neg, map_neg] at h₂
    change tr ((primaryPairAdjoint (form := form) hn (T r)).comp
      (ope.iQ.comp (lowerTensorAlternating ope (wedge c d)))) = (51875 / 12 : ℂ) * _
    rw [lowerTensorAlternating_wedge, LinearMap.comp_sub, LinearMap.comp_sub, map_sub]
    linear_combination h₁ - h₂
  have paired (r v : R) : read r (GD v) = (2126875 / 12 : ℂ) * t r v := by
    have h := LinearMap.congr_fun (traceG r) (exteriorAdjoint hn t D v)
    change read r (GD v) = (51875 / 12 : ℂ) * t r (D (exteriorAdjoint hn t D v)) at h
    rw [show D (exteriorAdjoint hn t D v) = (41 : ℂ) • v from
      LinearMap.congr_fun ward.weightFive v, map_smul, smul_eq_mul] at h
    linear_combination h
  have inj : Function.Injective GD := by
    intro u v huv
    apply sub_eq_zero.mp
    apply ht.flip.1
    intro r
    have h := congrArg (read r) huv
    rw [paired, paired] at h
    change t r (u - v) = 0
    rw [map_sub]
    linear_combination (12 / 2126875 : ℂ) * h
  exact ⟨paired, inj, LinearMap.finrank_range_of_inj inj⟩

#print axioms second_borcherds_lower_tensor_rank

end SecondCompression

private theorem wedge_trace_skew [FiniteDimensional ℂ P] (formP : s.IsSymm)
    (T : Module.End ℂ P) (skew : ∀ a b, s (T a) b = -s a (T b)) (a b : P) :
    LinearMap.trace ℂ P (W s (wedge a b) * T) = 2 * s (T a) b := by
  have w : W s (wedge a b) = (s b).smulRight a - (s a).smulRight b := by
    ext x
    simp [W_wedge_apply]
  change LinearMap.trace ℂ P ((W s (wedge a b)).comp T) = _
  rw [w, LinearMap.sub_comp, map_sub]
  change LinearMap.trace ℂ P ((s b ∘ₗ T).smulRight a) -
    LinearMap.trace ℂ P ((s a ∘ₗ T).smulRight b) = _
  rw [LinearMap.trace_smulRight, LinearMap.trace_smulRight, LinearMap.comp_apply,
    LinearMap.comp_apply, formP.eq b (T a)]
  linear_combination -(skew a b)

include vir grades gradeOne hi primaryRange in
/-- The weight-twelve matrix element with the weight-seven mixed primary
equals the contraction of the weight-five and weight-four primary channels. -/
theorem casimirResidualTwelve_pair_of_primary_commutator [FiniteDimensional ℂ P]
    (conformal : ope.conformal = ω) (sameInclusion : ope.iP = iP)
    (basis : Module.Basis ι ℂ P) (hn : s.Nondegenerate)
    (dim : Module.finrank ℂ P = 42987519) (formP : s.IsSymm)
    (pairing : ∀ a b, form (iP a) (iP b) = s a b)
    (t : BilinForm ℂ R) (modePairings : ModePairings ope t)
    (ward : WardContractions B D hn t)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (L n y))
    (weightP : ∀ a, L 0 (iP a) = (3 : ℂ) • iP a)
    (adjP : ∀ (a : P) (j : ℤ) (x y : V),
      form (μ j (iP a) x) y = -form x (μ (4 - j) (iP a) y))
    (adjFive : ∀ {u : V}, u ∈ G.grade 5 → (∀ n > (0 : ℤ), L n u = 0) →
      ∀ (j : ℤ) (x y : V), form (μ j u x) y = -form x (μ (8 - j) u y))
    (adjSeven : ∀ {u : V}, u ∈ G.grade 7 → (∀ n > (0 : ℤ), L n u = 0) →
      ∀ (j : ℤ) (x y : V), form (μ j u x) y = -form x (μ (12 - j) u y))
    (finite : ∀ n, 4 ≤ n → n < 12 → FiniteDimensional ℂ (G.grade n))
    (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)
    (design : GradeThreeConformalTraceDesign G ω 11)
    (gradeR : ∀ r, ope.iR r ∈ G.grade 5)
    (weightR : ∀ r, L 0 (ope.iR r) = (5 : ℂ) • ope.iR r)
    (highestR : ∀ r n, 0 < n → L n (ope.iR r) = 0)
    (c : P) (r v : R) :
    ∃ H : ℤ → V,
      (∀ j, 3 ≤ j → j ≤ 7 → H j ∈ G.grade j ∧
        L 0 (H j) = (j : ℂ) • H j ∧ (∀ n > (0 : ℤ), L n (H j) = 0) ∧
        μ (7 - j) (iP c) (ope.iR r) = ∑ h ∈ Finset.Icc 3 j, mixedChannel F ω h j (H h)) ∧
      form (H 7) (μ 9 (casimirResidualTwelve F ω basis hn iP) (ope.iR v)) =
        (9 / 2 : ℂ) * mixedPrimaryLowPair F ω form iP (ope.iR r) (ope.iR v)
          (exteriorAdjoint hn s B c) - (60667675 / 3512 : ℂ) * form (H 5) (ope.iR v) := by
  let A₃ := ope.primaryAction
  let Z := ope.weightFiveAction
  let T := Z r * Z v - Z v * Z r
  let tr := LinearMap.trace ℂ P
  let Ψ : (⋀[ℂ]^2 P) →ₗ[ℂ] ℂ :=
    (1 / 2 : ℂ) • (tr.comp ((LinearMap.llcomp ℂ P P P).flip T)).comp (W s)
  let low := mixedPrimaryLowPair F ω form iP (ope.iR r) (ope.iR v)
  let A : P →ₗ[ℂ] ℂ :=
    ((form.flip (ope.iR v)).comp ((LinearMap.applyₗ (R := ℂ)) (ope.iR r))).comp
      (mixedFiveAction (F := F) ω iP)
  let ρ : R →ₗ[ℂ] ℂ :=
    ((form.flip (ope.iR v)).comp ((LinearMap.applyₗ (R := ℂ)) (ope.iR r))).comp
      ((μ 4).comp ope.iR)
  have skewZ (u : R) (a b : P) : s (Z u a) b = -s a (Z u b) := by
    change s (ope.weightFiveAction u a) b = -s a (ope.weightFiveAction u b)
    rw [formP.eq a _, modePairings.weightFive, modePairings.weightFive, LocalOPE.wedge_swap a b,
      map_neg, map_neg, neg_neg]
  have skewT (a b : P) : s (T a) b = -s a (T b) := by
    simp only [T, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
    rw [skewZ r (Z v a) b, skewZ v (Z r a) b, skewZ v a (Z r b), skewZ r a (Z v b)]
    ring
  have readΨ (a b : P) :
      Ψ (wedge a b) =
        form (mixedPrimaryComponent F ω (iP a) (ope.iR r) 3)
          (mixedPrimaryComponent F ω (iP b) (ope.iR v) 3) -
        form (mixedPrimaryComponent F ω (iP b) (ope.iR r) 3)
          (mixedPrimaryComponent F ω (iP a) (ope.iR v) 3) := by
    change (1 / 2 : ℂ) * tr (W s (wedge a b) * T) = _
    rw [wedge_trace_skew formP T skewT]
    simp only [mixed_three_eq_neg_action vir grades gradeOne iP hi primaryRange ope
      conformal sameInclusion hn pairing translate virAdj gradeR weightP weightR highestR,
      map_neg, LinearMap.neg_apply, neg_neg, pairing]
    change (1 / 2 : ℂ) * (2 * s (T a) b) = s (Z r a) (Z v b) - s (Z r b) (Z v a)
    simp only [T, LinearMap.sub_apply, Module.End.mul_apply, s.map_sub₂]
    rw [skewZ r (Z v a) b, skewZ v (Z r a) b, formP.eq (Z r b) (Z v a)]
    ring
  have factor : low + (4 / 9 : ℂ) • Ψ - (22 / 75 : ℂ) • A.comp B = ρ.comp D := by
    apply wedge_ext
    intro a b
    have ga := primary_mem_grade_three iP primaryRange
    have pa := primary_highest vir grades gradeOne iP primaryRange
    have main := primary_commutator_five_pair ope formP conformal vir grades gradeOne
      (by simpa only [sameInclusion] using ga) (by simpa only [sameInclusion] using weightP)
      (by simpa only [sameInclusion] using pa)
      (by simpa only [sameInclusion, show (4 : ℤ) - 2 = 2 by decide] using
        fun a x y => adjP a 2 x y)
      translate virAdj a b (gradeR r) (gradeR v) (weightR r) (weightR v) (highestR r) (highestR v)
    simp only [sameInclusion] at main
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.comp_apply, low, mixedPrimaryLowPair_wedge, readΨ]
    change _ - (22 / 75 : ℂ) * form (mixedFiveAction (F := F) ω iP
      (B (wedge a b)) (ope.iR r)) (ope.iR v) =
        form (μ 4 (ope.iR (D (wedge a b))) (ope.iR r)) (ope.iR v)
    rw [mixedFiveAction_apply]
    linear_combination main
  let u := exteriorAdjoint hn s B c
  have Db : D u = 0 := LinearMap.congr_fun ward.mixed c
  have Bb : B u = (104725 / 8 : ℂ) • c := LinearMap.congr_fun ward.bracket c
  have vanish := LinearMap.congr_fun factor u
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, smul_eq_mul, Db, Bb, map_zero, map_smul] at vanish
  have primaryW := LinearMap.congr_fun (mode_factorizations ope hn t modePairings).1 c
  change A₃ c = -W s u at primaryW
  have cycled : tr (A₃ c * T) = tr ((A₃ c * Z r - Z r * A₃ c) * Z v) := by
    have cycle : tr (A₃ c * (Z v * Z r)) = tr ((Z r * A₃ c) * Z v) := by
      change LinearMap.trace ℂ P _ = _
      rw [← mul_assoc, LinearMap.trace_mul_comm ℂ (A₃ c * Z v) (Z r), ← mul_assoc]
    rw [show T = Z r * Z v - Z v * Z r from rfl, mul_sub, sub_mul, map_sub, map_sub,
      cycle, ← mul_assoc]
  have psi : Ψ u = -(1 / 2 : ℂ) * tr ((A₃ c * Z r - Z r * A₃ c) * Z v) := by
    change (1 / 2 : ℂ) * tr (W s u * T) = _
    rw [show W s u = -A₃ c by rw [primaryW, neg_neg], neg_mul, map_neg, cycled]
    ring
  obtain ⟨H, hH, trace⟩ := projected_mixed_commutator_trace_casimir vir grades gradeOne iP hi
    primaryRange basis hn dim pairing translate virAdj weightP adjP adjFive adjSeven finite
    nondegenerate design c (gradeR r) (gradeR v) (weightR r) (weightR v) (highestR r) (highestR v)
  have pMode : A₃ c = projectedZeroModeAt e (primary_mem_grade_three iP primaryRange c) := by
    ext x
    rw [← ope_zeroModeAt vir grades iP hi primaryRange ope conformal sameInclusion]
    change ope.π (μ 2 (ope.iP c) (ope.iP x)) = ope.π (μ 2 (iP c) (ope.iP x))
    rw [sameInclusion]
  have rMode (u : R) : Z u = projectedZeroModeAt e (gradeR u) := by
    ext x
    exact ope_zeroModeAt vir grades iP hi primaryRange ope conformal sameInclusion (gradeR u) x
  have five := (hH 5 (by decide) (by decide)).2.2.2
  rw [show Finset.Icc (3 : ℤ) 5 = {3, 4, 5} by decide +kernel] at five
  norm_num [Finset.sum_insert, mixedChannel, mixedChannelWords, C48VacuumWard.descendant,
    Rat.cast_div] at five
  have act : A c = form (H 5) (ope.iR v) := by
    change form (mixedFiveAction (F := F) ω iP c (ope.iR r)) (ope.iR v) = _
    rw [mixedFiveAction_apply]
    have adj (n : ℤ) (x y : V) : form (L (-n) x) y = form x (L n y) := by
      change form (μ (-n + 1) ω x) y = _
      rw [show -n + 1 = 1 - n by omega, virAdj]
    have kill1 (u : V) : form (μ 0 ω u) (ope.iR v) = 0 := by
      rw [show (0 : ℤ) = 1 - 1 by decide, virAdj 1, highestR v 1 (by decide), map_zero]
    have kill2 (u : V) : form (μ (-1) ω u) (ope.iR v) = 0 := by
      rw [show (-1 : ℤ) = 1 - 2 by decide, virAdj 2, highestR v 2 (by decide), map_zero]
    rw [← mixed_mode_two_pair (iP c) (ope.iR r) adj (highestR v), five]
    simp only [form.map_add₂, form.map_smul₂, kill1, kill2, smul_zero, zero_add]
  rw [pMode, rMode r, rMode v] at psi
  change Ψ u = -(1 / 2 : ℂ) * _ at psi
  rw [trace] at psi
  rw [psi, act] at vanish
  refine ⟨H, hH, ?_⟩
  change _ = (9 / 2 : ℂ) * low u - _
  linear_combination (-9 / 2 : ℂ) * vanish

#print axioms casimirResidualTwelve_pair_of_primary_commutator

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms ``casimirResidualTwelve_pair_of_primary_commutator
  unless axioms.all allowed.contains do
    throwError "Unexpected axiom closure for the weight-twelve pairing: {axioms}"

end MixedTrace

section LocalOPEConstruction

open C48MixedPrimaryOPE (LocalOPE wedge exteriorSquareLift exteriorSquareLift_wedge)
open C48MixedPrimaryTrace (primary_commutator translation_mode_of_conformal)

local notation "L" => fun (n : ℤ) => μ (n + 1) ω

private theorem inclusion_leftInverse_of_mem_range {N : Type*} [AddCommGroup N] [Module ℂ N]
    (j : N →ₗ[ℂ] V) (hj : Function.Injective j) {v : V} (hv : v ∈ LinearMap.range j) :
    j (j.leftInverse v) = v := by
  obtain ⟨x, hx⟩ := hv
  rw [← hx, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hj)]

variable {Q R : Type*} [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
variable [FiniteDimensional ℂ P]

/-- Build the local inputs of the mixed OPE and rank theorems from the primary
inclusions. The projection is the adjoint of the weight-three inclusion for the
restricted nondegenerate form. -/
def localOPEOfPrimaryProducts
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (iP : P →ₗ[ℂ] V) (hi : Function.Injective iP)
    (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)
    (iQ : Q →ₗ[ℂ] V) (iR : R →ₗ[ℂ] V) (hiQ : Function.Injective iQ) (hiR : Function.Injective iR)
    (rangeQ : ∀ x, x ∈ LinearMap.range iQ ↔
      x ∈ G.grade 4 ∧ (∀ n > (0 : ℤ), L n x = 0))
    (rangeR : ∀ x, x ∈ LinearMap.range iR ↔
      x ∈ G.grade 5 ∧ (∀ n > (0 : ℤ), L n x = 0))
    (hn : s.Nondegenerate) (pairing : ∀ a b, form (iP a) (iP b) = s a b)
    (translate : F.translation = μ 0 ω)
    (gradedWeight : ∀ {h : ℤ} {u : V}, u ∈ G.grade h → L 0 u = (h : ℂ) • u)
    (virAdj : ∀ (n : ℤ) (x y : V), form (μ (1 - n) ω x) y = form x (L n y))
    (topAdj : ∀ a b : P, form (μ 5 (iP a) (iP b)) F.vacuum = -form (iP b) (iP a)) :
    Σ (B : (⋀[ℂ]^2 P) →ₗ[ℂ] P) (D : (⋀[ℂ]^2 P) →ₗ[ℂ] R),
      {ope : LocalOPE (Q := Q) F s B D //
        ope.conformal = ω ∧ ope.iP = iP ∧ ope.iQ = iQ ∧ ope.iR = iR ∧
          (∀ v a, s (ope.π v) a = form v (iP a)) ∧ (∀ a b, ope.C a b = ope.C b a)} := by
  have grade := primary_mem_grade_three iP primaryRange
  have highest := primary_highest vir grades gradeOne iP primaryRange
  have weight (a : P) : L 0 (iP a) = (3 : ℂ) • iP a := gradedWeight (grade a)
  have adj (a b : P) : form (μ 5 (iP a) (iP b)) F.vacuum =
      -form (iP b) (μ (-1) (iP a) F.vacuum) := by
    rw [show μ (-1) (iP a) F.vacuum = iP a from F.creation _, topAdj]
  have split (a b : P) := primaryProduct_decomposition vir grades (grade a) (grade b)
    translate (weight a) (highest a) (highest b) (adj a b) gradeOne gradedWeight
  have swap (a b : P) := primaryProduct_swap vir grades (grade a) (grade b) translate gradeOne
    (weight b) (highest a) (highest b) (adj b a)
  let bV := ((primaryProductThree F ω form).compl₂ iP).comp iP
  let eV := ((primaryProductFour F ω form).compl₂ iP).comp iP
  let dV := ((primaryProductFive F ω form).compl₂ iP).comp iP
  have bRange (a b : P) : bV a b ∈ LinearMap.range iP := by
    obtain ⟨hg, _, hh⟩ := (split a b).1
    rw [primaryRange]
    exact ⟨⟨bV a b, hg⟩, (mem_primary_iff vir grades gradeOne _).mpr hh, rfl⟩
  let b := bV.compr₂ iP.leftInverse
  let evenProduct := eV.compr₂ iQ.leftInverse
  let d := dV.compr₂ iR.leftInverse
  have bIncl (x y : P) : iP (b x y) = bV x y :=
    inclusion_leftInverse_of_mem_range iP hi (bRange x y)
  have eIncl (x y : P) : iQ (evenProduct x y) = eV x y :=
    inclusion_leftInverse_of_mem_range iQ hiQ ((rangeQ _).mpr
      ⟨(split x y).2.1.1, (split x y).2.1.2.2⟩)
  have dIncl (x y : P) : iR (d x y) = dV x y :=
    inclusion_leftInverse_of_mem_range iR hiR ((rangeR _).mpr
      ⟨(split x y).2.2.1.1, (split x y).2.2.1.2.2⟩)
  have bAlt (x : P) : b x x = 0 := by
    apply hi
    rw [bIncl, map_zero]
    have h : bV x x = -bV x x := (swap x x).1
    have hz : (2 : ℂ) • bV x x = 0 := by simpa only [two_smul, ← eq_neg_iff_add_eq_zero] using h
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have dAlt (x : P) : d x x = 0 := by
    apply hiR
    rw [dIncl, map_zero]
    have h : dV x x = -dV x x := (swap x x).2.2
    have hz : (2 : ℂ) • dV x x = 0 := by simpa only [two_smul, ← eq_neg_iff_add_eq_zero] using h
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  let π := primaryPairAdjoint (form := form) hn iP
  have projPair (v : V) (a : P) : s (π v) a = form v (iP a) :=
    primaryPairAdjoint_pair hn iP v a
  have killNegative (n : ℤ) (hn' : 0 < n) (v : V) : π (μ (1 - n) ω v) = 0 := by
    apply hn.1
    intro a
    rw [projPair, virAdj, highest a n hn', map_zero]
  refine ⟨exteriorSquareLift b bAlt, exteriorSquareLift d dAlt, ⟨{
    iP := iP
    iQ := iQ
    iR := iR
    π := π
    conformal := ω
    C := evenProduct
    project_primary := ?_
    project_vacuum := killNegative 3 (by decide) F.vacuum
    ope_two := ?_
    ope_one := ?_
    ope_zero := ?_
    primary_commutator_vacuum := ?_
    translation_mode := translation_mode_of_conformal translate
    conformal_translation := fun a => by rw [translate]
    conformal_weight := weight
    project_translation := fun v => by rw [translate]; exact killNegative 1 (by decide) v
    normal_left_zero := ?_
    normal_right_tail := ?_ }, rfl, rfl, rfl, rfl, projPair, ?_⟩⟩
  · intro a
    apply sub_eq_zero.mp
    apply hn.1
    intro b
    rw [s.map_sub₂, projPair, pairing, sub_self]
  · intro a b
    rw [exteriorSquareLift_wedge, bIncl]
    simpa [bV, LinearMap.compl₂_apply, pairing, C48VacuumWard.vacuumWord]
      using (split a b).2.2.2.1
  · intro a b
    rw [exteriorSquareLift_wedge, bIncl, eIncl]
    simpa [eV, bV, LinearMap.compl₂_apply, pairing, C48VacuumWard.vacuumWord]
      using (split a b).2.2.2.2.1
  · intro a b
    rw [exteriorSquareLift_wedge, dIncl, eIncl, exteriorSquareLift_wedge, bIncl]
    simpa [dV, eV, bV, LinearMap.compl₂_apply, pairing, C48VacuumWard.vacuumWord]
      using (split a b).2.2.2.2.2
  · intro a
    have comm := primary_commutator (translation_mode_of_conformal translate) (by rw [translate])
      (h := 3) (weight a) (highest a) (-3) 2 F.vacuum
    norm_num at comm
    simpa only [neg_smul] using comm
  · intro a x j
    rw [show (-1 - (j : ℤ)) = 1 - ((j : ℤ) + 2) by omega]
    exact killNegative _ (by omega) _
  · intro a x j hj
    have hz : μ j ω (iP x) = 0 := by
      simpa only [show (j : ℤ) - 1 + 1 = j by omega] using
        highest x ((j : ℤ) - 1) (by omega)
    rw [hz, map_zero, map_zero]
  · intro a b
    apply hiQ
    rw [eIncl, eIncl]
    exact (swap a b).2.1

#print axioms localOPEOfPrimaryProducts

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``primaryProduct_decomposition, ``primaryProduct_swap,
      ``localOPEOfPrimaryProducts] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end LocalOPEConstruction

section EvenCrossing

open C48MixedPrimaryOPE (LocalOPE wedge)
open C48VacuumWard (vacuumWord vacuumGram vacuumGram_eq_pairing primaryEigenvalue
  vacuumWord_zero_mode_on_primary)
open StateFieldResidueReconstruction (epsilon)

local notation "L" => fun (n : ℤ) => μ (n + 1) ω
local notation "vac₄" => (-(69 / 2096) : ℂ) • vacuumWord F ω [4] -
  (1 / 131 : ℂ) • vacuumWord F ω [2, 2]
local notation "vac₅" => (-(23 / 1048) : ℂ) • vacuumWord F ω [5] -
  (1 / 131 : ℂ) • vacuumWord F ω [3, 2]

variable {Q R : Type*} [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
variable {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
variable (ope : LocalOPE (Q := Q) F s B D)

private theorem even_vacuum_gram (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w)) :
    form vac₄ vac₄ = (861 / 2096 : ℂ) := by
  have adj (r : ℤ) (x : V) :
      form F.vacuum (μ (1 - r) ω x) = form (L r F.vacuum) x := by
    rw [grades.symmetric.eq F.vacuum, virAdj, grades.symmetric.eq x]
  have read (p q : List ℤ) (valid : ∀ r ∈ q, 1 < r) :
      form (vacuumWord F ω p) (vacuumWord F ω q) = (vacuumGram p q : ℂ) := by
    rw [vacuumWord_adjoint virAdj]
    exact vacuumGram_eq_pairing grades.vacuum_norm adj vir p q valid
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [read [4] [4] (by simp), read [4] [2, 2] (by simp),
    read [2, 2] [4] (by simp), read [2, 2] [2, 2] (by simp)]
  norm_num [vacuumGram, C48VacuumWard.actOnWord, C48VacuumWard.central]

private theorem even_product_pair_primary (conformal : ope.conformal = ω)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (a b : P) {u : V} (highest : ∀ n > (0 : ℤ), L n u = 0) :
    form (μ 1 (ope.iP a) (ope.iP b)) u = form (ope.iQ (ope.C a b)) u := by
  have kills (n : ℤ) (hn : 0 < n) (v : V) : form (μ (1 - n) ω v) u = 0 := by
    rw [virAdj, highest n hn, map_zero]
  rw [ope.ope_one, conformal, translate]
  have k0 (v : V) : form (μ 0 ω v) u = 0 := kills 1 (by decide) v
  have k3 (v : V) : form (μ (-3) ω v) u = 0 := kills 4 (by decide) v
  have k1 (v : V) : form (μ (-1) ω v) u = 0 := kills 2 (by decide) v
  simp only [form.map_add₂, form.map_sub₂, form.map_smul₂, k0, k3, k1,
    smul_zero, sub_self, add_zero]

set_option maxHeartbeats 800000 in
-- The expansion of the invariant form keeps all nine primary and descendant pairings.
private theorem even_product_gram
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (highestP : ∀ a n, 0 < n → L n (ope.iP a) = 0)
    (highestQ : ∀ c n, 0 < n → L n (ope.iQ c) = 0)
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (pairing : ∀ a b, form (ope.iP a) (ope.iP b) = s a b) (a b x y : P) :
    form (μ 1 (ope.iP a) (ope.iP x)) (μ 1 (ope.iP b) (ope.iP y)) =
      form (ope.iQ (ope.C a x)) (ope.iQ (ope.C b y)) +
        (3 / 2 : ℂ) * s (B (wedge a x)) (B (wedge b y)) +
        (861 / 2096 : ℂ) * s a x * s b y := by
  let p := B (wedge a x)
  let r := B (wedge b y)
  let u := ope.iQ (ope.C a x)
  let v := ope.iQ (ope.C b y)
  have expand (c d : P) : μ 1 (ope.iP c) (ope.iP d) =
      ope.iQ (ope.C c d) + (1 / 2 : ℂ) • μ 0 ω (ope.iP (B (wedge c d))) +
        s c d • vac₄ := by
    rw [ope.ope_one, conformal, translate]
    rfl
  have levelOne (c : P) :
      L 1 (μ 0 ω (ope.iP c)) = (6 : ℂ) • ope.iP c := by
    have h := vir 1 (-1) (ope.iP c)
    rw [highestP c 1 (by decide), map_zero, zero_add] at h
    norm_num [C48VacuumWard.central] at h
    rw [← conformal, ope.conformal_weight, smul_smul] at h
    norm_num at h
    rw [conformal] at h
    exact h
  have move (w z : V) : form (μ 0 ω w) z = form w (L 1 z) := virAdj 1 w z
  have vacuumCross (c : P) : form (ope.iP c) (L 1 vac₄) = 0 := by
    rw [(primaryProduct_vacuum_ward vir).2.2.1, map_smul, map_smul]
    change (3 : ℂ) • ((-(1 / 16) : ℂ) • form (ope.iP c) (μ (-2) ω F.vacuum)) = 0
    rw [grades.symmetric.eq (ope.iP c), show (-2 : ℤ) = 1 - 3 by decide,
      virAdj 3, highestP c 3 (by decide), map_zero, smul_zero, smul_zero]
  have ortho (c : Q) : form vac₄ (ope.iQ c) = 0 := by
    change form ((-(69 / 2096) : ℂ) • μ (-3) ω F.vacuum -
      (1 / 131 : ℂ) • μ (-1) ω (μ (-1) ω F.vacuum)) (ope.iQ c) = 0
    simp only [form.map_sub₂, form.map_smul₂,
      show (-3 : ℤ) = 1 - 4 by decide, show (-1 : ℤ) = 1 - 2 by decide]
    rw [virAdj 4, virAdj 2, highestQ c 4 (by decide), highestQ c 2 (by decide)]
    simp
  rw [expand, expand]
  change form (u + (1 / 2 : ℂ) • μ 0 ω (ope.iP p) + s a x • vac₄)
    (v + (1 / 2 : ℂ) • μ 0 ω (ope.iP r) + s b y • vac₄) = _
  have uvac : form u vac₄ = 0 := (grades.symmetric.eq _ _).trans (ortho _)
  have vacv : form vac₄ v = 0 := ortho _
  have udesc : form u (μ 0 ω (ope.iP r)) = 0 := by
    rw [grades.symmetric.eq u, move, highestQ _ 1 (by decide), map_zero]
  have vacdesc : form vac₄ (μ 0 ω (ope.iP r)) = 0 := by
    rw [grades.symmetric.eq vac₄, move, vacuumCross]
  have descv : form (ope.iP p) (L 1 v) = 0 := by
    rw [highestQ _ 1 (by decide), map_zero]
  have vacuumNorm : form vac₄ vac₄ = (861 / 2096 : ℂ) := even_vacuum_gram vir grades virAdj
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    uvac, vacv, udesc, vacdesc, move, descv, vacuumCross, levelOne, pairing, vacuumNorm]
  dsimp only [u, v, p, r]
  ring

set_option maxHeartbeats 800000 in
-- Expanding the four vacuum words and all iterates needs extra elaboration.
private theorem weight_four_five_iterate_pair
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (highestP : ∀ a n, 0 < n → L n (ope.iP a) = 0)
    (vir : VirasoroRelations F ω) (a b x y : P) :
    let z (n : ℤ) (u : V) := form (μ n u (ope.iP x)) (ope.iP y)
    z 4 (μ 0 (ope.iP a) (ope.iP b)) =
      z 4 (ope.iR (D (wedge a b))) - 2 * z 3 (ope.iQ (ope.C a b)) +
        (52 / 25 : ℂ) * z 2 (ope.iP (B (wedge a b))) +
        (117 / 262 : ℂ) * s a b * form (ope.iP x) (ope.iP y) ∧
    z 3 (μ 1 (ope.iP a) (ope.iP b)) =
      z 3 (ope.iQ (ope.C a b)) - (3 / 2 : ℂ) * z 2 (ope.iP (B (wedge a b))) -
        (861 / 2096 : ℂ) * s a b * form (ope.iP x) (ope.iP y) := by
  let z (n : ℤ) (u : V) := form (μ n u (ope.iP x)) (ope.iP y)
  have weight : L 0 (ope.iP x) = (3 : ℂ) • ope.iP x := conformal ▸ ope.conformal_weight x
  have shift (n : ℤ) (u : V) : z n (F.translation u) = -(n : ℂ) * z (n - 1) u := by
    simp [z, ope.translation_mode, smul_eq_mul]
  have levelTwo (u : V) : z 4 (μ (-1) ω u) = 6 * z 2 u := by
    have h := descendant_zero_mode_pair (F := F) (ω := ω) (u := u)
      (x := ope.iP x) (y := ope.iP y) (form := form) 3 2 (by decide)
      translate virAdj weight (highestP x) (highestP y)
    norm_num [epsilon] at h
    exact h
  have read (rs : List ℤ) (valid : ∀ r ∈ rs, 1 < r) :
      z (rs.sum - 1) (vacuumWord F ω rs) =
        (primaryEigenvalue rs : ℂ) * form (ope.iP x) (ope.iP y) := by
    have h := vacuumWord_zero_mode_on_primary (ω := ω) (x := ope.iP x)
      vir translate (highestP x) weight rs valid
    change form (μ (rs.sum - 1) (vacuumWord F ω rs) (ope.iP x)) (ope.iP y) = _
    rw [h, form.map_smul₂, smul_eq_mul]
  have z_add (n : ℤ) (u w : V) : z n (u + w) = z n u + z n w := by simp [z]
  have z_sub (n : ℤ) (u w : V) : z n (u - w) = z n u - z n w := by simp [z]
  have z_smul (n : ℤ) (c : ℂ) (u : V) : z n (c • u) = c * z n u := by
    simp [z, smul_eq_mul]
  have r4 : z 3 (vacuumWord F ω [4]) = 9 * form (ope.iP x) (ope.iP y) := by
    have h := read [4] (by simp)
    norm_num [primaryEigenvalue] at h
    exact h
  have r22 : z 3 (vacuumWord F ω [2, 2]) = 15 * form (ope.iP x) (ope.iP y) := by
    have h := read [2, 2] (by simp)
    norm_num [primaryEigenvalue] at h
    exact h
  have r5 : z 4 (vacuumWord F ω [5]) = -12 * form (ope.iP x) (ope.iP y) := by
    have h := read [5] (by simp)
    norm_num [primaryEigenvalue] at h
    simpa only [neg_mul] using h
  have r32 : z 4 (vacuumWord F ω [3, 2]) = -24 * form (ope.iP x) (ope.iP y) := by
    have h := read [3, 2] (by simp)
    norm_num [primaryEigenvalue] at h
    simpa only [neg_mul] using h
  change z 4 (μ 0 (ope.iP a) (ope.iP b)) = _ ∧ z 3 (μ 1 (ope.iP a) (ope.iP b)) = _
  rw [ope.ope_zero, ope.ope_one, conformal]
  change z 4 (ope.iR (D (wedge a b)) + (1 / 2 : ℂ) • F.translation (ope.iQ (ope.C a b)) +
          (8 / 75 : ℂ) • μ (-1) ω (ope.iP (B (wedge a b))) +
          (3 / 25 : ℂ) • F.translation (F.translation (ope.iP (B (wedge a b)))) +
          s a b • vac₅) = _ ∧
      z 3 (ope.iQ (ope.C a b) + (1 / 2 : ℂ) • F.translation (ope.iP (B (wedge a b))) +
          s a b • vac₄) = _
  constructor <;> simp only [z_add, z_sub, z_smul, shift, levelTwo, r4, r22, r5, r32,
    show (4 : ℤ) - 1 = 3 by decide, show (3 : ℤ) - 1 = 2 by decide]
  all_goals push_cast; ring

private theorem even_iterate_pair
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (highestP : ∀ a n, 0 < n → L n (ope.iP a) = 0)
    (vir : VirasoroRelations F ω) (a b x y : P) :
    let z (n : ℤ) (u : V) := form (μ n u (ope.iP x)) (ope.iP y)
    z 4 (μ 0 (ope.iP a) (ope.iP b)) + z 3 (μ 1 (ope.iP a) (ope.iP b)) =
      z 4 (ope.iR (D (wedge a b))) - z 3 (ope.iQ (ope.C a b)) +
        (29 / 50 : ℂ) * z 2 (ope.iP (B (wedge a b))) +
        (75 / 2096 : ℂ) * s a b * form (ope.iP x) (ope.iP y) := by
  obtain ⟨zero, one⟩ := weight_four_five_iterate_pair ope conformal translate virAdj
    highestP vir a b x y
  dsimp only at zero one ⊢
  rw [zero, one]
  ring

set_option maxHeartbeats 800000 in
-- Transporting the mode pairing through the invariant form elaborates several linear maps.
/-- The even primary zero mode pairs with the negative even product of its
two external weight-three primaries. -/
theorem even_primary_mode_pair
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (highestQ : ∀ c n, 0 < n → L n (ope.iQ c) = 0)
    (adjP : ∀ (a : P) (j : ℤ) (v w : V),
      form (μ j (ope.iP a) v) w = -form v (μ (4 - j) (ope.iP a) w))
    (grades : LowerGrades G ω form)
    (highestP : ∀ a n, 0 < n → L n (ope.iP a) = 0) (c : Q) (x y : P) :
    form (μ 3 (ope.iQ c) (ope.iP x)) (ope.iP y) =
      -form (ope.iQ c) (ope.iQ (ope.C x y)) := by
  have kills (v : V) : form (F.translation v) (ope.iP y) = 0 := by
    rw [translate, show (0 : ℤ) = 1 - 1 by decide, virAdj 1, highestP y 1 (by decide), map_zero]
  have skew := skew_pair 4 grades.symmetric (a := ope.iQ c) (v := ope.iP x) kills
  norm_num at skew
  calc
    form (μ 3 (ope.iQ c) (ope.iP x)) (ope.iP y) =
        form (ope.iP y) (μ 3 (ope.iQ c) (ope.iP x)) := grades.symmetric.eq _ _
    _ = form (μ 3 (ope.iP x) (ope.iQ c)) (ope.iP y) := skew
    _ = -form (ope.iQ c) (μ 1 (ope.iP x) (ope.iP y)) := adjP x 3 _ _
    _ = -form (μ 1 (ope.iP x) (ope.iP y)) (ope.iQ c) := congrArg Neg.neg (grades.symmetric.eq _ _)
    _ = -form (ope.iQ (ope.C x y)) (ope.iQ c) :=
      congrArg Neg.neg (even_product_pair_primary ope conformal translate virAdj
        x y (u := ope.iQ c) (highestQ c))
    _ = -form (ope.iQ c) (ope.iQ (ope.C x y)) := congrArg Neg.neg (grades.symmetric.eq _ _)

private theorem five_primary_mode_pair
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (highestR : ∀ r n, 0 < n → L n (ope.iR r) = 0)
    (adjP : ∀ (a : P) (j : ℤ) (v w : V),
      form (μ j (ope.iP a) v) w = -form v (μ (4 - j) (ope.iP a) w))
    (symm : form.IsSymm)
    (highestP : ∀ a n, 0 < n → L n (ope.iP a) = 0) (r : R) (x y : P) :
    form (μ 4 (ope.iR r) (ope.iP x)) (ope.iP y) =
      form (ope.iR r) (ope.iR (D (wedge x y))) := by
  have kills (v : V) : form (F.translation v) (ope.iP y) = 0 := by
    rw [translate, show (0 : ℤ) = 1 - 1 by decide, virAdj 1, highestP y 1 (by decide), map_zero]
  have product :
      form (μ 0 (ope.iP x) (ope.iP y)) (ope.iR r) = form (ope.iR (D (wedge x y))) (ope.iR r) := by
    have erase (n : ℤ) (hn : 0 < n) (v : V) : form (μ (1 - n) ω v) (ope.iR r) = 0 := by
      rw [virAdj, highestR r n hn, map_zero]
    have e0 (v : V) : form (μ 0 ω v) (ope.iR r) = 0 := erase 1 (by decide) v
    have e1 (v : V) : form (μ (-1) ω v) (ope.iR r) = 0 := erase 2 (by decide) v
    have e2 (v : V) : form (μ (-2) ω v) (ope.iR r) = 0 := erase 3 (by decide) v
    have e4 (v : V) : form (μ (-4) ω v) (ope.iR r) = 0 := erase 5 (by decide) v
    rw [ope.ope_zero, conformal, translate]
    simp only [form.map_add₂, form.map_sub₂, form.map_smul₂, e0, e1, e2, e4,
      smul_zero, sub_self, add_zero]
  have skew := skew_pair 5 symm (a := ope.iR r) (v := ope.iP x) kills
  norm_num at skew
  rw [symm.eq _ (ope.iP y), skew, adjP x 4, show (4 : ℤ) - 4 = 0 by decide, neg_neg,
    symm.eq (ope.iR r), product, symm.eq _ (ope.iR r)]

set_option maxHeartbeats 800000 in
-- The six commutator terms are paired through the same invariant form.
/-- The invariant pairing of two raw products of weight-three primaries at
weight `k + 1` is determined by the singular OPE. The direct contraction
survives only at weight six. -/
theorem primary_product_raw_pairing
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (gradeP : ∀ a, ope.iP a ∈ G.grade 3)
    (highestP : ∀ a n, 0 < n → L n (ope.iP a) = 0)
    (highestQ : ∀ q n, 0 < n → L n (ope.iQ q) = 0)
    (highestR : ∀ r n, 0 < n → L n (ope.iR r) = 0)
    (pairing : ∀ a b, form (ope.iP a) (ope.iP b) = s a b)
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (adjP : ∀ (a : P) (j : ℤ) (v w : V),
      form (μ j (ope.iP a) v) w = -form v (μ (4 - j) (ope.iP a) w))
    (k : ℕ) (hk : 5 ≤ k) (a b c d : P) :
    form (μ (4 - k) (ope.iP a) (ope.iP b)) (μ (4 - k) (ope.iP c) (ope.iP d)) =
      (if k = 5 then s a d * s b c else 0) +
        ((k.choose 2 : ℂ) - 3 * (k : ℂ) / 2 + 52 / 25) *
          s (B (wedge a c)) (B (wedge b d)) +
        ((k : ℂ) - 2) * form (ope.iQ (ope.C a c)) (ope.iQ (ope.C b d)) +
        form (ope.iR (D (wedge a c))) (ope.iR (D (wedge b d))) +
        ((k.choose 5 : ℂ) + (3 / 8 : ℂ) * ((k.choose 3 : ℂ) - (k.choose 2 : ℂ)) +
          861 * (k : ℂ) / 2096 - 117 / 262) * s a c * s b d := by
  have formP : s.IsSymm :=
    ⟨fun x y => (pairing x y).symm.trans ((grades.symmetric.eq _ _).trans (pairing y x))⟩
  have weight (x : P) : L 0 (ope.iP x) = (3 : ℂ) • ope.iP x :=
    conformal ▸ ope.conformal_weight x
  have topAdj (x y : P) :
      form (μ 5 (ope.iP x) (ope.iP y)) F.vacuum =
        -form (ope.iP y) (μ (-1) (ope.iP x) F.vacuum) := adjP x 5 _ _
  have top (x y : P) : μ 5 (ope.iP x) (ope.iP y) = (-s x y) • F.vacuum := by
    rw [gradeThree_mode_five grades (gradeP x) (gradeP y) (topAdj x y), pairing]
  have direct :
      -form (μ (4 - k) (ope.iP c) (μ k (ope.iP a) (ope.iP d))) (ope.iP b) =
        if k = 5 then s a d * s b c else 0 := by
    by_cases h : k = 5
    · subst k
      change -form (μ (-1) (ope.iP c) (μ 5 (ope.iP a) (ope.iP d))) (ope.iP b) = s a d * s b c
      rw [top, map_smul, creation_mode, form.map_smul₂, smul_eq_mul,
        pairing, formP.eq c b]
      ring
    · rw [ite_eq_right h, gradeThree_mode_zero (gradeP a) (gradeP d) (by omega : (5 : ℤ) < k),
        map_zero, form.map_zero₂, neg_zero]
  have bracket (p x y : P) :
      form (μ 2 (ope.iP p) (ope.iP x)) (ope.iP y) = s (B (wedge p x)) y := by
    have erase : form (μ (-2) ω F.vacuum) (ope.iP y) = 0 := by
      rw [show (-2 : ℤ) = 1 - 3 by decide, virAdj 3, highestP y 3 (by decide), map_zero]
    rw [ope.ope_two, conformal, form.map_sub₂, form.map_smul₂, erase, smul_zero, sub_zero, pairing]
  have bracketGram (p : P) :
      form (μ 2 (ope.iP p) (ope.iP d)) (ope.iP b) = -s p (B (wedge b d)) := by
    have h := adjP d 2 (ope.iP p) (ope.iP b)
    change form (μ 2 (ope.iP d) (ope.iP p)) (ope.iP b) =
      -form (ope.iP p) (μ 2 (ope.iP d) (ope.iP b)) at h
    rw [grades.symmetric.eq (ope.iP p)] at h
    simp only [bracket, LocalOPE.wedge_swap p d, LocalOPE.wedge_swap b d,
      map_neg, LinearMap.neg_apply, neg_neg] at h
    rw [bracket]
    simpa only [neg_neg, formP.eq (B (wedge b d)) p] using congrArg Neg.neg h
  have fourGram (q : Q) :
      form (μ 3 (ope.iQ q) (ope.iP d)) (ope.iP b) = -form (ope.iQ q) (ope.iQ (ope.C b d)) := by
    have kills (v : V) : form (F.translation v) (ope.iQ q) = 0 := by
      rw [translate, show (0 : ℤ) = 1 - 1 by decide, virAdj 1, highestQ q 1 (by decide), map_zero]
    have swap := skew_pair 2 grades.symmetric (a := ope.iP d) (v := ope.iP b) kills
    norm_num at swap
    rw [grades.symmetric.eq (ope.iQ q),
      even_product_pair_primary ope conformal translate virAdj d b (highestQ q),
      even_product_pair_primary ope conformal translate virAdj b d (highestQ q)] at swap
    rw [even_primary_mode_pair ope conformal translate virAdj highestQ adjP grades highestP,
      grades.symmetric.eq (ope.iQ q) (ope.iQ (ope.C d b)), swap,
      grades.symmetric.eq (ope.iQ (ope.C b d)) (ope.iQ q)]
  have fiveGram (r : R) :
      form (μ 4 (ope.iR r) (ope.iP d)) (ope.iP b) = -form (ope.iR r) (ope.iR (D (wedge b d))) := by
    rw [five_primary_mode_pair ope conformal translate virAdj highestR adjP grades.symmetric
      highestP, LocalOPE.wedge_swap b d, map_neg, map_neg, map_neg]
  let z (j : ℤ) (u : V) := form (μ j u (ope.iP d)) (ope.iP b)
  have readTwo : z 2 (μ 2 (ope.iP a) (ope.iP c)) =
      -s (B (wedge a c)) (B (wedge b d)) + (3 / 8 : ℂ) * s a c * s b d := by
    have vac := vacuumWord_zero_mode_on_primary (ω := ω) vir translate (highestP d) (weight d)
      [3] (by simp)
    norm_num [primaryEigenvalue] at vac
    rw [← neg_smul] at vac
    change μ 2 (μ (-2) ω F.vacuum) (ope.iP d) = (-6 : ℂ) • ope.iP d at vac
    dsimp only [z]
    rw [ope.ope_two, conformal]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, bracketGram, vac, pairing, formP.eq d b]
    ring
  have readThree : z 1 (μ 3 (ope.iP a) (ope.iP c)) = -(3 / 8 : ℂ) * s a c * s b d := by
    have h := gradeThree_mode_three vir grades (gradeP a) (gradeP c) translate (weight a)
      (highestP a) (highestP c) (topAdj a c)
    change μ 3 (ope.iP a) (ope.iP c) = form (ope.iP a) (ope.iP c) •
      ((-(1 / 8) : ℂ) • μ (-1) ω F.vacuum) at h
    dsimp only [z]
    rw [h, pairing, creation_mode]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, show
      μ 1 ω (ope.iP d) = (3 : ℂ) • ope.iP d from weight d, pairing, formP.eq d b]
    ring
  have readFour : z 0 (μ 4 (ope.iP a) (ope.iP c)) = 0 := by
    simp [z, gradeThree_mode_four gradeOne (gradeP a) (gradeP c)]
  have readFive : z (-1) (μ 5 (ope.iP a) (ope.iP c)) = -s a c * s b d := by
    have vac := vacuumWord_zero_mode_on_primary (ω := ω) vir translate (highestP d) (weight d)
      [] (by simp)
    norm_num [primaryEigenvalue] at vac
    change μ (-1) F.vacuum (ope.iP d) = ope.iP d at vac
    dsimp only [z]
    rw [top, map_smul, LinearMap.smul_apply, vac, form.map_smul₂, smul_eq_mul, pairing,
      formP.eq d b]
  have comm := nonnegative_mode_commutator (F := F) (ope.iP a) (ope.iP c) (ope.iP d)
    k (4 - k)
  rw [show (k : ℤ) + (4 - k) = 4 by omega,
    ← Finset.sum_subset (Finset.range_mono (by omega : 6 ≤ k + 1))] at comm
  swap
  · intro j _ hj
    have hj' : 6 ≤ j := by simpa using hj
    rw [gradeThree_mode_zero (gradeP a) (gradeP c) (by omega : (5 : ℤ) < j),
      map_zero, LinearMap.zero_apply, smul_zero]
  have commPair := congrArg (fun v => form v (ope.iP b)) comm
  norm_num [Finset.sum_range_succ, Nat.choose_one_right, form.map_sub₂, form.map_add₂,
    form.map_smul₂, smul_eq_mul] at commPair
  change _ - _ = z 4 (μ 0 (ope.iP a) (ope.iP c)) +
    (k : ℂ) * z 3 (μ 1 (ope.iP a) (ope.iP c)) +
    (k.choose 2 : ℂ) * z 2 (μ 2 (ope.iP a) (ope.iP c)) +
    (k.choose 3 : ℂ) * z 1 (μ 3 (ope.iP a) (ope.iP c)) +
    (k.choose 4 : ℂ) * z 0 (μ 4 (ope.iP a) (ope.iP c)) +
    (k.choose 5 : ℂ) * z (-1) (μ 5 (ope.iP a) (ope.iP c)) at commPair
  obtain ⟨zero, one⟩ := weight_four_five_iterate_pair ope conformal translate virAdj
    highestP vir a c d b
  change z 4 _ = _ at zero
  change z 3 _ = _ at one
  rw [zero, one, readTwo, readThree, readFour, readFive, mul_zero, add_zero] at commPair
  dsimp only [z] at commPair
  rw [fiveGram, fourGram, bracketGram, pairing, formP.eq d b] at commPair
  rw [adjP, show (4 : ℤ) - (4 - k) = k by omega, grades.symmetric.eq (ope.iP b), ← direct]
  linear_combination -commPair

#print axioms primary_product_raw_pairing

run_cmd do
  let name := ``primary_product_raw_pairing
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "Unexpected axiom closure for {name}: {axioms}"

set_option maxHeartbeats 800000 in
-- The two evaluations of the commutator include all primary channels.
/-- Pairing the actual ordinary commutator `[a₁,b₃]` on the weight-three
primaries gives the crossing of the weight-four primary Gram form. -/
theorem even_gram_crossing
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (primaryRange : LinearMap.range ope.iP = (primary G ω form).map (G.grade 3).subtype)
    (pairing : ∀ a b, form (ope.iP a) (ope.iP b) = s a b)
    (projection : ∀ v a, s (ope.π v) a = form v (ope.iP a))
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (highestQ : ∀ c n, 0 < n → L n (ope.iQ c) = 0)
    (adjP : ∀ (a : P) (j : ℤ) (v w : V),
      form (μ j (ope.iP a) v) w = -form v (μ (4 - j) (ope.iP a) w))
    (a b x y : P) :
    form (ope.iQ (ope.C a x)) (ope.iQ (ope.C b y)) -
        form (ope.iQ (ope.C a b)) (ope.iQ (ope.C x y)) =
      s (ope.jacobiDefect (wedge a b) x) y +
        (3 / 2 : ℂ) * (s (B (wedge a b)) (B (wedge x y)) - s (B (wedge a x)) (B (wedge b y))) +
        (75 / 2096 : ℂ) * (s a b * s x y - s a x * s b y) := by
  have highest := primary_highest vir grades gradeOne ope.iP primaryRange
  have weight (p : P) : L 0 (ope.iP p) = (3 : ℂ) • ope.iP p := conformal ▸ ope.conformal_weight p
  have formP : s.IsSymm :=
    ⟨fun p q => (pairing p q).symm.trans ((grades.symmetric.eq _ _).trans (pairing q p))⟩
  have bracket (p q r : P) : form (μ 2 (ope.iP p) (ope.iP q)) (ope.iP r) =
      s (B (wedge p q)) r := by
    rw [← projection]
    exact congrArg (fun v => s v r) (ope.primaryAction_apply p q)
  have bracketGram (p : P) : s (B (wedge p x)) y = s p (B (wedge x y)) := by
    have swap := adjP x 2 (ope.iP p) (ope.iP y)
    rw [show (4 : ℤ) - 2 = 2 by decide, bracket x p y, grades.symmetric.eq (ope.iP p),
      bracket x y p, LocalOPE.wedge_swap p x, map_neg, s.map_neg₂,
      formP.eq (B (wedge x y)) p] at swap
    exact neg_injective swap
  have fiveAction : form (μ 4 (ope.iR (D (wedge a b))) (ope.iP x)) (ope.iP y) =
      s (ope.jacobiDefect (wedge a b) x) y +
        (23 / 25 : ℂ) * s (B (wedge a b)) (B (wedge x y)) -
        (3 / 8 : ℂ) * (s b x * s a y - s a x * s b y) := by
    have factor := congrArg (fun T : (⋀[ℂ]^2 P) →ₗ[ℂ] Module.End ℂ P =>
      s (T (wedge a b) x) y) (ope.mixed_primary_factorization formP)
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, C48MixedPrimaryOPE.W_wedge_apply, ope.primaryAction_apply,
      s.map_sub₂, map_add, map_smul, map_neg, smul_eq_mul,
      bracketGram] at factor
    have read : form (μ 4 (ope.iR (D (wedge a b))) (ope.iP x)) (ope.iP y) =
        s (ope.weightFiveAction (D (wedge a b)) x) y := (projection _ _).symm
    rw [read]
    linear_combination factor
  have ordinary := nonnegative_mode_commutator (F := F) (ope.iP a) (ope.iP b) (ope.iP x) 1 3
  norm_num [Finset.sum_range_succ, Nat.choose] at ordinary
  have h := congrArg (fun v => form v (ope.iP y)) ordinary
  simp only [form.map_sub₂, form.map_add₂] at h
  rw [primary_conformal_product vir grades gradeOne ope.iP primaryRange translate weight pairing
      virAdj adjP b x, map_smul, primary_mode_on_conformal vir grades gradeOne ope.iP
      primaryRange translate weight a, smul_smul, form.map_smul₂, smul_eq_mul, pairing,
    adjP b 3, show (4 : ℤ) - 3 = 1 by decide] at h
  have gram := even_product_gram (form := form) ope conformal translate virAdj
    highest highestQ vir grades pairing a b x y
  rw [gram, formP.eq x b] at h
  have iter := even_iterate_pair ope conformal translate virAdj highest vir a b x y
  dsimp only at iter
  have even := even_primary_mode_pair (form := form) ope conformal translate virAdj
    highestQ adjP grades highest (ope.C a b) x y
  rw [fiveAction, even, bracket, bracketGram, pairing x y] at iter
  linear_combination h + iter

/-- The quartic remaining after subtracting the crossed bracket Gram and
restoring the metric term dictated by the even crossing. -/
def evenGramResidual (form : BilinForm ℂ V) (ope : LocalOPE (Q := Q) F s B D)
    (a b x y : P) : ℂ :=
  form (ope.iQ (ope.C a b)) (ope.iQ (ope.C x y)) -
    (s (B (wedge a x)) (B (wedge b y)) + s (B (wedge a y)) (B (wedge b x))) / 2 +
    (75 / 2096 : ℂ) * s a b * s x y

omit [AddCommGroup P] [Module ℂ P] in
private theorem quartic_symmetry_of_adjacent (f : P → P → P → P → ℂ)
    (first : ∀ a b x y, f b a x y = f a b x y)
    (middle : ∀ a b x y, f a x b y = f a b x y)
    (last : ∀ a b x y, f a b y x = f a b x y)
    (v : Fin 4 → P) (σ : Equiv.Perm (Fin 4)) :
    f (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) = f (v 0) (v 1) (v 2) (v 3) := by
  let evaluate (w : Fin 4 → P) := f (w 0) (w 1) (w 2) (w 3)
  have adjacent (i : Fin 3) (w : Fin 4 → P) :
      evaluate (w ∘ Equiv.swap i.castSucc i.succ) = evaluate w := by
    fin_cases i
    · exact first (w 0) (w 1) (w 2) (w 3)
    · exact middle (w 0) (w 1) (w 2) (w 3)
    · exact last (w 0) (w 1) (w 2) (w 3)
  have mem : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  change evaluate (v ∘ σ) = evaluate v
  refine Submonoid.closure_induction
    (s := Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ)
    (motive := fun ρ _ => ∀ w, evaluate (w ∘ ρ) = evaluate w) ?_ ?_ ?_ mem v
  · rintro ρ ⟨i, rfl⟩
    exact adjacent i
  · intro w
    rfl
  · intro ρ τ _ _ hρ hτ w
    simpa only [Equiv.Perm.coe_mul, Function.comp_assoc] using (hτ (w ∘ ρ)).trans (hρ w)

/-- The residual of the actual weight-four primary Gram is invariant under
every permutation of its four entries. -/
theorem evenGramResidual_symmetric
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (primaryRange : LinearMap.range ope.iP = (primary G ω form).map (G.grade 3).subtype)
    (pairing : ∀ a b, form (ope.iP a) (ope.iP b) = s a b)
    (projection : ∀ v a, s (ope.π v) a = form v (ope.iP a))
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (highestQ : ∀ c n, 0 < n → L n (ope.iQ c) = 0)
    (adjP : ∀ (a : P) (j : ℤ) (v w : V),
      form (μ j (ope.iP a) v) w = -form v (μ (4 - j) (ope.iP a) w))
    (evenSymm : ∀ a b, ope.C a b = ope.C b a)
    (v : Fin 4 → P) (σ : Equiv.Perm (Fin 4)) :
    evenGramResidual form ope (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) =
      evenGramResidual form ope (v 0) (v 1) (v 2) (v 3) := by
  have formP : s.IsSymm :=
    ⟨fun p q => (pairing p q).symm.trans ((grades.symmetric.eq _ _).trans (pairing q p))⟩
  have skew (a x y : P) : s (ope.primaryAction a x) y = -s x (ope.primaryAction a y) := by
    change s (ope.π (μ 2 (ope.iP a) (ope.iP x))) y =
      -s x (ope.π (μ 2 (ope.iP a) (ope.iP y)))
    rw [formP.eq x, projection, projection, adjP a 2, grades.symmetric.eq (ope.iP x)]
    rfl
  have cyclic (p x y : P) : s (ope.primaryAction p x) y = s p (B (wedge x y)) := by
    have h := skew x p y
    simp only [LocalOPE.primaryAction_apply, LocalOPE.wedge_swap p x, map_neg] at h
    rw [ope.primaryAction_apply]
    exact neg_injective h
  have J (a b x y : P) : s (ope.jacobiDefect (wedge a b) x) y =
      s (B (wedge a x)) (B (wedge b y)) -
      s (B (wedge a y)) (B (wedge b x)) - s (B (wedge a b)) (B (wedge x y)) := by
    simp only [LocalOPE.jacobiDefect, LinearMap.sub_apply, LinearMap.comp_apply,
      C48MixedPrimaryOPE.commutator_wedge, Module.End.mul_apply, s.map_sub₂]
    rw [skew a (ope.primaryAction b x) y, skew b (ope.primaryAction a x) y,
      cyclic (B (wedge a b)) x y]
    simp only [LocalOPE.primaryAction_apply, formP.eq (B (wedge b x))]
    ring
  have first (a b x y : P) :
      evenGramResidual form ope b a x y = evenGramResidual form ope a b x y := by
    unfold evenGramResidual
    rw [evenSymm b a, formP.eq b a, formP.eq (B (wedge b x)), formP.eq (B (wedge b y))]
    ring
  have middle (a b x y : P) :
      evenGramResidual form ope a x b y = evenGramResidual form ope a b x y := by
    have cross := even_gram_crossing ope vir grades gradeOne primaryRange pairing projection
      conformal translate virAdj highestQ adjP a b x y
    rw [J] at cross
    unfold evenGramResidual
    simp only [LocalOPE.wedge_swap b x, map_neg]
    linear_combination cross
  have last (a b x y : P) :
      evenGramResidual form ope a b y x = evenGramResidual form ope a b x y := by
    unfold evenGramResidual
    rw [evenSymm y x, formP.eq y x]
    ring
  exact quartic_symmetry_of_adjacent (evenGramResidual form ope) first middle last v σ

/-- The contraction of the residual over a primary basis and its dual, using
the weight-four vacuum Casimir condition and the normalized primary mode trace. -/
theorem evenGramResidual_pair_trace
    (b : Module.Basis ι ℂ P) (hn : s.Nondegenerate) (symm : s.IsSymm)
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (n : ℤ) (v w : V), form (μ (1 - n) ω v) w = form v (L n w))
    (highestQ : ∀ c n, 0 < n → L n (ope.iQ c) = 0)
    (projection : ∀ v a, s (ope.π v) a = form v (ope.iP a))
    (formSymm : form.IsSymm)
    (adjP : ∀ (a : P) (v w : V),
      form (μ 2 (ope.iP a) v) w = -form v (μ 2 (ope.iP a) w))
    (vacuumCasimir : casimir F 4 ope.iP b hn ∈
      C48VacuumWard.descendantLevel F ω F.vacuum 4)
    (tracePair : ∀ x y : P,
      LinearMap.trace ℂ P ((ope.primaryAction x).comp (ope.primaryAction y)) =
        (-104725 / 4 : ℂ) * s y x)
    (x y : P) :
    (∑ i, evenGramResidual form ope (b i) (s.dualBasis hn b i) x y) =
      ((75 / 2096 : ℂ) * Fintype.card ι - 104725 / 4) * s x y := by
  let d := s.dualBasis hn b
  let u := ope.iQ (ope.C x y)
  have vacPair : form (casimir F 4 ope.iP b hn) u = 0 := by
    have orth : C48VacuumWard.descendantLevel F ω F.vacuum 4 ≤
        LinearMap.ker (form.flip u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨rs, hrs, hsum, rfl⟩
      cases rs with
      | nil => simp at hsum
      | cons r rs =>
        change form (μ (1 - r) ω (C48VacuumWard.descendant F ω F.vacuum rs)) u = 0
        rw [virAdj, highestQ _ r (hrs r (by simp)), map_zero]
    exact orth vacuumCasimir
  have evenSum : (∑ i, form (ope.iQ (ope.C (b i) (d i))) (ope.iQ (ope.C x y))) = 0 := by
    rw [casimir, BilinForm.sum_left] at vacPair
    change (∑ i, form (μ 1 (ope.iP (b i)) (ope.iP (d i))) u) = 0 at vacPair
    have read (i : ι) : form (μ 1 (ope.iP (b i)) (ope.iP (d i))) u =
        form (ope.iQ (ope.C (b i) (d i))) u :=
      even_product_pair_primary ope conformal translate virAdj (b i) (d i)
        (u := u) (highestQ (ope.C x y))
    simpa only [read] using vacPair
  let A := ope.primaryAction
  have skew (a p q : P) : s (A a p) q = -s p (A a q) := by
    change s (ope.π (μ 2 (ope.iP a) (ope.iP p))) q =
      -s p (ope.π (μ 2 (ope.iP a) (ope.iP q)))
    rw [symm.eq p, projection, projection, adjP, formSymm.eq (ope.iP p)]
  have alternate (a p : P) : B (wedge p a) = -A a p := by
    change B (wedge p a) = -ope.primaryAction a p
    rw [LocalOPE.wedge_swap a p, map_neg, LocalOPE.primaryAction_apply]
  have coordinate (p : P) (i : ι) : s p (d i) = b.repr p i := by
    change s p (s.dualBasis hn b i) = b.repr p i
    rw [← BilinForm.dualBasis_repr_apply hn, BilinForm.dualBasis_dualBasis hn symm]
  have bracketSum (p q : P) :
      (∑ i, s (B (wedge (b i) p)) (B (wedge (d i) q))) =
        (104725 / 4 : ℂ) * s p q := by
    have h := tracePair q p
    change LinearMap.trace ℂ P ((A q).comp (A p)) = _ at h
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace] at h
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply] at h
    have diagonal (i : ι) : b.repr (A q (A p (b i))) i =
        -s (A p (b i)) (A q (d i)) :=
      (coordinate _ i).symm.trans (skew q _ _)
    simp only [diagonal, Finset.sum_neg_distrib] at h
    simp only [alternate, map_neg, LinearMap.neg_apply, neg_neg]
    linear_combination -h
  have metricSum : (∑ i, s (b i) (d i)) = (Fintype.card ι : ℂ) := by
    simp [d, BilinForm.apply_dualBasis_right hn symm]
  change (∑ i, evenGramResidual form ope (b i) (d i) x y) = _
  unfold evenGramResidual
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul,
    ← Finset.mul_sum, bracketSum, metricSum, symm.eq y x]
  rw [evenSum]
  ring

#print axioms even_gram_crossing
#print axioms evenGramResidual_symmetric
#print axioms evenGramResidual_pair_trace

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``even_gram_crossing, ``evenGramResidual_symmetric, ``evenGramResidual_pair_trace] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Unexpected axiom closure for {name}: {axioms}"

section OddProductSeven

open C48VacuumWard (descendant descendantLevel descendant_pair_eq_primaryGram
  descendant_pair_zero_of_ne_head_weights primaryGram primaryWordAction primaryWordAction_sound)
open C48MixedPrimaryOPE (wedge exteriorSquareLift exteriorSquareLift_wedge)
open C48MixedPrimaryTrace (primary_commutator translation_mode_of_conformal)

private def alternatingProduct (F : StateFieldVertexAlgebra V) (i : P →ₗ[ℂ] V) (j : ℤ) :
    P →ₗ[ℂ] P →ₗ[ℂ] V :=
  let f := ((modesOfStateField F.stateField j).compl₂ i).comp i
  (1 / 2 : ℂ) • (f - f.flip)

private theorem alternatingProduct_apply (i : P →ₗ[ℂ] V) (j : ℤ) (a b : P) :
    alternatingProduct F i j a b = (1 / 2 : ℂ) • (μ j (i a) (i b) - μ j (i b) (i a)) := rfl

private def oddSevenWords (h : ℤ) : List (ℚ × List ℤ) :=
  if h = 3 then
    [(6001/209450, [4]), (33481/1256700, [3, 1]), (1769/314175, [2, 2]),
      (8063/628350, [2, 1, 1]), (29953/15080400, [1, 1, 1, 1])]
  else [(43/439, [2]), (54/439, [1, 1])]

private def oddSevenChannel (h : ℤ) : V →ₗ[ℂ] V :=
  ((oddSevenWords h).map fun (c, w) => (c : ℂ) • descendantMap F ω w).sum

private theorem oddSevenChannel_apply (h : ℤ) (u : V) :
    oddSevenChannel (F := F) (ω := ω) h u =
      ((oddSevenWords h).map fun (c, w) => (c : ℂ) • descendant F ω u w).sum := by
  unfold oddSevenChannel
  change LinearMap.applyₗ (R := ℂ) u _ = _
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨c, w⟩ -
  exact congrArg ((c : ℂ) • ·) (descendantMap_apply w u)

private def oddSevenResidual : P →ₗ[ℂ] P →ₗ[ℂ] V :=
  alternatingProduct F ope.iP (-2) -
    (alternatingProduct F ope.iP 2).compr₂ (oddSevenChannel (F := F) (ω := ω) 3) -
    (alternatingProduct F ope.iP 0 -
      (alternatingProduct F ope.iP 2).compr₂
        ((8 / 75 : ℂ) • μ (-1) ω + (3 / 25 : ℂ) • (μ 0 ω).comp (μ 0 ω))).compr₂
      (oddSevenChannel (F := F) (ω := ω) 5)

/-- The alternating weight-seven product with its weight-three and weight-five
Virasoro descendants removed, in the determinant exterior-square convention. -/
def primaryProductSeven (ope : LocalOPE (Q := Q) F s B D) (ω : V) :
    (⋀[ℂ]^2 P) →ₗ[ℂ] V :=
  exteriorSquareLift (oddSevenResidual (ω := ω) ope) (by
    intro a
    simp [oddSevenResidual, alternatingProduct_apply, LinearMap.sub_apply,
      LinearMap.compr₂_apply, sub_self])

private theorem oddSevenChannel_level {h : ℤ} (hh : h = 3 ∨ h = 5) (u : V) :
    oddSevenChannel (F := F) (ω := ω) h u ∈ descendantLevel F ω u (7 - h) := by
  rw [oddSevenChannel_apply]
  apply list_sum_mem
  intro y hy
  obtain ⟨⟨c, w⟩, hw, rfl⟩ := List.mem_map.mp hy
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨w, ?_, ?_, rfl⟩
  · rcases hh with rfl | rfl <;>
      simp [oddSevenWords] at hw <;> aesop
  · rcases hh with rfl | rfl <;>
      simp [oddSevenWords] at hw <;> aesop

private theorem oddSevenChannel_ward {h : ℤ} {u : V}
    (vir : VirasoroRelations F ω) (hw : L 0 u = (h : ℂ) • u)
    (hp : ∀ n > (0 : ℤ), L n u = 0) (hh : h = 3 ∨ h = 5)
    (n : ℤ) (hn : n = 1 ∨ n = 2) :
    L n (oddSevenChannel (F := F) (ω := ω) h u) =
      if h = 3 then
        if n = 1 then (8 / 25 : ℂ) • descendant F ω u [3] +
          (8 / 25 : ℂ) • descendant F ω u [2, 1] +
          (11 / 100 : ℂ) • descendant F ω u [1, 1, 1]
        else (64 / 75 : ℂ) • descendant F ω u [2] +
          (24 / 25 : ℂ) • descendant F ω u [1, 1]
      else if n = 1 then (3 : ℂ) • descendant F ω u [1] else (8 : ℂ) • u := by
  rw [oddSevenChannel_apply, map_list_sum, List.map_map]
  have action : (L n) ∘ (fun p : ℚ × List ℤ => (p.1 : ℂ) • descendant F ω u p.2) =
      (fun (c, w) => (c : ℂ) •
        ((primaryWordAction h n w).map fun (d, z) => (d : ℂ) • descendant F ω u z).sum) := by
    funext p
    obtain ⟨c, w⟩ := p
    change L n ((c : ℂ) • descendant F ω u w) = _
    rw [map_smul, primaryWordAction_sound vir hw hp]
  rw [action]
  rcases hh with rfl | rfl <;> rcases hn with rfl | rfl <;>
    norm_num [oddSevenWords, primaryWordAction, central, smul_add, smul_smul,
      Rat.cast_div, descendant_one_two vir, descendant.eq_1, Function.comp_def] <;> module

private theorem oddSevenChannel_pair {h j : ℤ} {u v : V}
    (vir : VirasoroRelations F ω)
    (adj : ∀ n x y, form (μ (1 - n) ω x) y = form x (L n y))
    (hu : ∀ n > (0 : ℤ), L n u = 0) (hv : ∀ n > (0 : ℤ), L n v = 0)
    (wu : L 0 u = (h : ℂ) • u) (wv : L 0 v = (j : ℂ) • v)
    (hh : h = 3 ∨ h = 5) (hj : j = 3 ∨ j = 5) :
    form (oddSevenChannel (F := F) (ω := ω) h u) (oddSevenChannel (F := F) (ω := ω) j v) =
      (if h ≠ j then 0 else if h = 3 then 351903 / 104725 else 1964 / 439) * form u v := by
  have eval (rs ts : List ℤ) (ht : ∀ t ∈ ts, 0 < t) :
      form (descendant F ω u rs) (descendant F ω v ts) =
        if h ≠ j then 0 else (primaryGram j rs ts : ℂ) * form u v := by
    split
    · exact descendant_pair_zero_of_ne_head_weights vir adj hu hv wu wv ‹h ≠ j› rs ts ht
    · exact descendant_pair_eq_primaryGram vir adj hu hv wv rs ts ht
  have e4 (rs : List ℤ) := eval rs [4] (by simp)
  have e31 (rs : List ℤ) := eval rs [3, 1] (by simp)
  have e22 (rs : List ℤ) := eval rs [2, 2] (by simp)
  have e211 (rs : List ℤ) := eval rs [2, 1, 1] (by simp)
  have e1111 (rs : List ℤ) := eval rs [1, 1, 1, 1] (by simp)
  have e2 (rs : List ℤ) := eval rs [2] (by simp)
  have e11 (rs : List ℤ) := eval rs [1, 1] (by simp)
  rw [oddSevenChannel_apply, oddSevenChannel_apply]
  rcases hh with rfl | rfl <;> rcases hj with rfl | rfl <;>
    norm_num [oddSevenWords, Rat.cast_div, form.map_add₂, form.map_smul₂, smul_eq_mul,
      e4, e31, e22, e211, e1111, e2, e11] <;>
    norm_num [show primaryGram 3 [4] [4] = 264 by decide +kernel,
      show primaryGram 3 [4] [3, 1] = 42 by decide +kernel,
      show primaryGram 3 [4] [2, 2] = 216 by decide +kernel,
      show primaryGram 3 [4] [2, 1, 1] = 108 by decide +kernel,
      show primaryGram 3 [4] [1, 1, 1, 1] = 360 by decide +kernel,
      show primaryGram 3 [3, 1] [4] = 42 by decide +kernel,
      show primaryGram 3 [3, 1] [3, 1] = 720 by decide +kernel,
      show primaryGram 3 [3, 1] [2, 2] = 90 by decide +kernel,
      show primaryGram 3 [3, 1] [2, 1, 1] = 420 by decide +kernel,
      show primaryGram 3 [3, 1] [1, 1, 1, 1] = 1872 by decide +kernel,
      show primaryGram 3 [2, 2] [4] = 216 by decide +kernel,
      show primaryGram 3 [2, 2] [3, 1] = 90 by decide +kernel,
      show primaryGram 3 [2, 2] [2, 2] = 2880 by decide +kernel,
      show primaryGram 3 [2, 2] [2, 1, 1] = 1440 by decide +kernel,
      show primaryGram 3 [2, 2] [1, 1, 1, 1] = 2376 by decide +kernel,
      show primaryGram 3 [2, 1, 1] [4] = 108 by decide +kernel,
      show primaryGram 3 [2, 1, 1] [3, 1] = 420 by decide +kernel,
      show primaryGram 3 [2, 1, 1] [2, 2] = 1440 by decide +kernel,
      show primaryGram 3 [2, 1, 1] [2, 1, 1] = 4020 by decide +kernel,
      show primaryGram 3 [2, 1, 1] [1, 1, 1, 1] = 11088 by decide +kernel,
      show primaryGram 3 [1, 1, 1, 1] [4] = 360 by decide +kernel,
      show primaryGram 3 [1, 1, 1, 1] [3, 1] = 1872 by decide +kernel,
      show primaryGram 3 [1, 1, 1, 1] [2, 2] = 2376 by decide +kernel,
      show primaryGram 3 [1, 1, 1, 1] [2, 1, 1] = 11088 by decide +kernel,
      show primaryGram 3 [1, 1, 1, 1] [1, 1, 1, 1] = 72576 by decide +kernel,
      show primaryGram 5 [2] [2] = 44 by decide +kernel,
      show primaryGram 5 [2] [1, 1] = 30 by decide +kernel,
      show primaryGram 5 [1, 1] [2] = 30 by decide +kernel,
      show primaryGram 5 [1, 1] [1, 1] = 220 by decide +kernel] <;> ring

set_option maxHeartbeats 1000000 in
-- The primary test expands both finite positive-mode certificates.
/-- The actual alternating product in weight seven decomposes into its primary
and the level-four and level-two descendants of its odd singular products.
The invariant Gram subtracts the two exact descendant contractions. -/
theorem primary_product_seven_descendant_subtraction
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (gradeP : ∀ a, ope.iP a ∈ G.grade 3)
    (highestP : ∀ a n, 0 < n → L n (ope.iP a) = 0)
    (highestR : ∀ r n, 0 < n → L n (ope.iR r) = 0)
    (pairing : ∀ a b, form (ope.iP a) (ope.iP b) = s a b)
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ n x y, form (μ (1 - n) ω x) y = form x (L n y))
    (adjP : ∀ (a : P) (j : ℤ) (v w : V),
      form (μ j (ope.iP a) v) w = -form v (μ (4 - j) (ope.iP a) w))
    (a b c d : P) :
    let E := primaryProductSeven ope ω
    E (wedge a b) ∈ G.grade 7 ∧ (∀ n > (0 : ℤ), L n (E (wedge a b)) = 0) ∧
    form (E (wedge a b)) (E (wedge c d)) =
      form ((1 / 2 : ℂ) • (μ (-2) (ope.iP a) (ope.iP b) - μ (-2) (ope.iP b) (ope.iP a)))
        ((1 / 2 : ℂ) • (μ (-2) (ope.iP c) (ope.iP d) - μ (-2) (ope.iP d) (ope.iP c))) -
      (351903 / 104725 : ℂ) * s (B (wedge a b)) (B (wedge c d)) -
      (1964 / 439 : ℂ) * form (ope.iR (D (wedge a b))) (ope.iR (D (wedge c d))) := by
  let A := alternatingProduct F ope.iP
  let X (p q : P) := ope.iP (B (wedge p q))
  let Y (p q : P) := ope.iR (D (wedge p q))
  let E := primaryProductSeven ope ω
  have symm : s.IsSymm :=
    ⟨fun p q => (pairing p q).symm.trans ((grades.symmetric.eq _ _).trans (pairing q p))⟩
  have weight (p : P) : L 0 (ope.iP p) = (3 : ℂ) • ope.iP p :=
    conformal ▸ ope.conformal_weight p
  have topAdj (p q : P) : form (μ 5 (ope.iP p) (ope.iP q)) F.vacuum =
      -form (ope.iP q) (μ (-1) (ope.iP p) F.vacuum) := adjP p 5 _ _
  have threeHead (p q : P) : primaryProductThree F ω form (ope.iP p) (ope.iP q) = X p q := by
    rw [primaryProductThree_apply, ope.ope_two, conformal, pairing]
    change _ - s p q • ((-(1 / 16) : ℂ) • μ (-2) ω F.vacuum) = X p q
    dsimp only [X]
    module
  have fourHead (p q : P) :
      primaryProductFour F ω form (ope.iP p) (ope.iP q) = ope.iQ (ope.C p q) := by
    rw [primaryProductFour_apply, threeHead, ope.ope_one, conformal, translate, pairing]
    change _ - s p q • ((-(69 / 2096) : ℂ) • μ (-3) ω F.vacuum -
      (1 / 131 : ℂ) • μ (-1) ω (μ (-1) ω F.vacuum)) = _
    dsimp only [X]
    norm_num <;> module
  have even (p q : P) : ope.iQ (ope.C p q) = ope.iQ (ope.C q p) := by
    have swap := (primaryProduct_swap vir grades (gradeP p) (gradeP q) translate gradeOne
      (weight q) (highestP p) (highestP q) (topAdj q p)).2.1
    simpa only [fourHead] using swap
  have altTwo (p q : P) : A 2 p q = X p q := by
    simp only [A, alternatingProduct_apply, ope.ope_two, symm.eq q p,
      LocalOPE.wedge_swap p q, map_neg, X]
    module
  have altOne (p q : P) : A 1 p q = (1 / 2 : ℂ) • descendant F ω (X p q) [1] := by
    simp only [A, alternatingProduct_apply, ope.ope_one, symm.eq q p, ← even p q,
      LocalOPE.wedge_swap p q, map_neg, X, translate]
    norm_num [descendant] <;> module
  have altZero (p q : P) : A 0 p q = Y p q +
      (8 / 75 : ℂ) • descendant F ω (X p q) [2] +
      (3 / 25 : ℂ) • descendant F ω (X p q) [1, 1] := by
    simp only [A, alternatingProduct_apply, ope.ope_zero, conformal, symm.eq q p, ← even p q,
      LocalOPE.wedge_swap p q, map_neg, X, Y, translate]
    norm_num [descendant] <;> module
  have altNegOne (p q : P) : A (-1) p q =
      (1 / 2 : ℂ) • descendant F ω (Y p q) [1] +
      (4 / 75 : ℂ) • descendant F ω (X p q) [3] +
      (4 / 75 : ℂ) • descendant F ω (X p q) [2, 1] +
      (11 / 600 : ℂ) • descendant F ω (X p q) [1, 1, 1] := by
    have three (p q : P) : μ 3 (ope.iP p) (ope.iP q) =
        s p q • ((-(1 / 8) : ℂ) • vacuumWord F ω [2]) := by
      simpa only [pairing] using gradeThree_mode_three vir grades (gradeP p) (gradeP q)
        translate (weight p) (highestP p) (highestP q) (topAdj p q)
    have five (p q : P) : μ 5 (ope.iP p) (ope.iP q) = (-s p q) • F.vacuum := by
      rw [gradeThree_mode_five grades (gradeP p) (gradeP q) (topAdj p q), pairing]
    have pq := primaryProduct_skew (gradeP p) (gradeP q) (-1) (by decide)
    have qp := primaryProduct_skew (gradeP q) (gradeP p) (-1) (by decide)
    norm_num [Finset.sum_range_succ, pow_succ', Module.End.mul_apply, three, five,
      gradeThree_mode_four gradeOne (gradeP p) (gradeP q),
      gradeThree_mode_four gradeOne (gradeP q) (gradeP p), symm.eq q p, map_zero] at pq qp
    have skew : A (-1) p q =
        (1 / 2 : ℂ) • F.translation (A 0 p q) -
        (1 / 4 : ℂ) • F.translation (F.translation (A 1 p q)) +
        (1 / 12 : ℂ) • F.translation (F.translation (F.translation (A 2 p q))) := by
      simp only [A, alternatingProduct_apply, map_smul, map_sub]
      linear_combination (norm := module) (1 / 4 : ℂ) • pq - (1 / 4 : ℂ) • qp
    rw [skew, altZero, altOne, altTwo, translate]
    have commute := descendant_one_two vir (X p q)
    simp only [descendant] at commute ⊢
    change _ = (1 / 2 : ℂ) • μ 0 ω (Y p q) +
      (4 / 75 : ℂ) • μ (-2) ω (X p q) +
      (4 / 75 : ℂ) • μ (-1) ω (μ 0 ω (X p q)) +
      (11 / 600 : ℂ) • μ 0 ω (μ 0 ω (μ 0 ω (X p q)))
    change μ 0 ω (μ (-1) ω (X p q)) = _ at commute
    norm_num at commute
    norm_num [map_add, map_smul, commute] <;> module
  have grade (j : ℤ) (p q : P) : A j p q ∈ G.grade (5 - j) := by
    change alternatingProduct F ope.iP j p q ∈ _
    rw [alternatingProduct_apply]
    apply Submodule.smul_mem
    exact (G.grade (5 - j)).sub_mem
      (by simpa only [show 3 + 3 - j - 1 = 5 - j by omega] using G.mode_mem (gradeP p) (gradeP q) j)
      (by simpa only [show 3 + 3 - j - 1 = 5 - j by omega] using G.mode_mem (gradeP q) (gradeP p) j)
  have gradeX (p q : P) : X p q ∈ G.grade 3 := altTwo p q ▸ grade 2 p q
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have gradeY (p q : P) : Y p q ∈ G.grade 5 := by
    have b2 := G.virasoroMode_mem homega (gradeX p q) (-2)
    have b11 := G.virasoroMode_mem homega (G.virasoroMode_mem homega (gradeX p q) (-1)) (-1)
    have eq : Y p q = A 0 p q - (8 / 75 : ℂ) • descendant F ω (X p q) [2] -
        (3 / 25 : ℂ) • descendant F ω (X p q) [1, 1] := by rw [altZero]; module
    rw [eq]
    exact (G.grade 5).sub_mem ((G.grade 5).sub_mem (grade 0 p q) ((G.grade 5).smul_mem _ b2))
      ((G.grade 5).smul_mem _ b11)
  have altWeightZero (p q : P) : L 0 (A 0 p q) = (5 : ℂ) • A 0 p q := by
    have read (x y : P) : L 0 (μ 0 (ope.iP x) (ope.iP y)) =
        (5 : ℂ) • μ 0 (ope.iP x) (ope.iP y) := by
      have step := primary_commutator (translation_mode_of_conformal translate)
        (show μ 0 ω (ope.iP x) = F.translation (ope.iP x) by rw [translate])
        (h := 3) (weight x) (highestP x) 0 0 (ope.iP y)
      have wy : μ 1 ω (ope.iP y) = (3 : ℂ) • ope.iP y := weight y
      norm_num [wy, map_smul] at step
      rw [sub_eq_iff_eq_add] at step
      change μ 1 ω (μ 0 (ope.iP x) (ope.iP y)) = _
      rw [step]
      module
    simp only [A, alternatingProduct_apply, map_smul, map_sub, read]
    module
  have weightX (p q : P) : L 0 (X p q) = ((3 : ℤ) : ℂ) • X p q := by
    simpa only [Int.cast_ofNat] using weight (B (wedge p q))
  have weightY (p q : P) : L 0 (Y p q) = (5 : ℂ) • Y p q := by
    have read (w : List ℤ) (hs : w.sum = 2) :
        L 0 (descendant F ω (X p q) w) = (5 : ℂ) • descendant F ω (X p q) w := by
      have h := descendant_weight vir (weightX p q) w
      rw [hs] at h
      simpa using h
    have h := altWeightZero p q
    rw [altZero] at h
    simp only [map_add, map_smul, read [2] (by decide), read [1, 1] (by decide)] at h
    linear_combination (norm := module) h
  have residual (p q : P) : E (wedge p q) = A (-2) p q -
      oddSevenChannel (F := F) (ω := ω) 3 (X p q) -
      oddSevenChannel (F := F) (ω := ω) 5 (Y p q) := by
    have head : A 0 p q -
        ((8 / 75 : ℂ) • μ (-1) ω + (3 / 25 : ℂ) • (μ 0 ω).comp (μ 0 ω)) (X p q) =
        Y p q := by
      rw [altZero]
      norm_num [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, descendant] <;>
        module
    simp only [E, primaryProductSeven, exteriorSquareLift_wedge, oddSevenResidual,
      LinearMap.sub_apply, LinearMap.compr₂_apply]
    change A (-2) p q - oddSevenChannel (F := F) (ω := ω) 3 (A 2 p q) -
      oddSevenChannel (F := F) (ω := ω) 5 (A 0 p q - _) = _
    rw [altTwo, head]
  have positive (p q : P) (j n : ℤ) (hn : 0 < n) :
      L n (A j p q) = (((n + 1) * 2 - j : ℤ) : ℂ) • A (n + j) p q := by
    simp only [A, alternatingProduct_apply, map_smul, map_sub,
      primaryProduct_ward translate (weight p) (highestP p) (highestP q) j n hn,
      primaryProduct_ward translate (weight q) (highestP q) (highestP p) j n hn]
    module
  have primary (p q : P) : ∀ n > (0 : ℤ), L n (E (wedge p q)) = 0 := by
    have channelX (n : ℤ) (hn : n = 1 ∨ n = 2) :=
      oddSevenChannel_ward (h := 3) vir (weightX p q) (highestP (B (wedge p q))) (Or.inl rfl) n hn
    have channelY (n : ℤ) (hn : n = 1 ∨ n = 2) :=
      oddSevenChannel_ward (h := 5) vir (by simpa using weightY p q)
        (highestR (D (wedge p q))) (Or.inr rfl) n hn
    apply highest_of_one_two vir
    · rw [residual, map_sub, map_sub, positive p q (-2) 1 (by decide), channelX 1 (Or.inl rfl),
        channelY 1 (Or.inl rfl)]
      norm_num [altNegOne]
      module
    · rw [residual, map_sub, map_sub, positive p q (-2) 2 (by decide), channelX 2 (Or.inr rfl),
        channelY 2 (Or.inr rfl)]
      norm_num [altZero]
      module
  have orth {z u : V} {h : ℤ} (hz : ∀ n > (0 : ℤ), L n z = 0)
      (hh : h = 3 ∨ h = 5) :
      form (oddSevenChannel (F := F) (ω := ω) h u) z = 0 := by
    have vanish : descendantLevel F ω u (7 - h) ≤ LinearMap.ker (form.flip z) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨rs, valid, level, rfl⟩
      cases rs with
      | nil => simp at level; omega
      | cons r rs =>
        change form (μ (1 - r) ω (descendant F ω u rs)) z = 0
        rw [virAdj, hz r (valid r (by simp)), map_zero]
    exact vanish (oddSevenChannel_level hh u)
  have reconstruct (p q : P) : A (-2) p q = E (wedge p q) +
      oddSevenChannel (F := F) (ω := ω) 3 (X p q) +
      oddSevenChannel (F := F) (ω := ω) 5 (Y p q) := by rw [residual]; module
  change E (wedge a b) ∈ G.grade 7 ∧ _ ∧ _
  refine ⟨?_, primary a b, ?_⟩
  · rw [residual]
    have rawGrade := grade (-2) a b
    have xGrade := C48VacuumWard.descendantLevel_le_grade homega (gradeX a b) 4
      (oddSevenChannel_level (h := 3) (Or.inl rfl) (X a b))
    have yGrade := C48VacuumWard.descendantLevel_le_grade homega (gradeY a b) 2
      (oddSevenChannel_level (h := 5) (Or.inr rfl) (Y a b))
    norm_num at rawGrade xGrade yGrade
    exact (G.grade 7).sub_mem ((G.grade 7).sub_mem rawGrade xGrade) yGrade
  · have XX := oddSevenChannel_pair vir virAdj (highestP (B (wedge a b)))
        (highestP (B (wedge c d))) (weight (B (wedge a b))) (weight (B (wedge c d)))
        (Or.inl rfl) (Or.inl rfl)
    have XY := oddSevenChannel_pair vir virAdj (highestP (B (wedge a b)))
        (highestR (D (wedge c d))) (weight (B (wedge a b))) (weightY c d)
        (Or.inl rfl) (Or.inr rfl)
    have YX := oddSevenChannel_pair vir virAdj (highestR (D (wedge a b)))
        (highestP (B (wedge c d))) (weightY a b) (weight (B (wedge c d)))
        (Or.inr rfl) (Or.inl rfl)
    have YY := oddSevenChannel_pair vir virAdj (highestR (D (wedge a b)))
        (highestR (D (wedge c d))) (weightY a b) (weightY c d)
        (Or.inr rfl) (Or.inr rfl)
    norm_num at XX XY YX YY
    change form (E (wedge a b)) (E (wedge c d)) = form (A (-2) a b) (A (-2) c d) - _ - _
    have eX : form (E (wedge a b)) (oddSevenChannel (F := F) (ω := ω) 3 (X c d)) = 0 :=
      (grades.symmetric.eq _ _).trans (orth (primary a b) (Or.inl rfl))
    have eY : form (E (wedge a b)) (oddSevenChannel (F := F) (ω := ω) 5 (Y c d)) = 0 :=
      (grades.symmetric.eq _ _).trans (orth (primary a b) (Or.inr rfl))
    rw [reconstruct a b, reconstruct c d]
    simp only [LinearMap.add_apply, map_add, eX, eY,
      orth (primary c d) (Or.inl rfl), orth (primary c d) (Or.inr rfl),
      XX, XY, YX, YY, X, Y, pairing]
    ring

#print axioms primary_product_seven_descendant_subtraction

run_cmd do
  let name := ``primary_product_seven_descendant_subtraction
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "Unexpected axiom closure for {name}: {axioms}"

set_option maxHeartbeats 1000000 in
-- Expands the four alternating raw pairings and the two crossed OPE channels.
/-- The invariant Gram of the weight-seven primary product. The exterior
bilinear form uses the determinant normalization on decomposable wedges. -/
theorem primary_product_seven_gram
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (primaryRange : LinearMap.range ope.iP = (primary G ω form).map (G.grade 3).subtype)
    (highestQ : ∀ q n, 0 < n → L n (ope.iQ q) = 0)
    (highestR : ∀ r n, 0 < n → L n (ope.iR r) = 0)
    (pairing : ∀ a b, form (ope.iP a) (ope.iP b) = s a b)
    (projection : ∀ v a, s (ope.π v) a = form v (ope.iP a))
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ n x y, form (μ (1 - n) ω x) y = form x (L n y))
    (adjP : ∀ (a : P) (j : ℤ) (v w : V),
      form (μ j (ope.iP a) v) w = -form v (μ (4 - j) (ope.iP a) w))
    (a b c d : P) :
    form (primaryProductSeven ope ω (wedge a b)) (primaryProductSeven ope ω (wedge c d)) =
      (15 / 2 - 351903 / 104725 : ℂ) * s (B (wedge a b)) (B (wedge c d)) +
      (9 / 2 : ℂ) * s (ope.jacobiDefect (wedge a b) c) d +
      (81 / 16 : ℂ) * s.exteriorPower 2 (wedge a b) (wedge c d) -
      (1964 / 439 : ℂ) * form (ope.iR (D (wedge a b))) (ope.iR (D (wedge c d))) := by
  have gradeP := primary_mem_grade_three ope.iP primaryRange
  have highestP := primary_highest vir grades gradeOne ope.iP primaryRange
  have formP : s.IsSymm :=
    ⟨fun p q => (pairing p q).symm.trans ((grades.symmetric.eq _ _).trans (pairing q p))⟩
  let T (p q x y : P) := s (B (wedge p q)) (B (wedge x y))
  let M (p q x y : P) := form (ope.iQ (ope.C p q)) (ope.iQ (ope.C x y))
  let K (p q x y : P) := form (ope.iR (D (wedge p q))) (ope.iR (D (wedge x y)))
  let J (p q x y : P) := s (ope.jacobiDefect (wedge p q) x) y
  let I (p q x y : P) := s.exteriorPower 2 (wedge p q) (wedge x y)
  let raw (p q : P) := μ (-2) (ope.iP p) (ope.iP q)
  have determinant (p q x y : P) : I p q x y = s p x * s q y - s p y * s q x := by
    have h := C48MixedPrimaryOPE.W_pairing s (wedge p q) x y
    change _ = -I p q x y at h
    simp only [C48MixedPrimaryOPE.W_wedge_apply, s.map_sub₂, s.map_smul₂, smul_eq_mul] at h
    linear_combination h
  have skew (p x y : P) : s (ope.primaryAction p x) y = -s x (ope.primaryAction p y) := by
    change s (ope.π (μ 2 (ope.iP p) (ope.iP x))) y =
      -s x (ope.π (μ 2 (ope.iP p) (ope.iP y)))
    rw [formP.eq x, projection, projection, adjP p 2, grades.symmetric.eq (ope.iP x)]
    rfl
  have cyclic (p x y : P) : s (ope.primaryAction p x) y = s p (B (wedge x y)) := by
    have h := skew x p y
    simp only [LocalOPE.primaryAction_apply, LocalOPE.wedge_swap p x, map_neg] at h
    rw [ope.primaryAction_apply]
    exact neg_injective h
  have jacobi (p q x y : P) : J p q x y = T p x q y - T p y q x - T p q x y := by
    simp only [J, LocalOPE.jacobiDefect, LinearMap.sub_apply, LinearMap.comp_apply,
      C48MixedPrimaryOPE.commutator_wedge, Module.End.mul_apply, s.map_sub₂]
    rw [skew p (ope.primaryAction q x) y, skew q (ope.primaryAction p x) y,
      cyclic (B (wedge p q)) x y]
    simp only [T, LocalOPE.primaryAction_apply, formP.eq (B (wedge q x))]
    ring
  have jacobiCross : J a c b d - J a d b c = -2 * J a b c d := by
    rw [jacobi a c b d, jacobi a d b c, jacobi a b c d]
    simp only [T, LocalOPE.wedge_swap c d, LocalOPE.wedge_swap b d,
      LocalOPE.wedge_swap b c, map_neg]
    ring
  have jacobiSwap : J a b d c = -J a b c d := by
    rw [jacobi a b d c, jacobi a b c d]
    simp only [T, LocalOPE.wedge_swap c d, map_neg]
    ring
  have five (p q x y : P) :
      K p q x y = J p q x y + (23 / 25 : ℂ) * T p q x y + (3 / 8 : ℂ) * I p q x y := by
    have fact := congrArg (fun A : (⋀[ℂ]^2 P) →ₗ[ℂ] Module.End ℂ P =>
      s (A (wedge p q) x) y) (ope.mixed_primary_factorization formP)
    have read : s (ope.weightFiveAction (D (wedge p q)) x) y = K p q x y := by
      change s (ope.π (μ 4 (ope.iR (D (wedge p q))) (ope.iP x))) y = _
      rw [projection, five_primary_mode_pair ope conformal translate virAdj highestR adjP
        grades.symmetric highestP]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, s.map_add₂, s.map_smul₂, s.map_neg₂, smul_eq_mul,
      C48MixedPrimaryOPE.W_pairing, cyclic, read] at fact
    change (3 / 8 : ℂ) * -I p q x y = J p q x y +
      (23 / 25 : ℂ) * T p q x y + -K p q x y at fact
    linear_combination fact
  have fiveCross : K a c b d - K a d b c =
      -2 * J a b c d + (23 / 25 : ℂ) * (J a b c d + T a b c d) + (3 / 8 : ℂ) * I a b c d := by
    rw [five a c b d, five a d b c]
    have met : I a c b d - I a d b c = I a b c d := by
      simp only [determinant, formP.eq c b, formP.eq d b, formP.eq d c]
      ring
    linear_combination jacobiCross + (23 / 25 : ℂ) * (jacobi a b c d).symm + (3 / 8 : ℂ) * met
  have evenSwap : M a b d c = M a b c d := by
    let u := ope.iQ (ope.C a b)
    have kills (v : V) : form (F.translation v) u = 0 := by
      rw [translate, show (0 : ℤ) = 1 - 1 by decide, virAdj 1, highestQ _ 1 (by decide), map_zero]
    have h := skew_pair 2 grades.symmetric (a := ope.iP d) (v := ope.iP c) kills
    norm_num at h
    rw [grades.symmetric.eq u, even_product_pair_primary ope conformal translate
      virAdj d c (highestQ (ope.C a b)),
      even_product_pair_primary ope conformal translate virAdj c d (highestQ (ope.C a b))] at h
    exact (grades.symmetric.eq u _).trans (h.trans (grades.symmetric.eq _ u))
  have fourCross : M a c b d - M a d b c =
      (1 / 2 : ℂ) * J a b c d + (3 / 2 : ℂ) * T a b c d -
        (75 / 2096 : ℂ) * I a b c d := by
    have h := even_gram_crossing ope vir grades gradeOne primaryRange pairing projection
      conformal translate virAdj highestQ adjP a b c d
    have h' := even_gram_crossing ope vir grades gradeOne primaryRange pairing projection
      conformal translate virAdj highestQ adjP a b d c
    change M a c b d - M a b c d = J a b c d + (3 / 2 : ℂ) * (T a b c d - T a c b d) +
      (75 / 2096 : ℂ) * (s a b * s c d - s a c * s b d) at h
    change M a d b c - M a b d c = J a b d c + (3 / 2 : ℂ) * (T a b d c - T a d b c) +
      (75 / 2096 : ℂ) * (s a b * s d c - s a d * s b c) at h'
    have tSwap : T a b d c = -T a b c d := by
      simp only [T, LocalOPE.wedge_swap c d, map_neg]
    rw [evenSwap, jacobiSwap, tSwap, formP.eq d c] at h'
    linear_combination h - h' + (3 / 2 : ℂ) * jacobi a b c d +
      (75 / 2096 : ℂ) * determinant a b c d
  have rawSix (p q x y : P) : form (raw p q) (raw x y) =
      (202 / 25 : ℂ) * T p x q y + 4 * M p x q y + K p x q y +
        ((81 / 8 : ℂ) + 4 * (75 / 2096) - 3 / 8) * s p x * s q y := by
    have h := primary_product_raw_pairing ope vir grades gradeOne gradeP highestP highestQ
      highestR pairing conformal translate virAdj adjP 6 (by decide) p q x y
    norm_num [Nat.choose, raw, T, M, K] at h ⊢
    linear_combination h
  have rawSwap (p q x y : P) : form (raw q p) (raw x y) = form (raw p q) (raw y x) := by
    rw [rawSix, rawSix]
    dsimp only [T, M, K]
    rw [formP.eq (B (wedge q x)), grades.symmetric.eq (ope.iQ (ope.C q x)),
      grades.symmetric.eq (ope.iR (D (wedge q x)))]
    ring
  have rawAlternating :
      form ((1 / 2 : ℂ) • (raw a b - raw b a)) ((1 / 2 : ℂ) • (raw c d - raw d c)) =
        (15 / 2 : ℂ) * T a b c d + (9 / 2 : ℂ) * J a b c d + (81 / 16 : ℂ) * I a b c d := by
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      rawSwap a b c d, rawSwap a b d c, rawSix]
    linear_combination (101 / 25 : ℂ) * (jacobi a b c d).symm + 2 * fourCross +
      (1 / 2 : ℂ) * fiveCross +
      (((81 / 8 : ℂ) + 4 * (75 / 2096) - 3 / 8) / 2) * (determinant a b c d).symm
  have split := (primary_product_seven_descendant_subtraction ope vir grades gradeOne gradeP
    highestP highestR pairing conformal translate virAdj adjP a b c d).2.2
  change _ = form ((1 / 2 : ℂ) • (raw a b - raw b a)) ((1 / 2 : ℂ) • (raw c d - raw d c)) -
    (351903 / 104725 : ℂ) * T a b c d - (1964 / 439 : ℂ) * K a b c d at split
  rw [rawAlternating] at split
  change _ = (15 / 2 - 351903 / 104725 : ℂ) * T a b c d +
    (9 / 2 : ℂ) * J a b c d + (81 / 16 : ℂ) * I a b c d - (1964 / 439 : ℂ) * K a b c d
  linear_combination split

#print axioms primary_product_seven_gram

run_cmd do
  let name := ``primary_product_seven_gram
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "Unexpected axiom closure for {name}: {axioms}"

end OddProductSeven

end EvenCrossing

section AllWeightCrossing

open C48VacuumWard (vacuumWord descendantLevel vacuumGram wardFactor)
open StateFieldResidueReconstruction (epsilon integerBinomial)
open private vacuum_mode_apply from D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace

private def crossingVacuumWords (j : Fin 12) : List (ℚ × List ℤ) :=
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
  | 8 => [(-1381327 / 4, [8]), (-453509 / 6, [6, 2]), (-5546231 / 96, [5, 3]),
      (-183057 / 8, [4, 4]), (-249551 / 24, [4, 2, 2]), (-29468 / 3, [3, 3, 2]),
      (-27737 / 72, [2, 2, 2, 2])]
  | 9 => [(-272721, [9]), (-170060 / 3, [7, 2]), (-113389 / 3, [6, 3]),
      (-61019 / 2, [5, 4]), (-41585 / 6, [5, 2, 2]), (-31199 / 3, [4, 3, 2]),
      (-78595 / 48, [3, 3, 3]), (-27737 / 36, [3, 2, 2, 2])]
  | 10 => [(-865093 / 4, [10]), (-2036441 / 48, [8, 2]), (-907043 / 32, [7, 3]),
      (-159643 / 8, [6, 4]), (-36345 / 8, [6, 2, 2]), (-30511 / 3, [5, 5]),
      (-166369 / 24, [5, 3, 2]), (-88073 / 32, [4, 4, 2]), (-41609 / 16, [4, 3, 3]),
      (-19613 / 48, [4, 2, 2, 2]), (-6935 / 12, [3, 3, 2, 2]),
      (-12859 / 1440, [2, 2, 2, 2, 2])]
  | _ => [(-34565143 / 192, [11]), (-1206907 / 36, [9, 2]), (-678817 / 32, [8, 3]),
      (-478893 / 32, [7, 4]), (-327071 / 96, [7, 2, 2]), (-159661 / 12, [6, 5]),
      (-27263 / 6, [6, 3, 2]), (-44033 / 12, [5, 4, 2]), (-41603 / 24, [5, 3, 3]),
      (-19607 / 72, [5, 2, 2, 2]), (-88101 / 64, [4, 4, 3]), (-19617 / 32, [4, 3, 2, 2]),
      (-13873 / 72, [3, 3, 3, 2]), (-12859 / 576, [3, 2, 2, 2, 2])]

private theorem crossing_vacuum_rows (j : Fin 12) (q : Fin (lowerVacuumWords
    j).length) :
    ((crossingVacuumWords j).map (fun term =>
      term.1 * (vacuumGram (lowerVacuumWord j q) term.2 : ℚ))).sum =
        -42987519 * (wardFactor 3 (5 - (j.val : ℤ))
          (lowerVacuumWord j q) : ℚ) := by
  revert j q
  decide +kernel

private theorem crossing_vacuum_word_spec (j : Fin 12) (term : ℚ × List ℤ)
    (hm : term ∈ crossingVacuumWords j) :
    term.2.sum = (j.val : ℤ) ∧ ∀ r ∈ term.2, 1 < r := by
  have checked : ∀ j : Fin 12, ((crossingVacuumWords j).map Prod.snd).all
      (fun rs => decide (rs.sum = (j.val : ℤ)) && rs.all (fun r => decide (1 < r))) =
        true := by decide +kernel
  have h := List.all_eq_true.mp (checked j) _ (List.mem_map_of_mem hm)
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,
    fun r hr => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 r hr)⟩

private def crossingVacuumProjection (F : StateFieldVertexAlgebra V) (ω : V) (j : Fin 12) : V :=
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
    (top : ℕ) (htop : casimir F top iP b hs ∈ descendantLevel F ω F.vacuum top)
    (j : ℕ) (hj : j ≤ top) : casimir F j iP b hs ∈ descendantLevel F ω F.vacuum j := by
  have down (n : ℤ) (hn : 2 ≤ n)
      (mem : casimir F n iP b hs ∈ descendantLevel F ω F.vacuum n) :
      casimir F (n - 1) iP b hs ∈ descendantLevel F ω F.vacuum (n - 1) := by
    have step := C48VacuumWard.virasoro_mode_mem_descendantLevel vir (h := 0)
      (fun r hr => F.creativity ω (r + 1) (by omega))
      (show μ 1 ω F.vacuum = ((0 : ℤ) : ℂ) • F.vacuum by
        rw [Int.cast_zero, zero_smul]
        exact F.creativity ω 1 (by decide)) 1 n mem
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
  have lower (d : ℕ) (hd : d < top) :
      casimir F ((top : ℤ) - (d : ℤ)) iP b hs ∈
        descendantLevel F ω F.vacuum ((top : ℤ) - (d : ℤ)) := by
    induction d with
    | zero => simpa only [Nat.cast_zero, sub_zero] using htop
    | succ d ih =>
      have step := down ((top : ℤ) - (d : ℤ)) (by omega) (ih (by omega))
      rwa [show (top : ℤ) - (d : ℤ) - 1 = (top : ℤ) - (d.succ : ℤ) by omega] at step
  by_cases j0 : j = 0
  · simpa only [j0, Nat.cast_zero] using vac0'
  · have step := lower (top - j) (by omega)
    rwa [show (top : ℤ) - ((top - j : ℕ) : ℤ) = (j : ℤ) by omega] at step

set_option maxHeartbeats 800000 in
-- Comparing a dependent row of the vacuum Gram certificate requires extra elaboration.
include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
private theorem crossing_casimir_projection (j : Fin 12)
    (mem : casimir F j.val iP b hs ∈ descendantLevel F ω F.vacuum j.val) :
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
  have hd : d ∈ W := Submodule.sub_mem _ mem pv
  let r := j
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
      -(42987519 : ℂ) * (wardFactor 3 (5 - (j.val : ℤ)) (lowerVacuumWord r q) : ℂ) at actual
    have adj (n : ℤ) (x : V) :
        form F.vacuum (μ (1 - n) ω x) = form (μ (n + 1) ω F.vacuum) x := by
      rw [grades.symmetric.eq F.vacuum, virAdj, grades.symmetric.eq x]
    change form (vacuumWord F ω (lowerVacuumWord r q))
      (casimir F j.val iP b hs - crossingVacuumProjection F ω j) = 0
    rw [map_sub, actual, sub_eq_zero]
    unfold crossingVacuumProjection
    rw [map_list_sum, List.map_map]
    have read (term : ℚ × List ℤ) (hm : term ∈ crossingVacuumWords j) :
        form (vacuumWord F ω (lowerVacuumWord r q)) ((term.1 : ℂ) • vacuumWord F ω term.2) =
          ((term.1 * (vacuumGram (lowerVacuumWord r q) term.2 : ℚ) : ℚ) : ℂ) := by
      rw [map_smul, smul_eq_mul, vacuumWord_adjoint virAdj,
        C48VacuumWard.vacuumGram_eq_pairing grades.vacuum_norm adj vir _ _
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
    simp only [List.sum_nil, zero_sub, vacuumWord, crossingWordScalar, one_mul,
      vacuum_mode_apply, ite_true]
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

/-- Scalar by which the ordinary weight-`j) vacuum Casimir pairs on
primaries of external weight `p`, for `0 ≤ j ≤ 8`. -/
def crossingVacuumScalar (p : ℂ) (j : Fin 9) : ℂ :=
  ![-42987519, 0, -42987519 * p / 8, 42987519 * p / 8,
    -328149 * p * (16 * p + 239) / 16,
    328149 * p * (4 * p + 27) / 2,
    -57 * p * (3676 * p ^ 2 + 260118 * p + 1129121) / 16,
    171 * p * (1838 * p ^ 2 + 53299 * p + 172125) / 8,
    -p * (55474 * p ^ 3 + 10815462 * p ^ 2 + 187847498 * p + 488105067) / 144] j

private def crossingVacuumScalarBelowTwelve (p : ℂ) (j : Fin 12) : ℂ :=
  if hj : j.val < 9 then crossingVacuumScalar p ⟨j.val, hj⟩
  else if j.val = 9 then
    p * (55474 * p ^ 3 + 4215204 * p ^ 2 + 51579821 * p + 113162601) / 36
  else if j.val = 10 then
    -p * (12859 * p ^ 4 + 5351150 * p ^ 3 + 234062525 * p ^ 2 +
      2206850590 * p + 4222038426) / 1440
  else
    p * (12859 * p ^ 4 + 2022710 * p ^ 3 + 60353381 * p ^ 2 +
      463752718 * p + 791602332) / 288

private theorem crossing_vacuum_scalar (p : ℂ) (j : Fin 12) :
    ((crossingVacuumWords j).map (fun (a, rs) =>
      (a : ℂ) * crossingWordScalar p rs)).sum = crossingVacuumScalarBelowTwelve p j := by
  fin_cases j <;>
    norm_num [crossingVacuumWords, crossingVacuumScalarBelowTwelve,
      crossingVacuumScalar, crossingWordScalar] <;> ring

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
private theorem crossing_vacuum_casimir_pair_of_mem (j : Fin 12)
    (mem : casimir F j.val iP b hs ∈ descendantLevel F ω F.vacuum j.val)
    (p : ℂ) {x y : V} (weight : μ 1 ω x = p • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0) :
    form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
      crossingVacuumScalarBelowTwelve p j * form x y := by
  rw [crossing_casimir_projection vir grades gradeOne iP primaryRange b hs dim translate
    weightThree pairing virAdj adjP j mem, ← crossing_vacuum_scalar, crossingVacuumProjection]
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
  have mem := crossing_casimirs_vacuum vir grades gradeOne iP primaryRange b hs translate
    weightThree 8 eight j.val (by have := j.isLt; omega)
  have read := crossing_vacuum_casimir_pair_of_mem vir grades gradeOne iP primaryRange b hs dim
    translate weightThree pairing virAdj adjP ⟨j.val, by have := j.isLt; omega⟩ mem p weight hx hy
  simpa only [crossingVacuumScalarBelowTwelve, dite_eq_left j.isLt, Fin.eta] using read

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

#print axioms crossing_vacuum_casimir_pair
#print axioms fourthCrossingScalar_ne_zero

run_cmd do
  for name in [``crossing_vacuum_casimir_pair, ``fourthCrossingScalar_ne_zero] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"


open C48CrossingCoefficients (signed_choose_negative crossingDropWeight choose_successive_sum_sq)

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
    have step := C48MixedPrimaryTrace.primary_commutator
      (C48MixedPrimaryTrace.translation_mode_of_conformal translate)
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
    apply grade_two_zero_of_L2_zero vir grades (grade 2)
    rw [ward 2 2 (by decide), show (2 - 2 : ℤ) = 0 by decide, zero, smul_zero]
  change v j = 0
  by_cases neg : j < 0
  · simpa [G.negative j neg] using grade j
  · interval_cases j <;> assumption

private def ordinaryProductPair (x y : V) (t : ℤ) : P →ₗ[ℂ] P →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun a d => form (orderedProduct (F := F) (iP a) (iP d) x t) y)
    (by intros; simp [orderedProduct]) (by intros; simp [orderedProduct])
    (by intros; simp [orderedProduct]) (by intros; simp [orderedProduct])

-- The odd iterate index gives a sum of the forward and shifted reverse product weights.
include vir grades gradeOne primaryRange translate weightThree in
private theorem ordinary_product_moment (p h : ℕ) (hh : 4 ≤ h) (hp : h ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (highest : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (symm : s.IsSymm) :
    (∑ j ∈ Finset.range (h + 1), (Nat.choose h j : ℂ) *
      form (μ (2 * (h : ℤ) - 1 - (j : ℤ)) (casimir F (2 * (h : ℤ) - (j : ℤ)) iP b hs) x) y) =
    ∑ j ∈ Finset.range (p - h + 1), crossingDropWeight h (j + (h - 3)) *
      ∑ a, ordinaryProductPair (F := F) (form := form) iP x y (6 - (h : ℤ) - (j : ℤ))
        (b a) (s.dualBasis hs b a) := by
  let L := ordinaryProductPair (F := F) (form := form) iP x y
  let r := 2 * (h - 3)
  let A (j : ℕ) : ℂ := ((j + r).choose r : ℂ)
  let B (j : ℕ) : ℂ := ((j + r - 1).choose r : ℂ)
  let N := p - h + 1
  have below (a : P) (j : ℤ) (hj : (p : ℤ) + 3 - (h : ℤ) - j < 3) :
      μ ((h : ℤ) - 1 + j) (iP a) x = 0 := by
    simpa only [show (p : ℤ) + 2 - ((p : ℤ) + 3 - (h : ℤ) - j) = (h : ℤ) - 1 + j by omega] using
      primary_product_below_three vir grades gradeOne iP primaryRange translate weightThree
        p (by omega) xGrade highest a ((p : ℤ) + 3 - (h : ℤ) - j) hj
  have low (j : ℕ) (hj : N ≤ j) (a d : P) :
      L (6 - (h : ℤ) - (j : ℤ)) a d = 0 := by
    have vanish := below d j (by dsimp only [N] at hj; omega)
    simp [L, ordinaryProductPair, orderedProduct, vanish,
      show 5 - (6 - (h : ℤ) - (j : ℤ)) = (h : ℤ) - 1 + j by omega]
  have shifted (j : ℕ) : 5 - (h : ℤ) - (j : ℤ) = 6 - (h : ℤ) - ((j + 1 : ℕ) : ℤ) := by
    push_cast
    omega
  have raw (a d : P) :
      (∑ j ∈ Finset.range (h + 1), (Nat.choose h j : ℂ) *
        form (μ (2 * (h : ℤ) - 1 - (j : ℤ)) (μ (5 - 2 * (h : ℤ) + (j : ℤ)) (iP a) (iP d)) x) y) =
      ∑ j ∈ Finset.range N, A j * (L (6 - (h : ℤ) - (j : ℤ)) a d + L (5 - (h : ℤ) - (j : ℤ)) d a) := by
    have borcherds := (F.borcherds (iP a) (iP d) x h ((h : ℤ) - 1) (5 - 2 * (h : ℤ))).2.2.2
    change (∑ᶠ j : ℕ, integerBinomial h j •
        μ ((h : ℤ) + ((h : ℤ) - 1) - (j : ℤ))
          (μ (5 - 2 * (h : ℤ) + (j : ℤ)) (iP a) (iP d)) x) =
      ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial (5 - 2 * (h : ℤ)) j) •
        (μ ((h : ℤ) + (5 - 2 * (h : ℤ)) - (j : ℤ)) (iP a)
          (μ ((h : ℤ) - 1 + (j : ℤ)) (iP d) x) -
          epsilon (5 - 2 * (h : ℤ)) •
            μ ((h : ℤ) - 1 + (5 - 2 * (h : ℤ)) - (j : ℤ)) (iP d)
              (μ ((h : ℤ) + (j : ℤ)) (iP a) x)) at borcherds
    have chooseH (j : ℕ) : integerBinomial h j = (Nat.choose h j : ℂ) := by
      rw [integerBinomial, Ring.choose_natCast, Int.cast_natCast]
    have chooseR (j : ℕ) : (-1 : ℂ) ^ j * integerBinomial (5 - 2 * (h : ℤ)) j = A j := by
      rw [show 5 - 2 * (h : ℤ) = -((r + 1 : ℕ) : ℤ) by dsimp [r]; omega]
      exact signed_choose_negative r j
    have sign : epsilon (5 - 2 * (h : ℤ)) = (-1 : ℂ) := by
      rw [epsilon, neg_one_zpow_eq_ite, ite_eq_right]
      rw [Int.even_iff]
      omega
    simp only [chooseH, chooseR, sign, neg_one_smul, sub_neg_eq_add,
      show (h : ℤ) + ((h : ℤ) - 1) = 2 * (h : ℤ) - 1 by omega,
      show (h : ℤ) + (5 - 2 * (h : ℤ)) = 5 - (h : ℤ) by omega,
      show (h : ℤ) - 1 + (5 - 2 * (h : ℤ)) = 4 - (h : ℤ) by omega] at borcherds
    let f (j : ℕ) : V := (Nat.choose h j : ℂ) •
      μ (2 * (h : ℤ) - 1 - (j : ℤ)) (μ (5 - 2 * (h : ℤ) + (j : ℤ)) (iP a) (iP d)) x
    let g (j : ℕ) : V := A j •
      (μ (5 - (h : ℤ) - (j : ℤ)) (iP a) (μ ((h : ℤ) - 1 + (j : ℤ)) (iP d) x) +
        μ (4 - (h : ℤ) - (j : ℤ)) (iP d) (μ ((h : ℤ) + (j : ℤ)) (iP a) x))
    change (∑ᶠ j, f j) = ∑ᶠ j, g j at borcherds
    have fTail (j : ℕ) (hj : h + 1 ≤ j) : f j = 0 := by
      simp [f, Nat.choose_eq_zero_of_lt (show h < j by omega)]
    have gTail (j : ℕ) (hj : N ≤ j) : g j = 0 := by
      dsimp only [N] at hj
      have next : μ ((h : ℤ) + (j : ℤ)) (iP a) x = 0 := by
        rw [show (h : ℤ) + (j : ℤ) = (h : ℤ) - 1 + ((j : ℤ) + 1) by omega]
        exact below a ((j : ℤ) + 1) (by omega)
      dsimp only [g]
      simp only [below d j (by omega), next, map_zero, add_zero, smul_zero]
    rw [crossing_finsum_range f (h + 1) fTail, crossing_finsum_range g N gTail] at borcherds
    have paired := congrArg (fun v : V => form v y) borcherds
    simpa only [f, g, map_sum, LinearMap.sum_apply, form.map_smul₂, form.map_add₂,
      smul_eq_mul, L, ordinaryProductPair, LinearMap.mk₂_apply, orderedProduct,
      show ∀ j : ℕ, 6 - (h : ℤ) - (j : ℤ) - 1 = 5 - (h : ℤ) - j by intro; omega,
      show ∀ j : ℕ, 5 - (h : ℤ) - (j : ℤ) - 1 = 4 - (h : ℤ) - j by intro; omega,
      show ∀ j : ℕ, 5 - (6 - (h : ℤ) - (j : ℤ)) = (h : ℤ) - 1 + j by intro; omega,
      show ∀ j : ℕ, 5 - (5 - (h : ℤ) - (j : ℤ)) = (h : ℤ) + j by intro; omega] using paired
  let f (j : ℕ) : ℂ := ∑ a, L (6 - (h : ℤ) - (j : ℤ)) (b a) (s.dualBasis hs b a)
  have fN : f N = 0 := Finset.sum_eq_zero fun a _ => low N le_rfl _ _
  have shift :
      (∑ j ∈ Finset.range N, A j * f (j + 1)) = ∑ j ∈ Finset.range N, B j * f j := by
    have sum := Finset.sum_range_succ' (fun j => B j * f j) N
    rw [Finset.sum_range_succ, fN, mul_zero, add_zero] at sum
    have b0 : B 0 = 0 := by
      have hr : r - 1 < r := by dsimp [r]; omega
      simp [B, Nat.choose_eq_zero_of_lt hr]
    rw [b0, zero_mul, add_zero] at sum
    have step (j : ℕ) : B (j + 1) = A j := by
      dsimp only [B, A]
      rw [show j + 1 + r - 1 = j + r by omega]
    simpa only [step] using sum.symm
  change _ = ∑ j ∈ Finset.range N, crossingDropWeight h (j + (h - 3)) * f j
  calc
    _ = ∑ a, ∑ j ∈ Finset.range (h + 1), (Nat.choose h j : ℂ) *
        form (μ (2 * (h : ℤ) - 1 - (j : ℤ))
          (μ (5 - 2 * (h : ℤ) + (j : ℤ)) (iP (b a)) (iP (s.dualBasis hs b a))) x) y := by
      unfold casimir
      simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum,
        show ∀ j : ℕ, 5 - (2 * (h : ℤ) - (j : ℤ)) = 5 - 2 * (h : ℤ) + j by intro; omega]
      exact Finset.sum_comm
    _ = ∑ a, ∑ j ∈ Finset.range N, A j *
        (L (6 - (h : ℤ) - (j : ℤ)) (b a) (s.dualBasis hs b a) +
          L (5 - (h : ℤ) - (j : ℤ)) (s.dualBasis hs b a) (b a)) :=
      Finset.sum_congr rfl fun a _ => raw _ _
    _ = ∑ j ∈ Finset.range N, A j * (f j + f (j + 1)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_dual_swap _ b hs symm, shifted j]
    _ = ∑ j ∈ Finset.range N, crossingDropWeight h (j + (h - 3)) * f j := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [shift, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← add_mul]
      have index : j + (h - 3) + (h - 3) = j + r := by dsimp [r]; omega
      simp only [crossingDropWeight, index, A, B, r]

include vir grades gradeOne primaryRange translate weightThree pairing adjP in
/-- The paired ordinary Borcherds moment at coordinate `h`. The external
test vector is arbitrary and only the input needs to be a primary. -/
theorem ordinary_crossing_gram (p h : ℕ) (hh : 4 ≤ h) (hp : h ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0) :
    (∑ k ∈ Finset.Ico 3 (p - h + 4), crossingDropWeight h (p - k) *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) =
      -(∑ j ∈ Finset.range (h + 1), (Nat.choose h j : ℂ) *
        form (μ (2 * (h : ℤ) - 1 - (j : ℤ)) (casimir F (2 * (h : ℤ) - (j : ℤ)) iP b hs) x) y) := by
  have symm : s.IsSymm := ⟨fun a d => by rw [← pairing, ← pairing, grades.symmetric.eq]⟩
  have raw := ordinary_product_moment vir grades gradeOne iP primaryRange b hs translate
    weightThree p h hh hp xGrade hx symm (y := y)
  have product (j : ℕ) (a : ι) :
      ordinaryProductPair (F := F) (form := form) iP x y (6 - (h : ℤ) - (j : ℤ))
        (b a) (s.dualBasis hs b a) =
        -form (μ ((h : ℤ) - 1 + (j : ℤ)) (iP (s.dualBasis hs b a)) x)
          (μ ((h : ℤ) - 1 + (j : ℤ)) (iP (b a)) y) := by
    change form (μ (6 - (h : ℤ) - (j : ℤ) - 1) (iP (b a))
      (μ (5 - (6 - (h : ℤ) - (j : ℤ))) (iP (s.dualBasis hs b a)) x)) y = _
    rw [adjP, show 5 - (6 - (h : ℤ) - (j : ℤ)) = (h : ℤ) - 1 + j by omega,
      show 4 - (6 - (h : ℤ) - (j : ℤ) - 1) = (h : ℤ) - 1 + j by omega]
  simp_rw [product, Finset.sum_neg_distrib, mul_neg] at raw
  rw [Finset.sum_neg_distrib] at raw
  have lowered := congrArg Neg.neg raw
  rw [neg_neg] at lowered
  rw [Finset.sum_Ico_eq_sum_range, show p - h + 4 - 3 = p - h + 1 by omega]
  rw [← Finset.sum_range_reflect]
  refine Eq.trans ?_ lowered.symm
  apply Finset.sum_congr rfl
  intro j hj
  have bound := Finset.mem_range.mp hj
  have index : ((3 + (p - h + 1 - 1 - j) : ℕ) : ℤ) = (p : ℤ) + 3 - (h : ℤ) - j := by
    omega
  rw [show p - (3 + (p - h + 1 - 1 - j)) = j + (h - 3) by omega, index,
    show (p : ℤ) + 2 - ((p : ℤ) + 3 - (h : ℤ) - (j : ℤ)) = (h : ℤ) - 1 + j by omega]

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
  have raw := ordinary_crossing_gram vir grades gradeOne iP primaryRange b hs translate
    weightThree pairing adjP p 4 (by decide) hp xGrade hx (y := y)
  have range : p - 4 + 4 = p := by omega
  rw [range] at raw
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
  change _ = -(∑ j ∈ Finset.range 5, (Nat.choose 4 j : ℂ) *
    form (μ (7 - (j : ℤ)) (casimir F (8 - (j : ℤ)) iP b hs) x) y) at raw
  rw [readout, ← neg_mul] at raw
  refine Eq.trans ?_ raw
  apply Finset.sum_congr rfl
  intro k hk
  have bound := Finset.mem_Ico.mp hk
  have drop : p - k = (p - k - 1) + 1 := by omega
  have cast : ((p - k - 1 : ℕ) : ℂ) + 1 = (p : ℂ) - (k : ℂ) := by
    rw [Nat.cast_sub (show 1 ≤ p - k by omega), Nat.cast_sub (by omega : k ≤ p), Nat.cast_one]
    ring
  have weight4 : crossingDropWeight 4 (p - k) = ((p : ℂ) - (k : ℂ)) ^ 2 := by
    calc
      _ = crossingDropWeight 4 ((p - k - 1) + 1) := congrArg _ drop
      _ = (((p - k - 1 : ℕ) : ℂ) + 1) ^ 2 := by
        let d := p - k - 1
        change (((d + 1 + 1).choose 2 : ℂ) + (((d + 1 + 1) - 1).choose 2 : ℂ)) =
          ((d : ℂ) + 1) ^ 2
        rw [Nat.add_sub_cancel]
        exact choose_successive_sum_sq d
      _ = _ := congrArg (fun t : ℂ => t ^ 2) cast
  rw [weight4]

#print axioms all_weight_ordinary_gram

run_cmd do
  let name := ``all_weight_ordinary_gram
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "Unexpected axiom closure for {name}: {axioms}"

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

#print axioms all_weight_lower_product_orthogonal_eq_zero

run_cmd do
  let name := ``all_weight_lower_product_orthogonal_eq_zero
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "Unexpected axiom closure for {name}: {axioms}"

/-- The fifth symmetric coordinate divided by the external pairing when
the weight-ten Casimir is a vacuum descendant. -/
def fifthCrossingScalar (p : ℂ) : ℂ :=
  -p * (p - 4) * (12859 * p ^ 3 - 144814 * p ^ 2 + 541669 * p - 671754) / 1440

/-- The weight-ten crossing scalar is nonzero at every integral external
weight at least five. -/
theorem fifthCrossingScalar_ne_zero (p : ℕ) (hp : 5 ≤ p) :
    fifthCrossingScalar (p : ℂ) ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  have positive : 0 < (12859 * n ^ 3 + 48071 * n ^ 2 + 57954 * n + 23616 : ℕ) :=
    by positivity
  have cubic : (12859 * (n : ℂ) ^ 3 + 48071 * (n : ℂ) ^ 2 + 57954 * (n : ℂ) + 23616) ≠ 0 :=
    by exact_mod_cast positive.ne'
  have extWeight : ((5 + n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 5 + n ≠ 0 by omega)
  have drop : (1 : ℂ) + (n : ℂ) ≠ 0 := by exact_mod_cast (show 1 + n ≠ 0 by omega)
  rw [show fifthCrossingScalar ((5 + n : ℕ) : ℂ) =
      -((5 + n : ℕ) : ℂ) * (1 + (n : ℂ)) *
        (12859 * (n : ℂ) ^ 3 + 48071 * (n : ℂ) ^ 2 + 57954 * (n : ℂ) + 23616) / 1440 by
    unfold fifthCrossingScalar
    push_cast
    ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr extWeight) drop) cubic) (by norm_num)

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The weight-ten vacuum Casimir gives the all-weight Gram using only
intermediate grades at least two below the external weight. -/
theorem all_weight_ordinary_gram_drop_two (p : ℕ) (hp : 5 ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (weight : μ 1 ω x = (p : ℂ) • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0)
    (ten : casimir F 10 iP b hs ∈ descendantLevel F ω F.vacuum 10) :
    (∑ k ∈ Finset.Ico 3 (p - 1), crossingDropWeight 5 (p - k) *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) =
      -fifthCrossingScalar (p : ℂ) * form x y := by
  have raw := ordinary_crossing_gram vir grades gradeOne iP primaryRange b hs translate
    weightThree pairing adjP p 5 (by decide) hp xGrade hx (y := y)
  rw [show p - 5 + 4 = p - 1 by omega] at raw
  have vacuum (j : Fin 11) :
      form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
        crossingVacuumScalarBelowTwelve (p : ℂ) ⟨j.val, by have := j.isLt; omega⟩ * form x y :=
    crossing_vacuum_casimir_pair_of_mem vir grades gradeOne iP primaryRange b hs dim translate
      weightThree pairing virAdj adjP ⟨j.val, by have := j.isLt; omega⟩
      (crossing_casimirs_vacuum vir grades gradeOne iP primaryRange b hs translate weightThree
        10 ten j.val (by have := j.isLt; omega))
      p weight hx hy
  have read5 := vacuum 5
  have read6 := vacuum 6
  have read7 := vacuum 7
  have read8 := vacuum 8
  have read9 := vacuum 9
  have read10 := vacuum 10
  have readout :
      (∑ j ∈ Finset.range 6, (Nat.choose 5 j : ℂ) *
        form (μ (9 - (j : ℤ)) (casimir F (10 - (j : ℤ)) iP b hs) x) y) =
        fifthCrossingScalar (p : ℂ) * form x y := by
    norm_num [Finset.sum_range_succ, Nat.choose] at read5 read6 read7 read8 read9 read10 ⊢
    rw [read5, read6, read7, read8, read9, read10]
    norm_num [crossingVacuumScalarBelowTwelve, crossingVacuumScalar, fifthCrossingScalar]
    ring
  change _ = -(∑ j ∈ Finset.range 6, (Nat.choose 5 j : ℂ) *
    form (μ (9 - (j : ℤ)) (casimir F (10 - (j : ℤ)) iP b hs) x) y) at raw
  rwa [readout, ← neg_mul] at raw

#print axioms ordinary_crossing_gram
#print axioms all_weight_ordinary_gram_drop_two
#print axioms fifthCrossingScalar_ne_zero

run_cmd do
  for name in [``ordinary_crossing_gram, ``all_weight_ordinary_gram_drop_two,
      ``fifthCrossingScalar_ne_zero] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

private def crossingVacuumScalarTwelve (p : ℂ) : ℂ :=
  -(30992152306861063 / 11974566384) * p -
    (600217217981281301 / 359236991520) * p ^ 2 -
    (12302130710023307 / 47898265536) * p ^ 3 -
    (43394520558067 / 3781442016) * p ^ 4 -
    (2075453600999 / 15966088512) * p ^ 5 -
    (30575327857 / 179618495760) * p ^ 6

set_option maxHeartbeats 800000 in
-- The comparison evaluates the zero-mode polynomial of each of the twenty-one words.
private theorem crossing_vacuum_twelve_scalar (p : ℂ) :
    (∑ i : Fin 21, (vacuumCoeffTwelve i : ℂ) * crossingWordScalar p (vacuumWordTwelve i)) =
      crossingVacuumScalarTwelve p := by
  norm_num [Fin.sum_univ_succ, vacuumCoeffTwelve, vacuumWordTwelve, crossingWordScalar,
    crossingVacuumScalarTwelve]
  ring

include translate virAdj in
private theorem crossing_vacuum_twelve_pair (p : ℂ) {x y : V}
    (weight : μ 1 ω x = p • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0) :
    form (μ 11 (vacuumProjectionTwelve F ω) x) y =
      crossingVacuumScalarTwelve p * form x y := by
  rw [vacuumProjectionTwelve, ← crossing_vacuum_twelve_scalar]
  let eval := (form.flip y).comp ((μ 11).flip x)
  change eval _ = _
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change form (μ 11 ((vacuumCoeffTwelve i : ℂ) • vacuumWord F ω (vacuumWordTwelve i)) x) y = _
  rw [map_smul, LinearMap.smul_apply, form.map_smul₂, smul_eq_mul,
    show (11 : ℤ) = (vacuumWordTwelve i).sum - 1 by rw [word_twelve_weight]; decide,
    crossing_vacuum_word_pair translate virAdj p weight hx hy _ (word_twelve_valid i), mul_assoc]

/-- The vacuum contribution to the sixth symmetric crossing coordinate. -/
def sixthCrossingVacuumScalar (p : ℂ) : ℂ :=
  -p * (122301311428 * p ^ 5 - 2842681162455 * p ^ 4 + 26340003440830 * p ^ 3 -
    121548394066785 * p ^ 2 + 279144420029782 * p - 255031389581160) / 718473983040

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The sixth ordinary moment isolates the zero mode of the weight-twelve
Casimir residual and involves only drops of at least three. -/
theorem all_weight_ordinary_gram_drop_three_residual (p : ℕ) (hp : 6 ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (weight : μ 1 ω x = (p : ℂ) • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0)
    (eleven : casimir F 11 iP b hs ∈ descendantLevel F ω F.vacuum 11) :
    (∑ k ∈ Finset.Ico 3 (p - 2), crossingDropWeight 6 (p - k) *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) =
      -(sixthCrossingVacuumScalar (p : ℂ) * form x y +
        form (μ 11 (casimirResidualTwelve F ω b hs iP) x) y) := by
  have raw := ordinary_crossing_gram vir grades gradeOne iP primaryRange b hs translate
    weightThree pairing adjP p 6 (by decide) hp xGrade hx (y := y)
  rw [show p - 6 + 4 = p - 2 by omega] at raw
  have vacuum (j : Fin 12) :
      form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
        crossingVacuumScalarBelowTwelve (p : ℂ) j * form x y :=
    crossing_vacuum_casimir_pair_of_mem vir grades gradeOne iP primaryRange b hs dim translate
      weightThree pairing virAdj adjP j
      (crossing_casimirs_vacuum vir grades gradeOne iP primaryRange b hs translate weightThree
        11 eleven j.val (by have := j.isLt; omega))
      p weight hx hy
  have read6 := vacuum 6
  have read7 := vacuum 7
  have read8 := vacuum 8
  have read9 := vacuum 9
  have read10 := vacuum 10
  have read11 := vacuum 11
  have read12 : form (μ 11 (casimir F 12 iP b hs) x) y =
      form (μ 11 (casimirResidualTwelve F ω b hs iP) x) y +
        crossingVacuumScalarTwelve (p : ℂ) * form x y := by
    rw [casimirResidualTwelve, map_sub, LinearMap.sub_apply, form.map_sub₂,
      crossing_vacuum_twelve_pair translate virAdj p weight hx hy, sub_add_cancel]
  have readout :
      (∑ j ∈ Finset.range 7, (Nat.choose 6 j : ℂ) *
        form (μ (11 - (j : ℤ)) (casimir F (12 - (j : ℤ)) iP b hs) x) y) =
        sixthCrossingVacuumScalar (p : ℂ) * form x y +
          form (μ 11 (casimirResidualTwelve F ω b hs iP) x) y := by
    norm_num [Finset.sum_range_succ, Nat.choose] at read6 read7 read8 read9 read10 read11 ⊢
    rw [read6, read7, read8, read9, read10, read11, read12]
    norm_num [crossingVacuumScalarBelowTwelve, crossingVacuumScalar, crossingVacuumScalarTwelve,
      sixthCrossingVacuumScalar]
    ring
  change _ = -(∑ j ∈ Finset.range 7, (Nat.choose 6 j : ℂ) *
    form (μ (11 - (j : ℤ)) (casimir F (12 - (j : ℤ)) iP b hs) x) y) at raw
  rwa [readout] at raw

#print axioms all_weight_ordinary_gram_drop_three_residual

run_cmd do
  let name := ``all_weight_ordinary_gram_drop_three_residual
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "Unexpected axiom closure for {name}: {axioms}"

/-- The vacuum contribution to the weight-thirteen Casimir zero mode. -/
def crossingVacuumScalarThirteen (p : ℂ) : ℂ :=
  (610348465302514 / 249470133) * p +
    (12856970714013857 / 7484103990) * p ^ 2 +
    (227155765690736 / 748410399) * p ^ 3 +
    (1788120316603 / 105040056) * p ^ 4 +
    (216145274836 / 748410399) * p ^ 5 +
    (30575327857 / 29936415960) * p ^ 6

/-- The vacuum contribution to the weight-fourteen Casimir zero mode. -/
def crossingVacuumScalarFourteen (p : ℂ) : ℂ :=
  -(64842020761688201 / 27940654896) * p -
    (70024781843763983 / 39915221280) * p ^ 2 -
    (250778765345530691 / 718473983040) * p ^ 3 -
    (564738936889903 / 23949132768) * p ^ 4 -
    (78061273972111 / 143694796608) * p ^ 5 -
    (104299497739 / 29936415960) * p ^ 6 -
    (6912853279 / 2514658940640) * p ^ 7

/-- The scalar left after eliminating the weight-twelve residual from the
sixth and seventh ordinary Gram identities. -/
def combinedCrossingScalar (p : ℂ) : ℂ :=
  p * (p - 6) * (p - 5) * (p - 4) *
    (8300 * p ^ 3 - 110763 * p ^ 2 + 476755 * p - 647418) / 725760

/-- The scalar after eliminating the residual is nonzero at every integral
weight at least seven. -/
theorem combinedCrossingScalar_ne_zero (p : ℕ) (hp : 7 ≤ p) :
    combinedCrossingScalar (p : ℂ) ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  have positive : 0 < (8300 * n ^ 7 + 171437 * n ^ 6 + 1412054 * n ^ 5 +
      6065990 * n ^ 4 + 14791280 * n ^ 3 + 20598053 * n ^ 2 +
      15217806 * n + 4593960 : ℕ) := by positivity
  have nz : (8300 * (n : ℂ) ^ 7 + 171437 * (n : ℂ) ^ 6 + 1412054 * (n : ℂ) ^ 5 +
      6065990 * (n : ℂ) ^ 4 + 14791280 * (n : ℂ) ^ 3 + 20598053 * (n : ℂ) ^ 2 +
      15217806 * (n : ℂ) + 4593960) ≠ 0 := by exact_mod_cast positive.ne'
  rw [show combinedCrossingScalar ((7 + n : ℕ) : ℂ) =
      (8300 * (n : ℂ) ^ 7 + 171437 * (n : ℂ) ^ 6 + 1412054 * (n : ℂ) ^ 5 +
        6065990 * (n : ℂ) ^ 4 + 14791280 * (n : ℂ) ^ 3 + 20598053 * (n : ℂ) ^ 2 +
        15217806 * (n : ℂ) + 4593960) / 725760 by
    unfold combinedCrossingScalar
    push_cast
    ring]
  exact div_ne_zero nz (by norm_num)

-- The corrected weight-fourteen state supplied by the modular primary
-- vanishing is separated from the two low vacuum zero-mode input rows.
include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The sixth and seventh ordinary moments eliminate the weight-twelve
residual on external primaries once the two higher vacuum rows and the
weight-fourteen primary vanishing decomposition are supplied. -/
theorem all_weight_ordinary_gram_combined (p : ℕ) (hp : 7 ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (weight : μ 1 ω x = (p : ℂ) • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0)
    (eleven : casimir F 11 iP b hs ∈ descendantLevel F ω F.vacuum 11)
    {vacuum13 vacuum14 : V}
    (row13 : form (μ 12 vacuum13 x) y = crossingVacuumScalarThirteen (p : ℂ) * form x y)
    (row14 : form (μ 13 vacuum14 x) y = crossingVacuumScalarFourteen (p : ℂ) * form x y)
    (split13 : casimir F 13 iP b hs = vacuum13 +
      (1 / 2 : ℂ) • μ 0 ω (casimirResidualTwelve F ω b hs iP))
    (split14 : casimir F 14 iP b hs = vacuum14 +
      (1 / 12 : ℂ) • μ (-1) ω (casimirResidualTwelve F ω b hs iP) +
      (1 / 8 : ℂ) • μ 0 ω (μ 0 ω (casimirResidualTwelve F ω b hs iP))) :
    (((p : ℂ) - 6) / 12) * (∑ k ∈ Finset.Ico 3 (p - 2), crossingDropWeight 6 (p - k) *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) -
      (∑ k ∈ Finset.Ico 3 (p - 3), crossingDropWeight 7 (p - k) *
        ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
          (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) =
      combinedCrossingScalar (p : ℂ) * form x y := by
  let K := casimirResidualTwelve F ω b hs iP
  let A := form (μ 11 K x) y
  have sixth := all_weight_ordinary_gram_drop_three_residual vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP p (by omega) xGrade weight hx hy eleven
  have seventh := ordinary_crossing_gram vir grades gradeOne iP primaryRange b hs translate
    weightThree pairing adjP p 7 (by decide) hp xGrade hx (y := y)
  rw [show p - 7 + 4 = p - 3 by omega] at seventh
  have vacuum (j : Fin 12) :
      form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
        crossingVacuumScalarBelowTwelve (p : ℂ) j * form x y :=
    crossing_vacuum_casimir_pair_of_mem vir grades gradeOne iP primaryRange b hs dim translate
      weightThree pairing virAdj adjP j
      (crossing_casimirs_vacuum vir grades gradeOne iP primaryRange b hs translate weightThree
        11 eleven j.val (by have := j.isLt; omega))
      p weight hx hy
  have read7 := vacuum 7
  have read8 := vacuum 8
  have read9 := vacuum 9
  have read10 := vacuum 10
  have read11 := vacuum 11
  have read12 : form (μ 11 (casimir F 12 iP b hs) x) y =
      A + crossingVacuumScalarTwelve (p : ℂ) * form x y := by
    dsimp only [A, K]
    rw [casimirResidualTwelve, map_sub, LinearMap.sub_apply, form.map_sub₂,
      crossing_vacuum_twelve_pair translate virAdj p weight hx hy, sub_add_cancel]
  have shift1 : form (μ 12 (μ 0 ω K) x) y = -12 * A := by
    simpa [epsilon, A] using descendant_zero_mode_pair (u := K) 12 1 (by decide)
      translate virAdj weight hx hy
  have shift2 : form (μ 13 (μ (-1) ω K) x) y = ((p : ℂ) + 12) * A := by
    have read := descendant_zero_mode_pair (u := K) 12 2 (by decide)
      translate virAdj weight hx hy
    norm_num [epsilon, A] at read ⊢
    rw [read]
    ring
  have shift11 : form (μ 13 (μ 0 ω (μ 0 ω K)) x) y = 156 * A := by
    have read := descendant_zero_mode_pair (u := μ 0 ω K) 13 1 (by decide)
      translate virAdj weight hx hy
    norm_num [epsilon] at read
    rw [read, shift1]
    ring
  have read13 : form (μ 12 (casimir F 13 iP b hs) x) y =
      crossingVacuumScalarThirteen (p : ℂ) * form x y - 6 * A := by
    rw [split13, map_add, LinearMap.add_apply, form.map_add₂, map_smul, LinearMap.smul_apply,
      form.map_smul₂, smul_eq_mul, row13, show casimirResidualTwelve F ω b hs iP = K from rfl,
      shift1]
    ring
  have read14 : form (μ 13 (casimir F 14 iP b hs) x) y =
      crossingVacuumScalarFourteen (p : ℂ) * form x y +
        (((p : ℂ) + 12) / 12 + 156 / 8) * A := by
    simp only [split14, map_add, LinearMap.add_apply, form.map_add₂, map_smul, LinearMap.smul_apply,
      form.map_smul₂, smul_eq_mul, row14, show casimirResidualTwelve F ω b hs iP = K from rfl,
      shift2, shift11]
    ring
  change _ = -(∑ j ∈ Finset.range 8, (Nat.choose 7 j : ℂ) *
    form (μ (13 - (j : ℤ)) (casimir F (14 - (j : ℤ)) iP b hs) x) y) at seventh
  norm_num [Finset.sum_range_succ, Nat.choose] at seventh read7 read8 read9 read10 read11
  rw [read7, read8, read9, read10, read11, read12, read13, read14] at seventh
  change _ = -(sixthCrossingVacuumScalar (p : ℂ) * form x y + A) at sixth
  rw [sixth, seventh]
  norm_num [crossingVacuumScalarBelowTwelve, crossingVacuumScalar, crossingVacuumScalarTwelve,
    crossingVacuumScalarThirteen, crossingVacuumScalarFourteen, sixthCrossingVacuumScalar,
    combinedCrossingScalar]
  ring

#print axioms all_weight_ordinary_gram_combined
#print axioms combinedCrossingScalar_ne_zero

run_cmd do
  for name in [``all_weight_ordinary_gram_combined, ``combinedCrossingScalar_ne_zero] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end AllWeightCrossing

end

end D5.S3.VertexAlgebra.StateField.C48CasimirTrace
