/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirTrace
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48CasimirTrace
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Signed ordinary Casimir pairing and trace-design vacuum membership at c=48. -/

import D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree
import D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace
import D5.S3.VertexAlgebra.StateField.SkewSymmetry
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! The signed Casimir pairing on grade three, the trace-design vacuum span,
and the weight-twelve primary one-point coefficient. Source: c=48 research
checkpoint `d4bd775d9401ff077706315ede318025a6cf04b7`, C48CasimirTrace.lean. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary mem_primary_iff split)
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

/-- Identify grade three with the embedded primary space and the vacuum line. -/
def splitOfRange :
    {e : (P × ℂ) ≃ₗ[ℂ] G.grade 3 //
      ∀ x : P × ℂ, (e x : V) = iP x.1 + x.2 • μ (-2) ω F.vacuum} := by
  let j := (primary G ω form).equivMapOfInjective (G.grade 3).subtype Subtype.val_injective
  let p := (LinearEquiv.ofInjective iP hi).trans (LinearEquiv.ofEq _ _ primaryRange)
  refine ⟨((p.trans j.symm).prodCongr (LinearEquiv.refl ℂ ℂ)).trans (split vir grades), ?_⟩
  intro x
  change (G.grade 3).subtype (j.symm (p x.1) : G.grade 3) + x.2 • μ (-2) ω F.vacuum = _
  exact congrArg (fun v : V => v + x.2 • μ (-2) ω F.vacuum)
    (Submodule.map_equivMapOfInjective_symm_apply _ Subtype.val_injective _ (p x.1))

local notation "e" => Subtype.val (splitOfRange vir grades iP hi primaryRange)

include vir grades gradeOne primaryRange in
/-- Every positive Virasoro mode annihilates each vector in the embedded grade-three primary space. -/
theorem primary_highest (p : P) (r : ℤ) (hr : 0 < r) :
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

open C48VacuumWard (descendant descendantLevel vacuumWord_mem_grade
  zero_mode_vacuum_coordinate descendant_vacuum_eq_word)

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
/-- Vacuum orthogonality kills the vacuum diagonal of the grade-three zero mode. -/
theorem trace_eq_primary_of_vacuum_orthogonal [FiniteDimensional ℂ P]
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
/-- If the grade-three primary compression pairs as a scalar and the vacuum
diagonal vanishes by vacuum orthogonality, the trace is that scalar times
the primary dimension. -/
theorem zeroModeTrace_eq_card_mul_of_primary_scalar
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    {h : ℤ} {v : V} (hv : v ∈ G.grade h) (hh : 4 ≤ h)
    (orthogonal : ∀ w ∈ descendantLevel F ω F.vacuum h, form w v = 0)
    (c : ℂ) (scalar : ∀ x y : P, form (μ (h - 1) v (iP x)) (iP y) = c * form (iP x) (iP y)) :
    G.zeroModeTrace h v = c * (Fintype.card ι : ℂ) := by
  let _ := b.finiteDimensional_of_finite
  have compression : projectedZeroModeAt e hv = c • LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply sub_eq_zero.mp
    apply hs.1
    intro y
    rw [s.map_sub₂, ← projectedZeroModeAt_pair vir grades gradeOne iP hi primaryRange
      pairing virAdj hv, scalar, LinearMap.smul_apply, LinearMap.id_apply,
      s.map_smul₂, smul_eq_mul, pairing, sub_self]
  rw [G.zeroModeTrace_eq hv,
    trace_eq_primary_of_vacuum_orthogonal vir grades gradeOne iP hi primaryRange
      translate virAdj hv hh orthogonal, compression, map_smul, LinearMap.trace_id,
      Module.finrank_eq_card_basis b, smul_eq_mul]

#print axioms trace_eq_primary_of_vacuum_orthogonal

include vir grades gradeOne hi primaryRange in
/-- For a highest-weight insertion of weight at least four, the grade-three
zero-mode trace equals its compression to the primary summand. -/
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

include primaryRange in
/-- The image of the primary embedding is homogeneous of grade three. -/
theorem primary_mem_grade_three (p : P) : iP p ∈ G.grade 3 := by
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
  have zeroBlock : G.modeBlock (design.map_grade hv) 3 3 = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change μ (h + 3 - 3 - 1) (π v) x = 0
    rw [hvzero, map_zero, LinearMap.zero_apply]
  rw [design.trace_eq hv h0 ht, zeroBlock, map_zero]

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

end

end D5.S3.VertexAlgebra.StateField.C48CasimirTrace
