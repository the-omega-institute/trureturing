/- GID: D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Total centred deletion energy attains the regular connected bound only at order two. -/

import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation

/-! Equality in the total centred deletion bound for regular connected graphs. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.SpectralGraph.KumarSharmaCentredEnergy

open Matrix
open scoped BigOperators Matrix

universe u v

section Spectral

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The nuclear norm of a real symmetric matrix, with multiplicities. -/
noncomputable def nuclearNorm {X : Matrix ι ι ℝ} (hX : X.IsHermitian) : ℝ :=
  ∑ i, |hX.eigenvalues i|

private theorem nuclearNorm_eq_roots {X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    nuclearNorm hX = (X.charpoly.roots.map abs).sum := by
  simp [nuclearNorm, hX.roots_charpoly_eq_eigenvalues, Multiset.map_map]

private theorem cfc_eq_mul {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    hX.cfc f = (hX.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => f (hX.eigenvalues i)) * star (hX.eigenvectorUnitary : Matrix ι ι ℝ) := by
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def]

private theorem cfc_id {X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    hX.cfc id = X := by
  conv_rhs => rw [hX.spectral_theorem]
  rfl

private theorem cfc_hermitian {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    (hX.cfc f).IsHermitian := by
  rw [cfc_eq_mul]
  exact isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _))

private theorem cfc_mul {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (f g : ℝ → ℝ) :
    hX.cfc f * hX.cfc g = hX.cfc (fun x => f x * g x) := by
  let U : Matrix ι ι ℝ := hX.eigenvectorUnitary
  have hU : star U * U = 1 := hX.eigenvectorUnitary.2.1
  simp only [cfc_eq_mul, ← show U = ↑hX.eigenvectorUnitary by rfl]
  calc
    _ = U * diagonal (fun i => f (hX.eigenvalues i)) * (star U * U) *
        diagonal (fun i => g (hX.eigenvalues i)) * star U := by noncomm_ring
    _ = _ := by rw [hU, mul_one, mul_assoc U, diagonal_mul_diagonal]

private theorem trace_cfc {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    (hX.cfc f).trace = ∑ i, f (hX.eigenvalues i) := by
  let U : Matrix ι ι ℝ := hX.eigenvectorUnitary
  have hU : star U * U = 1 := hX.eigenvectorUnitary.2.1
  rw [cfc_eq_mul, trace_mul_comm]
  change (star U * (U * _)).trace = _
  rw [← mul_assoc, hU, one_mul, trace_diagonal]

private noncomputable def spectralSign (x : ℝ) : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0

private theorem sign_mul_abs (x : ℝ) : spectralSign x * x = |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [spectralSign, h, abs_of_neg h]
  · simp [spectralSign]
  · simp [spectralSign, h, not_lt_of_ge h.le, abs_of_pos h]

private theorem cfc_one {X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    hX.cfc (fun _ => 1) = 1 := by
  rw [cfc_eq_mul, diagonal_one, mul_one]
  exact hX.eigenvectorUnitary.2.2

private theorem cfc_add {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (f g : ℝ → ℝ) :
    hX.cfc f + hX.cfc g = hX.cfc (fun x => f x + g x) := by
  simp only [cfc_eq_mul, ← add_mul, ← mul_add, ← Matrix.diagonal_add, Pi.add_apply]

private theorem cfc_sub {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (f g : ℝ → ℝ) :
    hX.cfc f - hX.cfc g = hX.cfc (fun x => f x - g x) := by
  simp only [cfc_eq_mul, ← sub_mul, ← mul_sub, ← Matrix.diagonal_sub, Pi.sub_apply]

private theorem cfc_congr {X : Matrix ι ι ℝ} (hX : X.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hX.eigenvalues i) = g (hX.eigenvalues i)) : hX.cfc f = hX.cfc g := by
  simp only [cfc_eq_mul, funext h]

private theorem cfc_nonneg {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (hX.eigenvalues i)) : (hX.cfc f).PosSemidef := by
  rw [cfc_eq_mul]
  exact (posSemidef_diagonal_iff.mpr hf).mul_mul_conjTranspose_same _

private theorem cfc_pos {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 < f (hX.eigenvalues i)) : (hX.cfc f).PosDef := by
  rw [cfc_eq_mul]
  exact (posDef_diagonal_iff.mpr hf).mul_mul_conjTranspose_same
    (vecMul_injective_of_isUnit (Unitary.isUnit_coe (U := hX.eigenvectorUnitary)))

private theorem cfc_mulVec_eigenvector {X : Matrix ι ι ℝ} (hX : X.IsHermitian)
    (f : ℝ → ℝ) {x : ι → ℝ} {t : ℝ} (hx : X *ᵥ x = t • x) :
    hX.cfc f *ᵥ x = f t • x := by
  let U : Matrix ι ι ℝ := hX.eigenvectorUnitary
  have hU : U * star U = 1 := hX.eigenvectorUnitary.2.2
  have hUs : star U * U = 1 := hX.eigenvectorUnitary.2.1
  let y := star U *ᵥ x
  have hy : U *ᵥ y = x := by simp [y, mulVec_mulVec, hU]
  have hdiag : diagonal hX.eigenvalues *ᵥ y = t • y := by
    have hh := congrArg (fun z => star U *ᵥ z) hx
    rw [← cfc_id hX, cfc_eq_mul] at hh
    change star U *ᵥ ((U * diagonal hX.eigenvalues * star U) *ᵥ x) =
      star U *ᵥ (t • x) at hh
    have hmat : star U * (U * diagonal hX.eigenvalues * star U) =
        diagonal hX.eigenvalues * star U := by
      rw [← mul_assoc, ← mul_assoc, hUs, one_mul]
    rw [mulVec_mulVec, hmat, ← mulVec_mulVec, mulVec_smul] at hh
    exact hh
  have hop : diagonal (fun i => f (hX.eigenvalues i)) *ᵥ y = f t • y := by
    funext i
    have hi := congrFun hdiag i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi ⊢
    by_cases hz : y i = 0
    · simp [hz]
    · rw [mul_right_cancel₀ hz hi]
  rw [cfc_eq_mul]
  change (U * _ * star U) *ᵥ x = _
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  change U *ᵥ (_ *ᵥ y) = _
  rw [hop, mulVec_smul, hy]

private theorem trace_mul_le_nuclearNorm {X Z : Matrix ι ι ℝ} (hX : X.IsHermitian)
    (hminus : (1 - Z).PosSemidef) (hplus : (1 + Z).PosSemidef) :
    (Z * X).trace ≤ nuclearNorm hX ∧
      ((Z * X).trace = nuclearNorm hX → Commute Z X) := by
  let U : Matrix ι ι ℝ := hX.eigenvectorUnitary
  let D := diagonal hX.eigenvalues
  let W := star U * Z * U
  have hU : U * star U = 1 := hX.eigenvectorUnitary.2.2
  have hUs : star U * U = 1 := hX.eigenvectorUnitary.2.1
  have hXrep : X = U * D * star U := by rw [← cfc_id hX, cfc_eq_mul]; rfl
  have hm : (1 - W).PosSemidef := by
    have hh := hminus.conjTranspose_mul_mul_same U
    change (star U * (1 - Z) * U).PosSemidef at hh
    rwa [mul_sub, sub_mul, mul_one, hUs] at hh
  have hp : (1 + W).PosSemidef := by
    have hh := hplus.conjTranspose_mul_mul_same U
    change (star U * (1 + Z) * U).PosSemidef at hh
    rwa [mul_add, add_mul, mul_one, hUs] at hh
  have htr : (Z * X).trace = ∑ i, W i i * hX.eigenvalues i := by
    calc
      (Z * X).trace = ((Z * U * D) * star U).trace :=
        congrArg Matrix.trace ((congrArg (Z * ·) hXrep).trans (by noncomm_ring))
      _ = (W * D).trace := by rw [trace_mul_comm]; congr 1; dsimp [W]; noncomm_ring
      _ = _ := by simp [D, Matrix.trace, Matrix.mul_diagonal]
  have hl (i : ι) : -1 ≤ W i i ∧ W i i ≤ 1 := by
    have hl := hp.diag_nonneg (i := i)
    have hu := hm.diag_nonneg (i := i)
    simp only [Matrix.add_apply, Matrix.sub_apply, one_apply_eq] at hl hu
    constructor <;> linarith
  have hle (i : ι) : W i i * hX.eigenvalues i ≤ |hX.eigenvalues i| := by
    rcases le_or_gt 0 (hX.eigenvalues i) with h | h
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hl i).2) h]
    · rw [abs_of_neg h]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ W i i + 1 by linarith [(hl i).1]) h.le]
  refine ⟨htr.trans_le (Finset.sum_le_sum fun i _ => hle i), ?_⟩
  intro he
  have hterm (i : ι) : W i i * hX.eigenvalues i = |hX.eigenvalues i| := by
    have hsum : ∑ j, (|hX.eigenvalues j| - W j j * hX.eigenvalues j) = 0 := by
      rw [Finset.sum_sub_distrib, ← htr, he, nuclearNorm, sub_self]
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (hle j))).mp hsum i (Finset.mem_univ i)) |>.symm
  have hdiag (i : ι) (hi : hX.eigenvalues i ≠ 0) :
      W *ᵥ Pi.single i 1 = spectralSign (hX.eigenvalues i) • Pi.single i 1 := by
    have ht := hterm i
    rcases lt_or_gt_of_ne hi with hn | hn
    · rw [abs_of_neg hn] at ht
      have hi' : W i i = -1 := mul_right_cancel₀ hi (by linarith)
      have hz : (1 + W) *ᵥ Pi.single i 1 = 0 := hp.dotProduct_mulVec_zero_iff.mp (by
        simp [col_apply, hi'])
      rw [add_mulVec, one_mulVec] at hz
      simpa [spectralSign, hn] using (eq_neg_of_add_eq_zero_right hz)
    · rw [abs_of_pos hn] at ht
      have hi' : W i i = 1 := mul_right_cancel₀ hi (by linarith)
      have hz : (1 - W) *ᵥ Pi.single i 1 = 0 := hm.dotProduct_mulVec_zero_iff.mp (by
        simp [col_apply, hi'])
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at hz
      simpa [spectralSign, hn, not_lt_of_ge hn.le] using hz.symm
  have hWD : W * D = diagonal (fun i => |hX.eigenvalues i|) := by
    ext j i
    rw [Matrix.mul_diagonal]
    by_cases hi : hX.eigenvalues i = 0
    · by_cases hji : j = i <;> simp_all [diagonal_apply]
    · have hh := congrFun (hdiag i hi) j
      simp only [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at hh
      rw [hh]
      by_cases hji : j = i
      · subst j
        simpa [D] using sign_mul_abs (hX.eigenvalues i)
      · simp [D, diagonal_apply, Pi.single_eq_of_ne hji, hji]
  have hZ : Z * X = hX.cfc abs := by
    have hUW : U * W = Z * U := by
      dsimp [W]
      rw [← mul_assoc U, ← mul_assoc U, hU, one_mul]
    calc
      Z * X = (Z * U * D) * star U :=
        (congrArg (Z * ·) hXrep).trans (by noncomm_ring)
      _ = U * (W * D) * star U := by rw [← hUW, mul_assoc U]
      _ = _ := by rw [hWD, cfc_eq_mul]
  have hzh : Z.IsHermitian := by
    have hh := hplus.isHermitian.sub (isHermitian_one : (1 : Matrix ι ι ℝ).IsHermitian)
    simpa using hh
  exact (hzh.commute_iff hX).mpr (hZ.symm ▸ cfc_hermitian hX abs)

private theorem sign_maximizes {X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    let Z := hX.cfc spectralSign
    (1 - Z).PosSemidef ∧ (1 + Z).PosSemidef ∧ (Z * X).trace = nuclearNorm hX := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [← cfc_one hX, cfc_sub]
    exact cfc_nonneg hX _ (fun i => by
      unfold spectralSign
      split
      · norm_num
      · split <;> norm_num)
  · rw [← cfc_one hX, cfc_add]
    exact cfc_nonneg hX _ (fun i => by
      unfold spectralSign
      split
      · norm_num
      · split <;> norm_num)
  · calc
      _ = (hX.cfc spectralSign * hX.cfc id).trace :=
        congrArg (fun M => (hX.cfc spectralSign * M).trace) (cfc_id hX).symm
      _ = _ := by rw [cfc_mul, trace_cfc]; simp [nuclearNorm, sign_mul_abs]

private theorem nuclearNorm_smul {X : Matrix ι ι ℝ} (hX : X.IsHermitian) {s : ℝ}
    (hs : 0 ≤ s) (hY : (s • X).IsHermitian) : nuclearNorm hY = s * nuclearNorm hX := by
  obtain ⟨hm, hp, he⟩ := sign_maximizes hX
  obtain ⟨hm', hp', he'⟩ := sign_maximizes hY
  apply le_antisymm
  · rw [← he', mul_smul_comm, trace_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (trace_mul_le_nuclearNorm hX hm' hp').1 hs
  · rw [← he, ← smul_eq_mul, ← trace_smul, ← mul_smul_comm]
    exact (trace_mul_le_nuclearNorm hY hm hp).1

end Spectral

section Graph

open D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation (averageDegree)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The degree and adjacency mixture shifted by its mean eigenvalue. -/
noncomputable def centredMatrix (α : ℝ) : Matrix V V ℝ :=
  α • G.degMatrix ℝ + (1 - α) • G.adjMatrix ℝ -
    (α * averageDegree G) • 1

private theorem hermitian_smul {M : Matrix V V ℝ} (h : M.IsHermitian) (t : ℝ) :
    (t • M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [h.isSymm.apply i j]

private theorem centredMatrix_hermitian (α : ℝ) : (centredMatrix G α).IsHermitian :=
  ((hermitian_smul (G.isHermitian_degMatrix ℝ) α).add
    (hermitian_smul (G.isHermitian_adjMatrix ℝ) (1 - α))).sub
    (hermitian_smul isHermitian_one _)

/-- The centred energy of the graph. -/
noncomputable def centredEnergy (α : ℝ) : ℝ :=
  nuclearNorm (centredMatrix_hermitian G α)

/-- Deletion retains the induced graph on every vertex other than `v`. -/
def deleteVertex (v : V) : SimpleGraph {u : V // u ≠ v} :=
  G.induce {u | u ≠ v}

instance (v : V) : DecidableRel (deleteVertex G v).Adj :=
  fun _ _ => inferInstanceAs (Decidable (G.Adj _ _))

/-- Total change in centred energy when deleting one vertex at a time. -/
noncomputable def totalCentredDeletionEnergy (α : ℝ) : ℝ :=
  ∑ v, (centredEnergy G α - centredEnergy (deleteVertex G v) α)

private theorem averageDegree_eq_sum :
    averageDegree G = (∑ u, (G.degree u : ℝ)) / Fintype.card V := by
  unfold averageDegree
  congr 1
  have h := G.sum_degrees_eq_twice_card_edges.symm
  have hEq : @SimpleGraph.fintypeEdgeSet _ G _ (fun a b => Classical.propDecidable (G.Adj a b)) =
      inferInstanceAs (Fintype G.edgeSet) := Subsingleton.elim _ _
  rw [hEq]
  exact_mod_cast h

private theorem deletion_card (v : V) :
    Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
  have h := Fintype.card_congr (Equiv.optionSubtypeNe v)
  rw [Fintype.card_option] at h
  omega

private theorem adj_sum (i : V) : ∑ j, G.adjMatrix ℝ i j = G.degree i := by
  simpa [Matrix.mulVec, dotProduct] using
    (G.adjMatrix_mulVec_const_apply (a := (1 : ℝ)) (v := i))

private theorem delete_degree (v u : V) (hu : u ≠ v) :
    ((deleteVertex G v).degree ⟨u, hu⟩ : ℝ) = G.degree u - G.adjMatrix ℝ u v := by
  have hs := adj_sum G u
  rw [Fintype.sum_eq_add_sum_subtype_ne _ v] at hs
  have hd := adj_sum (deleteVertex G v) ⟨u, hu⟩
  change (∑ j : {j : V // j ≠ v}, G.adjMatrix ℝ u j) = _ at hd
  linarith

private theorem regular_centre {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hn : 0 < Fintype.card V) (α : ℝ) :
    centredMatrix G α = (1 - α) • G.adjMatrix ℝ := by
  have hc : averageDegree G = r := by
    rw [averageDegree_eq_sum, Finset.sum_congr rfl (fun x _ => by rw [hreg x])]
    simp [ne_of_gt (show (0 : ℝ) < Fintype.card V by exact_mod_cast hn)]
  have hD : G.degMatrix ℝ = (r : ℝ) • (1 : Matrix V V ℝ) := by
    rw [← diagonal_one]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [SimpleGraph.degMatrix, hreg i]
    · simp [SimpleGraph.degMatrix, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  rw [centredMatrix, hc, hD, smul_smul, add_sub_cancel_left]

private theorem delete_average {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hn : 2 ≤ Fintype.card V) (v : V) :
    averageDegree (deleteVertex G v) =
      (r : ℝ) - r / ((Fintype.card V : ℝ) - 1) := by
  have ht : (1 : ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  have hcard : (Fintype.card {u : V // u ≠ v} : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [deletion_card, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  have hs : (∑ u : {u : V // u ≠ v}, G.adjMatrix ℝ (u : V) v) = r := by
    simp_rw [fun u : {u : V // u ≠ v} => (G.isSymm_adjMatrix (α := ℝ)).apply v u]
    have h := adj_sum G v
    rwa [Fintype.sum_eq_add_sum_subtype_ne _ v, G.adjMatrix_apply, if_neg (G.irrefl),
      zero_add, hreg v] at h
  have hdeg (u : {u : V // u ≠ v}) :
      ((deleteVertex G v).degree u : ℝ) = G.degree (u : V) - G.adjMatrix ℝ (u : V) v :=
    delete_degree G v u u.property
  rw [averageDegree_eq_sum]
  simp_rw [hdeg]
  rw [Finset.sum_sub_distrib, hs, hcard]
  simp_rw [hreg.degree_eq]
  simp [hcard]
  field_simp
  rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]

private noncomputable def paddedDeletion (α : ℝ) (v : V) : Matrix V V ℝ :=
  of fun i j => if hi : i ≠ v then if hj : j ≠ v then
    centredMatrix (deleteVertex G v) α ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

private theorem paddedDeletion_hermitian (α : ℝ) (v : V) :
    (paddedDeletion G α v).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  by_cases hi : i = v <;> by_cases hj : j = v <;>
    simp [paddedDeletion, hi, hj]
  exact (centredMatrix_hermitian (deleteVertex G v) α).isSymm.apply _ _

private theorem paddedDeletion_norm (α : ℝ) (v : V) :
    nuclearNorm (paddedDeletion_hermitian G α v) =
      centredEnergy (deleteVertex G v) α := by
  classical
  let e := Equiv.subtypeNeSumPUnit.{0} v
  let C := centredMatrix (deleteVertex G v) α
  have hB : reindex e.symm e.symm (paddedDeletion G α v) =
      fromBlocks C 0 0 (0 : Matrix PUnit.{1} PUnit.{1} ℝ) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [e, C, paddedDeletion, Equiv.subtypeNeSumPUnit, reindex_apply, i.2, j.2]
      | inr j => simp [e, C, paddedDeletion, Equiv.subtypeNeSumPUnit, reindex_apply, i.2]
    | inr i =>
      cases j <;> simp [e, C, paddedDeletion, Equiv.subtypeNeSumPUnit, reindex_apply]
  have hpoly : (paddedDeletion G α v).charpoly = C.charpoly * Polynomial.X := by
    rw [← charpoly_reindex e.symm (paddedDeletion G α v), hB, charpoly_fromBlocks_zero₁₂]
    simp [charpoly_zero]
  unfold centredEnergy
  rw [nuclearNorm_eq_roots, nuclearNorm_eq_roots, hpoly,
    Polynomial.roots_mul (mul_ne_zero C.charpoly_monic.ne_zero Polynomial.X_ne_zero)]
  simp [C]

private noncomputable def coordinate (i : V) : V → ℝ := Pi.single i 1

private theorem paddedDeletion_regular {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hn : 2 ≤ Fintype.card V) (α : ℝ) (v : V) :
    let A := G.adjMatrix ℝ
    let E := diagonal (coordinate v)
    let d := (r : ℝ) / ((Fintype.card V : ℝ) - 1)
    paddedDeletion G α v =
      (1 - α) • (A - E * A - A * E) +
        diagonal (fun i => if i = v then 0 else α * (d - A i v)) := by
  dsimp only
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : i = v
  · subst i
    by_cases hj : j = v
    · subst j; simp [paddedDeletion, coordinate]
    · simp [paddedDeletion, coordinate, diagonal_apply, hj, Ne.symm hj]
  by_cases hj : j = v
  · subst j
    simp [paddedDeletion, coordinate, Matrix.diagonal_mul, Matrix.mul_diagonal,
      diagonal_apply, hi, Ne.symm hi]
  have hval : (deleteVertex G v).adjMatrix ℝ ⟨i, hi⟩ ⟨j, hj⟩ = G.adjMatrix ℝ i j := rfl
  by_cases hij : i = j
  · subst j
    simp [paddedDeletion, hi, centredMatrix, SimpleGraph.degMatrix, coordinate,
      Matrix.diagonal_mul, Matrix.mul_diagonal, delete_degree G v i hi, hreg i,
      delete_average G hreg hn, hval]
    ring
  · have hsub : (⟨i, hi⟩ : {u : V // u ≠ v}) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
    simp [paddedDeletion, hi, hj, centredMatrix, SimpleGraph.degMatrix, coordinate,
      diagonal_apply, hij, hsub, Matrix.one_apply_ne hsub]
    rfl

private theorem sum_paddedDeletion {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hn : 2 ≤ Fintype.card V) (α : ℝ) :
    ∑ v, paddedDeletion G α v = ((Fintype.card V : ℝ) - 2) • ((1 - α) • G.adjMatrix ℝ) := by
  let A := G.adjMatrix ℝ
  let d := (r : ℝ) / ((Fintype.card V : ℝ) - 1)
  have hd : ∀ i : V, (∑ v, if i = v then 0 else α * (d - A i v)) = 0 := by
    intro i
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    have hh (v : {v : V // v ≠ i}) : i ≠ (v : V) := Ne.symm v.property
    simp only [ite_true, zero_add, hh, if_false]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, deletion_card, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    have hs := adj_sum G i
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, hreg i] at hs
    have hz : A i i = 0 := by simp [A]
    change A i i + _ = _ at hs
    rw [hz, zero_add] at hs
    rw [hs]
    have hn' : (1 : ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
    dsimp [d]
    field_simp
    <;> ring
  ext i j
  rw [Matrix.sum_apply]
  simp only [paddedDeletion_regular G hreg hn, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change (∑ _ : V, (1 - α) * A i j) -
    (∑ v : V, (1 - α) * (coordinate v i * A i j)) -
    (∑ v : V, (1 - α) * (A i j * coordinate v j)) +
    (∑ v : V, diagonal (fun k => if k = v then 0 else α * d - α * A k v) i j) = _
  have hsum (k : V) : ∑ v : V, coordinate v k = 1 := by
    simp [coordinate, Pi.single_apply, eq_comm]
  have hleft : (∑ v, (1 - α) * (coordinate v i * A i j)) = (1 - α) * A i j := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
  have hright : (∑ v, (1 - α) * (A i j * coordinate v j)) = (1 - α) * A i j := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one]
  rw [hleft, hright]
  by_cases hij : i = j
  · subst j
    have hh (v : V) : (if i = v then 0 else α * d - α * A i v) =
        (if i = v then 0 else α * (d - A i v)) := by
      split <;> ring
    simp only [diagonal_apply_eq, hh, hd]
    simp [A]
  · by_cases h : G.Adj i j
    · simp [diagonal_apply, hij, A, SimpleGraph.adjMatrix_apply, h]; ring
    · simp [diagonal_apply, hij, A, SimpleGraph.adjMatrix_apply, h]

private theorem adj_ones {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (r : ℝ) • (1 : V → ℝ) := by
  funext i
  simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) (v := i) hreg

private theorem padded_ones {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hn : 2 ≤ Fintype.card V) (α : ℝ) (v : V) :
    let A := G.adjMatrix ℝ
    let a := (1 - α) * r + α * ((r : ℝ) / ((Fintype.card V : ℝ) - 1))
    paddedDeletion G α v *ᵥ (1 : V → ℝ) =
      a • ((1 : V → ℝ) - coordinate v) - A *ᵥ coordinate v := by
  dsimp only
  rw [paddedDeletion_regular G hreg hn, add_mulVec, smul_mulVec,
    sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, adj_ones G hreg]
  have he : diagonal (coordinate v) *ᵥ (1 : V → ℝ) = coordinate v := by
    funext i
    rw [mulVec_diagonal, Pi.one_apply, mul_one]
  rw [he]
  funext i
  have hz : G.adjMatrix ℝ v v = 0 := by simp
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, Pi.one_apply,
    smul_eq_mul, mul_one, coordinate, Matrix.mulVec_single_one, col_apply]
  by_cases hi : i = v
  · subst i
    simp [hz]
  · simp [Pi.single_eq_of_ne hi, hi]
    ring

private theorem padded_column_zero (α : ℝ) (v : V) :
    paddedDeletion G α v *ᵥ coordinate v = 0 := by
  funext i
  simp [coordinate, col_apply, paddedDeletion]

private theorem common_sign {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (ha : α < 1)
    (he : totalCentredDeletionEnergy G α = 2 * centredEnergy G α) :
    ∀ v, Commute ((G.isHermitian_adjMatrix ℝ).cfc spectralSign) (paddedDeletion G α v) := by
  let A := G.adjMatrix ℝ
  let hA := G.isHermitian_adjMatrix ℝ
  let Z := hA.cfc spectralSign
  obtain ⟨hm, hp, ht⟩ := sign_maximizes hA
  have hE : centredEnergy G α = (1 - α) * nuclearNorm hA := by
    have hC := regular_centre G hreg (by omega) α
    let hY : ((1 - α) • A).IsHermitian := hermitian_smul hA _
    calc
      centredEnergy G α = nuclearNorm hY := by
        simp only [centredEnergy, nuclearNorm_eq_roots, hC, A]
      _ = _ := nuclearNorm_smul hA (sub_nonneg.mpr ha.le) hY
  have hsum : ∑ v, nuclearNorm (paddedDeletion_hermitian G α v) =
      ((Fintype.card V : ℝ) - 2) * centredEnergy G α := by
    simp only [totalCentredDeletionEnergy, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at he
    simp_rw [paddedDeletion_norm]
    linarith
  have htrace : ∑ v, (Z * paddedDeletion G α v).trace =
      ((Fintype.card V : ℝ) - 2) * centredEnergy G α := by
    rw [← Matrix.trace_sum, ← Finset.mul_sum, sum_paddedDeletion G hreg hn,
      mul_smul_comm, mul_smul_comm, trace_smul, trace_smul]
    change _ * ((1 - α) * (Z * A).trace) = _
    rw [ht, hE]
  have hb (v : V) := trace_mul_le_nuclearNorm (paddedDeletion_hermitian G α v) hm hp
  intro v
  apply (hb v).2
  have hh : ∑ w, (nuclearNorm (paddedDeletion_hermitian G α w) -
      (Z * paddedDeletion G α w).trace) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, htrace, sub_self]
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun w _ => sub_nonneg.mpr (hb w).1)).mp hh v (Finset.mem_univ v))).symm

private theorem sign_fixed_shift {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hr : 0 < r)
    (hc : ∀ v, Commute ((G.isHermitian_adjMatrix ℝ).cfc spectralSign) (paddedDeletion G α v)) :
    let A := G.adjMatrix ℝ
    let Z := (G.isHermitian_adjMatrix ℝ).cfc spectralSign
    let a := (1 - α) * r + α * ((r : ℝ) / ((Fintype.card V : ℝ) - 1))
    Z * (A + a • 1) = A + a • 1 := by
  dsimp only
  let A := G.adjMatrix ℝ
  let Z := (G.isHermitian_adjMatrix ℝ).cfc spectralSign
  let a := (1 - α) * r + α * ((r : ℝ) / ((Fintype.card V : ℝ) - 1))
  change Z * (A + a • 1) = A + a • 1
  have hZ1 : Z *ᵥ (1 : V → ℝ) = 1 := by
    simpa [spectralSign, show (0 : ℝ) < r by exact_mod_cast hr,
      not_lt_of_ge (show (0 : ℝ) ≤ r by positivity)] using
      cfc_mulVec_eigenvector (G.isHermitian_adjMatrix ℝ) spectralSign (adj_ones G hreg)
  apply Matrix.ext_of_mulVec_single
  intro v
  have hrow : paddedDeletion G α v *ᵥ (1 : V → ℝ) =
      a • (1 : V → ℝ) - (A + a • 1) *ᵥ coordinate v := by
    rw [padded_ones G hreg hn, add_mulVec, smul_mulVec, one_mulVec, smul_sub]
    abel
  have h := congrArg (fun M : Matrix V V ℝ => M *ᵥ (1 : V → ℝ)) (hc v).eq
  change (Z * paddedDeletion G α v) *ᵥ (1 : V → ℝ) =
    (paddedDeletion G α v * Z) *ᵥ (1 : V → ℝ) at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, hZ1, hrow, mulVec_sub, mulVec_smul, hZ1] at h
  rw [← mulVec_mulVec]
  exact sub_right_inj.mp h

private theorem complete_of_no_induced_path (hc : G.Connected)
    (h : ∀ ⦃v u w : V⦄, G.Adj v u → G.Adj u w → v ≠ w → G.Adj v w) : G = ⊤ := by
  apply le_antisymm le_top
  intro v w hvw
  have hp := hc v w
  obtain ⟨p⟩ := hp
  have step : ∀ {i j : V}, G.Walk i j → i = j ∨ G.Adj i j := by
    intro i j q
    induction q with
    | nil => exact Or.inl rfl
    | @cons i k j hik _ ih =>
      rcases ih with rfl | hkj
      · exact Or.inr hik
      · by_cases hij : i = j
        · exact Or.inl hij
        · exact Or.inr (h hik hkj hij)
  exact (step p).resolve_left ((SimpleGraph.top_adj v w).mp hvw)

private theorem cfc_smul {ι : Type u} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (t : ℝ) (f : ℝ → ℝ) :
    t • hX.cfc f = hX.cfc (fun x => t * f x) := by
  simp only [cfc_eq_mul]
  let U : Matrix ι ι ℝ := hX.eigenvectorUnitary
  let f' : ι → ℝ := fun i => f (hX.eigenvalues i)
  change t • (U * diagonal f' * star U) = U * diagonal (t • f') * star U
  rw [Matrix.diagonal_smul, mul_smul_comm, smul_mul_assoc]

private noncomputable def negativeIndicator (x : ℝ) : ℝ := if x < 0 then 1 else 0

private theorem shift_eigenvalue {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {a t : ℝ}
    (hfix : hA.cfc spectralSign * (A + a • 1) = A + a • 1)
    {x : ι → ℝ} (hx : x ≠ 0) (he : A *ᵥ x = t • x) :
    spectralSign t * (t + a) = t + a := by
  have h := congrArg (fun M : Matrix ι ι ℝ => M *ᵥ x) hfix
  change (_ * _) *ᵥ x = _ at h
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, he, ← add_smul,
    mulVec_smul, cfc_mulVec_eigenvector hA spectralSign he, smul_smul, mul_comm (t+a)] at h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact mul_right_cancel₀ hi (congrFun h i)

private theorem projector_entry {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hn : 2 ≤ Fintype.card V) (α a : ℝ) {P : Matrix V V ℝ}
    (hAP : G.adjMatrix ℝ * P = (-a) • P) (v u : V) (hu : u ≠ v)
    (hc : Commute P (paddedDeletion G α v)) :
    (α * ((r : ℝ) / ((Fintype.card V : ℝ) - 1)) - (1 - α) * a -
      α * G.adjMatrix ℝ u v) * P u v = (1 - α) * G.adjMatrix ℝ u v * P v v := by
  let A := G.adjMatrix ℝ
  let E := diagonal (coordinate v)
  have hz : paddedDeletion G α v *ᵥ (P *ᵥ coordinate v) = 0 := by
    rw [mulVec_mulVec, ← hc.eq, ← mulVec_mulVec, padded_column_zero, mulVec_zero]
  have h := congrFun hz u
  change (paddedDeletion G α v *ᵥ (P *ᵥ coordinate v)) u = 0 at h
  rw [paddedDeletion_regular G hreg hn, add_mulVec, smul_mulVec,
    sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at h
  have haction : A *ᵥ (P *ᵥ coordinate v) = (-a) • (P *ᵥ coordinate v) := by
    rw [mulVec_mulVec]
    change ((G.adjMatrix ℝ * P) *ᵥ _) = _
    rw [hAP, smul_mulVec]
  have hsel : E *ᵥ (P *ᵥ coordinate v) = (P v v) • coordinate v := by
    funext j
    change (diagonal (coordinate v) *ᵥ (P *ᵥ coordinate v)) j = _
    rw [mulVec_diagonal]
    by_cases hj : j = v
    · subst j; simp [coordinate, col_apply]
    · simp [coordinate, Pi.single_apply, hj]
  change ((1 - α) •
      (A *ᵥ (P *ᵥ coordinate v) - E *ᵥ (A *ᵥ (P *ᵥ coordinate v)) -
        A *ᵥ (E *ᵥ (P *ᵥ coordinate v))) + _) u = 0 at h
  rw [haction, hsel, mulVec_smul, hsel, mulVec_smul] at h
  simp [E, coordinate, mulVec_diagonal, col_apply, hu, Pi.single_apply] at h
  change (_ - _ - α * A u v) * _ = (1 - α) * A u v * _
  by_cases hj : G.Adj u v
  · simp [A, SimpleGraph.adjMatrix_apply, hj] at h ⊢
    linear_combination h
  · simp only [A, SimpleGraph.adjMatrix_apply, if_neg hj, mul_zero, sub_zero] at h ⊢
    linear_combination h

private theorem projector_path {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hn : 2 ≤ Fintype.card V) (α a : ℝ) {P : Matrix V V ℝ}
    (hAP : G.adjMatrix ℝ * P = (-a) • P) (hPA : P * G.adjMatrix ℝ = (-a) • P)
    {v u w : V} (hvu : G.Adj v u) (hvw : ¬ G.Adj v w) (hvw' : w ≠ v)
    (hc : Commute P (paddedDeletion G α v)) :
    (1 - α) * P v w + α * P u w = 0 := by
  let A := G.adjMatrix ℝ
  let E := diagonal (coordinate v)
  let D := diagonal (fun i => if i = v then 0
    else α * ((r : ℝ) / ((Fintype.card V : ℝ) - 1) - A i v))
  let s := 1 - α
  have h := hc.eq
  rw [paddedDeletion_regular G hreg hn] at h
  change P * (s • (A - E * A - A * E) + D) =
    (s • (A - E * A - A * E) + D) * P at h
  have hh := congrArg (fun M : Matrix V V ℝ => M u w) h
  have hzero : coordinate v u = 0 := Pi.single_eq_of_ne hvu.ne.symm _
  have hzero' : coordinate v w = 0  := Pi.single_eq_of_ne hvw' _
  have ha : A u v = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hvu.symm]
  have hb : A v w = 0 := by simp [A, SimpleGraph.adjMatrix_apply, hvw]
  have hb' : A w v = 0 := by
    simp [A, SimpleGraph.adjMatrix_apply, show ¬ G.Adj w v from fun h => hvw h.symm]
  have hpe : (P * (E * A)) u w = P u v * A v w := by
    change (P * (diagonal (coordinate v) * A)) u w = _
    rw [mul_apply]
    simp only [diagonal_mul]
    simp [coordinate, Pi.single_apply]
  have hep : ((A * E) * P) u w = A u v * P v w := by
    change ((A * diagonal (coordinate v)) * P) u w = _
    rw [mul_apply]
    simp only [mul_diagonal]
    simp [coordinate, Pi.single_apply]
  have hpA : P * A = (-a) • P := hPA
  have hAp : A * P = (-a) • P := hAP
  have he : s • ((P * A) - P * (E * A) - (P * A) * E) + P * D =
      s • ((A * P) - E * (A * P) - (A * E) * P) + D * P := by
    calc
      _ = P * (s • (A - E * A - A * E) + D) := by
        simp only [mul_add, mul_smul_comm, mul_sub, mul_assoc]
      _ = (s • (A - E * A - A * E) + D) * P := h
      _ = _ := by simp only [add_mul, smul_mul_assoc, sub_mul, mul_assoc]
  have hentry := congrArg (fun M : Matrix V V ℝ => M u w) he
  simp only [hpA, hAp, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, hpe, hep] at hentry
  change s * ((-a) * P u w - P u v * A v w - ((-a) • P * diagonal (coordinate v)) u w) +
    (P * D) u w = s * ((-a) * P u w - (diagonal (coordinate v) * ((-a) • P)) u w -
      A u v * P v w) + (D * P) u w at hentry
  simp only [D, mul_diagonal, diagonal_mul, hzero, hzero', ha, hb, hb',
    if_neg hvu.ne.symm, if_neg hvw', mul_zero, zero_mul, sub_zero, mul_one, one_mul] at hentry
  dsimp [s] at hentry
  linarith

private theorem order_two_complete (hc : G.Connected) (hn : Fintype.card V = 2) :
    G = ⊤ := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply le_antisymm le_top
  intro v w hvw
  have hw : v ≠ w := (SimpleGraph.top_adj v w).mp hvw
  have hd : G.degree v = 1 := by
    have hpos := hc.preconnected.degree_pos_of_nontrivial v
    have hlt := G.degree_lt_card_verts v
    omega
  have hu := (G.degree_eq_card_sub_one v).mp (by omega)
  exact hu hw

private theorem order_two_deletion_zero (hc : G.Connected) (hn : Fintype.card V = 2)
    (α : ℝ) (v : V) :
    centredEnergy (deleteVertex G v) α = 0 := by
  have hcard := deletion_card v
  have hs : Subsingleton {u : V // u ≠ v} :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hbot : deleteVertex G v = ⊥ := by
    rw [deleteVertex, order_two_complete G hc hn]
    exact Subsingleton.elim _ _
  have hz : centredMatrix (deleteVertex G v) α = 0 := by
    classical
    have hnAdj (i j : {u : V // u ≠ v}) : ¬ (deleteVertex G v).Adj i j := by
      rw [hbot]
      simp
    have hd : ∀ i, (deleteVertex G v).degree i = 0 := fun i =>
      (SimpleGraph.degree_eq_zero _ i).mpr (fun j => hnAdj i j)
    have ha : (deleteVertex G v).adjMatrix ℝ = 0 := by
      ext i j
      simp [SimpleGraph.adjMatrix_apply, show ¬ (deleteVertex G v).Adj i j from
        fun h => h.ne (Subsingleton.elim i j)]
    simp [centredMatrix, averageDegree_eq_sum, hd, ha, SimpleGraph.degMatrix]
  have hh : (centredMatrix_hermitian (deleteVertex G v) α).eigenvalues = 0 :=
    (centredMatrix_hermitian (deleteVertex G v) α).eigenvalues_eq_zero_iff.mpr hz
  simp [centredEnergy, nuclearNorm, hh]

/-- Kumar–Sharma, §4. Equality in (12) among connected regular graphs occurs exactly at order two. -/
theorem result (α : ℝ) (hα : 0 < α) (hα' : α < 1) (hc : G.Connected)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hn : 2 ≤ Fintype.card V) :
    totalCentredDeletionEnergy G α = 2 * centredEnergy G α ↔ Fintype.card V = 2 := by
  classical
  refine ⟨?_, ?_⟩
  · intro he
    by_contra htwo
    have hthree : 2 < Fintype.card V := by omega
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let A := G.adjMatrix ℝ
    let hA := G.isHermitian_adjMatrix ℝ
    let Z := hA.cfc spectralSign
    let s := 1 - α
    let d := (r : ℝ) / ((Fintype.card V : ℝ) - 1)
    let a := s * r + α * d
    let b := α * d - s * a
    let P := hA.cfc negativeIndicator
    have hs : 0 < s := sub_pos.mpr hα'
    have hr : 0 < r := by
      obtain ⟨v⟩ := hc.nonempty
      rw [← hreg v]
      exact hc.preconnected.degree_pos_of_nontrivial v
    have ha : 0 < a := by
      have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      have hn' : (1 : ℝ) < Fintype.card V := by
        exact_mod_cast (show 1 < Fintype.card V by omega)
      exact add_pos (mul_pos hs hr') (mul_pos hα (div_pos hr' (sub_pos.mpr hn')))
    have hcomm := common_sign G hreg hn hα' he
    have hfix : Z * (A + a • 1) = A + a • 1 := sign_fixed_shift G hreg hn hr hcomm
    have hspectrum (i : V) : 0 < hA.eigenvalues i ∨ hA.eigenvalues i = -a := by
      have hi := shift_eigenvalue hA hfix
        ((WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i))
        (hA.mulVec_eigenvectorBasis i)
      rcases lt_trichotomy (hA.eigenvalues i) 0 with hh | hh | hh
      · right
        simp [spectralSign, hh] at hi
        linarith
      · simp [hh, spectralSign] at hi
        linarith
      · exact Or.inl hh
    have hpRep : P = (1 / 2 : ℝ) • (1 - Z) := by
      change hA.cfc negativeIndicator = _
      rw [← cfc_one hA, cfc_sub, cfc_smul]
      apply cfc_congr
      intro i
      rcases hspectrum i with hi | hi
      · simp [negativeIndicator, spectralSign, hi, not_lt_of_ge hi.le]
      · simp [negativeIndicator, spectralSign, hi, neg_neg, ha, neg_lt_zero.mpr ha]
        <;> norm_num
    have hPB (v : V) : Commute P (paddedDeletion G α v) := by
      rw [hpRep]
      exact ((Commute.one_left _).sub_left (hcomm v)).smul_left _
    have hAP : A * P = (-a) • P := by
      change A * hA.cfc negativeIndicator = (-a) • hA.cfc negativeIndicator
      have hid : hA.cfc id = A := cfc_id hA
      conv_lhs => arg 1; rw [← hid]
      rw [cfc_mul, cfc_smul]
      apply cfc_congr
      intro i
      rcases hspectrum i with hi | hi
      · simp [negativeIndicator, not_lt_of_ge hi.le]
      · simp [hi]
    have hPA : P * A = (-a) • P := by
      change hA.cfc negativeIndicator * A = _
      calc
        _ = A * hA.cfc negativeIndicator := by
          have hid : hA.cfc id = A := cfc_id hA
          conv_lhs => arg 2; rw [← hid]
          conv_rhs => arg 1; rw [← hid]
          rw [cfc_mul, cfc_mul]
          congr 1
          funext x
          exact mul_comm _ _
        _ = _ := hAP
    have hP1 : P *ᵥ (1 : V → ℝ) = 0 := by
      change hA.cfc negativeIndicator *ᵥ (1 : V → ℝ) = 0
      simpa [negativeIndicator, not_lt_of_ge (show (0 : ℝ) ≤ r by positivity)] using
        cfc_mulVec_eigenvector hA negativeIndicator (adj_ones G hreg)
    have hPpsd : P.PosSemidef :=
      cfc_nonneg hA _ (fun i => by unfold negativeIndicator; split <;> norm_num)
    have hAs : Matrix.PosDef (A + (a+1) • P) := by
      change Matrix.PosDef (A + (a+1) • hA.cfc negativeIndicator)
      have hid : hA.cfc id = A := cfc_id hA
      conv => arg 1; arg 1; rw [← hid]
      rw [cfc_smul, cfc_add]
      apply cfc_pos
      intro i
      rcases hspectrum i with hi | hi
      · simpa [negativeIndicator, not_lt_of_ge hi.le] using hi
      · simp [negativeIndicator, hi, neg_lt_zero.mpr ha]
    have hpos {x : V → ℝ} (hx : x ≠ 0) (hPx : P *ᵥ x = 0) : 0 < x ⬝ᵥ (A *ᵥ x) := by
      simpa [add_mulVec, smul_mulVec, hPx] using hAs.dotProduct_mulVec_pos hx
    have hdiag (v : V) : 0 < P v v := by
      have hnon := hPpsd.diag_nonneg (i := v)
      by_contra! hnpos
      have hz : P v v = 0 := le_antisymm hnpos hnon
      have hx : coordinate v ≠ (0 : V → ℝ) := by
        intro hh
        simpa [coordinate] using congrFun hh v
      have hPx : P *ᵥ coordinate v = 0 := hPpsd.dotProduct_mulVec_zero_iff.mp (by
        simp [coordinate, col_apply, hz])
      simpa [A, coordinate, col_apply] using hpos hx hPx
    have hentry {u v : V} (hu : u ≠ v) :
        (b - α * A u v) * P u v = s * A u v * P v v :=
      projector_entry G hreg hn α a hAP v u hu (hPB v)
    have hEdge {u v : V} (huv : G.Adj u v) :
        (b - α) * P u v = s * P v v := by
      simpa [A, SimpleGraph.adjMatrix_apply, huv] using hentry huv.ne
    have hsame {u v : V} (huv : G.Adj u v) : P u u = P v v := by
      have h := hEdge huv
      have h' := hEdge huv.symm
      have hp : P v u = P u v := hPpsd.isHermitian.isSymm.apply _ _
      rw [hp] at h'
      exact mul_left_cancel₀ hs.ne' (h'.symm.trans h)
    have haOneOfComplete (hcomplete : G = ⊤) : a = 1 := by
      obtain ⟨v,w,hvw⟩ := exists_pair_ne V
      let x := coordinate v - coordinate w
      have hx : x ≠ 0 := by
        intro hh
        simpa [x, coordinate, Pi.single_eq_of_ne hvw] using congrFun hh v
      have hAentry (i j : V) : A i j = if i = j then 0 else 1 := by
        by_cases h : i = j
        · subst j; simp [A]
        · have hadj : G.Adj i j := hcomplete ▸ (SimpleGraph.top_adj i j).mpr h
          simp [A, SimpleGraph.adjMatrix_apply, hadj, h]
      have heig : A *ᵥ x = (-1 : ℝ) • x := by
        dsimp [x]
        rw [mulVec_sub]
        funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coordinate,
          Matrix.mulVec_single_one, col_apply, hAentry, Pi.single_apply]
        by_cases hiv : i = v <;> by_cases hiw : i = w <;> simp_all
      have hh := shift_eigenvalue hA hfix hx heig
      norm_num [spectralSign] at hh
      linarith
    have hcomplete : G = ⊤ := by
      apply complete_of_no_induced_path G hc
      intro v u w hvu huw hvw
      by_contra hnot
      have hAvu : A v u = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hvu]
      have hAuw : A u w = 1 := by simp [A, SimpleGraph.adjMatrix_apply, huw]
      have hAvw : A v w = 0 := by simp [A, SimpleGraph.adjMatrix_apply, hnot]
      have hHA : A.IsSymm := hA.isSymm
      have hHdiag (i : V) : A i i = 0 := by simp [A]
      by_cases hb : b = 0
      · have h := projector_path G hreg hn α a hAP hPA hvu hnot hvw.symm (hPB v)
        have h' := hEdge huw
        rw [hb, zero_sub] at h'
        have hpvw : P v w = P w w := by
          apply mul_left_cancel₀ hs.ne'
          dsimp [s] at h h' ⊢
          linarith
        have hvwDiag : P v v = P w w := (hsame hvu).trans (hsame huw)
        let x := coordinate v - coordinate w
        have hx : x ≠ 0 := by
          intro hh
          simpa [x, coordinate, Pi.single_eq_of_ne hvw] using congrFun hh v
        have hPv : P w v = P v w := hPpsd.isHermitian.isSymm.apply _ _
        have hxP : P *ᵥ x = 0 := hPpsd.dotProduct_mulVec_zero_iff.mp (by
          dsimp [x]
          rw [mulVec_sub]
          simp [sub_dotProduct, dotProduct_sub, coordinate, col_apply, hPv, hpvw, hvwDiag])
        have hh := hpos hx hxP
        have hAwv : A w v = A v w := hHA.apply _ _
        dsimp [x] at hh
        rw [mulVec_sub] at hh
        simp [sub_dotProduct, dotProduct_sub, coordinate, col_apply, hAwv, hAvw, hHdiag] at hh
      · have hv (i j : V) (hij : i ≠ j) (hnadj : ¬ G.Adj i j) : P i j = 0 := by
          have hh := hentry hij
          simp [A, SimpleGraph.adjMatrix_apply, hnadj] at hh
          exact hh.resolve_left hb
        have hrow : (∑ j, P v j) = 0 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hP1 v
        rw [Fintype.sum_eq_add_sum_subtype_ne _ v] at hrow
        have hdp := congrArg (fun M : Matrix V V ℝ => M v v) hPA
        change (P * A) v v = (-a) * P v v at hdp
        rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ v, hHdiag v,
          mul_zero, zero_add] at hdp
        have hh : ∑ j : {j : V // j ≠ v}, P v j * A j v =
            ∑ j : {j : V // j ≠ v}, P v j := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : G.Adj v j
          · simp [A, SimpleGraph.adjMatrix_apply, hj.symm]
          · simp [hv v j (Ne.symm j.property) hj]
        rw [hh] at hdp
        have ha1 : a = 1 := mul_right_cancel₀ (hdiag v).ne' (by linarith)
        have hpsd : (A + 1).PosSemidef := by
          have hid : hA.cfc id = A := cfc_id hA
          conv => arg 1; arg 1; rw [← hid]
          rw [← cfc_one hA, cfc_add]
          apply cfc_nonneg
          intro i
          rcases hspectrum i with hi | hi
          · simpa using (show 0 ≤ hA.eigenvalues i + 1 by linarith)
          · simp [hi, ha1]
        have hh := hpsd.dotProduct_mulVec_nonneg (coordinate v - coordinate u + coordinate w)
        have hAuv : A u v = A v u := hHA.apply _ _
        have hAwu : A w u = A u w := hHA.apply _ _
        have hAwv : A w v = A v w := hHA.apply _ _
        simp only [mulVec_add, mulVec_sub, add_mulVec, one_mulVec, add_dotProduct,
          sub_dotProduct, dotProduct_add, dotProduct_sub, coordinate,
          Matrix.mulVec_single_one, col_apply, single_dotProduct, one_mul, Pi.single_apply,
          hAuv, hAwu, hAwv, hAvu, hAuw, hAvw, hHdiag] at hh
        simp [hvu.ne, huw.ne, hvw, hvu.ne.symm, huw.ne.symm, hvw.symm] at hh
        norm_num [hAuv, hAwu, hAwv, hAvu, hAuw, hAvw, hHdiag] at hh
    have ha1 := haOneOfComplete hcomplete
    have hrN : r = Fintype.card V - 1 := by
      obtain ⟨v⟩ := hc.nonempty
      have huv : G.IsUniversal v := by
        intro w hvw
        exact hcomplete ▸ (SimpleGraph.top_adj v w).mpr hvw
      exact (hreg v).symm.trans ((G.degree_eq_card_sub_one v).mpr huv)
    have hrR : (r : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [hrN, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    have hnR : (2 : ℝ) < Fintype.card V := by exact_mod_cast hthree
    have hd1 : d = 1 := by
      dsimp [d]
      rw [hrR, div_self (by linarith)]
    dsimp [a] at ha1
    rw [hrR, hd1] at ha1
    nlinarith [mul_pos hs (show 0 < (Fintype.card V : ℝ) - 2 by linarith)]
  · intro htwo
    simp [totalCentredDeletionEnergy, order_two_deletion_zero G hc htwo, htwo, two_mul]

end Graph

end D5.S3.Combinatorics.SpectralGraph.KumarSharmaCentredEnergy
