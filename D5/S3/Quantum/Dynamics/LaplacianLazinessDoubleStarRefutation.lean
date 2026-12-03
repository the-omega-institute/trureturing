/- GID: D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.claim; result=D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.result; claim=D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.claim
   digest: A connected and co-connected graph on nineteen vertices beats the double star. -/

/-
admission_basis: open-problem-resolution (#13090; Refuted)
proof_shape: result: content
Direct frozen dependency: D5/S3/Quantum/Dynamics/LaplacianPeakTransferTrees.lapIdempotent
statement_id: sha256:eaa12760074ad3f2e25fbb0d69c7cc50dd9a77cb4cda1a9af1cf193e798d8975.
escape_witness: A polynomial kernel evaluated in the two eigenvalue variables
  is the equality indicator on the roots of an annihilator. Applied to the
  two Laplacians it yields their distinct-eigenspace traces by integer arithmetic.
-/

import D5.S3.Quantum.Dynamics.LaplacianPeakTransferTrees
import Lean.Elab.Tactic.Omega
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An exact Laplacian average-mixing trace comparison at order nineteen. -/

open Matrix Finset
open scoped BigOperators Matrix
open D5.S3.Quantum.Dynamics.LaplacianPeakTransferTrees (lapIdempotent specProj specProj_eigenvector)

namespace D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation

set_option autoImplicit false

noncomputable section

/-- The matrix of orthogonal projection onto the real eigenspace at θ. -/
private def spectralProjector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm
    (Module.End.eigenspace (Matrix.toEuclideanLin A) θ).starProjection.toLinearMap

/-- The unnormalized trace of the average mixing matrix for the real Laplacian. -/
def laziness {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ := by
  classical
  let A := G.lapMatrix ℝ
  let hA : A.IsHermitian := G.isHermitian_lapMatrix ℝ
  exact Matrix.trace (∑ θ ∈ univ.image hA.eigenvalues,
    lapIdempotent G θ ⊙ lapIdempotent G θ)

end

/-- With labels 0 through n-1, the large centre is n-3 and the small centre n-2. -/
def doubleStar (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j =>
    (i.val < n - 3 ∧ j.val = n - 3) ∨
    (i.val = n - 3 ∧ j.val = n - 2) ∨
    (i.val = n - 2 ∧ j.val = n - 1)

instance doubleStarDecidable (n : ℕ) : DecidableRel (doubleStar n).Adj := by
  unfold doubleStar
  infer_instance

/-- Mohan–Tamon–Xu–Zhan, arXiv:2608.20739v1, Section 8(i). -/
def claim : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → Gᶜ.Connected → laziness G ≤ laziness (doubleStar n)

private def rival : SimpleGraph (Fin 19) :=
  SimpleGraph.fromRel fun i j =>
    (i.val < 14 ∧ (j = 14 ∨ j = 15)) ∨
    (i = 14 ∧ (j = 15 ∨ j = 16)) ∨
    (i = 15 ∧ (j = 16 ∨ j = 18)) ∨ (i = 16 ∧ j = 17)

private instance rivalDecidable : DecidableRel rival.Adj := by
  unfold rival
  infer_instance

private theorem rival_connected : rival.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable rival).mpr ⟨15, fun i => ?_⟩
  fin_cases i
  all_goals first
    | exact SimpleGraph.Reachable.refl _
    | apply SimpleGraph.Adj.reachable
      decide
    | apply SimpleGraph.Reachable.trans (v := 16)
      all_goals exact SimpleGraph.Adj.reachable (by decide)

private theorem rival_compl_connected : rivalᶜ.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable rivalᶜ).mpr ⟨17, fun i => ?_⟩
  fin_cases i
  all_goals first
    | exact SimpleGraph.Reachable.refl _
    | apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.compl_adj]
      decide
    | apply SimpleGraph.Reachable.trans (v := 0)
      all_goals
        apply SimpleGraph.Adj.reachable
        rw [SimpleGraph.compl_adj]
        decide

noncomputable section

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- The intrinsic projection acts as the identity on the eigenvectors at θ. -/
private theorem projector_eigenbasis (hA : A.IsHermitian) (θ : ℝ) (j : Fin n) :
    Matrix.toEuclideanLin (spectralProjector A θ) (hA.eigenvectorBasis j) =
      (if hA.eigenvalues j = θ then 1 else 0 : ℝ) • hA.eigenvectorBasis j := by
  classical
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin n)) := Matrix.toEuclideanLin A
  let E := Module.End.eigenspace T θ
  have hj : hA.eigenvectorBasis j ∈ Module.End.eigenspace T (hA.eigenvalues j) := by
    rw [Module.End.mem_eigenspace_iff]
    apply WithLp.ofLp_injective 2
    simpa only [T, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using
      hA.mulVec_eigenvectorBasis j
  rw [spectralProjector, LinearEquiv.apply_symm_apply]
  change E.starProjection (hA.eigenvectorBasis j) = _
  split_ifs with he
  · rw [one_smul]
    apply E.starProjection_eq_self_iff.mpr
    simpa only [he] using hj
  · rw [zero_smul]
    apply E.starProjection_apply_eq_zero_iff.mpr
    rw [E.mem_orthogonal']
    intro w hw
    have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).orthogonalFamily_eigenspaces he
      ⟨hA.eigenvectorBasis j, hj⟩ ⟨w, hw⟩
    exact h

private theorem conjugated_entry (hA : A.IsHermitian) (f : Fin n → ℝ) (u v : Fin n) :
    Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary (diagonal f) u v =
      ∑ j, f j * (hA.eigenvectorBasis j u * hA.eigenvectorBasis j v) := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, star_eq_conjTranspose, conjTranspose_apply,
    star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply]
  apply sum_congr rfl
  intro j _
  ring

open Classical in
private theorem projector_eq_sum (hA : A.IsHermitian) (θ : ℝ) :
    spectralProjector A θ = ∑ j ∈ univ.filter (fun j => hA.eigenvalues j = θ),
      vecMulVec ⇑(hA.eigenvectorBasis j) ⇑(hA.eigenvectorBasis j) := by
  classical
  change spectralProjector A θ = specProj hA θ
  apply Matrix.toEuclideanLin.injective
  apply hA.eigenvectorBasis.toBasis.ext
  intro j
  change Matrix.toEuclideanLin (spectralProjector A θ) (hA.eigenvectorBasis j) =
    Matrix.toEuclideanLin (specProj hA θ) (hA.eigenvectorBasis j)
  rw [projector_eigenbasis hA]
  apply WithLp.ofLp_injective 2
  change (⇑((if hA.eigenvalues j = θ then 1 else 0 : ℝ) • hA.eigenvectorBasis j)) =
    specProj hA θ *ᵥ ⇑(hA.eigenvectorBasis j)
  rw [specProj_eigenvector hA _ _ _ (hA.mulVec_eigenvectorBasis j)]
  by_cases he : hA.eigenvalues j = θ
  · simp [he]
  · simp [he, Ne.symm he]

open Classical in
private theorem projector_diag (hA : A.IsHermitian) (θ : ℝ) (v : Fin n) :
    spectralProjector A θ v v =
      ∑ j ∈ univ.filter (fun j => hA.eigenvalues j = θ), (hA.eigenvectorBasis j v)^2 := by
  simp only [projector_eq_sum hA, Matrix.sum_apply, Matrix.vecMulVec_apply, pow_two]

private theorem pow_diag (hA : A.IsHermitian) (k : ℕ) (v : Fin n) :
    (A^k) v v = ∑ j, (hA.eigenvalues j)^k * (hA.eigenvectorBasis j v)^2 := by
  let U := (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary).toAlgEquiv.toAlgHom
  have hA' : A = U (diagonal hA.eigenvalues) := hA.spectral_theorem
  calc
    (A^k) v v = (U (diagonal (fun j => (hA.eigenvalues j)^k))) v v := by
      have hpow : (hA.eigenvalues ^ k) = (fun j => (hA.eigenvalues j)^k) := by
        funext j
        simp only [Pi.pow_apply]
      rw [← hpow, ← Matrix.diagonal_pow, map_pow, ← hA']
    _ = _ := by simpa only [U, AlgEquiv.toAlgHom_apply, StarAlgEquiv.coe_toAlgEquiv, pow_two] using
      conjugated_entry hA (fun j => (hA.eigenvalues j)^k) v v

/-- Evaluate ascending integer coefficients in a ring. -/
def polynomial {R : Type*} [Ring R] {d : ℕ} (c : Fin d → ℤ) (x : R) : R :=
  ∑ k, (c k : R) * x^k.val

/-- Evaluate integer coefficients in two commuting variables. -/
def pairPolynomial {R : Type*} [CommRing R] {d : ℕ}
    (K : Matrix (Fin d) (Fin d) ℤ) (x y : R) : R :=
  ∑ r, ∑ s, (K r s : R) * x^r.val * y^s.val

/-- Contract a coefficient matrix against pairs of diagonal matrix moments. -/
def momentSum {R : Type*} [CommRing R] {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (K : Matrix (Fin d) (Fin d) ℤ) : R :=
  ∑ v, ∑ r, ∑ s, (K r s : R) * (A^r.val) v v * (A^s.val) v v

private theorem roots_of_annihilator (hA : A.IsHermitian) {d : ℕ} (c : Fin d → ℤ)
    (hz : polynomial c A = 0) (j : Fin n) :
    polynomial c (hA.eigenvalues j) = 0 := by
  let U := (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary).toAlgEquiv
  let D := Matrix.diagonalRingHom (Fin n) ℝ
  let F := U.toRingEquiv.toRingHom.comp D
  have hd : F hA.eigenvalues = A := hA.spectral_theorem.symm
  have hfun : polynomial c hA.eigenvalues = 0 := by
    have hF : Function.Injective F := U.injective.comp Matrix.diagonal_injective
    apply hF
    calc
      F (polynomial c hA.eigenvalues) = polynomial c A := by
        simp only [polynomial, map_sum, map_mul, map_intCast, map_pow, hd]
      _ = F 0 := by rw [hz, map_zero]
  have hj := congrFun hfun j
  simpa only [polynomial, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply,
    Pi.intCast_apply, Pi.zero_apply] using hj

open Classical in
private theorem pairSum_eq_grouped {I : Type*} [Fintype I]
    (l w : I → ℝ) :
    (∑ i, ∑ j, (if l i = l j then 1 else 0 : ℝ) * w i * w j) =
      ∑ θ ∈ univ.image l, (∑ j ∈ univ.filter (fun j => l j = θ), w j)^2 := by
  classical
  let fiber := fun θ => ∑ j ∈ univ.filter (fun j => l j = θ), w j
  calc
    _ = ∑ i, w i * fiber (l i) := by
      apply sum_congr rfl
      intro i _
      dsimp only [fiber]
      rw [Finset.mul_sum, Finset.sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : l i = l j
      · simp [h]
      · have hn : l j ≠ l i := Ne.symm h
        simp [h, hn]
    _ = ∑ θ ∈ univ.image l, ∑ j ∈ univ.filter (fun j => l j = θ), w j * fiber (l j) :=
      (Finset.sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem l hi) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro θ _
      rw [pow_two]
      change (∑ j ∈ univ.filter (fun j => l j = θ), w j * fiber (l j)) =
        (∑ j ∈ univ.filter (fun j => l j = θ), w j) * fiber θ
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hj).2]

private theorem momentSum_eq {d : ℕ} (hA : A.IsHermitian)
    (K : Matrix (Fin d) (Fin d) ℤ) :
    momentSum A K =
      ∑ v, ∑ i, ∑ j, pairPolynomial K (hA.eigenvalues i) (hA.eigenvalues j) *
        (hA.eigenvectorBasis i v)^2 * (hA.eigenvectorBasis j v)^2 := by
  classical
  unfold momentSum
  apply sum_congr rfl
  intro v _
  let f := fun (r s : Fin d) (i j : Fin n) =>
    (K r s : ℝ) * ((hA.eigenvalues i)^r.val * (hA.eigenvectorBasis i v)^2) *
      ((hA.eigenvalues j)^s.val * (hA.eigenvectorBasis j v)^2)
  calc
    _ = ∑ r, ∑ s, ∑ i, ∑ j, f r s i j := by
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      rw [pow_diag hA r.val, pow_diag hA s.val, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp only [f]
      ring
    _ = ∑ i, ∑ j, ∑ r, ∑ s, f r s i j := by
      calc
        _ = ∑ r, ∑ i, ∑ s, ∑ j, f r s i j := by
          apply sum_congr rfl
          intro r _
          rw [Finset.sum_comm]
        _ = ∑ i, ∑ r, ∑ s, ∑ j, f r s i j := Finset.sum_comm
        _ = ∑ i, ∑ r, ∑ j, ∑ s, f r s i j := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro r _
          rw [Finset.sum_comm]
        _ = _ := by
          apply sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    _ = _ := by
      simp only [pairPolynomial, Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      dsimp only [f]
      ring

open Classical in
private theorem trace_of_pairPolynomial {d : ℕ} (hA : A.IsHermitian)
    (K : Matrix (Fin d) (Fin d) ℤ) (scale : ℝ)
    (hK : ∀ i j, pairPolynomial K (hA.eigenvalues i) (hA.eigenvalues j) =
      if hA.eigenvalues i = hA.eigenvalues j then scale else 0) :
    momentSum A K =
      scale * (∑ θ ∈ univ.image hA.eigenvalues, ∑ v, (spectralProjector A θ v v)^2) := by
  classical
  rw [momentSum_eq hA]
  calc
    _ = ∑ v, scale * (∑ i, ∑ j, (if hA.eigenvalues i = hA.eigenvalues j then 1 else 0 : ℝ) *
        (hA.eigenvectorBasis i v)^2 * (hA.eigenvectorBasis j v)^2) := by
      apply sum_congr rfl
      intro v _
      simp only [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [hK]
      split_ifs <;> ring
    _ = _ := by
      simp only [pairSum_eq_grouped, projector_diag hA]
      rw [← Finset.mul_sum]
      apply congrArg (scale * ·)
      exact Finset.sum_comm

end

/-- Integer coefficients, in ascending degree, of the annihilator. -/
private def rivalQ : Fin 8 → ℤ := ![0, 1292, -4532, 5431, -2718, 567, -42, 1]
private def rivalB : Fin 7 → ℤ := ![724457122940427175936, -53671803795714288163282, 113725321108337307000629, -72785138346012344295632, 17072158920901613240485, -1320438465650420335896, 32090932372092107347]
private def rivalW : Fin 6 → ℤ := ![-5082414367130055667712, 65849518515820681890585, -59404042447351673349038, 15975348599805213242433, -1293057771672972163218, 32090932372092107347]
private def rivalScale : ℤ := 935998602839031911309312
private def rivalKernel : Matrix (Fin 7) (Fin 7) ℤ :=
  !![935998602839031911309312, -3283239681166015961341952, 3934526634689459992508416, -1969074460152081064194048, 410767188707222208755712, -30427199163497941389312, 724457122940427175936;
    -3283239681166015961341952, 100242026564894813303689772, -199422242131628431249022046, 124233500579653773129849568, -28756333453713156255992574, 2213478731918197527341456, -53671803795714288163282;
    3934526634689459992508416, -199422242131628431249022046, 412013472534905743102461443, -260490731996647845477824176, 60711508674017745634417427, -4684699184835559751693096, 113725321108337307000629;
    -1969074460152081064194048, 124233500579653773129849568, -260490731996647845477824176, 165822619599062635920871168, -38782571320077126123065264, 2996415277928023532415616, -72785138346012344295632;
    410767188707222208755712, -28756333453713156255992574, 60711508674017745634417427, -38782571320077126123065264, 9087377636441395766805283, -702592658836533752626856, 17072158920901613240485;
    -30427199163497941389312, 2213478731918197527341456, -4684699184835559751693096, 2996415277928023532415616, -702592658836533752626856, 54335015823243042482368, -1320438465650420335896;
    724457122940427175936, -53671803795714288163282, 113725321108337307000629, -72785138346012344295632, 17072158920901613240485, -1320438465650420335896, 32090932372092107347]
private def rivalOffDiagonal : Fin 8 → ℤ := ![0, 0, 2, 39, 690, 12093, 211884, 3715072]
private def rivalEntries (k : Fin 8) : Matrix (Fin 6) (Fin 6) ℤ :=
  ![!![1, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0;
      0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 1],
    !![2, -1, -1, 0, 0, 0;
      -1, 16, -1, -1, 0, 0;
      -1, -1, 17, -1, 0, -1;
      0, -1, -1, 3, -1, 0;
      0, 0, 0, -1, 1, 0;
      0, 0, -1, 0, 0, 1],
    !![6, -17, -18, 2, 0, 1;
      -17, 272, -18, -18, 1, 1;
      -18, -18, 306, -19, 1, -18;
      2, -18, -19, 12, -4, 1;
      0, 1, 1, -4, 2, 0;
      1, 1, -18, 1, 0, 2],
    !![47, -288, -324, 41, -2, 19;
      -288, 4626, -323, -309, 19, 19;
      -324, -323, 5509, -346, 20, -324;
      41, -309, -346, 77, -16, 20;
      -2, 19, 20, -16, 6, -1;
      19, 19, -324, 20, -1, 20],
    !![706, -4879, -5834, 737, -43, 343;
      -4879, 78680, -5795, -5249, 328, 342;
      -5834, -5795, 99182, -6244, 366, -5833;
      737, -5249, -6244, 902, -93, 366;
      -43, 328, 366, -93, 22, -21;
      343, 342, -5833, 366, -21, 344],
    !![12125, -82643, -105055, 12967, -780, 6177;
      -82643, 1338230, -103982, -88960, 5577, 6137;
      -105055, -103982, 1785642, -112485, 6610, -105015;
      12967, -88960, -112485, 14292, -995, 6610;
      -780, 5577, 6610, -995, 115, -387;
      6177, 6137, -105015, 6610, -387, 6177],
    !![211948, -1399534, -1891770, 227379, -13747, 111232;
      -1399534, 22761624, -1866099, -1506705, 94537, 110119;
      -1891770, -1866099, 32148166, -2025725, 119095, -1890657;
      227379, -1506705, -2025725, 245316, -15287, 119095;
      -13747, 94537, 119095, -15287, 1110, -6997;
      111232, 110119, -1890657, 119095, -6997, 111192],
    !![3715200, -23694593, -34065607, 3987188, -241126, 2003002;
      -23694593, 387152264, -33495245, -25510177, 1601242, 1976218;
      -34065607, -33495245, 578786083, -36478337, 2144820, -34038823;
      3987188, -25510177, -36478337, 4283665, -260603, 2144820;
      -241126, 1601242, 2144820, -260603, 16397, -126092;
      2003002, 1976218, -34038823, 2144820, -126092, 2001849]] k
private def rivalMoment : ℤ := 15070895257842947968155648

/-- Integer coefficients, in ascending degree, of the annihilator. -/
private def starQ : Fin 6 → ℤ := ![0, 19, -74, 76, -22, 1]
private def starB : Fin 5 → ℤ := ![6649088, -103881947, 152762565, -49955069, 2321155]
private def starW : Fin 4 → ℤ := ![-51792896, 129899637, -48844728, 2321155]
private def starScale : ℤ := 126332672
private def starKernel : Matrix (Fin 5) (Fin 5) ℤ :=
  !![126332672, -492032512, 505330688, -146279936, 6649088;
    -492032512, 5290106031, -7092161597, 2247949977, -103881947;
    505330688, -7092161597, 10161229811, -3292892907, 152762565;
    -146279936, 2247949977, -3292892907, 1075366303, -49955069;
    6649088, -103881947, 152762565, -49955069, 2321155]
private def starOffDiagonal : Fin 6 → ℤ := ![0, 0, 1, 19, 343, 6176]
private def starEntries (k : Fin 6) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![1, 0, 0, 0;
      0, 1, 0, 0;
      0, 0, 1, 0;
      0, 0, 0, 1],
    !![1, -1, 0, 0;
      -1, 17, -1, 0;
      0, -1, 2, -1;
      0, 0, -1, 1],
    !![2, -18, 1, 0;
      -18, 306, -19, 1;
      1, -19, 6, -3;
      0, 1, -3, 2],
    !![20, -324, 20, -1;
      -324, 5509, -345, 20;
      20, -345, 34, -9;
      -1, 20, -9, 5],
    !![344, -5833, 365, -21;
      -5833, 99182, -6219, 365;
      365, -6219, 422, -43;
      -21, 365, -43, 14],
    !![6177, -105015, 6584, -386;
      -105015, 1785641, -111985, 6584;
      6584, -111985, 7106, -465;
      -386, 6584, -465, 57]] k
private def starMoment : ℤ := 2032509040

private def expandPower {d t : ℕ} (twins : ℕ) (off : Fin d → ℤ)
    (entries : Fin d → Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ)
    (k : Fin d) : Matrix (Fin 19) (Fin 19) ℤ := fun i j =>
  if i.val < twins ∧ j.val < twins ∧ i ≠ j then off k
  else entries k (slot i) (slot j)
where
  slot (i : Fin 19) : Fin (t + 1) := if i.val < twins then 0 else Fin.ofNat (t + 1) (i.val - twins + 1)

private def rivalPower (k : Fin 8) : Matrix (Fin 19) (Fin 19) ℤ :=
  expandPower 14 rivalOffDiagonal rivalEntries k

private def starPower (k : Fin 6) : Matrix (Fin 19) (Fin 19) ℤ :=
  expandPower 16 starOffDiagonal starEntries k

/-- The identity row and successive products certify a finite table of matrix powers. -/
theorem matrix_pow_eq_table {n d : ℕ} {L : Matrix (Fin n) (Fin n) ℤ}
    (table : Fin (d + 1) → Matrix (Fin n) (Fin n) ℤ)
    (hzero : table 0 = 1)
    (hstep : ∀ k : Fin d, table k.succ = table k.castSucc * L)
    (k : ℕ) (hk : k < d+1) : L^k = table ⟨k, hk⟩ := by
  induction k with
  | zero => simpa using hzero.symm
  | succ k ih =>
      have hkd : k < d := by omega
      rw [pow_succ, ih (by omega)]
      exact (hstep ⟨k, hkd⟩).symm

private theorem pow_eq_table {d : ℕ} {L : Matrix (Fin 19) (Fin 19) ℤ}
    (table : Fin (d + 1) → Matrix (Fin 19) (Fin 19) ℤ)
    (hzero : table 0 = 1)
    (hstep : ∀ k : Fin d, table k.succ = table k.castSucc * L)
    (k : ℕ) (hk : k < d+1) : L^k = table ⟨k, hk⟩ :=
  matrix_pow_eq_table table hzero hstep k hk

private theorem lapMatrix_intCast {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Int.castRingHom ℝ).mapMatrix (G.lapMatrix ℤ) = G.lapMatrix ℝ := by
  ext i j
  change ((G.lapMatrix ℤ i j : ℤ) : ℝ) = G.lapMatrix ℝ i j
  by_cases h : i = j
  · subst j
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply]
  · by_cases ha : G.Adj i j <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
        h, ha]

private theorem cast_polynomial {d n : ℕ} (c : Fin d → ℤ)
    (L : Matrix (Fin n) (Fin n) ℤ) :
    (Int.castRingHom ℝ).mapMatrix (polynomial c L) =
      polynomial c ((Int.castRingHom ℝ).mapMatrix L) := by
  simp only [polynomial, map_sum, map_mul, map_intCast, map_pow]

private theorem cast_momentSum {d n : ℕ} (K : Matrix (Fin d) (Fin d) ℤ)
    (L : Matrix (Fin n) (Fin n) ℤ) :
    ((momentSum L K : ℤ) : ℝ) = momentSum ((Int.castRingHom ℝ).mapMatrix L) K := by
  simp only [momentSum, Int.cast_sum, Int.cast_mul, Int.cast_id]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  let f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  change (K r s : ℝ) * f (L^r.val) v v * f (L^s.val) v v =
    (K r s : ℝ) * (f L ^ r.val) v v * (f L ^ s.val) v v
  simp only [map_pow]

/-- An integer annihilator and an equality kernel on its roots determine
the Laplacian average-mixing trace by contracting diagonal matrix moments. -/
theorem laziness_of_integer_certificate {n d e b w : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (K : Matrix (Fin d) (Fin d) ℤ)
    (q : Fin e → ℤ) (B : Fin b → ℤ) (W : Fin w → ℤ) (scale moment : ℤ)
    (hq : polynomial q (G.lapMatrix ℤ) = 0)
    (hoff : ∀ x y : ℝ, (x-y) * pairPolynomial K x y =
      polynomial q x * polynomial B y - polynomial q y * polynomial B x)
    (hdiag : ∀ x : ℝ, pairPolynomial K x x = (scale : ℝ) + polynomial q x * polynomial W x)
    (hmoment : momentSum (G.lapMatrix ℤ) K = moment) :
    (scale : ℝ) * laziness G = (moment : ℝ) := by
  classical
  let A := G.lapMatrix ℝ
  let hA : A.IsHermitian := G.isHermitian_lapMatrix ℝ
  have hzero : polynomial q A = 0 := by
    have h := congrArg ((Int.castRingHom ℝ).mapMatrix) hq
    rw [cast_polynomial, lapMatrix_intCast, map_zero] at h
    exact h
  have hroots (j : Fin n) := roots_of_annihilator hA q hzero j
  have hK (i j : Fin n) : pairPolynomial K (hA.eigenvalues i) (hA.eigenvalues j) =
      if hA.eigenvalues i = hA.eigenvalues j then (scale : ℝ) else 0 := by
    by_cases h : hA.eigenvalues i = hA.eigenvalues j
    · rw [ite_eq_left h, h, hdiag, hroots, zero_mul, add_zero]
    · rw [ite_eq_right h]
      have he := hoff (hA.eigenvalues i) (hA.eigenvalues j)
      simp only [hroots, zero_mul, sub_self] at he
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)
  have hproj (θ : ℝ) : lapIdempotent G θ = spectralProjector A θ :=
    (projector_eq_sum hA θ).symm
  have htrace : laziness G =
      ∑ θ ∈ univ.image hA.eigenvalues, ∑ v, (spectralProjector A θ v v)^2 := by
    unfold laziness
    rw [Matrix.trace_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.hadamard_apply, pow_two, hproj]
  rw [htrace, ← trace_of_pairPolynomial hA K _ hK]
  change momentSum (G.lapMatrix ℝ) K = (moment : ℝ)
  rw [← lapMatrix_intCast G, ← cast_momentSum, hmoment]

-- Finite matrix equality is checked by the computable quantifier on Fin.
private local instance finiteForall {k : ℕ} {p : Fin k → Prop} [DecidablePred p] :
    Decidable (∀ i, p i) := Fintype.decidableForallFintype

-- The tables store one twin representative and a second entry for unequal twins.
-- The recursion checks every full-matrix entry through the annihilator degree.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem rival_pow (k : ℕ) (hk : k < 8) :
    (rival.lapMatrix ℤ)^k = rivalPower ⟨k, hk⟩ := by
  refine pow_eq_table rivalPower ?_ ?_ k hk
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · have hL : rival.lapMatrix ℤ = rivalPower 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [hL]
    intro p
    fin_cases p
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem star_pow (k : ℕ) (hk : k < 6) :
    ((doubleStar 19).lapMatrix ℤ)^k = starPower ⟨k, hk⟩ := by
  refine pow_eq_table starPower ?_ ?_ k hk
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · have hL : (doubleStar 19).lapMatrix ℤ = starPower 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [hL]
    intro p
    fin_cases p
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem rival_annihilator : polynomial rivalQ (rival.lapMatrix ℤ) = 0 := by
  have hp (i : Fin 8) := rival_pow i.val i.isLt
  unfold polynomial
  simp_rw [hp]
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem star_annihilator : polynomial starQ ((doubleStar 19).lapMatrix ℤ) = 0 := by
  have hp (i : Fin 6) := star_pow i.val i.isLt
  unfold polynomial
  simp_rw [hp]
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

-- In the moment contraction only the diagonal entries of powers are needed.
private theorem rival_moment : momentSum (rival.lapMatrix ℤ) rivalKernel = rivalMoment := by
  have hp (i : Fin 7) := rival_pow i.val (by omega)
  unfold momentSum
  simp_rw [hp]
  decide +kernel

private theorem star_moment : momentSum ((doubleStar 19).lapMatrix ℤ) starKernel = starMoment := by
  have hp (i : Fin 5) := star_pow i.val (by omega)
  unfold momentSum
  simp_rw [hp]
  decide +kernel

private theorem rival_off (x y : ℝ) :
    (x-y) * pairPolynomial rivalKernel x y =
      polynomial rivalQ x * polynomial rivalB y - polynomial rivalQ y * polynomial rivalB x := by
  simp only [pairPolynomial, polynomial, rivalKernel, rivalQ, rivalB,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num only [Int.cast_ofNat, Int.cast_neg]
  ring

private theorem star_off (x y : ℝ) :
    (x-y) * pairPolynomial starKernel x y =
      polynomial starQ x * polynomial starB y - polynomial starQ y * polynomial starB x := by
  simp only [pairPolynomial, polynomial, starKernel, starQ, starB,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num only [Int.cast_ofNat, Int.cast_neg]
  ring

private theorem rival_diag (x : ℝ) :
    pairPolynomial rivalKernel x x = (rivalScale : ℝ) + polynomial rivalQ x * polynomial rivalW x := by
  simp only [pairPolynomial, polynomial, rivalKernel, rivalQ, rivalScale, rivalW,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num only [Int.cast_ofNat, Int.cast_neg]
  ring

private theorem star_diag (x : ℝ) :
    pairPolynomial starKernel x x = (starScale : ℝ) + polynomial starQ x * polynomial starW x := by
  simp only [pairPolynomial, polynomial, starKernel, starQ, starScale, starW,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num only [Int.cast_ofNat, Int.cast_neg]
  ring

private theorem rival_trace : laziness rival = (47862967811734962 : ℝ) / 2972595206392903 := by
  have h := laziness_of_integer_certificate rival rivalKernel rivalQ rivalB rivalW
    rivalScale rivalMoment rival_annihilator rival_off rival_diag rival_moment
  apply (mul_left_cancel₀ (show (rivalScale : ℝ) ≠ 0 by norm_num [rivalScale]))
  rw [h]
  norm_num [rivalScale, rivalMoment]

private theorem star_trace : laziness (doubleStar 19) = (6685885 : ℝ) / 415568 := by
  have h := laziness_of_integer_certificate (doubleStar 19) starKernel starQ starB starW
    starScale starMoment star_annihilator star_off star_diag star_moment
  apply (mul_left_cancel₀ (show (starScale : ℝ) ≠ 0 by norm_num [starScale]))
  rw [h]
  norm_num [starScale, starMoment]

/-- A strict counterexample to the proposed maximum, on nineteen vertices. -/
theorem result : ¬ claim := by
  intro h
  have hbound := h 19 (by decide) rival rival_connected rival_compl_connected
  rw [rival_trace, star_trace] at hbound
  have hle := sub_nonpos.mpr hbound
  have hgap :
      (47862967811734962 : ℝ) / 2972595206392903 - 6685885 / 415568 =
        (44011374218449901 : ℝ) / 3421926439696082864 := by norm_num
  rw [hgap] at hle
  exact (not_le_of_gt (by norm_num : (0 : ℝ) < 44011374218449901 / 3421926439696082864)) hle

end D5.S3.Quantum.Dynamics.LaplacianLazinessDoubleStarRefutation
