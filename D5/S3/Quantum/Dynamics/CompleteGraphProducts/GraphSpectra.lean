/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/GraphSpectra
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/GraphSpectra
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Tensor and Cartesian complete graph products have explicit adjacency return amplitudes. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.PairFloor
import Mathlib.Combinatorics.SimpleGraph.Prod

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix Kronecker Matrix.Norms.L2Operator
open D5.S3.Quantum.Dynamics.ProjectionProbabilityFlow (hamiltonianPropagator)

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

/-- The direct product joins vertices adjacent in both coordinates. -/
def tensorGraph {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm.symm _ _ h := ⟨G.symm.symm _ _ h.1, H.symm.symm _ _ h.2⟩
  loopless := ⟨fun _ hx => G.irrefl hx.1⟩

def complete (a : ℕ) : SimpleGraph (Fin (a + 1)) := ⊤

open scoped Classical in
theorem tensorGraph_adjMatrix {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    (tensorGraph G H).adjMatrix ℂ = G.adjMatrix ℂ ⊗ₖ H.adjMatrix ℂ := by
  ext x y
  simp only [SimpleGraph.adjMatrix_apply, Matrix.kroneckerMap_apply]
  have he : (tensorGraph G H).Adj x y ↔ G.Adj x.1 y.1 ∧ H.Adj x.2 y.2 := Iff.rfl
  by_cases h : G.Adj x.1 y.1 <;> by_cases k : H.Adj x.2 y.2 <;> simp [he, h, k]

open scoped Classical in
theorem boxProd_adjMatrix {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.boxProd H).adjMatrix ℂ = G.adjMatrix ℂ ⊗ₖ (1 : Matrix W W ℂ) +
      (1 : Matrix V V ℂ) ⊗ₖ H.adjMatrix ℂ := by
  ext x y
  simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.boxProd_adj, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;> simp [h₁, h₂]

open scoped Classical

theorem complete_adjMatrix (a : ℕ) : (complete a).adjMatrix ℂ = clique a := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  have he : (complete a).Adj i j ↔ i ≠ j := Iff.rfl
  by_cases hij : i = j <;> simp [he, clique, hij]

/-- Use the paper's positive sign in the adjacency exponential. -/
def amplitude {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) (t : ℝ) : ℂ :=
  hamiltonianPropagator (G.adjMatrix ℂ) (-t) u u

def SedentaryAt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → C ≤ ‖amplitude G u t‖

private theorem diag_from_projections {V S : Type} [Fintype V] [DecidableEq V] [Fintype S]
    (A : Matrix V V ℂ) (P : S → Matrix V V ℂ) (e : S → ℂ)
    (hs : ∑ s, P s = 1) (hp : ∀ s, A * P s = e s • P s) (u : V) (t : ℝ) :
    hamiltonianPropagator A (-t) u u = ∑ s, phase t (e s) * P s u u := by
  have he : (Pi.single u 1 : V → ℂ) = ∑ s, (P s).col u := by
    funext v
    have h := congrArg (fun M : Matrix V V ℂ => M v u) hs
    simpa [Matrix.sum_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm
  have h := congrFun (congrArg ((hamiltonianPropagator A (-t)).mulVec) he) u
  simpa only [Matrix.mulVec_single_one, Matrix.mulVec_sum, exp_col_of_eigenmatrix _ _ _ (hp _),
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using h

private theorem tensor_sum {V W S T : Type} [DecidableEq V] [DecidableEq W]
    [Fintype S] [Fintype T] (P : S → Matrix V V ℂ) (Q : T → Matrix W W ℂ)
    (hP : ∑ s, P s = 1) (hQ : ∑ r, Q r = 1) :
    ∑ sr : S × T, P sr.1 ⊗ₖ Q sr.2 = 1 := by
  let B : Matrix V V ℂ →ₗ[ℂ] Matrix W W ℂ →ₗ[ℂ] Matrix (V × W) (V × W) ℂ :=
    Matrix.kroneckerBilinear
  rw [Fintype.sum_prod_type]
  have h (s : S) : ∑ r, P s ⊗ₖ Q r = P s ⊗ₖ (∑ r, Q r) := by
    classical
    exact (map_sum (B (P s)) _ _).symm
  simp_rw [h, hQ]
  have hk : ∑ s, P s ⊗ₖ (1 : Matrix W W ℂ) =
      (∑ s, P s) ⊗ₖ (1 : Matrix W W ℂ) := by
    classical
    exact (map_sum (B.flip (1 : Matrix W W ℂ)) _ _).symm
  rw [hk, hP, Matrix.one_kronecker_one]

private theorem tensor_eigen {V W : Type} [Fintype V] [Fintype W]
    (A P : Matrix V V ℂ) (B Q : Matrix W W ℂ) (e f : ℂ)
    (hP : A * P = e • P) (hQ : B * Q = f • Q) :
    (A ⊗ₖ B) * (P ⊗ₖ Q) = (e * f) • (P ⊗ₖ Q) := by
  rw [← Matrix.mul_kronecker_mul, hP, hQ,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

private theorem box_eigen {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (A P : Matrix V V ℂ) (B Q : Matrix W W ℂ) (e f : ℂ)
    (hP : A * P = e • P) (hQ : B * Q = f • Q) :
    (A ⊗ₖ (1 : Matrix W W ℂ) + (1 : Matrix V V ℂ) ⊗ₖ B) * (P ⊗ₖ Q) =
      (e + f) • (P ⊗ₖ Q) := by
  rw [add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,
    one_mul, hP, hQ, Matrix.smul_kronecker, Matrix.kronecker_smul, add_smul]

theorem complete_amplitude (a : ℕ) (u : Fin (a + 1)) (t : ℝ) :
    amplitude (complete a) u t = (phase t a + a * phase t (-1)) / ((a : ℂ) + 1) := by
  unfold amplitude
  rw [complete_adjMatrix]
  rw [diag_from_projections _ _ _ (projector_sum a) (clique_mul_proj a)]
  simp only [Fintype.sum_bool, proj_diag, eig, wt, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem pair_amplitude (a b : ℕ) (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    amplitude (tensorGraph (complete a) (complete b)) u t =
      (phase t ((a : ℂ) * b) + b * phase t (-(a : ℂ)) +
        a * phase t (-(b : ℂ)) + (a : ℂ) * b * phase t 1) /
        (((a : ℂ) + 1) * ((b : ℂ) + 1)) := by
  unfold amplitude
  rw [tensorGraph_adjMatrix, complete_adjMatrix, complete_adjMatrix]
  exact direct_diag a b u t

/-- Three complete-graph tensor factors yield eight projected eigenvalue terms. -/
theorem triple_amplitude (a b c : ℕ)
    (u : (Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) (t : ℝ) :
    amplitude (tensorGraph (tensorGraph (complete a) (complete b)) (complete c)) u t =
      (phase t ((a : ℂ) * b * c) +
        a * phase t (-((b : ℂ) * c)) + b * phase t (-((a : ℂ) * c)) +
        c * phase t (-((a : ℂ) * b)) + (a : ℂ) * b * phase t c +
        (a : ℂ) * c * phase t b + (b : ℂ) * c * phase t a +
        (a : ℂ) * b * c * phase t (-1)) / (((a : ℂ) + 1) * (b + 1) * (c + 1)) := by
  let P (s : Bool × Bool) := proj a s.1 ⊗ₖ proj b s.2
  have hs : ∑ s, P s = 1 := tensor_sum _ _ (projector_sum a) (projector_sum b)
  have hp (s : Bool × Bool) :=
    tensor_eigen _ _ _ _ _ _ (clique_mul_proj a s.1) (clique_mul_proj b s.2)
  unfold amplitude
  rw [tensorGraph_adjMatrix, tensorGraph_adjMatrix, complete_adjMatrix, complete_adjMatrix,
    complete_adjMatrix]
  rw [diag_from_projections _ _ (fun s : (Bool × Bool) × Bool =>
    (eig a s.1.1 * eig b s.1.2) * eig c s.2) (tensor_sum P _ hs (projector_sum c))
    (fun s => tensor_eigen _ _ _ _ _ _ (hp s.1) (clique_mul_proj c s.2))]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, P, Matrix.kroneckerMap_apply, proj_diag,
    eig, wt, Bool.false_eq_true, ite_false, ite_true, mul_one, one_mul, neg_mul, mul_neg,
    neg_neg]
  have ha : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have hb : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  have hc : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
  field_simp
  ring

/-- Cartesian adjacency adds the eigenvalues of the two projections and hence
multiplies the return amplitudes at the same time. -/
theorem box_amplitude {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (u : V × W) (t : ℝ)
    {S T : Type} [Fintype S] [Fintype T]
    (P : S → Matrix V V ℂ) (Q : T → Matrix W W ℂ) (e : S → ℂ) (f : T → ℂ)
    (hP : ∑ s, P s = 1) (hQ : ∑ r, Q r = 1)
    (he : ∀ s, (G.adjMatrix ℂ) * P s = e s • P s)
    (hf : ∀ r, (H.adjMatrix ℂ) * Q r = f r • Q r) :
    amplitude (G.boxProd H) u t = amplitude G u.1 t * amplitude H u.2 t := by
  unfold amplitude
  rw [boxProd_adjMatrix, diag_from_projections _ _ (fun sr : S × T => e sr.1 + f sr.2)
    (tensor_sum P Q hP hQ) (fun sr => box_eigen _ _ _ _ _ _ (he sr.1) (hf sr.2)),
    diag_from_projections _ _ _ hP he, diag_from_projections _ _ _ hQ hf,
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [phase_add, Matrix.kroneckerMap_apply]
  ring

theorem box_pair_amplitude (a b : ℕ) (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    amplitude ((complete a).boxProd (complete b)) u t =
      amplitude (complete a) u.1 t * amplitude (complete b) u.2 t :=
  box_amplitude _ _ _ _ (proj a) (proj b) (eig a) (eig b)
    (projector_sum a) (projector_sum b)
    (by simpa only [complete_adjMatrix] using clique_mul_proj a)
    (by simpa only [complete_adjMatrix] using clique_mul_proj b)

theorem box_triple_amplitude (a b c : ℕ)
    (u : (Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) (t : ℝ) :
    amplitude (((complete a).boxProd (complete b)).boxProd (complete c)) u t =
      amplitude (complete a) u.1.1 t * amplitude (complete b) u.1.2 t *
        amplitude (complete c) u.2 t := by
  let P (s : Bool × Bool) := proj a s.1 ⊗ₖ proj b s.2
  have he (s : Bool × Bool) :
      (((complete a).boxProd (complete b)).adjMatrix ℂ) * P s =
        (eig a s.1 + eig b s.2) • P s := by
    rw [boxProd_adjMatrix, complete_adjMatrix, complete_adjMatrix]
    exact box_eigen _ _ _ _ _ _ (clique_mul_proj a s.1) (clique_mul_proj b s.2)
  rw [box_amplitude _ _ _ _ P (proj c) _ (eig c)
    (tensor_sum _ _ (projector_sum a) (projector_sum b)) (projector_sum c)
    he (by simpa only [complete_adjMatrix] using clique_mul_proj c), box_pair_amplitude]


end D5.S3.Quantum.Dynamics.CompleteGraphProducts
