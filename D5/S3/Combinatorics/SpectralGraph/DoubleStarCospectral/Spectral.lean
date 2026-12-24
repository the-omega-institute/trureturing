/- GID: D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Adjacency spectra determine rank and all walk traces, and preserve bipartiteness of the selected double star. -/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral
/-- The double star with `a` leaves at one centre and `b` leaves at the other, written `P2(a,b)`
in the edition. Its vertex set is `Fin (a + b + 2)`: vertices `0` and `1` are the two adjacent
centres, vertices `2` to `a + 1` are the leaves of vertex `0`, and vertices `a + 2` to `a + b + 1`
are the leaves of vertex `1`. -/
def doubleStar (a b : ℕ) : SimpleGraph (Fin (a + b + 2)) :=
  SimpleGraph.fromRel fun u v =>
    (u.val = 0 ∧ v.val = 1) ∨
      (u.val = 0 ∧ 2 ≤ v.val ∧ v.val < a + 2) ∨
      (u.val = 1 ∧ a + 2 ≤ v.val)

/-- The integer adjacency matrix of a simple graph on `Fin n`, with entry `1` for adjacent
vertices and `0` otherwise. Adjacency is decided classically, so no decidability instance is
needed. -/
noncomputable def adjacencyInt {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => @ite ℤ (G.Adj i j) (Classical.propDecidable _) 1 0

/-- Two graphs on the same vertex set are cospectral when their adjacency matrices have the same
characteristic polynomial, equivalently the same eigenvalues with multiplicities. -/
def AreCospectral {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  (adjacencyInt G).charpoly = (adjacencyInt H).charpoly


end D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

namespace D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

open Matrix

noncomputable def realAdj {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (adjacencyInt G).map (Int.castRingHom ℝ)

lemma realAdj_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    realAdj G = G.adjMatrix ℝ := by
  ext i j
  by_cases h : G.Adj i j <;> simp [realAdj,adjacencyInt,SimpleGraph.adjMatrix_apply,h]

lemma realAdj_hermitian {n : ℕ} (G : SimpleGraph (Fin n)) : (realAdj G).IsHermitian := by
  classical
  rw [realAdj_eq G]
  ext i j
  by_cases h : G.Adj i j
  · simp [Matrix.conjTranspose_apply,SimpleGraph.adjMatrix_apply,h,G.adj_comm]
  · simp [Matrix.conjTranspose_apply,SimpleGraph.adjMatrix_apply,h,G.adj_comm]

lemma real_charpoly_eq {n : ℕ} {G H : SimpleGraph (Fin n)} (h : AreCospectral G H) :
    (realAdj G).charpoly = (realAdj H).charpoly := by
  unfold realAdj
  rw [Matrix.charpoly_map,Matrix.charpoly_map,h]

/-- Real adjacency matrices of cospectral graphs have the same rank. -/
theorem rank_eq_of_cospectral {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : AreCospectral G H) : (realAdj G).rank = (realAdj H).rank := by
  let hG := realAdj_hermitian G
  let hH := realAdj_hermitian H
  have he := (hG.eigenvalues_eq_eigenvalues_iff hH).mpr (real_charpoly_eq h)
  rw [hG.rank_eq_rank_diagonal,hH.rank_eq_rank_diagonal,he]

private theorem trace_pow_eigs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) (m : ℕ) :
    (A^m).trace = ((diagonal (RCLike.ofReal ∘ h.eigenvalues) : Matrix (Fin n) (Fin n) ℝ)^m).trace := by
  conv_lhs => rw [h.spectral_theorem]
  rw [← map_pow,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle]
  simp

/-- Cospectral simple graphs have the same closed-walk traces in every length. -/
theorem trace_pow_eq_of_cospectral {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : AreCospectral G H) (m : ℕ) : (realAdj G ^ m).trace = (realAdj H ^ m).trace := by
  let hG := realAdj_hermitian G
  let hH := realAdj_hermitian H
  have he := (hG.eigenvalues_eq_eigenvalues_iff hH).mpr (real_charpoly_eq h)
  rw [trace_pow_eigs hG m,trace_pow_eigs hH m,he]

/-- A binary-colorable graph has zero trace at every odd power. -/
theorem odd_trace_zero_of_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (color : Fin n → Bool) (proper : ∀ {u v}, G.Adj u v → color u ≠ color v)
    (m : ℕ) (hm : m % 2 = 1) : (realAdj G ^ m).trace = 0 := by
  classical
  rw [realAdj_eq]
  simp only [Matrix.trace,Matrix.diag_apply]
  apply Finset.sum_eq_zero
  intro v _
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  have hz : IsEmpty {p : G.Walk v v // p.length = m} := ⟨fun p => by
    let c : G.Coloring Bool := SimpleGraph.Coloring.mk color proper
    have hh := Nat.even_iff.mp ((c.even_length_iff_congr p.val).2 Iff.rfl)
    rw [p.property,hm] at hh
    omega⟩
  have hc : Fintype.card {p : G.Walk v v // p.length = m} = 0 :=
    @Fintype.card_of_isEmpty _ _ hz
  exact_mod_cast hc

/-- A zero odd-power trace forbids a closed walk of that odd length. -/
theorem even_closed_walk_of_odd_trace_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (htrace : ∀ m : ℕ, m % 2 = 1 → (realAdj G ^ m).trace = 0)
    (v : Fin n) (w : G.Walk v v) : w.length % 2 = 0 := by
  classical
  by_contra h
  have hm : w.length % 2 = 1 := by omega
  have hz := htrace w.length hm
  rw [realAdj_eq] at hz
  simp only [Matrix.trace,Matrix.diag_apply] at hz
  simp only [SimpleGraph.adjMatrix_pow_apply_eq_card_walk] at hz
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => by positivity)).mp hz v (Finset.mem_univ v)
  let z : {p : G.Walk v v // p.length = w.length} := ⟨w,rfl⟩
  have hpos : 0 < Fintype.card {p : G.Walk v v // p.length = w.length} := Fintype.card_pos_iff.mpr ⟨z⟩
  exact (ne_of_gt hpos) (by exact_mod_cast hzero)

/-- A finite graph with only even closed walks has a proper Boolean coloring. -/
theorem coloring_of_even_closed {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ v (w : G.Walk v v), w.length % 2 = 0) :
    ∃ color : Fin n → Bool, ∀ {u v}, G.Adj u v → color u ≠ color v := by
  obtain ⟨c⟩ := (SimpleGraph.two_colorable_iff_forall_loop_even (G := G)).2
    (fun v w => Nat.even_iff.mpr (h v w))
  refine ⟨fun v => finTwoEquiv (c v), ?_⟩
  intro u v huv he
  exact c.valid huv (finTwoEquiv.injective he)

def starColor (i : Fin 40) : Bool := decide (i.val = 0 ∨ 6 ≤ i.val)

lemma starColor_proper {u v : Fin 40} (h : (doubleStar 4 34).Adj u v) :
    starColor u ≠ starColor v := by
  simp only [doubleStar,SimpleGraph.fromRel_adj] at h
  intro heq
  have hh : (u.val=0 ∨ 6≤u.val) ↔ (v.val=0 ∨ 6≤v.val) :=
    decide_eq_decide.mp heq
  omega

theorem cospectral_star_coloring (G : SimpleGraph (Fin 40))
    (h : AreCospectral G (doubleStar 4 34)) :
    ∃ color : Fin 40 → Bool, ∀ {u v}, G.Adj u v → color u ≠ color v := by
  apply coloring_of_even_closed G
  apply even_closed_walk_of_odd_trace_zero G
  intro m hm
  rw [trace_pow_eq_of_cospectral h]
  exact odd_trace_zero_of_coloring _ starColor starColor_proper m hm


end D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral
