/- GID: D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/PhaseGauge
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/HellingerReadout/PhaseGauge
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Diagonal conjugation removes the phases on a spanning forest of the readout support. -/

import D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Diagonal phase reduction along a spanning forest and the eight-label count. -/

open Matrix Unitary
open scoped ComplexOrder ComplexConjugate MatrixOrder Norms.Frobenius

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.PhaseGauge

attribute [local instance 102] instDecidableEqFin

open RHLinalg

open Optimum

variable {ι : Type}

private def gauge (parent : ι → Option ι) (height : ι → ℕ)
    (decreases : ∀ i j, parent i = some j → height j < height i)
    (M : Matrix ι ι ℂ) (i : ι) : ℂ :=
  match _path : parent i with
  | none => 1
  | some j => gauge parent height decreases M j * phaseOf (M j i)
termination_by height i
decreasing_by exact decreases _ _ (by assumption)

private theorem gauge_unit (parent : ι → Option ι) (height : ι → ℕ)
    (decreases : ∀ i j, parent i = some j → height j < height i)
    (M : Matrix ι ι ℂ) (i : ι) : ‖gauge parent height decreases M i‖ = 1 := by
  rw [gauge]
  split
  · exact norm_one
  · rename_i j path
    rw [norm_mul, norm_phase, gauge_unit parent height decreases M j, mul_one]
termination_by height i
decreasing_by exact decreases _ _ (by assumption)

theorem gauge_on_forest_edges (parent : ι → Option ι) (height : ι → ℕ)
    (decreases : ∀ i j, parent i = some j → height j < height i)
    (M : Matrix ι ι ℂ) :
    ∃ u : ι → ℂ, (∀ i, ‖u i‖ = 1) ∧
      ∀ i j, parent i = some j → u j * M j i * conj (u i) = (‖M j i‖ : ℂ) := by
  let u := gauge parent height decreases M
  refine ⟨u, gauge_unit parent height decreases M, fun i j h => ?_⟩
  have next : u i = u j * phaseOf (M j i) := by
    unfold u
    rw [gauge.eq_def parent height decreases M i, h]
  have prod : u j * conj (u j) = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
      gauge_unit parent height decreases M, one_pow, Complex.ofReal_one]
  have align : M j i * conj (phaseOf (M j i)) = ↑‖M j i‖ := by
    have eq := congrArg conj (phase_alignment (M j i))
    simpa [map_mul, Complex.conj_conj, Complex.conj_ofReal, mul_comm] using eq
  rw [next, map_mul]
  calc
    u j * M j i * (conj (u j) * conj (phaseOf (M j i))) =
      (u j * conj (u j)) * (M j i * conj (phaseOf (M j i))) := by ring
    _ = ↑‖M j i‖ := by rw [prod, align, one_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def supportGraph {s : Matrix ι ι ℝ} (sym : sᵀ = s) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ s i j ≠ 0
  symm := ⟨by
    intro i j h
    have e : s j i = s i j := congrFun (congrFun sym i) j
    exact ⟨h.1.symm, e ▸ h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem shorter_walk_neighbor {G : SimpleGraph ι} {i r : ι} (hne : i ≠ r)
    (w : G.Walk i r) (length : w.length = G.dist i r) :
    ∃ j, G.Adj i j ∧ G.dist j r < G.dist i r := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons h tail =>
    rw [← length, SimpleGraph.Walk.length_cons]
    exact ⟨_, h, Nat.lt_succ_of_le (G.dist_le tail)⟩

omit [Fintype ι] in
private theorem support_forest (G : SimpleGraph ι) :
    ∃ (root : ι → ι) (parent : ι → Option ι) (height : ι → ℕ),
      (∀ i, G.Reachable i (root i)) ∧
      (∀ i j, G.Reachable i j → root i = root j) ∧
      (∀ i, parent i = none ↔ i = root i) ∧
      (∀ i j, parent i = some j → G.Adj i j ∧ height j < height i) := by
  classical
  have existsRepresentative (c : G.ConnectedComponent) :
      ∃ v, G.connectedComponentMk v = c := c.exists_rep
  let representative (c : G.ConnectedComponent) := (existsRepresentative c).choose
  let root (i : ι) := representative (G.connectedComponentMk i)
  let height (i : ι) := G.dist i (root i)
  have inComponent (i : ι) : G.Reachable i (root i) :=
    SimpleGraph.ConnectedComponent.exact ((existsRepresentative _).choose_spec.symm)
  have sameRoot (i j : ι) (h : G.Reachable i j) : root i = root j :=
    congrArg representative (SimpleGraph.ConnectedComponent.sound h)
  have next (i : ι) (hne : i ≠ root i) : ∃ j, G.Adj i j ∧ height j < height i := by
    obtain ⟨walk, shortest⟩ := (inComponent i).exists_walk_length_eq_dist
    obtain ⟨j, h, closer⟩ := shorter_walk_neighbor hne walk shortest
    have hroot := sameRoot _ _ h.reachable
    refine ⟨j, h, ?_⟩
    unfold height
    rwa [← hroot]
  let parent (i : ι) := if h : i = root i then none else some (next i h).choose
  refine ⟨root, parent, height, inComponent, sameRoot, fun i => ?_, fun i j hj => ?_⟩
  · by_cases h : i = root i
    · dsimp only [parent]
      rw [dite_eq_left h]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · dsimp only [parent]
      rw [dite_eq_right h]
      exact ⟨fun eq => False.elim (Option.some_ne_none _ eq), fun eq => False.elim (h eq)⟩
  · by_cases h : i = root i
    · dsimp only [parent] at hj
      rw [dite_eq_left h] at hj
      cases hj
    · have e : (next i h).choose = j := by
        simpa only [parent, dite_eq_right h, Option.some.injEq] using hj
      rw [← e]
      exact (next i h).choose_spec

private def gaugeMatrix (u : ι → ℂ) (unit : ∀ i, ‖u i‖ = 1) : unitaryGroup ι ℂ :=
  ⟨diagonal u, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    change u i * conj (u i) = 1
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, unit i, one_pow,
      Complex.ofReal_one]⟩

private theorem diagonal_gauge_entry (u : ι → ℂ) (unit : ∀ i, ‖u i‖ = 1)
    (M : Matrix ι ι ℂ) (i j : ι) :
    conjStarAlgAut ℂ _ (gaugeMatrix u unit) M i j = u i * M i j * conj (u j) := by
  rw [conjStarAlgAut_apply]
  change (diagonal u * M * (diagonal u)ᴴ) i j = _
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  rfl

private theorem conjugate_lift {s : Matrix ι ι ℝ} {M : Matrix ι ι ℂ}
    (h : PhaseLift s M) (u : ι → ℂ) (unit : ∀ i, ‖u i‖ = 1) :
    PhaseLift s (conjStarAlgAut ℂ _ (gaugeMatrix u unit) M) := by
  let N : Matrix ι ι ℂ := (conjStarAlgAut ℂ _ (gaugeMatrix u unit)) M
  change PhaseLift s N
  have adjoint : N.IsHermitian := by
    let f : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ := conjStarAlgAut ℂ _ (gaugeMatrix u unit)
    exact (IsSelfAdjoint.map f h.1.isSelfAdjoint).isHermitian
  have entry (i j : ι) : N i j = u i * M i j * conj (u j) :=
    diagonal_gauge_entry u unit M i j
  refine ⟨adjoint, ?_, ?_⟩
  · intro i j
    rw [entry, norm_mul, norm_mul, Complex.norm_conj, unit i, unit j,
      one_mul, mul_one, h.2.1]
  · intro i
    have hi : u i * conj (u i) = 1 := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, unit i, one_pow,
        Complex.ofReal_one]
    rw [entry, mul_right_comm, hi, one_mul, h.2.2]

private theorem conjugate_positive_norm (U : unitaryGroup ι ℂ) {M : Matrix ι ι ℂ}
    (h : M.IsHermitian) (hg : (conjStarAlgAut ℂ _ U M).IsHermitian) :
    ‖hermPosPart hg‖ = ‖hermPosPart h‖ := by
  have ch : (conjStarAlgAut ℂ _ U M).charpoly = M.charpoly := by
    rw [conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul]
  have roots := hg.roots_charpoly_eq_eigenvalues
  rw [ch, h.roots_charpoly_eq_eigenvalues] at roots
  have eq := congrArg (fun v : Multiset ℂ =>
    (v.map fun z => posPart z.re ^ 2).sum) roots
  have e : ‖hermPosPart h‖ ^ 2 = ‖hermPosPart hg‖ ^ 2 := by
    rw [hermPosPart, hermPosPart, frobenius_spectral_part h _,
      frobenius_spectral_part hg _]
    simpa [Multiset.map_map, Function.comp_def] using eq
  nlinarith [norm_nonneg (hermPosPart h), norm_nonneg (hermPosPart hg)]

theorem phase_forest_reduction (s : Matrix ι ι ℝ) (sym : sᵀ = s) :
    ∃ (root : ι → ι) (parent : ι → Option ι) (height : ι → ℕ),
      (∀ i, (supportGraph sym).Reachable i (root i)) ∧
      (∀ i j, (supportGraph sym).Reachable i j → root i = root j) ∧
      (∀ i, parent i = none ↔ i = root i) ∧
      (∀ i j, parent i = some j → i ≠ j ∧ s i j ≠ 0 ∧ height j < height i) ∧
      ∀ (M : Matrix ι ι ℂ) (hm : PhaseLift s M),
        ∃ (N : Matrix ι ι ℂ) (hn : PhaseLift s N),
          ‖hermPosPart hn.1‖ = ‖hermPosPart hm.1‖ ∧
          ∀ i j, parent i = some j → N j i = (s j i : ℂ) := by
  obtain ⟨root, parent, height, reach, same, noParent, prev⟩ := support_forest (supportGraph sym)
  refine ⟨root, parent, height, reach, same, noParent, ?_, fun M hm => ?_⟩
  · intro i j e
    exact ⟨(prev i j e).1.1, (prev i j e).1.2, (prev i j e).2⟩
  obtain ⟨u, unit, gaugeEdge⟩ := gauge_on_forest_edges parent height (fun i j e => (prev i j e).2) M
  let N := conjStarAlgAut ℂ _ (gaugeMatrix u unit) M
  have hn : PhaseLift s N := conjugate_lift hm u unit
  refine ⟨N, hn, conjugate_positive_norm _ hm.1 hn.1, fun i j e => ?_⟩
  exact (diagonal_gauge_entry u unit M j i).trans (by rw [gaugeEdge i j e, hm.2.1])

attribute [-instance] Classical.decEq Classical.propDecidable in
def freePhaseEdges : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun ij => ij.1 ≠ 0 ∧ ij.1 < ij.2)

theorem eight_label_phase_bound (s : Matrix (Fin 8) (Fin 8) ℝ)
    (M : Matrix (Fin 8) (Fin 8) ℂ) (hm : PhaseLift s M) :
    freePhaseEdges.card = 21 ∧
      ∃ (N : Matrix (Fin 8) (Fin 8) ℂ) (hn : PhaseLift s N),
        ‖hermPosPart hn.1‖ = ‖hermPosPart hm.1‖ ∧
        ∀ i j, i < j → (i,j) ∉ freePhaseEdges → N i j = (s i j : ℂ) := by
  let parent (i : Fin 8) : Option (Fin 8) := if i = 0 then none else some 0
  let hgt (i : Fin 8) : ℕ := i.val
  have down (i j : Fin 8) (h : parent i = some j) : hgt j < hgt i := by
    by_cases hi : i = 0
    · simp [parent, hi] at h
    · have j0 : j = 0 := (by simpa [parent, hi] using h.symm)
      subst j
      exact Fin.pos_iff_ne_zero.mpr hi
  obtain ⟨u, unit, eq⟩ := gauge_on_forest_edges parent hgt down M
  let N : Matrix (Fin 8) (Fin 8) ℂ := conjStarAlgAut ℂ _ (gaugeMatrix u unit) M
  have hn : PhaseLift s N := conjugate_lift hm u unit
  refine ⟨by decide, N, hn, conjugate_positive_norm _ hm.1 hn.1, fun i j lt he => ?_⟩
  have zero : i = 0 := by
    by_contra hi
    exact he (by simp [freePhaseEdges, hi, lt])
  subst i
  have nonzero : j ≠ 0 := ne_of_gt lt
  have ej : parent j = some 0 := by simp [parent, nonzero]
  exact (diagonal_gauge_entry u unit M 0 j).trans (by rw [eq j 0 ej, hm.2.1])

end D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.PhaseGauge
