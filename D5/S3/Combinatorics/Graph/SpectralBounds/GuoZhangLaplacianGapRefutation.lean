/- GID: D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.claim; result=D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.result; claim=D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.claim
   digest: Guo–Zhang Question 2 fails for real unnormalized Laplacian gaps at order five. -/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.Configuration

open Matrix SimpleGraph Configuration
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.SpectralBounds.GuoZhangLaplacianGapRefutation

open Module.End in
private theorem mem_matrix_spectrum_iff {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (t : ℝ) :
    t ∈ spectrum ℝ M ↔ ∃ x : V → ℝ, x ≠ 0 ∧ M *ᵥ x = t • x := by
  rw [← Matrix.spectrum_toLin', ← hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, hx.apply_eq_smul⟩
  · rintro ⟨x, hx, he⟩
    exact hasEigenvalue_of_hasEigenvector (x := x) ⟨mem_eigenspace_iff.mpr he, hx⟩

/-- The graph Laplacian is real symmetric. Its mean eigenvalue is trace divided by order. -/
private noncomputable def laplacianMean {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.lapMatrix ℝ).trace / Fintype.card V

private theorem laplacianMean_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacianMean G = (2 * (G.edgeFinset.card : ℝ)) / Fintype.card V := by
  unfold laplacianMean Matrix.trace
  simp only [Matrix.diag_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, sub_zero]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The minimum distance from the mean, expressed with its attained lower bound. -/
private def HasLaplacianGap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : ℝ) : Prop :=
  IsLeast ((fun t => |t - laplacianMean G|) '' spectrum ℝ (G.lapMatrix ℝ)) g

private theorem self_dot_pos {V : Type*} [Fintype V] {x : V → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hx

private theorem self_dot_nonneg {V : Type*} [Fintype V] (x : V → ℝ) :
    0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Explicit Rayleigh bounds on opposite diagonal blocks exclude the open interval
between those bounds from the spectrum. The off-diagonal block is arbitrary. -/
private theorem block_spectrum_exclusion {C P : Type*} [Fintype C] [Fintype P]
    [DecidableEq C] [DecidableEq P]
    (A : Matrix C C ℝ) (B : Matrix C P ℝ) (D : Matrix P P ℝ)
    {lower upper t : ℝ}
    (hA : ∀ x : C → ℝ, upper * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hD : ∀ y : P → ℝ, y ⬝ᵥ (D *ᵥ y) ≤ lower * (y ⬝ᵥ y))
    (hlt : lower < t) (htu : t < upper) :
    t ∉ spectrum ℝ (fromBlocks A B Bᵀ D) := by
  intro ht
  obtain ⟨z, hz, he⟩ := (mem_matrix_spectrum_iff _ _).mp ht
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  rw [fromBlocks_mulVec] at he
  have hx : A *ᵥ x + B *ᵥ y = t • x := congrArg (fun f => f ∘ Sum.inl) he
  have hy : Bᵀ *ᵥ x + D *ᵥ y = t • y := congrArg (fun f => f ∘ Sum.inr) he
  have hxx := congrArg (dotProduct x) hx
  have hyy := congrArg (dotProduct y) hy
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec] at hxx hyy
  have hc : (upper - t) * (x ⬝ᵥ x) + (t - lower) * (y ⬝ᵥ y) ≤ 0 := by
    linarith [hA x, hD y]
  have h1 := mul_nonneg (sub_nonneg.mpr htu.le) (self_dot_nonneg x)
  have h2 := mul_nonneg (sub_nonneg.mpr hlt.le) (self_dot_nonneg y)
  have hx0 : x = 0 := by
    by_contra hn
    have := mul_pos (sub_pos.mpr htu) (self_dot_pos hn)
    linarith
  have hy0 : y = 0 := by
    by_contra hn
    have := mul_pos (sub_pos.mpr hlt) (self_dot_pos hn)
    linarith
  apply hz
  funext i
  cases i with
  | inl i => exact congrFun hx0 i
  | inr i => exact congrFun hy0 i

/-- A two-coloring with exactly the stated number of vertices of each color. -/
private def HasBipartitionOfSize {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ color : V → Bool, (∀ i j, G.Adj i j → color i ≠ color j) ∧
    (Finset.univ.filter fun i => color i = false).card = n ∧
    (Finset.univ.filter fun i => color i = true).card = n

/-- A graph with an independent periphery has a spectral exclusion between an upper
bound for peripheral degrees and a lower bound for the number of peripheral neighbors
of each core vertex. -/
private theorem laplacian_spectrum_exclusion {C P : Type*} [Fintype C] [Fintype P]
    [DecidableEq C] [DecidableEq P] (G : SimpleGraph (C ⊕ P)) [DecidableRel G.Adj]
    (hP : ∀ i j : P, ¬G.Adj (.inr i) (.inr j))
    {low high : ℕ}
    (hC : ∀ i : C, (G.comap Sum.inl).degree i + high ≤ G.degree (.inl i))
    (hdeg : ∀ j : P, G.degree (.inr j) ≤ low)
    {t : ℝ} (hlt : (low : ℝ) < t) (htu : t < (high : ℝ)) :
    t ∉ spectrum ℝ (G.lapMatrix ℝ) := by
  let core := G.comap Sum.inl
  let extra : C → ℝ := fun i => (G.degree (.inl i) : ℝ) - core.degree i
  let A := core.lapMatrix ℝ + diagonal extra
  let B : Matrix C P ℝ := of fun i j => if G.Adj (.inl i) (.inr j) then -1 else 0
  let D : Matrix P P ℝ := diagonal fun j => G.degree (.inr j)
  have hsplit : G.lapMatrix ℝ = fromBlocks A B Bᵀ D := by
    ext (i | i) (j | j)
    · by_cases h : i = j
      · subst j
        simp [A, core, extra, lapMatrix, degMatrix]
      · have hn : Sum.inl i ≠ (Sum.inl j : C ⊕ P) := by simpa
        simp [A, core, extra, lapMatrix, degMatrix, diagonal_apply_ne, h, hn]
    · by_cases h : G.Adj (.inl i) (.inr j) <;> simp [B, lapMatrix, degMatrix, h]
    · by_cases h : G.Adj (.inl j) (.inr i)
      · simp [B, lapMatrix, degMatrix, h, h.symm]
      · have hn : ¬ G.Adj (.inr i) (.inl j) := fun hj => h hj.symm
        simp [B, lapMatrix, degMatrix, h, hn]
    · by_cases h : i = j
      · subst j
        simp [D, lapMatrix, degMatrix]
      · have hn : Sum.inr i ≠ (Sum.inr j : C ⊕ P) := by simpa
        simp [D, lapMatrix, degMatrix, hP, diagonal_apply_ne, h, hn]
  rw [hsplit]
  apply block_spectrum_exclusion A B D _ _ hlt htu
  · intro x
    have hnonneg : 0 ≤ x ⬝ᵥ (core.lapMatrix ℝ *ᵥ x) := by
      simpa only [star_trivial] using (core.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
    have hdiag : (high : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (diagonal extra *ᵥ x) := by
      simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hi : (core.degree i : ℝ) + high ≤ G.degree (.inl i) := by
        exact_mod_cast hC i
      have hx := mul_le_mul_of_nonneg_right (show (high : ℝ) ≤ extra i by dsimp [extra]; linarith)
        (mul_self_nonneg (x i))
      convert hx using 1; ring
    simpa only [A, add_mulVec, dotProduct_add] using le_add_of_nonneg_of_le hnonneg hdiag
  · intro y
    simp only [D, dotProduct, mulVec_diagonal, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hj : (G.degree (.inr j) : ℝ) ≤ (low : ℝ) := by exact_mod_cast hdeg j
    convert mul_le_mul_of_nonneg_right hj (mul_self_nonneg (y j)) using 1; ring

/-- The difference of the unit vectors at two vertices with identical neighborhoods
is a Laplacian eigenvector at their common degree. -/
private theorem twin_degree_mem_lap_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v)
    (htwin : ∀ w, G.Adj w u ↔ G.Adj w v) (hdeg : G.degree u = G.degree v) :
    (G.degree u : ℝ) ∈ spectrum ℝ (G.lapMatrix ℝ) := by
  let x : V → ℝ := Pi.single u 1 - Pi.single v 1
  refine (mem_matrix_spectrum_iff _ _).mpr ⟨x, ?_, ?_⟩
  · intro h
    have hu := congrFun h u
    simp [x, Pi.single_eq_of_ne hne] at hu
  · have hadj : G.adjMatrix ℝ *ᵥ x = 0 := by
      ext w
      simp [x, htwin w]
    rw [lapMatrix, sub_mulVec, hadj, sub_zero]
    ext w
    rw [degMatrix_mulVec_apply]
    by_cases hu : w = u
    · subst w
      simp
    by_cases hv : w = v
    · subst w
      simp [hdeg]
    simp [x, Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hv]

private abbrev Core := Fin 6 ⊕ Fin 6
private abbrev Periphery := Fin 25 ⊕ Fin 25
private abbrev CompetitorVertex := Core ⊕ Periphery

/-- Peripheral vertex `i` attaches to the three cyclically consecutive core
vertices starting at `i % 6`, on the opposite side. -/
private def cyclicNeighbor (i : Fin 25) (j : Fin 6) : Prop :=
  (j.val + 6 - i.val % 6) % 6 < 3

private instance : DecidableRel cyclicNeighbor := fun i j =>
  inferInstanceAs (Decidable ((j.val + 6 - i.val % 6) % 6 < 3))

private def corePeripheralAdj : Core → Periphery → Prop
  | .inl j, .inr i => cyclicNeighbor i j
  | .inr j, .inl i => cyclicNeighbor i j
  | _, _ => False

private instance : DecidableRel corePeripheralAdj := fun c p => by
  cases c <;> cases p <;> unfold corePeripheralAdj <;> infer_instance

private def competitorAdj : CompetitorVertex → CompetitorVertex → Prop
  | .inl c, .inl c' => (completeBipartiteGraph _ _).Adj c c'
  | .inl c, .inr p => corePeripheralAdj c p
  | .inr p, .inl c => corePeripheralAdj c p
  | .inr _, .inr _ => False

/-- A complete bipartite core with 25 additional vertices on each side. -/
private def competitor : SimpleGraph CompetitorVertex where
  Adj := competitorAdj
  symm := ⟨by
    intro v w h
    cases v <;> cases w
    · exact (completeBipartiteGraph _ _).adj_symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    intro v
    cases v with
    | inl c => exact (completeBipartiteGraph _ _).irrefl
    | inr p => exact id⟩

private instance : DecidableRel competitorAdj
  | .inl c, .inl c' =>
      inferInstanceAs (Decidable (c.isLeft ∧ c'.isRight ∨ c.isRight ∧ c'.isLeft))
  | .inl c, .inr p => inferInstanceAs (Decidable (corePeripheralAdj c p))
  | .inr p, .inl c => inferInstanceAs (Decidable (corePeripheralAdj c p))
  | .inr _, .inr _ => isFalse id

private instance : DecidableRel competitor.Adj := inferInstanceAs (DecidableRel competitorAdj)

private theorem competitor_vertex_count : Fintype.card CompetitorVertex = 62 := by decide

private def competitorColor : CompetitorVertex → Bool
  | .inl (.inl _) | .inr (.inl _) => false
  | .inl (.inr _) | .inr (.inr _) => true

private theorem competitor_balanced : HasBipartitionOfSize competitor 31 := by
  refine ⟨competitorColor, ?_, by decide +kernel, by decide +kernel⟩
  rintro ((i | i) | (i | i)) ((j | j) | (j | j)) h <;>
    simp_all [competitor, competitorAdj, competitorColor, corePeripheralAdj,
      completeBipartiteGraph]

private def start (i : Fin 25) : Fin 6 := ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩

private theorem cyclicNeighbor_start (i : Fin 25) : cyclicNeighbor i (start i) := by
  unfold cyclicNeighbor start
  have h : i.val % 6 + 6 - i.val % 6 = 6 := by omega
  rw [h]
  decide

private theorem competitor_connected : competitor.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl (.inl 0), ?_⟩
  have toRight (i : Fin 6) :
      competitor.Reachable (.inl (.inl 0)) (.inl (.inr i)) :=
    (show competitor.Adj (.inl (.inl 0)) (.inl (.inr i)) from Or.inl ⟨rfl, rfl⟩).reachable
  have toLeft (i : Fin 6) :
      competitor.Reachable (.inl (.inl 0)) (.inl (.inl i)) :=
    (toRight 0).trans
      (show competitor.Adj (.inl (.inr 0)) (.inl (.inl i)) from Or.inr ⟨rfl, rfl⟩).reachable
  rintro ((i | i) | (i | i))
  · exact toLeft i
  · exact toRight i
  · exact (toRight (start i)).trans
      (show competitor.Adj (.inl (.inr (start i))) (.inr (.inl i)) from
        cyclicNeighbor_start i).reachable
  · exact (toLeft (start i)).trans
      (show competitor.Adj (.inl (.inl (start i))) (.inr (.inr i)) from
        cyclicNeighbor_start i).reachable

set_option maxHeartbeats 2000000 in
private theorem competitor_degree_sum : ∑ v, competitor.degree v = 372 := by decide +kernel

private theorem competitor_edge_count : competitor.edgeFinset.card = 186 := by
  have h := competitor.sum_degrees_eq_twice_card_edges
  rw [competitor_degree_sum] at h
  omega

private theorem competitor_mean : laplacianMean competitor = 6 := by
  rw [laplacianMean_eq, competitor_edge_count, competitor_vertex_count]
  norm_num

set_option maxHeartbeats 2000000 in
private theorem competitor_core_lower :
    ∀ i : Core, (competitor.comap Sum.inl).degree i + 12 ≤ competitor.degree (.inl i) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem competitor_peripheral_degree :
    ∀ i : Periphery, competitor.degree (.inr i) = 3 := by
  decide +kernel

private theorem competitor_excludes_interval {t : ℝ} (hlt : 3 < t) (htu : t < 12) :
    t ∉ spectrum ℝ (competitor.lapMatrix ℝ) := by
  apply laplacian_spectrum_exclusion competitor (fun _ _ h => h) competitor_core_lower
    (fun i => (competitor_peripheral_degree i).le) <;> simpa

private theorem competitor_three_in_spectrum : (3 : ℝ) ∈ spectrum ℝ (competitor.lapMatrix ℝ) := by
  let u : CompetitorVertex := .inr (.inr 0)
  let v : CompetitorVertex := .inr (.inr 6)
  have he := twin_degree_mem_lap_spectrum competitor (u := u) (v := v)
    (by decide) (by
      rintro ((i | i) | (i | i)) <;> rfl)
    ((competitor_peripheral_degree (.inr 0)).trans (competitor_peripheral_degree (.inr 6)).symm)
  simpa only [u, competitor_peripheral_degree, Nat.cast_ofNat] using he

/-- The competitor attains distance three at a peripheral twin eigenvector. -/
private theorem competitor_gap : HasLaplacianGap competitor 3 := by
  unfold HasLaplacianGap
  rw [competitor_mean]
  constructor
  · exact ⟨3, competitor_three_in_spectrum, by norm_num⟩
  · rintro _ ⟨t, ht, rfl⟩
    by_contra! h
    have h' := abs_lt.mp h
    exact competitor_excludes_interval (by linarith) (by linarith) ht

section Incidence

variable {P L : Type*} [Membership P L]

private def incidenceAdj : (P ⊕ L) → (P ⊕ L) → Prop
  | .inl p, .inr l | .inr l, .inl p => p ∈ l
  | _, _ => False

/-- The point-line incidence graph of a configuration. -/
private def incidenceGraph : SimpleGraph (P ⊕ L) where
  Adj := incidenceAdj
  symm := ⟨by rintro (p | l) (p' | l') h <;> exact h⟩
  loopless := ⟨by rintro (p | l) <;> exact id⟩

local notation "G" => incidenceGraph (P := P) (L := L)

@[simp] private theorem incidence_adj_inl_inl (p p' : P) :
    ¬ (G).Adj (.inl p) (.inl p') := id

@[simp] private theorem incidence_adj_inr_inr (l l' : L) :
    ¬ (G).Adj (.inr l) (.inr l') := id

@[simp] private theorem incidence_adj_inl_inr (p : P) (l : L) :
    (G).Adj (.inl p) (.inr l) ↔ p ∈ l := Iff.rfl

@[simp] private theorem incidence_adj_inr_inl (l : L) (p : P) :
    (G).Adj (.inr l) (.inl p) ↔ p ∈ l := Iff.rfl

variable [DecidableRel (fun (p : P) (l : L) => p ∈ l)]

private instance : DecidableRel (incidenceGraph (P := P) (L := L)).Adj
  | .inl p, .inr l | .inr l, .inl p => inferInstanceAs (Decidable (p ∈ l))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id

variable [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] [ProjectivePlane P L]

local notation "q" => ProjectivePlane.order P L

omit [DecidableRel (fun (p : P) (l : L) => p ∈ l)] [Fintype P] [Fintype L]
  [DecidableEq L] in
private theorem incidence_connected : (G).Connected := by
  obtain ⟨p, p₂, -, -, l₂, -, -, -, -, hp₂, -⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl p, ?_⟩
  have toPoint (p' : P) : (G).Reachable (.inl p) (.inl p') := by
    by_cases h : p = p'
    · subst p'
      exact Reachable.rfl
    obtain ⟨l, ⟨hl, hl'⟩, -⟩ := HasLines.existsUnique_line P L p p' h
    exact (show (G).Adj (.inl p) (.inr l) from hl).reachable.trans
      (show (G).Adj (.inr l) (.inl p') from hl').reachable
  rintro (p' | l)
  · exact toPoint p'
  · have h : ∃ p' : P, p' ∈ l := by
      by_cases he : l = l₂
      · exact ⟨p₂, he ▸ hp₂⟩
      · obtain ⟨p', hp', -⟩ := HasPoints.existsUnique_point P L l l₂ he
        exact ⟨p', hp'.1⟩
    obtain ⟨p', hp'⟩ := h
    exact (toPoint p').trans (show (G).Adj (.inl p') (.inr l) from hp').reachable

private def incidenceColor : P ⊕ L → Bool
  | .inl _ => false
  | .inr _ => true

omit [DecidableRel (fun (p : P) (l : L) => p ∈ l)] [DecidableEq P] [DecidableEq L] in
private theorem incidence_balanced : HasBipartitionOfSize G (q ^ 2 + q + 1) := by
  refine ⟨incidenceColor, ?_, ?_, ?_⟩
  · rintro (p | l) (p' | l') h <;> simp_all [incidenceColor, incidenceGraph, incidenceAdj]
  · have h := Finset.natCast_card_filter (R := ℕ)
      (fun i : P ⊕ L => incidenceColor i = false) Finset.univ
    rw [← ProjectivePlane.card_points P L]
    simpa [Fintype.sum_sum_type, incidenceColor] using h
  · have h := Finset.natCast_card_filter (R := ℕ)
      (fun i : P ⊕ L => incidenceColor i = true) Finset.univ
    rw [← ProjectivePlane.card_lines P L]
    simpa [Fintype.sum_sum_type, incidenceColor] using h

omit [DecidableEq P] [DecidableEq L] in
private theorem incidence_regular : (G).IsRegularOfDegree (q + 1) := by
  intro v
  have hv := (G).degree_eq_sum_if_adj (R := ℕ) v
  simp only [Nat.cast_id, Fintype.sum_sum_type] at hv
  rw [hv]
  cases v with
  | inl p =>
    simp only [incidence_adj_inl_inl, incidence_adj_inl_inr, ite_false, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact ProjectivePlane.lineCount_eq L p
  | inr l =>
    simp only [incidence_adj_inr_inl, incidence_adj_inr_inr, ite_false, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact ProjectivePlane.pointCount_eq P l

omit [DecidableEq P] [DecidableEq L] in
private theorem incidence_edge_count : (G).edgeFinset.card = (q + 1) * (q ^ 2 + q + 1) := by
  have h := (G).sum_degrees_eq_twice_card_edges
  simp only [(incidence_regular (P := P) (L := L)).degree_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_sum, ProjectivePlane.card_points P L, ProjectivePlane.card_lines P L] at h
  simp only [Nat.cast_id] at h
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← h]
  ring

private theorem incidence_mean : laplacianMean G = (q : ℝ) + 1 := by
  rw [laplacianMean_eq, incidence_edge_count, Fintype.card_sum,
    ProjectivePlane.card_points P L, ProjectivePlane.card_lines P L]
  push_cast
  have h : (0 : ℝ) < (q : ℝ) ^ 2 + q + 1 := by positivity
  field_simp
  all_goals ring

private noncomputable def incidenceMatrix : Matrix P L ℝ :=
  of fun p l => if p ∈ l then 1 else 0

omit [DecidableEq P] [DecidableEq L] in
private theorem sum_incidence_at_point (p : P) :
    ∑ l, incidenceMatrix (P := P) (L := L) p l = (q : ℝ) + 1 := by
  simp only [incidenceMatrix, of_apply, Finset.sum_boole]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount,
    ProjectivePlane.lineCount_eq, Nat.cast_add, Nat.cast_one]

omit [DecidableEq P] [DecidableEq L] in
private theorem sum_incidence_at_line (l : L) :
    ∑ p, incidenceMatrix (P := P) (L := L) p l = (q : ℝ) + 1 := by
  simp only [incidenceMatrix, of_apply, Finset.sum_boole]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← pointCount,
    ProjectivePlane.pointCount_eq, Nat.cast_add, Nat.cast_one]

local notation "B" => incidenceMatrix (P := P) (L := L)

omit [DecidableEq L] in
private theorem point_gram : B * Bᵀ = (q : ℝ) • (1 : Matrix P P ℝ) + of (fun _ _ => 1) := by
  ext p p'
  rw [mul_apply]
  simp only [transpose_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
  by_cases h : p = p'
  · subst p'
    rw [one_apply_eq, mul_one, ← sum_incidence_at_point p]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : p ∈ l <;> simp [incidenceMatrix, hl]
  · obtain ⟨l, hl, hu⟩ := HasLines.existsUnique_line P L p p' h
    rw [one_apply_ne h, mul_zero, zero_add, Finset.sum_eq_single l]
    · simp [incidenceMatrix, hl.1, hl.2]
    · intro k _ hk
      by_cases hp : p ∈ k <;> by_cases hp' : p' ∈ k
      · exact (hk (hu k ⟨hp, hp'⟩)).elim
      all_goals simp [incidenceMatrix, hp, hp']
    · simp

omit [DecidableEq P] in
private theorem line_gram : Bᵀ * B = (q : ℝ) • (1 : Matrix L L ℝ) + of (fun _ _ => 1) := by
  ext l l'
  rw [mul_apply]
  simp only [transpose_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
  by_cases h : l = l'
  · subst l'
    rw [one_apply_eq, mul_one, ← sum_incidence_at_line l]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ l <;> simp [incidenceMatrix, hp]
  · obtain ⟨p, hp, hu⟩ := HasPoints.existsUnique_point P L l l' h
    rw [one_apply_ne h, mul_zero, zero_add, Finset.sum_eq_single p]
    · simp [incidenceMatrix, hp.1, hp.2]
    · intro r _ hr
      by_cases h1 : r ∈ l <;> by_cases h2 : r ∈ l'
      · exact (hr (hu r ⟨h1, h2⟩)).elim
      all_goals simp [incidenceMatrix, h1, h2]
    · simp

private theorem plane_lap_split :
    (G).lapMatrix ℝ =
      fromBlocks (((q : ℝ) + 1) • (1 : Matrix P P ℝ)) (-B) (-Bᵀ)
        (((q : ℝ) + 1) • (1 : Matrix L L ℝ)) := by
  ext (p | l) (p' | l')
  · by_cases h : p = p'
    · subst p'
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, (incidence_regular (P := P) (L := L)).degree_eq]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h,
        diagonal_apply_ne, one_apply_ne]
  · by_cases h : p ∈ l' <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, incidenceMatrix, h]
  · by_cases h : p' ∈ l <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, incidenceMatrix, h]
  · by_cases h : l = l'
    · subst l'
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, (incidence_regular (P := P) (L := L)).degree_eq]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h,
        diagonal_apply_ne, one_apply_ne]

private theorem plane_eigen_iff (z : P ⊕ L → ℝ) (t : ℝ) :
    (G).lapMatrix ℝ *ᵥ z = t • z ↔
      B *ᵥ (z ∘ Sum.inr) = ((q : ℝ) + 1 - t) • (z ∘ Sum.inl) ∧
      Bᵀ *ᵥ (z ∘ Sum.inl) = ((q : ℝ) + 1 - t) • (z ∘ Sum.inr) := by
  rw [plane_lap_split, fromBlocks_mulVec]
  simp only [smul_mulVec, one_mulVec, neg_mulVec, funext_iff, Pi.smul_apply,
    Function.comp_apply, smul_eq_mul, sub_mul]
  constructor
  · exact fun h => ⟨fun i => by have hi := h (.inl i); dsimp at hi; linarith,
                    fun j => by have hj := h (.inr j); dsimp at hj; linarith⟩
  · rintro ⟨h1, h2⟩ (i | j)
    · have hi := h1 i
      dsimp
      linarith
    · have hj := h2 j
      dsimp
      linarith

private theorem gram_action {V : Type*} [Fintype V] [DecidableEq V] (a : ℝ) (x : V → ℝ) (i : V) :
    (((a • (1 : Matrix V V ℝ) + of (fun _ _ => 1)) *ᵥ x) i) = a * x i + ∑ j, x j := by
  rw [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp [mulVec, dotProduct]

private theorem lower_of_gram_eigen {V : Type*} [Fintype V] [DecidableEq V]
    {a μ : ℝ} {x : V → ℝ} (hx : x ≠ 0)
    (he : (a • (1 : Matrix V V ℝ) + of (fun _ _ => 1)) *ᵥ x = μ ^ 2 • x) :
    a ≤ μ ^ 2 := by
  have hi (i : V) : a * x i + ∑ j, x j = μ ^ 2 * x i := by
    simpa only [gram_action, Pi.smul_apply, smul_eq_mul] using congrFun he i
  have hsum : (μ ^ 2 - a) * (x ⬝ᵥ x) = (∑ i, x i) ^ 2 := by
    simp only [dotProduct, Finset.mul_sum, sq]
    apply Finset.sum_congr rfl
    intro i _
    have hh := hi i
    rw [pow_two] at hh
    calc
      (μ * μ - a) * (x i * x i) = x i * (μ * μ * x i - a * x i) := by ring
      _ = _ := by
        rw [show μ * μ * x i - a * x i = ∑ j, x j by linarith, mul_comm]
  have hp : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hx
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (hsum ▸ sq_nonneg _) hp)

private theorem incidence_gap_lower {t : ℝ} (ht : t ∈ spectrum ℝ ((G).lapMatrix ℝ)) :
    Real.sqrt (q : ℝ) ≤ |t - ((q : ℝ) + 1)| := by
  obtain ⟨z, hz, he⟩ := (mem_matrix_spectrum_iff _ _).mp ht
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  let μ : ℝ := (q : ℝ) + 1 - t
  have hxy : B *ᵥ y = μ • x ∧ Bᵀ *ᵥ x = μ • y := (plane_eigen_iff z t).mp he
  have hxx : (B * Bᵀ) *ᵥ x = μ ^ 2 • x := by
    rw [← mulVec_mulVec, hxy.2, mulVec_smul, hxy.1, smul_smul, pow_two]
  have hyy : (Bᵀ * B) *ᵥ y = μ ^ 2 • y := by
    rw [← mulVec_mulVec, hxy.1, mulVec_smul, hxy.2, smul_smul, pow_two]
  have hq : (q : ℝ) ≤ μ ^ 2 := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        apply hz
        funext i
        cases i with
        | inl i => exact congrFun hx i
        | inr i => exact congrFun hy i
      rw [line_gram] at hyy
      exact lower_of_gram_eigen hy hyy
    · rw [point_gram] at hxx
      exact lower_of_gram_eigen hx hxx
  rw [abs_sub_comm]
  exact (Real.sqrt_le_left (abs_nonneg μ)).mpr (by rwa [sq_abs])

private theorem incidence_gap_attained (p p' : P) (hne : p ≠ p') :
    ((q : ℝ) + 1 - Real.sqrt (q : ℝ)) ∈ spectrum ℝ ((G).lapMatrix ℝ) := by
  let x : P → ℝ := Pi.single p 1 - Pi.single p' 1
  let μ : ℝ := Real.sqrt (q : ℝ)
  have hμ : μ ≠ 0 := by
    apply ne_of_gt
    exact Real.sqrt_pos.2 (by exact_mod_cast (ProjectivePlane.one_lt_order P L).trans' Nat.zero_lt_one)
  have hμsq : μ ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  let y : L → ℝ := μ⁻¹ • (Bᵀ *ᵥ x)
  have hsum : ∑ i, x i = 0 := by simp [x, Finset.sum_sub_distrib]
  have hx : B *ᵥ y = μ • x := by
    rw [show y = μ⁻¹ • (Bᵀ *ᵥ x) from rfl, mulVec_smul, mulVec_mulVec, point_gram]
    ext i
    rw [Pi.smul_apply, smul_eq_mul, gram_action, hsum, add_zero, ← hμsq, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hy : Bᵀ *ᵥ x = μ • y := by
    rw [show y = μ⁻¹ • (Bᵀ *ᵥ x) from rfl, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  refine (mem_matrix_spectrum_iff _ _).mpr ⟨Sum.elim x y, ?_, ?_⟩
  · intro h
    have hp := congrFun h (.inl p)
    simp [x, Pi.single_eq_of_ne hne] at hp
  · apply (plane_eigen_iff _ _).mpr
    rw [show (q : ℝ) + 1 - ((q : ℝ) + 1 - μ) = μ by ring]
    exact ⟨hx, hy⟩

/-- Any finite projective plane of order `q` has minimum Laplacian distance
`sqrt q` from its mean eigenvalue. -/
private theorem incidence_gap : HasLaplacianGap G (Real.sqrt (q : ℝ)) := by
  obtain ⟨p, p', -, -, l, -, hp, -, -, hp', -⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  have hne : p ≠ p' := by
    intro he
    subst p'
    exact hp hp'
  unfold HasLaplacianGap
  rw [incidence_mean]
  constructor
  · refine ⟨_, incidence_gap_attained p p' hne, ?_⟩
    dsimp
    rw [show (q : ℝ) + 1 - Real.sqrt (q : ℝ) - ((q : ℝ) + 1) = -Real.sqrt (q : ℝ) by ring,
      abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rintro _ ⟨t, ht, rfl⟩
    exact incidence_gap_lower ht

end Incidence

/-- Cyclic incidence on 31 labels using the order-five difference set.
Using the sum of the two labels amounts to negating the line labels in the
usual difference-set presentation. -/
private def orderFiveIncidence (p l : Fin 31) : Prop :=
  let n := (p.val + l.val) % 31
  n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 8 ∨ n = 12 ∨ n = 18

@[instance_reducible] private def orderFiveMembership : Membership (Fin 31) (Fin 31) :=
  ⟨fun l p => orderFiveIncidence p l⟩

attribute [local instance] orderFiveMembership

@[instance_reducible] private def orderFiveIncidenceDecidable : DecidableRel (fun (p l : Fin 31) => p ∈ l) :=
  fun p l =>
    inferInstanceAs (Decidable (
    (p.val + l.val) % 31 = 0 ∨ (p.val + l.val) % 31 = 1 ∨
    (p.val + l.val) % 31 = 3 ∨ (p.val + l.val) % 31 = 8 ∨
    (p.val + l.val) % 31 = 12 ∨ (p.val + l.val) % 31 = 18))

attribute [local instance] orderFiveIncidenceDecidable

private theorem incidence_symm {p l : Fin 31} : p ∈ l ↔ l ∈ p := by
  change orderFiveIncidence p l ↔ orderFiveIncidence l p
  unfold orderFiveIncidence
  rw [Nat.add_comm p.val l.val]

set_option maxHeartbeats 2000000 in
private theorem common_line_count : ∀ p p' : Fin 31, p ≠ p' →
    (Finset.univ.filter (fun l : Fin 31 => p ∈ l ∧ p' ∈ l)).card = 1 := by
  decide +kernel

private theorem unique_line (p p' : Fin 31) (hne : p ≠ p') : ∃! l : Fin 31, p ∈ l ∧ p' ∈ l := by
  have h := Finset.card_eq_one_iff_existsUnique.mp (common_line_count p p' hne)
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h

private theorem unique_point (l l' : Fin 31) (hne : l ≠ l') : ∃! p : Fin 31, p ∈ l ∧ p ∈ l' := by
  obtain ⟨p, ⟨h₁, h₂⟩, hu⟩ := unique_line l l' hne
  exact ⟨p, ⟨incidence_symm.mp h₁, incidence_symm.mp h₂⟩,
    fun x hx => hu x ⟨incidence_symm.mp hx.1, incidence_symm.mp hx.2⟩⟩

private theorem missing_line : ∀ p : Fin 31, ∃ l : Fin 31, p ∉ l := by decide +kernel

@[instance_reducible] private noncomputable def orderFivePlane : ProjectivePlane (Fin 31) (Fin 31) where
  exists_point l := by
    obtain ⟨p, hp⟩ := missing_line l
    exact ⟨p, fun h => hp (incidence_symm.mp h)⟩
  exists_line := missing_line
  eq_or_eq := by
    intro p₁ p₂ l₁ l₂ h₁ h₂ h₃ h₄
    by_cases h : p₁ = p₂
    · exact Or.inl h
    · obtain ⟨l, -, hu⟩ := unique_line p₁ p₂ h
      exact Or.inr ((hu l₁ ⟨h₁, h₂⟩).trans (hu l₂ ⟨h₃, h₄⟩).symm)
  mkPoint {l₁ l₂} h := Classical.choose (unique_point l₁ l₂ h).exists
  mkPoint_ax h := Classical.choose_spec (unique_point _ _ h).exists
  mkLine {p₁ p₂} h := Classical.choose (unique_line p₁ p₂ h).exists
  mkLine_ax h := Classical.choose_spec (unique_line _ _ h).exists
  exists_config := ⟨1, 0, 2, 2, 1, 3, by decide +kernel⟩

attribute [local instance] orderFivePlane

private theorem order_five : ProjectivePlane.order (Fin 31) (Fin 31) = 5 := by
  have h := ProjectivePlane.lineCount_eq (Fin 31) (0 : Fin 31)
  rw [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hsize : (Finset.univ.filter (fun l : Fin 31 => (0 : Fin 31) ∈ l)).card = 6 := by
    decide +kernel
  rw [hsize] at h
  omega

/-- An incidence graph of a concrete finite projective plane of order five. -/
private def planeFive : SimpleGraph (Fin 31 ⊕ Fin 31) := incidenceGraph

private instance : DecidableRel planeFive.Adj := inferInstanceAs (DecidableRel (incidenceGraph
  (P := Fin 31) (L := Fin 31)).Adj)

section Comparison

variable {P L : Type*} [Membership P L] [DecidableRel (fun (p : P) (l : L) => p ∈ l)]
  [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] [ProjectivePlane P L]

/-- Every order-five projective-plane incidence graph loses the matched-count comparison
to the explicit connected competitor. -/
private theorem order_five_comparison (horder : ProjectivePlane.order P L = 5) :
    let G := incidenceGraph (P := P) (L := L)
    G.Connected ∧ competitor.Connected ∧
    HasBipartitionOfSize G 31 ∧ HasBipartitionOfSize competitor 31 ∧
    Fintype.card (P ⊕ L) = 62 ∧ Fintype.card CompetitorVertex = 62 ∧
    G.edgeFinset.card = 186 ∧ competitor.edgeFinset.card = 186 ∧
    HasLaplacianGap G (Real.sqrt 5) ∧ HasLaplacianGap competitor 3 ∧ Real.sqrt 5 < 3 := by
  have nP := ProjectivePlane.card_points P L
  have nL := ProjectivePlane.card_lines P L
  have hbal := incidence_balanced (P := P) (L := L)
  have he := incidence_edge_count (P := P) (L := L)
  have hg := incidence_gap (P := P) (L := L)
  rw [horder] at nP nL hbal he hg
  refine ⟨incidence_connected, competitor_connected, hbal, competitor_balanced, ?_,
    competitor_vertex_count, he, competitor_edge_count, ?_, competitor_gap, ?_⟩
  · rw [Fintype.card_sum, nP, nL]
    decide
  · simpa using hg
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

end Comparison

/-- A concrete refutation of Question 2 with equal vertex, edge and side counts. -/
private theorem order_five_counterexample :
    planeFive.Connected ∧ competitor.Connected ∧
    HasBipartitionOfSize planeFive 31 ∧ HasBipartitionOfSize competitor 31 ∧
    Fintype.card (Fin 31 ⊕ Fin 31) = 62 ∧ Fintype.card CompetitorVertex = 62 ∧
    planeFive.edgeFinset.card = 186 ∧ competitor.edgeFinset.card = 186 ∧
    HasLaplacianGap planeFive (Real.sqrt 5) ∧ HasLaplacianGap competitor 3 ∧ Real.sqrt 5 < 3 :=
  order_five_comparison order_five

/-- The affirmative comparison in Question 2 within the matched-count class.
Each graph has a balanced bipartition with as many vertices on a side as
there are points in the plane. Each gap is an attained minimum over the
real spectrum of the unnormalized Laplacian. -/
def claim : Prop :=
  ∀ (P L V : Type) [Membership P L] [DecidableRel (fun (p : P) (l : L) => p ∈ l)]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] [ProjectivePlane P L]
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let I := incidenceGraph (P := P) (L := L)
    I.Connected → G.Connected →
    HasBipartitionOfSize I (Fintype.card P) → HasBipartitionOfSize G (Fintype.card P) →
    Fintype.card (P ⊕ L) = Fintype.card V → I.edgeFinset.card = G.edgeFinset.card →
    ∀ a b : ℝ, HasLaplacianGap I a → HasLaplacianGap G b → b ≤ a

/-- The matched connected balanced bipartite competitor has gap 3,
strictly above the order-five plane's gap √5. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨hI, hG, bI, bG, vI, vG, eI, eG, gapI, gapG, hlt⟩ := order_five_counterexample
  have bound := h (Fin 31) (Fin 31) CompetitorVertex competitor hI hG
    (by simpa [planeFive] using bI) (by simpa using bG) (vI.trans vG.symm) (eI.trans eG.symm)
    (Real.sqrt 5) 3 gapI gapG
  exact (not_le_of_gt hlt) bound

end D5.S3.Combinatorics.Graph.SpectralBounds.GuoZhangLaplacianGapRefutation
