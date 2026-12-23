/- GID: D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree
   mirror-E: none(waiver:finite-graph-construction)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Sum]
   utility: none
   digest: Connected graphs of degree at most seventy have an unbounded fractional zero forcing gap. -/

import D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61Matrix
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Mojallal's Question 6.1 with bounded degree

For each positive `r`, use a path of `r` connectors with four copies of the
17-vertex graph `D` at each connector. The same graph has fractional zero
forcing at least `40r/3` and maximum nullity at most `13r`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61

open scoped BigOperators Matrix
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite
  (IsFort finiteNeighbors)
open D5.S3.Combinatorics.SpectralGraph.UnequalSpiderPowerZeroForcing
  (SymGraphMatrices matrixNullity maxSymNullity)

/-- A connector, or a vertex in one of its four copies of D. -/
abbrev ConnectorPathVertex (r : ℕ) := Sum (Fin r) (Fin r × Fin 4 × Fin 17)

private def connectorPathAdj {r : ℕ} :
    ConnectorPathVertex r → ConnectorPathVertex r → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl i, .inr q => i = q.1
  | .inr q, .inl i => i = q.1
  | .inr q, .inr s => q.1 = s.1 ∧ q.2.1 = s.2.1 ∧ D.Adj q.2.2 s.2.2

private instance {r : ℕ} : DecidableRel (@connectorPathAdj r) := fun x y => by
  cases x <;> cases y <;> unfold connectorPathAdj <;> infer_instance

/-- The connector path with four whole copies of D attached at each index. -/
def ConnectorPath (r : ℕ) : SimpleGraph (ConnectorPathVertex r) where
  Adj := connectorPathAdj
  symm := ⟨by
    intro x y h
    rcases x with i | q <;> rcases y with j | s
    · exact h.elim Or.inr Or.inl
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, D.adj_symm h.2.2⟩⟩
  loopless := ⟨by
    intro x h
    rcases x with i | q
    · change i.val + 1 = i.val ∨ i.val + 1 = i.val at h
      omega
    · exact D.irrefl h.2.2⟩

instance (r : ℕ) : DecidableRel (ConnectorPath r).Adj :=
  inferInstanceAs (DecidableRel (@connectorPathAdj r))

theorem connectorPath_connected {r : ℕ} (hr : 0 < r) : (ConnectorPath r).Connected := by
  let first : Fin r := ⟨0, hr⟩
  have hreach (n : ℕ) (hn : n < r) :
      (ConnectorPath r).Reachable (.inl first) (.inl ⟨n, hn⟩) := by
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
        have hprev : n < r := by omega
        have hedge : (ConnectorPath r).Adj (.inl ⟨n, hprev⟩) (.inl ⟨n + 1, hn⟩) :=
          Or.inl rfl
        exact (ih hprev).trans hedge.reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable (ConnectorPath r)).mpr
  refine ⟨.inl first, ?_⟩
  rintro (i | q)
  · exact hreach i.val i.isLt
  · have hedge : (ConnectorPath r).Adj (.inl q.1) (.inr q) := rfl
    exact (hreach q.1.val q.1.isLt).trans hedge.reachable

theorem connectorPath_card (r : ℕ) : Fintype.card (ConnectorPathVertex r) = 69 * r := by
  change Fintype.card (Fin r ⊕ (Fin r × Fin 4 × Fin 17)) = 69 * r
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

private theorem connector_degree_le {r : ℕ} (i : Fin r) :
    (ConnectorPath r).degree (.inl i) ≤ 70 := by
  let neighborCode :
      (ConnectorPath r).neighborSet (.inl i) → Bool ⊕ (Fin 4 × V17) :=
    fun x =>
      match x.val with
      | .inl j => .inl (decide (j.val < i.val))
      | .inr q => .inr q.2
  have hinj : Function.Injective neighborCode := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    apply Subtype.ext
    rcases x with j | ⟨j, k, v⟩ <;> rcases y with l | ⟨l, m, u⟩
    · change ((Sum.inl (decide (j.val < i.val)) : Bool ⊕ (Fin 4 × V17)) =
        .inl (decide (l.val < i.val))) at h
      have hcode := Sum.inl.inj h
      change i.val + 1 = j.val ∨ j.val + 1 = i.val at hx
      change i.val + 1 = l.val ∨ l.val + 1 = i.val at hy
      apply congrArg Sum.inl
      apply Fin.ext
      by_cases hj : j.val < i.val <;> by_cases hl : l.val < i.val
      · omega
      · simp [hj, hl] at hcode
      · simp [hj, hl] at hcode
      · omega
    · simp [neighborCode] at h
    · simp [neighborCode] at h
    · change i = j at hx
      change i = l at hy
      subst j
      subst l
      change (Sum.inr (k, v) : Bool ⊕ (Fin 4 × V17)) = .inr (m, u) at h
      exact congrArg (fun q : Fin 4 × V17 => (Sum.inr (i, q) : ConnectorPathVertex r))
        (Sum.inr.inj h)
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  simpa using Fintype.card_le_of_injective neighborCode hinj

private theorem copy_degree_le {r : ℕ} (i : Fin r) (k : Fin 4) (v : V17) :
    (ConnectorPath r).degree (.inr (i, k, v)) ≤ 18 := by
  let neighborCode :
      (ConnectorPath r).neighborSet (.inr (i, k, v)) → Unit ⊕ V17 :=
    fun x =>
      match x.val with
      | .inl _ => .inl ()
      | .inr q => .inr q.2.2
  have hinj : Function.Injective neighborCode := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    apply Subtype.ext
    rcases x with j | ⟨j, l, u⟩ <;> rcases y with j' | ⟨j', l', u'⟩
    · change j = i at hx
      change j' = i at hy
      exact congrArg Sum.inl (hx.trans hy.symm)
    · simp [neighborCode] at h
    · simp [neighborCode] at h
    · change i = j ∧ k = l ∧ D.Adj v u at hx
      change i = j' ∧ k = l' ∧ D.Adj v u' at hy
      obtain ⟨rfl, rfl, _⟩ := hx
      obtain ⟨rfl, rfl, _⟩ := hy
      change (Sum.inr u : Unit ⊕ V17) = .inr u' at h
      exact congrArg (fun x => (Sum.inr (i, k, x) : ConnectorPathVertex r))
        (Sum.inr.inj h)
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  simpa using Fintype.card_le_of_injective neighborCode hinj

/-- Each connector has at most two path neighbors and exactly 68 copy vertices
available as neighbors. Each copy vertex has at most 18 neighbors. -/
theorem connectorPath_degree_le (r : ℕ) (x : ConnectorPathVertex r) :
    (ConnectorPath r).degree x ≤ 70 := by
  rcases x with i | ⟨i, k, v⟩
  · exact connector_degree_le i
  · exact (copy_degree_le i k v).trans (by decide)

/-! ## The lifted fort inequalities -/

private def copyEmbedding {r : ℕ} (i : Fin r) (k : Fin 4) : V17 ↪ ConnectorPathVertex r where
  toFun v := .inr (i, k, v)
  inj' := fun _ _ h => congrArg (fun q : Fin r × Fin 4 × V17 => q.2.2) (Sum.inr.inj h)

private theorem mem_finite_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    y ∈ finiteNeighbors G x ↔ G.Adj x y :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))

private theorem neighbors_inter_copy {r : ℕ} (i : Fin r) (k : Fin 4)
    (z : ConnectorPathVertex r) (F : Finset V17) :
    finiteNeighbors (ConnectorPath r) z ∩ F.map (copyEmbedding i k) =
      (F.filter (fun v => (ConnectorPath r).Adj z (copyEmbedding i k v))).map
        (copyEmbedding i k) := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, mem_finite_neighbors]
  constructor
  · rintro ⟨hy, v, hv, rfl⟩
    exact ⟨v, ⟨hv, hy⟩, rfl⟩
  · rintro ⟨v, ⟨hv, hy⟩, rfl⟩
    exact ⟨hy, v, hv, rfl⟩

private theorem connectorPath_lift_fort {r : ℕ} (i : Fin r) (k : Fin 4) (F : Finset V17)
    (hF : IsFort D F) (hsize : 2 ≤ F.card) :
    IsFort (ConnectorPath r) (F.map (copyEmbedding i k)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := hF.1
    exact ⟨copyEmbedding i k v, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
  · intro z hz
    rw [neighbors_inter_copy, Finset.card_map]
    rcases z with j | ⟨j, l, x⟩
    · change (F.filter (fun _ => j = i)).card ≠ 1
      by_cases hji : j = i
      · simpa [hji] using (show F.card ≠ 1 by omega)
      · simp [hji]
    · change (F.filter (fun v => j = i ∧ l = k ∧ D.Adj x v)).card ≠ 1
      by_cases hji : j = i
      · subst j
        by_cases hlk : l = k
        · subst l
          have hx : x ∉ F := fun h => hz (Finset.mem_map.mpr ⟨x, h, rfl⟩)
          have hinter : F.filter (D.Adj x) = finiteNeighbors D x ∩ F := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_inter, mem_finite_neighbors, and_comm]
          simpa only [eq_self, true_and, hinter] using hF.2 x hx
        · simp [hlk]
      · simp [hji]

/-- The ten indexed supports in one copy, including both root entries. -/
def connectorCertificateFort {r : ℕ} (i : Fin r) (k : Fin 4) (q : Fin 10) :
    Finset (ConnectorPathVertex r) :=
  (localCertificate q).map (copyEmbedding i k)

theorem connector_certificate_fort {r : ℕ} (i : Fin r) (k : Fin 4) (q : Fin 10) :
    IsFort (ConnectorPath r) (connectorCertificateFort i k q) := by
  refine connectorPath_lift_fort i k (localCertificate q) ?_ ?_
  · have hfort : ∀ t : Fin 10, IsFort D (localCertificate t) := by
      simp only [IsFort]
      decide +kernel
    exact hfort q
  · have hsize : ∀ t : Fin 10, 2 ≤ (localCertificate t).card := by decide +kernel
    exact hsize q

private theorem connector_copy_weight_lower {r : ℕ} {w : ConnectorPathVertex r → ℝ}
    (hw : FeasibleWeight (ConnectorPath r) w) (i : Fin r) (k : Fin 4) :
    (10 : ℝ) ≤ 3 * ∑ v : V17, w (.inr (i, k, v)) := by
  apply local_certificate_weight_lower (fun v => w (copyEmbedding i k v)) (fun v => hw.1 _)
  intro q
  have hq := hw.2 _ (connector_certificate_fort i k q)
  simpa only [connectorCertificateFort, Finset.sum_map] using hq

private theorem connector_weight_lower {r : ℕ} {w : ConnectorPathVertex r → ℝ}
    (hw : FeasibleWeight (ConnectorPath r) w) :
    (40 : ℝ) * (r : ℝ) / 3 ≤ ∑ x : ConnectorPathVertex r, w x := by
  have hblocks :
      (∑ i : Fin r, ∑ k : Fin 4, (10 : ℝ)) ≤
        ∑ i : Fin r, ∑ k : Fin 4, 3 * ∑ v : V17, w (.inr (i, k, v)) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => connector_copy_weight_lower hw i k))
  have hcopies :
      (40 : ℝ) * (r : ℝ) ≤ 3 * ∑ q : Fin r × Fin 4 × V17, w (.inr q) := by
    calc
      (40 : ℝ) * (r : ℝ) = ∑ i : Fin r, ∑ k : Fin 4, (10 : ℝ) := by
        simp [mul_comm]
        norm_num
      _ ≤ _ := hblocks
      _ = _ := by simp only [Fintype.sum_prod_type, Finset.mul_sum]
  have hconnectors : 0 ≤ ∑ i : Fin r, w (.inl i) :=
    Finset.sum_nonneg (fun i _ => hw.1 (.inl i))
  rw [Fintype.sum_sum_type]
  linarith

private theorem unit_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    FeasibleWeight G (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, ?_⟩
  intro F hF
  simpa using (Nat.one_le_cast (α := ℝ)).mpr (Finset.card_pos.mpr hF.1)

theorem connectorPath_fractional_lower (r : ℕ) :
    (40 : ℝ) * (r : ℝ) / 3 ≤ fractionalZeroForcing (ConnectorPath r) := by
  unfold fractionalZeroForcing
  apply le_csInf
  · exact ⟨_, fun _ => 1, unit_feasible _, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact connector_weight_lower hw

/-! ## Deleting the connectors -/

private def copyVertexOnPath {r : ℕ} (q : Σ _ : Fin r × Fin 4, V17) :
    ConnectorPathVertex r :=
  copyEmbedding q.1.1 q.1.2 q.2

private def pathCopyBlock {r : ℕ} (A : Matrix (ConnectorPathVertex r) (ConnectorPathVertex r) ℝ)
    (i : Fin r × Fin 4) : Matrix V17 V17 ℝ :=
  A.submatrix (copyEmbedding i.1 i.2) (copyEmbedding i.1 i.2)

private theorem pathCopyBlock_allowed {r : ℕ}
    {A : Matrix (ConnectorPathVertex r) (ConnectorPathVertex r) ℝ}
    (hA : A ∈ SymGraphMatrices (ConnectorPath r)) (i : Fin r × Fin 4) :
    pathCopyBlock A i ∈ SymGraphMatrices D := by
  refine ⟨Matrix.IsSymm.ext (fun x y => hA.1.apply _ _), ?_⟩
  intro x y hxy
  have hne := fun h => hxy ((copyEmbedding i.1 i.2).injective h)
  have h := hA.2 (copyEmbedding i.1 i.2 x) (copyEmbedding i.1 i.2 y) hne
  change _ ↔ i.1 = i.1 ∧ i.2 = i.2 ∧ D.Adj x y at h
  simpa only [pathCopyBlock, Matrix.submatrix_apply, eq_self, true_and] using h

private theorem connector_deleted_eq_blockDiagonal {r : ℕ}
    {A : Matrix (ConnectorPathVertex r) (ConnectorPathVertex r) ℝ}
    (hA : A ∈ SymGraphMatrices (ConnectorPath r)) :
    A.submatrix copyVertexOnPath copyVertexOnPath = Matrix.blockDiagonal' (pathCopyBlock A) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst j
    simp only [Matrix.blockDiagonal'_apply_eq, pathCopyBlock, copyVertexOnPath,
      Matrix.submatrix_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    change A (copyEmbedding i.1 i.2 x) (copyEmbedding j.1 j.2 y) = 0
    let copyIndex (q : Fin r × Fin 4 × V17) : Fin r × Fin 4 := (q.1, q.2.1)
    have hne : copyEmbedding i.1 i.2 x ≠ copyEmbedding j.1 j.2 y := by
      intro heq
      have hindices := congrArg copyIndex
        (Sum.inr.inj (show Sum.inr (i.1, i.2, x) = Sum.inr (j.1, j.2, y) from heq))
      exact hij hindices
    by_contra hn
    have hadj := (hA.2 _ _ hne).mp hn
    change i.1 = j.1 ∧ i.2 = j.2 ∧ D.Adj x y at hadj
    exact hij (Prod.ext hadj.1 hadj.2.1)

/-- Every admissible matrix retains at least `56r` rank on the copy vertices alone. -/
theorem connectorPath_copy_rank_lower {r : ℕ}
    {A : Matrix (ConnectorPathVertex r) (ConnectorPathVertex r) ℝ}
    (hA : A ∈ SymGraphMatrices (ConnectorPath r)) :
    56 * r ≤ (A.submatrix copyVertexOnPath copyVertexOnPath).rank := by
  rw [connector_deleted_eq_blockDiagonal hA, block_rank]
  calc
    56 * r = ∑ _ : Fin r × Fin 4, (14 : ℕ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Nat.nsmul_eq_mul]
      omega
    _ ≤ ∑ i, (pathCopyBlock A i).rank :=
      Finset.sum_le_sum (fun i _ => d_rank_lower _ (pathCopyBlock_allowed hA i))

theorem connectorPath_max_nullity_upper (r : ℕ) :
    maxSymNullity (ConnectorPath r) ≤ 13 * r := by
  unfold maxSymNullity
  apply csSup_le'
  rintro _ ⟨A, hA, rfl⟩
  have hrank :=
    (connectorPath_copy_rank_lower hA).trans (Matrix.rank_submatrix_le A copyVertexOnPath copyVertexOnPath)
  have hdim : A.rank + matrixNullity A = Fintype.card (ConnectorPathVertex r) := by
    simpa only [Matrix.rank, matrixNullity, Module.finrank_pi] using
      A.mulVecLin.finrank_range_add_finrank_ker
  rw [connectorPath_card] at hdim
  omega

/-- A single finite simple graph witnesses all the conditions and the strict gap. -/
theorem connected_bounded_degree_gap_unbounded (L : ℝ) :
    ∃ r : ℕ, 0 < r ∧ (ConnectorPath r).Connected ∧
      Fintype.card (ConnectorPathVertex r) = 69 * r ∧
      (∀ x, (ConnectorPath r).degree x ≤ 70) ∧
      L < fractionalZeroForcing (ConnectorPath r) - (maxSymNullity (ConnectorPath r) : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * L)
  let r := n + 1
  have hpos : 0 < r := Nat.succ_pos n
  have hlarge : 3 * L < (r : ℝ) := by
    change 3 * L < ((n + 1 : ℕ) : ℝ)
    push_cast
    linarith
  refine ⟨r, hpos, connectorPath_connected hpos, connectorPath_card r,
    connectorPath_degree_le r, ?_⟩
  have hz := connectorPath_fractional_lower r
  have hm : (maxSymNullity (ConnectorPath r) : ℝ) ≤ 13 * (r : ℝ) := by
    exact_mod_cast connectorPath_max_nullity_upper r
  linarith
