/- GID: D5/S3/Combinatorics/Graph/Eulerian/BipartiteArborescence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Eulerian/BipartiteArborescence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.SchurComplement]
   utility: none
   digest: A normalized inward arborescence count equals a Gram determinant for every fixed root. -/

import D5.S3.Combinatorics.Graph.DirectedAllMinorsMatrixTree
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Inward arborescences of complete bipartite orientations

For the labeled complete bipartite graph, the normalized count at any fixed root
has the determinant in Eq. (14) of Pico Gilman, *Ratios of Bounds on Arborescences*,
arXiv:2612.00800v1, §3. The matrix of signs here is twice the half-sign matrix there.
https://arxiv.org/html/2612.00800v1#S3.E14
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Eulerian.BipartiteArborescence

open Matrix BigOperators
open scoped Matrix

private def underlying {α : Type*} (F : Finset (α × α)) : SimpleGraph α :=
  SimpleGraph.fromRel (fun i j => (i, j) ∈ F)

/-- Edges are stored as (parent, child); the original arc goes from child to parent.
Connectedness and acyclicity refer to the undirected spanning graph. -/
private def Rooted {α : Type*} (r : α) (F : Finset (α × α)) : Prop :=
  (∀ edge ∈ F, edge.1 ≠ edge.2) ∧ (underlying F).IsAcyclic ∧
  (∀ v, (underlying F).Reachable v r) ∧
  (∀ i j, (i, j) ∈ F → (underlying F).dist r i < (underlying F).dist r j)

def InArborescence {α : Type*} (E : α → α → Prop) (r : α) :=
  {F : Finset (α × α) // Rooted r F ∧ ∀ edge ∈ F, E edge.2 edge.1}

noncomputable instance {α : Type*} [Fintype α] (E : α → α → Prop) (r : α) :
    Fintype (InArborescence E r) := by
  classical
  unfold InArborescence
  infer_instance

private theorem inward_card_fin {N : ℕ} (E : Fin N → Fin N → Prop) [DecidableRel E] (r : Fin N)
    (L : Matrix (Fin N) (Fin N) ℚ) (hcol : ∀ j, ∑ i, L i j = 0)
    (hoff : ∀ i j, i ≠ j → L i j = if E j i then -1 else 0) :
    (L.submatrix (fun i : {v : Fin N // v ≠ r} => i.val)
      (fun i : {v : Fin N // v ≠ r} => i.val)).det =
      (Fintype.card (InArborescence E r) : ℚ) := by
  classical
  let U : Finset (Fin N) := {r}
  have hU : U.card = 1 := by simp [U]
  let u : Fin (N - 1) ≃o ↥(Uᶜ) := Uᶜ.orderIsoOfFin (by simp [Finset.card_compl, hU])
  let e : Fin (N - 1) ≃ {v : Fin N // v ≠ r} :=
    u.toEquiv.trans (Equiv.subtypeEquivRight (by simp [U]))
  let IsForest (F : Finset (Fin N × Fin N)) : Prop :=
    (∀ edge ∈ F, edge.1 ≠ edge.2) ∧
    (underlying F).IsAcyclic ∧
    (∀ v, ∃! u, u ∈ U ∧ (underlying F).Reachable v u) ∧
    (∀ v, ∃! w, w ∈ U ∧ (underlying F).Reachable v w) ∧
    (∀ i j, (i, j) ∈ F → ∀ u ∈ U, (underlying F).Reachable u i →
      (underlying F).dist u i < (underlying F).dist u j)
  let Forest := {F : Finset (Fin N × Fin N) // IsForest F}
  have hforest (F : Finset (Fin N × Fin N)) : IsForest F ↔ Rooted r F := by
    constructor
    · rintro ⟨hn, ha, hr, _, hd⟩
      have hreach (v : Fin N) : (underlying F).Reachable v r := by
        obtain ⟨u, ⟨hu, hreach⟩, _⟩ := hr v
        have heq : u = r := by simpa [U] using hu
        exact heq ▸ hreach
      exact ⟨hn, ha, hreach, fun i j hij => hd i j hij r (by simp [U]) (hreach i).symm⟩
    · rintro ⟨hn, ha, hr, hd⟩
      have hreach (v : Fin N) : ∃! u, u ∈ U ∧ (underlying F).Reachable v u := by
        exact ⟨r, ⟨by simp [U], hr v⟩, fun u hu => by simpa [U] using hu.1⟩
      refine ⟨hn, ha, hreach, hreach, ?_⟩
      intro i j hij u hu _
      have heq : u = r := by simpa [U] using hu
      subst u
      exact hd i j hij
  have hnegcol (j : Fin N) : ∑ i, (-L) i j = 0 := by
    simp [hcol]
  have hN : 0 < N := r.pos
  have hparity : N + 1 + (∑ i ∈ U, i.val) + ∑ i ∈ U, i.val = (N - 1) + 2 * (1 + r.val) := by
    simp [U]
    omega
  have hsign (p : Equiv.Perm (Fin 1)) :
      ((((-1 : ℤ) ^ (N + 1 + (∑ i ∈ U, i.val) + ∑ i ∈ U, i.val)) *
        (Equiv.Perm.sign p : ℤ) : ℤ) : ℚ) = (-1 : ℚ) ^ (N - 1) := by
    have hp : p = 1 := Subsingleton.elim _ _
    rw [hp, hparity]
    norm_num [pow_add, pow_mul]
  obtain ⟨matching, _, hdet⟩ :=
    D5.S3.Combinatorics.Graph.DirectedAllMinorsMatrixTree.directed_all_minors_matrix_tree
      (-L) U U hU hU (by decide) hnegcol
  change ((-L).submatrix (fun i => (e i).val) (fun i => (e i).val)).det =
    ∑ F : Forest, _ at hdet
  let A : Matrix {v : Fin N // v ≠ r} {v : Fin N // v ≠ r} ℚ :=
    L.submatrix Subtype.val Subtype.val
  have hleft : ((-L).submatrix (fun i => (e i).val) (fun i => (e i).val)).det =
      (-1 : ℚ) ^ (N - 1) * A.det := by
    change (-(A.submatrix e e)).det = _
    rw [Matrix.det_neg, Fintype.card_fin, det_submatrix_equiv_self]
  rw [hleft] at hdet
  simp only [hsign, ← Finset.mul_sum] at hdet
  have hsum := mul_left_cancel₀ (pow_ne_zero (N - 1) (by norm_num : (-1 : ℚ) ≠ 0)) hdet
  change A.det = _
  rw [hsum]
  let Good (F : Forest) := ∀ edge ∈ F.val, E edge.2 edge.1
  have hweight (F : Forest) : (∏ edge ∈ F.val, (-L) edge.1 edge.2) =
      if Good F then 1 else 0 := by
    by_cases H : Good F
    · rw [ite_eq_left H]
      apply Finset.prod_eq_one
      intro edge hedge
      have hn := F.property.1 edge hedge
      simp [hoff _ _ hn, H edge hedge]
    · rw [ite_eq_right H]
      change ¬ (∀ edge ∈ F.val, E edge.2 edge.1) at H
      push Not at H
      obtain ⟨edge, hedge, hbad⟩ := H
      have hn := F.property.1 edge hedge
      exact Finset.prod_eq_zero hedge (by simp [hoff _ _ hn, hbad])
  simp_rw [hweight]
  rw [← Finset.sum_filter]
  let et : {F : Forest // Good F} ≃ InArborescence E r :=
    { toFun := fun F => ⟨F.val.val, (hforest _).mp F.val.property, F.property⟩
      invFun := fun F => ⟨⟨F.val, (hforest _).mpr F.property.1⟩, F.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : (Finset.univ.filter Good).card = Fintype.card {F : Forest // Good F} :=
    Fintype.card_of_subtype _ (fun _ => by simp) |>.symm
  simp [hcard, Fintype.card_congr et]


private theorem dist_map_le {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G →g H) {u v : α} (h : G.Reachable u v) :
    H.dist (f u) (f v) ≤ G.dist u v := by
  obtain ⟨p, _, hp⟩ := h.exists_path_of_dist
  simpa only [SimpleGraph.Walk.length_map, hp] using SimpleGraph.dist_le (p.map f)

private theorem dist_iso {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G ≃g H) {u v : α} (h : G.Reachable u v) :
    H.dist (f u) (f v) = G.dist u v := by
  refine le_antisymm (dist_map_le f.toHom h) ?_
  have h' := dist_map_le f.symm.toHom (h.map f.toHom)
  change G.dist (f.symm (f u)) (f.symm (f v)) ≤ H.dist (f u) (f v) at h'
  simpa only [RelIso.symm_apply_apply] using h'

private abbrev mapEdges {α β : Type*} (e : α ≃ β) :=
  (e.prodCongr e).finsetCongr

private theorem mem_mapEdges {α β : Type*} (e : α ≃ β) (F : Finset (α × α)) (u v : α) :
    (e u, e v) ∈ mapEdges e F ↔ (u, v) ∈ F := by
  change (e.prodCongr e) (u, v) ∈ F.map (e.prodCongr e).toEmbedding ↔ _
  exact Finset.mem_map' (e.prodCongr e).toEmbedding

private def underlyingIso {α β : Type*} (e : α ≃ β) (F : Finset (α × α)) :
    underlying F ≃g underlying (mapEdges e F) where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    change (e u ≠ e v ∧ ((e u, e v) ∈ mapEdges e F ∨ (e v, e u) ∈ mapEdges e F)) ↔
      (u ≠ v ∧ ((u, v) ∈ F ∨ (v, u) ∈ F))
    rw [mem_mapEdges, mem_mapEdges, e.injective.ne_iff]

private theorem rooted_map {α β : Type*} (e : α ≃ β) (r : α) {F : Finset (α × α)}
    (h : Rooted r F) : Rooted (e r) (mapEdges e F) := by
  let f := underlyingIso e F
  refine ⟨?_, f.isAcyclic_iff.mp h.2.1, ?_, ?_⟩
  · rintro ⟨i, j⟩ hij
    obtain ⟨u, rfl⟩ := e.surjective i
    obtain ⟨v, rfl⟩ := e.surjective j
    exact e.injective.ne (h.1 (u, v) ((mem_mapEdges e F u v).mp hij))
  · intro i
    obtain ⟨u, rfl⟩ := e.surjective i
    exact (h.2.2.1 u).map f.toHom
  · intro i j hij
    obtain ⟨u, rfl⟩ := e.surjective i
    obtain ⟨v, rfl⟩ := e.surjective j
    change (underlying _).dist (f r) (f u) < (underlying _).dist (f r) (f v)
    rw [dist_iso f (h.2.2.1 u).symm, dist_iso f (h.2.2.1 v).symm]
    exact h.2.2.2 u v ((mem_mapEdges e F u v).mp hij)

private theorem map_rooted_iff {α β : Type*} (e : α ≃ β) (r : α) (F : Finset (α × α)) :
    Rooted (e r) (mapEdges e F) ↔ Rooted r F := by
  refine ⟨fun h => ?_, rooted_map e r⟩
  have h' := rooted_map e.symm (e r) h
  change Rooted (e.symm (e r)) ((mapEdges e).symm (mapEdges e F)) at h'
  simpa only [Equiv.symm_apply_apply] using h'

/-- The cofactor computes the number of inward spanning trees on the named vertices. -/
private theorem inward_card {α : Type*} [Fintype α] [DecidableEq α]
    (E : α → α → Prop) [DecidableRel E] (r : α)
    (L : Matrix α α ℚ) (hcol : ∀ j, ∑ i, L i j = 0)
    (hoff : ∀ i j, i ≠ j → L i j = if E j i then -1 else 0) :
    (L.submatrix (fun i : {v : α // v ≠ r} => i.val)
      (fun i : {v : α // v ≠ r} => i.val)).det =
      (Fintype.card (InArborescence E r) : ℚ) := by
  let e := Fintype.equivFin α
  let E' (i j : Fin (Fintype.card α)) := E (e.symm i) (e.symm j)
  let : DecidableRel E' := fun i j => inferInstanceAs (Decidable (E (e.symm i) (e.symm j)))
  let L' := L.submatrix e.symm e.symm
  let er : {v : α // v ≠ r} ≃ {v : Fin (Fintype.card α) // v ≠ e r} :=
    e.subtypeEquiv (fun _ => e.injective.ne_iff.symm)
  have hcol' (j) : ∑ i, L' i j = 0 := by
    change ∑ i, L (e.symm i) (e.symm j) = 0
    exact (e.symm.sum_comp (fun i => L i (e.symm j))).trans (hcol _)
  have hoff' i j (hne : i ≠ j) : L' i j = if E' j i then -1 else 0 :=
    hoff _ _ (e.symm.injective.ne hne)
  have h := inward_card_fin E' (e r) L' hcol' hoff'
  have hminor :
      ((L'.submatrix (fun i : {v : Fin (Fintype.card α) // v ≠ e r} => i.val)
        (fun i : {v : Fin (Fintype.card α) // v ≠ e r} => i.val)).submatrix er er) =
      L.submatrix (fun i : {v : α // v ≠ r} => i.val)
        (fun i : {v : α // v ≠ r} => i.val) := by
    ext i j
    simp [L', er, Matrix.submatrix_apply]
  have hcard : Fintype.card (InArborescence E r) =
      Fintype.card (InArborescence E' (e r)) := by
    apply Fintype.card_congr
    apply (mapEdges e).subtypeEquiv
    intro F
    rw [map_rooted_iff]
    apply and_congr_right
    intro _
    constructor
    · rintro h ⟨i, j⟩ hij
      obtain ⟨u, rfl⟩ := e.surjective i
      obtain ⟨v, rfl⟩ := e.surjective j
      simpa only [E', Equiv.symm_apply_apply] using h (u, v) ((mem_mapEdges e F u v).mp hij)
    · rintro h ⟨u, v⟩ huv
      simpa only [E', Equiv.symm_apply_apply] using h (e u, e v) ((mem_mapEdges e F u v).mpr huv)
  rw [← hminor, det_submatrix_equiv_self, h, hcard]

private abbrev Away {α : Type*} (r : α) := {i : α // i ≠ r}

private def splitRoot {α : Type*} [DecidableEq α] (r : α) : Away r ⊕ PUnit.{1} ≃ α :=
  (Equiv.optionEquivSumPUnit.{0} _).symm.trans (Equiv.optionSubtypeNe r)

@[simp] private theorem splitRoot_left {α : Type*} [DecidableEq α] (r : α) (i : Away r) :
    splitRoot r (.inl i) = i := rfl

@[simp] private theorem splitRoot_right {α : Type*} [DecidableEq α] (r : α) (i : PUnit.{1}) :
    splitRoot r (.inr i) = r := by cases i; rfl

/-- A matrix with unit row and column sums has determinant equal to the size of the
matrix times any principal cofactor after subtracting the averaging projection. -/
private theorem det_sub_average_cofactor {α : Type*} [Fintype α] [DecidableEq α]
    (r : α) (A : Matrix α α ℚ) (hr : ∀ i, ∑ j, A i j = 1)
    (hc : ∀ j, ∑ i, A i j = 1) :
    (A.submatrix (Subtype.val : Away r → α) Subtype.val -
      (of fun _ _ => (Fintype.card α : ℚ)⁻¹)).det =
      A.det / (Fintype.card α : ℚ) := by
  let d : ℚ := Fintype.card α
  have hd : d ≠ 0 := by
    have : Nonempty α := ⟨r⟩
    change (Fintype.card α : ℚ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  let R := A.updateRow r (fun _ => 1)
  let S := R.updateCol r (fun i => if i = r then d else 1)
  have hR : R.det = A.det := by
    have h := A.det_updateRow_sum r (fun _ => (1 : ℚ))
    have hrw : (∑ k, (1 : ℚ) • A k) = (fun _ => 1) := by
      funext j
      rw [Finset.sum_apply]
      simpa only [one_smul] using hc j
    rw [hrw, one_smul] at h
    exact h
  have hS : S.det = R.det := by
    have h := R.det_updateCol_sum r (fun _ => (1 : ℚ))
    have hrw : (fun k => ∑ i, (1 : ℚ) • R k i) = (fun i => if i = r then d else 1) := by
      funext i
      by_cases hi : i = r
      · subst i
        simp [R, d]
      · simpa [R, hi] using hr i
    rw [hrw, one_smul] at h
    exact h
  let B : Matrix (Away r) (Away r) ℚ := A.submatrix Subtype.val Subtype.val
  let U : Matrix (Away r) PUnit.{1} ℚ := of fun _ _ => 1
  let V : Matrix PUnit.{1} (Away r) ℚ := of fun _ _ => d⁻¹
  let D : Matrix PUnit.{1} PUnit.{1} ℚ := d • 1
  have hblock : S.submatrix (splitRoot r) (splitRoot r) = fromBlocks B U (d • V) D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [S, R, B, submatrix_apply, i.property, j.property]
    · simp [S, U, submatrix_apply, i.property]
    · simp [S, R, V, hd, submatrix_apply, j.property]
    · simp [S, D, submatrix_apply]
  have hfactor : fromBlocks B U (d • V) D =
      fromBlocks (1 : Matrix (Away r) (Away r) ℚ) 0 0 D * fromBlocks B U V 1 := by
    rw [fromBlocks_multiply]
    simp [D]
  have hUV : U * V = of fun _ _ => d⁻¹ := by
    ext i j
    simp [U, V, mul_apply]
  have hDet : A.det = d * (B - of fun _ _ => d⁻¹).det := by
    rw [← hR, ← hS, ← det_submatrix_equiv_self (splitRoot r), hblock, hfactor,
      det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, det_fromBlocks_one₂₂, hUV]
    simp [D]
  exact (eq_div_iff hd).2 (by rw [mul_comm]; exact hDet.symm)

abbrev Vertices (n m : ℕ) := Fin n ⊕ Fin m

/-- The entries of the left-to-right and right-to-left adjacency blocks. -/
private def forward {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ) : Matrix (Fin n) (Fin m) ℚ :=
  of fun i j => (1 + B i j) / 2

private def backward {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ) : Matrix (Fin m) (Fin n) ℚ :=
  of fun j i => (1 - B i j) / 2

/-- The outward-degree Laplacian with the left root deleted. -/
private noncomputable def leftCofactor {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ) (r : Fin n) :
    Matrix (Away r ⊕ Fin m) (Away r ⊕ Fin m) ℚ :=
  fromBlocks ((m / 2 : ℚ) • 1) (-(forward B).submatrix Subtype.val id)
    (-(backward B).submatrix id Subtype.val) ((n / 2 : ℚ) • 1)

private theorem scaled_leftCofactor {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ)
    (r : Fin n) (hm : 0 < m) :
    fromBlocks ((2 / m : ℚ) • 1) 0 0 ((2 / n : ℚ) • 1) * leftCofactor B r =
      fromBlocks 1 (-(2 / m : ℚ) • (forward B).submatrix Subtype.val id)
        (-(2 / n : ℚ) • (backward B).submatrix id Subtype.val) 1 := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast r.pos.ne'
  rw [leftCofactor, fromBlocks_multiply]
  simp [smul_smul, neg_smul,
    show (m / 2 : ℚ) * (2 / m) = 1 by field_simp,
    show (n / 2 : ℚ) * (2 / n) = 1 by field_simp]

private theorem normalizedProduct {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ)
    (r : Fin n) (hm : 0 < m) (hr : ∀ i, ∑ j, B i j = 0) :
    (-(2 / m : ℚ) • (forward B).submatrix (Subtype.val : Away r → Fin n) id) *
      (-(2 / n : ℚ) • (backward B).submatrix id (Subtype.val : Away r → Fin n)) =
      of (fun _ _ => (n : ℚ)⁻¹) -
        (((m : ℚ) * n)⁻¹ • (B * Bᵀ)).submatrix Subtype.val Subtype.val := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast r.pos.ne'
  ext i j
  simp only [mul_apply, Matrix.smul_apply, smul_eq_mul, submatrix_apply, id_eq, forward, backward,
    of_apply, Matrix.sub_apply, transpose_apply]
  conv_lhs =>
    arg 2
    ext k
    rw [show (-(2 / (m : ℚ)) * ((1 + B i k) / 2)) *
        (-(2 / (n : ℚ)) * ((1 - B j k) / 2)) =
        (((m : ℚ) * n)⁻¹) * (1 + B i k - B j k - B i k * B j k) by
      field_simp
      ring]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hr, add_zero, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [mul_sub]
  congr 1
  field_simp

private theorem gram_row_sum {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ)
    (hc : ∀ j, ∑ i, B i j = 0) (i : Fin n) :
    ∑ j, (B * Bᵀ) i j = 0 := by
  simp only [mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hc]

private theorem gram_col_sum {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ)
    (hc : ∀ j, ∑ i, B i j = 0) (j : Fin n) :
    ∑ i, (B * Bᵀ) i j = 0 := by
  have hs : (B * Bᵀ)ᵀ = B * Bᵀ := by rw [transpose_mul, transpose_transpose]
  change ∑ i, (B * Bᵀ)ᵀ j i = 0
  rw [hs]
  exact gram_row_sum B hc j

/-- Schur complement at an arbitrary fixed left vertex. Both balance conditions are used.
The powers on the left are Gilman's normalization, with a full-sign matrix in the Gram term. -/
private theorem normalized_left_cofactor {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ)
    (r : Fin n) (hm : 0 < m) (hr : ∀ i, ∑ j, B i j = 0)
    (hc : ∀ j, ∑ i, B i j = 0) :
    (leftCofactor B r).det * (2 / m : ℚ) ^ (n - 1) * (2 / n : ℚ) ^ (m - 1) =
      (1 + ((m : ℚ) * n)⁻¹ • (Bᵀ * B)).det / 2 := by
  have hcard : Fintype.card (Away r) = n - 1 := by
    have h := Fintype.card_congr (splitRoot r)
    simp only [Fintype.card_sum, Fintype.card_punit, Fintype.card_fin] at h
    omega
  have hscaled := congrArg Matrix.det (scaled_leftCofactor B r hm)
  rw [det_mul, det_fromBlocks_zero₂₁, det_smul, det_smul, det_one, det_one,
    mul_one, mul_one, hcard, Fintype.card_fin, det_fromBlocks_one₂₂,
    normalizedProduct B r hm hr] at hscaled
  let t : ℚ := ((m : ℚ) * n)⁻¹
  let A : Matrix (Fin n) (Fin n) ℚ := 1 + t • (B * Bᵀ)
  have hrow (i : Fin n) : ∑ j, A i j = 1 := by
    simp [A, Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum, gram_row_sum B hc, one_apply]
  have hcol (j : Fin n) : ∑ i, A i j = 1 := by
    simp [A, Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum, gram_col_sum B hc, one_apply]
  have hsub : A.submatrix (Subtype.val : Away r → Fin n) (Subtype.val : Away r → Fin n) =
      1 + (t • (B * Bᵀ)).submatrix Subtype.val Subtype.val := by
    rw [Matrix.submatrix_add]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, Subtype.ext_iff]
  have hdet := det_sub_average_cofactor r A hrow hcol
  rw [hsub, Fintype.card_fin] at hdet
  rw [sub_sub_eq_add_sub, hdet] at hscaled
  have hswap : A.det = (1 + t • (Bᵀ * B)).det := by
    have h := det_one_add_mul_comm (t • B) Bᵀ
    rw [Matrix.smul_mul, Matrix.mul_smul] at h
    exact h
  rw [← hswap]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow : (2 / n : ℚ) ^ m = (2 / n : ℚ) ^ (m - 1) * (2 / n) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    exact pow_succ _ _
  rw [hpow] at hscaled
  field_simp at hscaled ⊢
  linear_combination hscaled

abbrev Orientation (n m : ℕ) := Fin n → Fin m → Bool

/-- The two named parts have all cross-edges and each Boolean chooses one direction. -/
def arc {n m : ℕ} (o : Orientation n m) : Vertices n m → Vertices n m → Prop
  | .inl i, .inr j => o i j = true
  | .inr j, .inl i => o i j = false
  | _, _ => False

instance {n m : ℕ} (o : Orientation n m) : DecidableRel (arc o)
  | .inl _, .inr _ | .inr _, .inl _ => inferInstanceAs (Decidable (_ = _ : Prop))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id

private def adjacency {n m : ℕ} (o : Orientation n m) (u v : Vertices n m) : ℚ :=
  if arc o u v then 1 else 0

/-- Equality of outdegree and indegree at every named vertex. The sums of rational
indicators are the corresponding natural cardinalities embedded into the rationals. -/
def IsEulerian {n m : ℕ} (o : Orientation n m) : Prop :=
  ∀ v, (∑ u, adjacency o v u) = ∑ u, adjacency o u v

def signs {n m : ℕ} (o : Orientation n m) : Matrix (Fin n) (Fin m) ℚ :=
  of fun i j => if o i j = true then 1 else -1

def Balanced {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ) : Prop :=
  (∀ i j, B i j = 1 ∨ B i j = -1) ∧
  (∀ i, ∑ j, B i j = 0) ∧ (∀ j, ∑ i, B i j = 0)

private theorem sign_eq_difference {n m : ℕ} (o : Orientation n m) (i : Fin n) (j : Fin m) :
    signs o i j = adjacency o (.inl i) (.inr j) - adjacency o (.inr j) (.inl i) := by
  cases h : o i j <;> norm_num [signs, adjacency, arc, h]

private theorem eulerian_iff_balanced {n m : ℕ} (o : Orientation n m) :
    IsEulerian o ↔ Balanced (signs o) := by
  have hrow (i : Fin n) : (∑ j, signs o i j) =
      (∑ u, adjacency o (.inl i) u) - ∑ u, adjacency o u (.inl i) := by
    simp [Fintype.sum_sum_type, adjacency, arc, sign_eq_difference, Finset.sum_sub_distrib]
  have hcol (j : Fin m) : (∑ i, signs o i j) =
      (∑ u, adjacency o u (.inr j)) - ∑ u, adjacency o (.inr j) u := by
    simp [Fintype.sum_sum_type, adjacency, arc, sign_eq_difference, Finset.sum_sub_distrib]
  constructor
  · intro he
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · cases h : o i j <;> simp [signs, h]
    · rw [hrow, he, sub_self]
    · rw [hcol, he, sub_self]
  · rintro ⟨_, hr, hc⟩ v
    rcases v with i | j
    · exact sub_eq_zero.mp ((hrow i).symm.trans (hr i))
    · exact (sub_eq_zero.mp ((hcol j).symm.trans (hc j))).symm

/-- This equivalence retains the vertex labels and sends the left-to-right arc to +1. -/
def eulerianEquivBalanced (n m : ℕ) :
    {o : Orientation n m // IsEulerian o} ≃ {B : Matrix (Fin n) (Fin m) ℚ // Balanced B} where
  toFun o := ⟨signs o.val, (eulerian_iff_balanced _).mp o.property⟩
  invFun B := ⟨fun i j => decide (B.val i j = 1), by
    apply (eulerian_iff_balanced _).mpr
    have h : signs (fun i j => decide (B.val i j = 1)) = B.val := by
      ext i j
      rcases B.property.1 i j with h | h <;> norm_num [signs, h]
    rw [h]
    exact B.property⟩
  left_inv o := by
    apply Subtype.ext
    funext i j
    cases h : o.val i j <;> norm_num [signs, h]
  right_inv B := by
    apply Subtype.ext
    ext i j
    rcases B.property.1 i j with h | h <;> norm_num [signs, h]

private theorem forward_eq {n m : ℕ} (o : Orientation n m) (i : Fin n) (j : Fin m) :
    forward (signs o) i j = adjacency o (.inl i) (.inr j) := by
  cases h : o i j <;> norm_num [forward, signs, adjacency, arc, h]

private theorem backward_eq {n m : ℕ} (o : Orientation n m) (i : Fin n) (j : Fin m) :
    backward (signs o) j i = adjacency o (.inr j) (.inl i) := by
  cases h : o i j <;> norm_num [backward, signs, adjacency, arc, h]

/-- Gilman's outward-degree Laplacian, specialized using the IsEulerian half-degrees. -/
private def laplacian {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ) : Matrix (Vertices n m) (Vertices n m) ℚ :=
  fromBlocks ((m / 2 : ℚ) • 1) (-forward B) (-backward B) ((n / 2 : ℚ) • 1)

private theorem laplacian_rows {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ)
    (hB : Balanced B) (v : Vertices n m) : ∑ u, laplacian B v u = 0 := by
  have hr (i : Fin n) : ∑ j, forward B i j = m / 2 := by
    simp only [forward, of_apply, ← Finset.sum_div, Finset.sum_add_distrib, hB.2.1 i]
    simp
  have hc (j : Fin m) : ∑ i, backward B j i = n / 2 := by
    simp only [backward, of_apply, ← Finset.sum_div, Finset.sum_sub_distrib, hB.2.2 j]
    simp
  rcases v with i | j
  · simp [laplacian, Fintype.sum_sum_type, one_apply, hr]
  · simp [laplacian, Fintype.sum_sum_type, one_apply, hc]

private theorem laplacian_offdiag {n m : ℕ} (o : Orientation n m)
    (u v : Vertices n m) (hne : u ≠ v) :
    laplacian (signs o) u v = if arc o u v then -1 else 0 := by
  rcases u with i | i <;> rcases v with j | j
  · have hij : i ≠ j := fun h => hne (congrArg Sum.inl h)
    simp [laplacian, one_apply, hij, arc]
  · cases h : o i j <;> simp [laplacian, forward_eq, adjacency, arc, h]
  · cases h : o j i <;> simp [laplacian, backward_eq, adjacency, arc, h]
  · have hij : i ≠ j := fun h => hne (congrArg Sum.inr h)
    simp [laplacian, one_apply, hij, arc]

private def awayLeft {n m : ℕ} (r : Fin n) :
    Away r ⊕ Fin m ≃ Away (Sum.inl r : Vertices n m) where
  toFun
    | .inl i => ⟨.inl i.val, fun h => i.property (Sum.inl.inj h)⟩
    | .inr j => ⟨.inr j, Sum.inr_ne_inl⟩
  invFun
    | ⟨.inl i, h⟩ => .inl ⟨i, fun he => h (congrArg Sum.inl he)⟩
    | ⟨.inr j, _⟩ => .inr j
  left_inv := by rintro (i | j) <;> rfl
  right_inv := by rintro ⟨i | j, h⟩ <;> rfl

private theorem leftCofactor_eq {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ) (r : Fin n) :
    (((laplacian B).submatrix (Subtype.val : Away (Sum.inl r : Vertices n m) → Vertices n m)
      Subtype.val).submatrix (awayLeft r) (awayLeft r)) = leftCofactor B r := by
  ext u v
  rcases u with i | i <;> rcases v with j | j
  · simp [laplacian, leftCofactor, awayLeft, submatrix_apply, one_apply, Subtype.ext_iff]
  · rfl
  · rfl
  · rfl

private theorem laplacian_cofactor_eq_count {n m : ℕ} (o : Orientation n m)
    (hB : Balanced (signs o)) (v : Vertices n m) :
    ((laplacian (signs o)).submatrix (Subtype.val : Away v → Vertices n m)
      (Subtype.val : Away v → Vertices n m)).det =
      (Fintype.card (InArborescence (arc o) v) : ℚ) := by
  -- The all-minors theorem stores an original arc from child j to parent i in column j.
  have ht := inward_card (arc o) v (laplacian (signs o))ᵀ
    (laplacian_rows _ hB) (fun i j hij => laplacian_offdiag o j i hij.symm)
  rw [← det_transpose ((laplacian (signs o)).submatrix
    (Subtype.val : Away v → Vertices n m) (Subtype.val : Away v → Vertices n m))]
  exact ht

/-- For a labeled Eulerian orientation of the complete bipartite graph, the normalized
number of inward spanning arborescences at any fixed left root is the Gram determinant
form of Gilman's equation (14), expressed with full-sign entries. -/
private theorem normalized_inward_count_left {n m : ℕ} (o : Orientation n m) (he : IsEulerian o)
    (r : Fin n) (hm : 0 < m) :
    (Fintype.card (InArborescence (arc o) (.inl r)) : ℚ) *
        (2 / m : ℚ) ^ (n - 1) * (2 / n : ℚ) ^ (m - 1) =
      (1 + ((m : ℚ) * n)⁻¹ • ((signs o)ᵀ * signs o)).det / 2 := by
  have hB := (eulerian_iff_balanced o).mp he
  have ht := laplacian_cofactor_eq_count o hB (.inl r)
  let A : Matrix (Away (Sum.inl r : Vertices n m)) (Away (Sum.inl r : Vertices n m)) ℚ :=
    (laplacian (signs o)).submatrix Subtype.val Subtype.val
  have hc : A.det = (leftCofactor (signs o) r).det := by
    rw [← leftCofactor_eq (signs o) r]
    exact (det_submatrix_equiv_self (awayLeft r) A).symm
  rw [← ht, hc]
  exact normalized_left_cofactor (signs o) r hm hB.2.1 hB.2.2

private theorem laplacian_swap {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ) :
    (laplacian B).submatrix (Equiv.sumComm (Fin m) (Fin n)) (Equiv.sumComm (Fin m) (Fin n)) =
      laplacian (-Bᵀ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · simp [laplacian, submatrix_apply, forward, backward, sub_eq_add_neg]
  · simp [laplacian, submatrix_apply, forward, backward, sub_neg_eq_add]
  · rfl

private theorem normalized_inward_count_right {n m : ℕ} (o : Orientation n m) (he : IsEulerian o)
    (r : Fin m) (hn : 0 < n) :
    (Fintype.card (InArborescence (arc o) (.inr r)) : ℚ) *
        (2 / m : ℚ) ^ (n - 1) * (2 / n : ℚ) ^ (m - 1) =
      (1 + ((m : ℚ) * n)⁻¹ • ((signs o)ᵀ * signs o)).det / 2 := by
  let B := signs o
  have hB := (eulerian_iff_balanced o).mp he
  let e := Equiv.sumComm (Fin m) (Fin n)
  let er : Away (Sum.inl r : Vertices m n) ≃ Away (Sum.inr r : Vertices n m) :=
    e.subtypeEquiv (fun _ => e.injective.ne_iff.symm)
  let A : Matrix (Away (Sum.inr r : Vertices n m)) (Away (Sum.inr r : Vertices n m)) ℚ :=
    (laplacian B).submatrix Subtype.val Subtype.val
  let S : Matrix (Away (Sum.inl r : Vertices m n)) (Away (Sum.inl r : Vertices m n)) ℚ :=
    (laplacian (-Bᵀ)).submatrix Subtype.val Subtype.val
  have hreindex : A.submatrix er er = S := by
    have h := congrArg (fun M : Matrix (Vertices m n) (Vertices m n) ℚ =>
      M.submatrix (Subtype.val : Away (Sum.inl r : Vertices m n) → Vertices m n)
        (Subtype.val : Away (Sum.inl r : Vertices m n) → Vertices m n)) (laplacian_swap B)
    exact h
  have ht := laplacian_cofactor_eq_count o hB (.inr r)
  have hdet : A.det = (leftCofactor (-Bᵀ) r).det := calc
    A.det = (A.submatrix er er).det := (det_submatrix_equiv_self er A).symm
    _ = S.det := by rw [hreindex]
    _ = _ := by
      rw [← leftCofactor_eq (-Bᵀ) r]
      exact (det_submatrix_equiv_self (awayLeft r) S).symm
  rw [← ht, hdet]
  have h := normalized_left_cofactor (-Bᵀ) r hn
    (fun j => by simp [hB.2.2 j, B]) (fun i => by simp [hB.2.1 i, B])
  simp only [transpose_neg, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h
  let t : ℚ := ((m : ℚ) * n)⁻¹
  have hswap : (1 + t • (B * Bᵀ)).det = (1 + t • (Bᵀ * B)).det := by
    have h' := det_one_add_mul_comm (t • B) Bᵀ
    rw [Matrix.smul_mul, Matrix.mul_smul] at h'
    exact h'
  rw [mul_comm (n : ℚ) (m : ℚ), hswap] at h
  rw [mul_right_comm]
  exact h

/-- Gilman's normalized inward arborescence count for either choice of part of the
fixed root. The vertex set is labeled and the signs record left-to-right arcs as +1. -/
theorem normalized_inward_count {n m : ℕ} (o : Orientation n m) (he : IsEulerian o)
    (v : Vertices n m) (hn : 0 < n) (hm : 0 < m) :
    (Fintype.card (InArborescence (arc o) v) : ℚ) *
        (2 / m : ℚ) ^ (n - 1) * (2 / n : ℚ) ^ (m - 1) =
      (1 + ((m : ℚ) * n)⁻¹ • ((signs o)ᵀ * signs o)).det / 2 := by
  cases v with
  | inl r => exact normalized_inward_count_left o he r hm
  | inr r => exact normalized_inward_count_right o he r hn

end D5.S3.Combinatorics.Graph.Eulerian.BipartiteArborescence
