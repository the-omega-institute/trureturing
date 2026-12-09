/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Lattice/SquarefreeDegrees
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Squarefree Degrees for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.HallTreeEmbedding

/-! A right-rooted support tree for the scaled margins is squarefree on the left. -/

set_option autoImplicit false

open Finset MatrixEhrhartZeta MatrixTransportation SimpleGraph

namespace ThawinrakSquarefree

variable {C R : Type*} [Fintype C] [Fintype R] {q : C → R → Prop}

private abbrev sameSide (f : Flow (augmented q)) (e : Edge (augmented q)) :=
  (support f).deleteEdges {e.key}

open Classical in
private noncomputable def rightSubtree (f : Flow (augmented q)) (e : Edge (augmented q)) :
    Finset R :=
  (rightCut (support f) e).eraseNoneᶜ

omit [Fintype C] in
private theorem mem_rightSubtree {f : Flow (augmented q)} {e : Edge (augmented q)} {j : R} :
    j ∈ rightSubtree f e ↔ ¬(sameSide f e).Reachable e.left (.inr (some j)) := by
  classical
  simp [rightSubtree, rightCut]

omit [Fintype C] [Fintype R] in
private theorem eq_of_incident_separating {f : Flow (augmented q)} (hT : (support f).IsTree)
    {e d : Edge (augmented q)} (he : 0 < f e) (hd : 0 < f d) (hleft : e.left = d.left)
    {v : (C ⊕ R) ⊕ Option R} (hev : ¬(sameSide f e).Reachable e.left v)
    (hdv : ¬(sameSide f d).Reachable d.left v) : e = d := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath e.left v
  have hed := p.mem_edges_of_not_reachable_deleteEdges (e := e.key) hev
  have hdd := p.mem_edges_of_not_reachable_deleteEdges (e := d.key) (hleft.symm ▸ hdv)
  have hed' := hT.isAcyclic.eq_snd_of_adj_start hp ((support_adj_edge f e).mpr he)
    (p.snd_mem_support_of_mem_edges hed)
  have hdadj : (support f).Adj e.left d.right := hleft.symm ▸ (support_adj_edge f d).mpr hd
  unfold Edge.key at hdd
  rw [← hleft] at hdd
  have hdd' := hT.isAcyclic.eq_snd_of_adj_start hp hdadj (p.snd_mem_support_of_mem_edges hdd)
  have hright : e.right = d.right := hed'.trans hdd'.symm
  exact Subtype.ext (Prod.ext (Sum.inl.inj hleft) (Sum.inr.inj hright))

private theorem right_child_value {x : R → ℕ} {f : Flow (augmented q)}
    (hf : Feasible (fun _ => scale R) (columns (C := C) x) f) (hT : (support f).IsTree)
    {e : Edge (augmented q)} (he : 0 < f e)
    (hroot : (sameSide f e).Reachable e.left (.inr none)) :
    f e = scale R - (rightSubtree f e).card := by
  classical
  let U := leftCut (support f) e
  let V := rightCut (support f) e
  let k := (rightSubtree f e).card
  have hn : none ∈ V := by simpa [V, rightCut] using hroot
  have hc : V.eraseNone.card + k = Fintype.card R := by
    simp [k, rightSubtree, V, card_compl, card_le_univ]
  have hnot : ¬(sameSide f e).Reachable e.left e.right :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic)
      ((support_adj_edge f e).mpr he))
  have hk : 0 < k := by
    cases h : e.val.2 with
    | none => exact (hnot (by simpa [Edge.right, h] using hroot)).elim
    | some j =>
      exact card_pos.mpr ⟨j, mem_rightSubtree.mpr (by simpa [Edge.right, h] using hnot)⟩
  have hV : V.eraseNone.insertNone = V := by
    rw [insertNone_eraseNone, insert_eq_of_mem hn]
  have hrows : (∑ u ∈ U, row f u) = scale R * U.card := by
    simp [hf.2.1, mul_comm]
  have hcols : (∑ v ∈ V, col f v) =
      scale R * ((Fintype.card C : ℤ) - ∑ j, (x j : ℤ) +
        ∑ j ∈ V.eraseNone, (x j + 1 : ℤ)) + k := by
    conv_lhs => rw [← hV]
    rw [Finset.sum_insertNone]
    simp only [hf.2.2, columns, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    have hc' : (V.eraseNone.card : ℤ) + k = Fintype.card R := by exact_mod_cast hc
    linarith [hc']
  have hz (d : Edge (augmented q)) (hd : ¬ 0 < f d) : f d = 0 :=
    le_antisymm (not_lt.mp hd) (hf.1 d)
  have hcut := forest_edge_eq_cut hT.isAcyclic hz he
  change f e = (∑ u ∈ U, row f u) - ∑ v ∈ V, col f v at hcut
  rw [hrows, hcols] at hcut
  have hdiv : scale R ∣ f e + k - scale R := by
    refine ⟨(U.card : ℤ) - ((Fintype.card C : ℤ) - ∑ j, (x j : ℤ) +
        ∑ j ∈ V.eraseNone, (x j + 1 : ℤ)) - 1, ?_⟩
    rw [hcut]
    ring
  have hfM := edge_le_scale hf e
  change f e = scale R - k
  have hkM : (k : ℤ) < scale R := by unfold scale; omega
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
  omega

open Classical in
/-- Each left vertex has at most two incident edges in a feasible tree support
with the scaled column residues. -/
theorem left_degree_le_two {x : R → ℕ} {f : Flow (augmented q)}
    (hf : Feasible (fun _ => scale R) (columns (C := C) x) f) (hT : (support f).IsTree)
    (u : C ⊕ R) :
    (univ.filter (fun e : Edge (augmented q) => 0 < f e ∧ e.val.1 = u)).card ≤ 2 := by
  classical
  let A := univ.filter (fun e : Edge (augmented q) => 0 < f e ∧ e.val.1 = u)
  let onRootSide (e : Edge (augmented q)) := (sameSide f e).Reachable e.left (.inr none)
  have sameLeft {e d : Edge (augmented q)} (he : e ∈ A) (hd : d ∈ A) :
      e.left = d.left := congrArg Sum.inl ((mem_filter.mp he).2.2.trans (mem_filter.mp hd).2.2.symm)
  have hone : (A.filter (fun e => ¬ onRootSide e)).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he d hd
    obtain ⟨heA, her⟩ := mem_filter.mp he
    obtain ⟨hdA, hdr⟩ := mem_filter.mp hd
    exact eq_of_incident_separating hT (mem_filter.mp heA).2.1 (mem_filter.mp hdA).2.1
      (sameLeft heA hdA) her hdr
  have htwo : (A.filter onRootSide).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he d hd
    obtain ⟨heA, her⟩ := mem_filter.mp he
    obtain ⟨hdA, hdr⟩ := mem_filter.mp hd
    by_contra hne
    have hepos := (mem_filter.mp heA).2.1
    have hdpos := (mem_filter.mp hdA).2.1
    have hdisj : Disjoint (rightSubtree f e) (rightSubtree f d) := by
      apply Finset.disjoint_left.mpr
      intro j hej hdj
      exact hne (eq_of_incident_separating hT hepos hdpos (sameLeft heA hdA)
        (mem_rightSubtree.mp hej) (mem_rightSubtree.mp hdj))
    have hcard : (rightSubtree f e).card + (rightSubtree f d).card ≤ Fintype.card R := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_univ _
    have heval := right_child_value hf hT hepos her
    have hdval := right_child_value hf hT hdpos hdr
    have hbound : f e + f d ≤ scale R := by
      have hrow := hf.2.1 u
      rw [row_eq_sum] at hrow
      change _ = scale R at hrow
      have hfun (g : Edge (augmented q)) : @ite ℤ (u = g.val.1) (Classical.propDecidable _)
          (f g) 0 = if u = g.val.1 then f g else 0 := by
        by_cases hg : u = g.val.1 <;> simp [hg]
      simp only [hfun] at hrow
      have hsum := sum_le_sum_of_subset_of_nonneg
        (s := {e, d}) (subset_univ _) (f := fun g => if u = g.val.1 then f g else 0)
        (fun g _ _ => by split <;> simp [hf.1 g])
      have heu := (mem_filter.mp heA).2.2.symm
      have hdu := (mem_filter.mp hdA).2.2.symm
      rw [sum_pair hne] at hsum
      rw [ite_eq_left heu, ite_eq_left hdu] at hsum
      exact hsum.trans (le_of_eq hrow)
    unfold scale at *
    omega
  have hs := card_filter_add_card_filter_not (s := A) (p := onRootSide)
  change A.card ≤ 2
  omega

open Classical in
/-- The canonical scaled minimum injects Hall demands into admissible trees
whose left degrees are at most two. -/
noncomputable def hallEmbeddingSquarefreeTrees (q : C → R → Prop)
    [LinearOrder (Edge (augmented q))] :
    HallDemands q ↪ {T : AdmissibleTrees (augmented q) // ∀ u,
      (univ.filter (fun e : Edge (augmented q) => T.1 e ∧ e.val.1 = u)).card ≤ 2} := by
  let f (x : HallDemands q) := (exists_minimum_admissible q x).choose
  have hf (x : HallDemands q) := (exists_minimum_admissible q x).choose_spec
  refine
    { toFun := fun x => ⟨⟨(fun e => 0 < f x e), (hf x).2⟩, by
        intro u
        have h := left_degree_le_two (hf x).1.1 (hf x).2.choose u
        convert h using 1
        congr 1
        ext e
        simp only [mem_filter, mem_univ, true_and]
        rfl⟩
      inj' := ?_ }
  intro x y he
  have hs := congrArg (fun T => graph T.1.1) he
  exact Subtype.ext (eq_of_same_forest (hf x).1.1 (hf y).1.1 (hf x).2.choose.isAcyclic hs).2

end ThawinrakSquarefree


