/- GID: D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Deleting the fixed root matches the depth-two column with two-component labelled forests. -/

import D5.S3.Combinatorics.Graph.TreeRecords.DuchiLilloRecordBijection
import D5.S3.Combinatorics.Graph.CayleyColoring.RootedCoordinates
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.Finite

/-! # The sum of record depths equal to two

The second column of Table 4 in Lillo, Rosas and Trandafir,
*On the enumeration of records of rooted trees and rooted forests* (arXiv:2510.12536v1, §6.2),
counts unrooted forests with two connected components. Label 0 represents the distinguished root.
-/

open Function SimpleGraph

namespace DuchiLillo.DepthTwo

variable {n : ℕ}

/-! ## Records and depth -/

variable {n : ℕ}

private abbrev Child (T : Tree n) := { x : Label n // x ≠ 0 ∧ T.parent x = 0 }

private def records (T : Tree n) : Finset (Label n) := Finset.univ.filter T.Record

private def parentDepthSum (T : Tree n) : ℕ := (records T).sum T.height

/-- Sum the distances to the root over the positive records of a graph tree. -/
noncomputable def graphDepthSum (G : SimpleGraph (Label n)) : ℕ := by
  classical
  exact (Finset.univ.filter (GraphTree.Record G)).sum (fun x => G.dist x 0)

/-- Graph trees on labels 0 through n, rooted at 0, whose record depths sum to two. -/
abbrev Trees (n : ℕ) :=
  {G : {G : SimpleGraph (Label n) // G.IsTree} // graphDepthSum G.val = 2}

/-- Acyclic graphs with two unordered connected components on the positive labels,
represented by `Fin n` via `Fin.succEmb n`. -/
abbrev Forests (n : ℕ) :=
  {F : SimpleGraph (Fin n) // F.IsAcyclic ∧ Nat.card F.ConnectedComponent = 2}

private abbrev ParentTrees (n : ℕ) := {T : Tree n // parentDepthSum T = 2}

private theorem height_one (T : Tree n) (x : Label n) :
    T.height x = 1 ↔ x ≠ 0 ∧ T.parent x = 0 := by
  have hp := T.height_parent x
  constructor
  · intro h
    exact ⟨fun e => by simp [e, (T.height_eq_zero 0).mpr rfl] at h,
      (T.height_eq_zero _).mp (by omega)⟩
  · rintro ⟨hx, hpz⟩
    have hz := (T.height_eq_zero _).mpr hpz
    have hn := mt (T.height_eq_zero x).mp hx
    omega

private theorem child_record (T : Tree n) {x : Label n} (hx : x ≠ 0) (hp : T.parent x = 0) :
    T.Record x := by
  rw [T.record_iff, hp, T.block_zero]
  exact bot_lt_iff_ne_bot.mpr hx

private theorem deep_record_forces_three (T : Tree n) {x : Label n}
    (hr : T.Record x) (hd : 2 ≤ T.height x) : 3 ≤ parentDepthSum T := by
  let y := T.parent^[T.height x - 1] x
  have hy : T.height y = 1 := by
    dsimp [y]
    rw [T.height_iterate]
    omega
  have hne : x ≠ y := fun he => by rw [← he] at hy; omega
  have hy' := (height_one T y).mp hy
  have hm : ({x,y} : Finset (Label n)) ⊆ records T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp [records, hr]
    · simp [records, child_record T hy'.1 hy'.2]
  have hs := Finset.sum_le_sum_of_subset hm (f := T.height)
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton, hy] at hs
  exact (by omega : 3 ≤ T.height x + 1).trans hs

private theorem sum_eq_card (T : Tree n) (h : ∀ x, T.Record x → T.parent x = 0) :
    parentDepthSum T = Nat.card (Child T) := by
  have hf : records T = Finset.univ.filter (fun x => x ≠ 0 ∧ T.parent x = 0) := by
    ext x
    simp only [records, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr => ⟨hr.1, h x hr⟩, fun hc => child_record T hc.1 hc.2⟩
  calc
    parentDepthSum T = (records T).card := by
      unfold parentDepthSum
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro x hx
      have hr := (Finset.mem_filter.mp hx).2
      exact (height_one T x).mpr ⟨hr.1, h x hr⟩
    _ = Nat.card (Child T) := by
      rw [hf, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem parentDepthSum_eq_two (T : Tree n) :
    parentDepthSum T = 2 ↔
      Nat.card (Child T) = 2 ∧ ∀ x, T.Record x → T.parent x = 0 := by
  constructor
  · intro h
    have shallow (x) (hr : T.Record x) : T.parent x = 0 := by
      have hp : T.height x ≠ 0 := mt (T.height_eq_zero x).mp hr.1
      have hd : ¬ 2 ≤ T.height x := fun hd => by
        have := deep_record_forces_three T hr hd
        omega
      exact ((height_one T x).mp (by omega)).2
    exact ⟨(sum_eq_card T shallow).symm.trans h, shallow⟩
  · rintro ⟨hc, h⟩
    exact (sum_eq_card T h).trans hc

private theorem rootWalk_length (T : Tree n) (x : Label n) :
    (T.rootWalk x).length = T.height x := by
  induction x using (measure T.height).wf.induction with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      rw [Tree.rootWalk, dite_eq_left rfl, Walk.length_nil]
      exact ((T.height_eq_zero 0).mpr rfl).symm
    · rw [Tree.rootWalk, dite_eq_right hx, Walk.length_cons,
        ih (T.parent x) (T.height_parent_lt hx), T.height_parent]
      have hpos : T.height x ≠ 0 := mt (T.height_eq_zero x).mp hx
      omega

private theorem height_eq_dist (T : Tree n) (x : Label n) : T.height x = T.graph.dist x 0 := by
  obtain ⟨p, hp, hl⟩ := T.graph_connected.exists_path_of_dist x 0
  rw [(T.graph_isTree.existsUnique_path x 0).unique hp (T.rootWalk_isPath x)] at hl
  exact (rootWalk_length T x).symm.trans hl

private theorem graphDepthSum_graph (T : Tree n) : graphDepthSum T.graph = parentDepthSum T := by
  classical
  unfold graphDepthSum parentDepthSum records
  apply Finset.sum_congr
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GraphTree.record_graph_iff]
  · intro x _
    exact (height_eq_dist T x).symm

private noncomputable def parentEquiv (n : ℕ) : ParentTrees n ≃ Trees n :=
  (Tree.graphEquiv (n := n)).subtypeEquiv
    (fun T => (congrArg (· = 2) (graphDepthSum_graph T)).symm.to_iff)

/-! ## Deleting the root -/

private abbrev Shallow (T : Tree n) := ∀ x, T.Record x → T.parent x = 0

private def deleteRoot (G : SimpleGraph (Label n)) : SimpleGraph (Fin n) :=
  G.comap (Fin.succEmb n)

private def ComponentMaximum (F : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∀ y, F.Reachable x y → y ≤ x

private theorem block_ne_zero (T : Tree n) {x : Label n} (hx : x ≠ 0) : T.block x ≠ 0 := by
  intro h
  have hl := T.le_block_self x
  rw [h] at hl
  exact hx (le_bot_iff.mp hl)

private theorem block_cutParent (T : Tree n) (x : Label n) :
    T.block (T.cutParent x) = T.block x := by
  by_cases h : T.block x = x
  · simp [Tree.cutParent, h]
  · simpa only [Tree.cutParent, ite_eq_right h] using T.block_parent_eq_of_internal h

private theorem block_eq_of_delete_adj (T : Tree n) (h : Shallow T) {x y : Fin n}
    (ha : (deleteRoot T.graph).Adj x y) : T.block x.succ = T.block y.succ := by
  change x.succ ≠ y.succ ∧
    (T.parent x.succ = y.succ ∨ T.parent y.succ = x.succ) at ha
  have step {a b : Fin n} (hp : T.parent a.succ = b.succ) :
      T.block a.succ = T.block b.succ := by
    have hn : T.block a.succ ≠ a.succ := fun he =>
      Fin.succ_ne_zero b (hp.symm.trans
        (h _ (T.record_of_block_eq (Fin.succ_ne_zero a) he)))
    exact (T.block_parent_eq_of_internal hn).symm.trans (congrArg T.block hp)
  exact ha.2.elim step (fun hp => (step hp).symm)

private theorem cut_reaches_delete (T : Tree n) {x y : Fin n}
    (hr : Reaches T.cutParent x.succ y.succ) : (deleteRoot T.graph).Reachable x y := by
  obtain ⟨k, hk⟩ := hr
  induction k generalizing x with
  | zero =>
    have hxy : x = y := Fin.succ_inj.mp hk
    exact hxy ▸ Reachable.rfl
  | succ k ih =>
    rw [iterate_succ_apply] at hk
    have hn : T.cutParent x.succ ≠ 0 := by
      intro he
      have hb := block_cutParent T x.succ
      rw [he, T.block_zero] at hb
      exact block_ne_zero T (Fin.succ_ne_zero x) hb.symm
    obtain ⟨z, hz⟩ := (Fin.eq_zero_or_eq_succ (T.cutParent x.succ)).resolve_left hn
    rw [hz] at hk
    apply Reachable.trans _ (ih hk)
    by_cases he : x = z
    · exact he ▸ Reachable.rfl
    · apply Adj.reachable
      change x.succ ≠ z.succ ∧
        (T.parent x.succ = z.succ ∨ T.parent z.succ = x.succ)
      have hn' : x.succ ≠ z.succ := fun h => he (Fin.succ_inj.mp h)
      have hb : T.block x.succ ≠ x.succ := by
        intro h
        exact hn' ((ite_eq_left h).symm.trans hz)
      exact ⟨hn', Or.inl ((ite_eq_right hb).symm.trans hz)⟩

private theorem delete_reachable_iff (T : Tree n) (h : Shallow T) (x y : Fin n) :
    (deleteRoot T.graph).Reachable x y ↔ T.block x.succ = T.block y.succ := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons ha _ ih => exact (block_eq_of_delete_adj T h ha).trans ih
  · intro hb
    obtain ⟨z, hz⟩ := (Fin.eq_zero_or_eq_succ (T.block x.succ)).resolve_left
      (block_ne_zero T (Fin.succ_ne_zero x))
    have hhead : T.block z.succ = z.succ := hz ▸ T.block_idempotent x.succ
    exact (cut_reaches_delete T ((T.cut_reaches_iff hhead).mpr hz)).trans
      (cut_reaches_delete T ((T.cut_reaches_iff hhead).mpr (hb.symm.trans hz))).symm

private theorem maximum_iff_block (T : Tree n) (h : Shallow T) (x : Fin n) :
    ComponentMaximum (deleteRoot T.graph) x ↔ T.block x.succ = x.succ := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := (Fin.eq_zero_or_eq_succ (T.block x.succ)).resolve_left
      (block_ne_zero T (Fin.succ_ne_zero x))
    have hr : (deleteRoot T.graph).Reachable x z := (delete_reachable_iff T h x z).mpr
      (hz.trans (hz ▸ T.block_idempotent x.succ).symm)
    exact le_antisymm (hz ▸ Fin.succ_le_succ_iff.mpr (hx z hr)) (T.le_block_self _)
  · intro hb y hr
    have he := (delete_reachable_iff T h x y).mp hr
    exact Fin.succ_le_succ_iff.mp ((T.le_block_self _).trans (he.symm.trans hb).le)

private theorem root_adj_iff_maximum (T : Tree n) (h : Shallow T) (x : Fin n) :
    T.graph.Adj x.succ 0 ↔ ComponentMaximum (deleteRoot T.graph) x := by
  rw [maximum_iff_block T h]
  constructor
  · rintro ⟨_, hp | hp⟩
    · exact (T.block_eq_iff _).mpr (Or.inr (child_record T (Fin.succ_ne_zero x) hp))
    · exact (Fin.succ_ne_zero x (hp.symm.trans T.parent_zero)).elim
  · intro hb
    exact ⟨Fin.succ_ne_zero x, Or.inl (h _ (T.record_of_block_eq (Fin.succ_ne_zero x) hb))⟩

private noncomputable def childComponentEquiv (T : Tree n) (h : Shallow T) :
    Child T ≃ (deleteRoot T.graph).ConnectedComponent := by
  let F := deleteRoot T.graph
  let f : Child T → F.ConnectedComponent := fun x =>
    F.connectedComponentMk (x.val.pred x.prop.1)
  apply Equiv.ofBijective f
  have block_child (x : Child T) : T.block x.val = x.val :=
    (T.block_eq_iff _).mpr (Or.inr (child_record T x.prop.1 x.prop.2))
  constructor
  · intro x y he
    apply Subtype.ext
    have hr := ConnectedComponent.exact he
    have hb := (delete_reachable_iff T h (x.val.pred x.prop.1) (y.val.pred y.prop.1)).mp hr
    simpa only [Fin.succ_pred, block_child] using hb
  · intro c
    obtain ⟨x, rfl⟩ := c.exists_rep
    have hz := block_ne_zero T (Fin.succ_ne_zero x)
    have hhead := T.block_idempotent x.succ
    let y : Child T := ⟨T.block x.succ, hz, h _ (T.record_of_block_eq hz hhead)⟩
    refine ⟨y, ConnectedComponent.sound ((delete_reachable_iff T h _ _).mpr ?_)⟩
    rw [Fin.succ_pred]
    exact hhead

private def toForest {n : ℕ} (T : ParentTrees n) : Forests n :=
  let h := (parentDepthSum_eq_two T.val).mp T.property
  ⟨deleteRoot T.val.graph, T.val.graph_isTree.isAcyclic.of_comap (Fin.succEmb n),
    (Nat.card_congr (childComponentEquiv T.val h.2)).symm.trans h.1⟩

/-! ## Attaching the root -/

section AttachRoot

variable {F : SimpleGraph (Fin n)}

private noncomputable def maximumVertex (c : F.ConnectedComponent) : c := by
  classical
  let s := Finset.univ.filter (fun x => x ∈ c.supp)
  have hs : s.Nonempty := by
    obtain ⟨x, hx⟩ := c.nonempty_supp
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  exact ⟨s.max' hs, (Finset.mem_filter.mp (s.max'_mem hs)).2⟩

private theorem le_maximumVertex {c : F.ConnectedComponent} (x : c) :
    x.val ≤ (maximumVertex c).val := by
  classical
  unfold maximumVertex
  apply Finset.le_max'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.prop⟩

private theorem maximumVertex_iff {c : F.ConnectedComponent} (x : c) :
    x = maximumVertex c ↔ ComponentMaximum F x.val := by
  constructor
  · rintro rfl y hy
    have hm : y ∈ c.supp := (ConnectedComponent.sound hy).symm.trans (maximumVertex c).prop
    exact le_maximumVertex ⟨y, hm⟩
  · intro h
    apply Subtype.ext
    exact le_antisymm (le_maximumVertex x)
      (h _ (ConnectedComponent.exact (x.prop.trans (maximumVertex c).prop.symm)))

private noncomputable def localMap (hF : F.IsAcyclic) (c : F.ConnectedComponent) :
    CayleyParent.RootMap (maximumVertex c) :=
  CayleyParent.rootMapEquiv (maximumVertex c) ⟨c.toSimpleGraph, hF.isTree_connectedComponent c⟩

private noncomputable def localAttach (hF : F.IsAcyclic) (c : F.ConnectedComponent) (x : c) :
    Label n := by
  classical
  exact if x = maximumVertex c then 0 else ((localMap hF c).val x).val.succ

private noncomputable def attachParent (hF : F.IsAcyclic) : Label n → Label n :=
  Fin.cases 0 (fun x => localAttach hF (F.connectedComponentMk x) ⟨x, rfl⟩)

private theorem attachParent_of_mem (hF : F.IsAcyclic) {c : F.ConnectedComponent} (x : c) :
    attachParent hF x.val.succ = localAttach hF c x := by
  obtain ⟨x,hx⟩ := x
  change F.connectedComponentMk x = c at hx
  subst c
  rfl

private theorem attachParent_at_maximum (hF : F.IsAcyclic) (c : F.ConnectedComponent) :
    attachParent hF (maximumVertex c).val.succ = 0 := by
  classical
  rw [attachParent_of_mem hF (maximumVertex c)]
  simp [localAttach]

private theorem attachParent_reaches_maximum (hF : F.IsAcyclic)
    {c : F.ConnectedComponent} (x : c) :
    Reaches (attachParent hF) x.val.succ (maximumVertex c).val.succ := by
  classical
  obtain ⟨k,hk⟩ := (localMap hF c).prop.2 x
  induction k generalizing x with
  | zero =>
    have he : x = maximumVertex c := hk
    rw [he]
    exact CayleyParent.hits_refl _ _
  | succ k ih =>
    by_cases h : x = maximumVertex c
    · rw [h]
      exact CayleyParent.hits_refl _ _
    · let y := (localMap hF c).val x
      have hy : attachParent hF x.val.succ = y.val.succ := by
        rw [attachParent_of_mem hF x]
        simp [localAttach, h, y]
      have hstep : Reaches (attachParent hF) x.val.succ y.val.succ :=
        hy ▸ CayleyParent.hits_step _ _
      exact CayleyParent.hits_trans hstep (ih y (by simpa only [iterate_succ_apply] using hk))

private noncomputable def attachTree (hF : F.IsAcyclic) : Tree n where
  parent := attachParent hF
  parent_zero := rfl
  reaches_zero x := by
    refine Fin.cases (CayleyParent.hits_refl _ _) (fun v => ?_) x
    let c := F.connectedComponentMk v
    let w := (maximumVertex c).val.succ
    have hw : Reaches (attachParent hF) w 0 :=
      attachParent_at_maximum hF c ▸ CayleyParent.hits_step _ _
    exact CayleyParent.hits_trans (attachParent_reaches_maximum hF (c := c) ⟨v, rfl⟩) hw

private theorem attach_parent_zero_iff (hF : F.IsAcyclic) {c : F.ConnectedComponent} (x : c) :
    (attachTree hF).parent x.val.succ = 0 ↔ x = maximumVertex c := by
  classical
  change attachParent hF x.val.succ = 0 ↔ _
  rw [attachParent_of_mem hF x]
  by_cases h : x = maximumVertex c <;> simp [localAttach, h]

private theorem attach_shallow (hF : F.IsAcyclic) : Shallow (attachTree hF) := by
  intro x hx
  obtain ⟨v,rfl⟩ := (Fin.eq_zero_or_eq_succ x).resolve_left hx.1
  let c := F.connectedComponentMk v
  let a : c := ⟨v,rfl⟩
  apply (attach_parent_zero_iff hF a).mpr
  by_contra hn
  have hm : v ≤ (maximumVertex c).val := le_maximumVertex a
  have hne : (maximumVertex c).val.succ ≠ v.succ := by
    intro h
    exact hn (Subtype.ext (Fin.succ_inj.mp h.symm))
  have hr := attachParent_reaches_maximum hF a
  have hstrict := hr.eq_or_parent.resolve_left hne
  exact (not_lt_of_ge (Fin.succ_le_succ_iff.mpr hm)) (hx.2 _ hstrict)

private noncomputable def attachChildEquiv (hF : F.IsAcyclic) :
    F.ConnectedComponent ≃ Child (attachTree hF) := by
  let f : F.ConnectedComponent → Child (attachTree hF) := fun c =>
    ⟨(maximumVertex c).val.succ, Fin.succ_ne_zero _, attachParent_at_maximum hF c⟩
  apply Equiv.ofBijective f
  constructor
  · intro c d h
    have he := Fin.succ_inj.mp (congrArg Subtype.val h)
    exact (maximumVertex c).prop.symm.trans ((congrArg F.connectedComponentMk he).trans (maximumVertex d).prop)
  · rintro ⟨x,hx,hp⟩
    obtain ⟨v,rfl⟩ := (Fin.eq_zero_or_eq_succ x).resolve_left hx
    let c := F.connectedComponentMk v
    have he := (attach_parent_zero_iff hF (c := c) ⟨v,rfl⟩).mp hp
    exact ⟨c, Subtype.ext (congrArg (fun u : c => u.val.succ) he.symm)⟩

private noncomputable def fromForest (S : Forests n) : ParentTrees n :=
  ⟨attachTree S.property.1, (parentDepthSum_eq_two _).mpr
    ⟨(Nat.card_congr (attachChildEquiv S.property.1)).symm.trans S.property.2,
      attach_shallow S.property.1⟩⟩

private theorem local_adj_iff (hF : F.IsAcyclic) {c : F.ConnectedComponent} (x y : c) :
    F.Adj x.val y.val ↔
      (x ≠ maximumVertex c ∧ (localMap hF c).val x = y) ∨
      (y ≠ maximumVertex c ∧ (localMap hF c).val y = x) := by
  let e := CayleyParent.rootMapEquiv (maximumVertex c)
  let t : CayleyProbe.Tree c := ⟨c.toSimpleGraph, hF.isTree_connectedComponent c⟩
  have he := congrArg Subtype.val (e.left_inv t)
  change CayleyParent.toGraph (maximumVertex c) (localMap hF c) = c.toSimpleGraph at he
  change c.toSimpleGraph.Adj x y ↔ _
  rw [← he]
  rfl

private theorem adj_of_attach_parent (hF : F.IsAcyclic) {x y : Fin n}
    (hp : (attachTree hF).parent x.succ = y.succ) : F.Adj x y := by
  classical
  let c := F.connectedComponentMk x
  let a : c := ⟨x,rfl⟩
  have hn : a ≠ maximumVertex c := fun h =>
    Fin.succ_ne_zero y (hp.symm.trans ((attach_parent_zero_iff hF a).mpr h))
  let b := (localMap hF c).val a
  have hb : b.val = y := by
    change attachParent hF a.val.succ = y.succ at hp
    rw [attachParent_of_mem hF a] at hp
    exact Fin.succ_inj.mp (by simpa only [localAttach, ite_eq_right hn] using hp)
  rw [← hb]
  exact (local_adj_iff hF a b).mpr (Or.inl ⟨hn,rfl⟩)

private theorem delete_attach (hF : F.IsAcyclic) : deleteRoot (attachTree hF).graph = F := by
  classical
  ext x y
  change (x.succ ≠ y.succ ∧
    ((attachTree hF).parent x.succ = y.succ ∨ (attachTree hF).parent y.succ = x.succ)) ↔ _
  constructor
  · rintro ⟨_, hp | hp⟩
    · exact adj_of_attach_parent hF hp
    · exact (adj_of_attach_parent hF hp).symm
  · intro ha
    let c := F.connectedComponentMk x
    let a : c := ⟨x,rfl⟩
    let b : c := ⟨y, (ConnectedComponent.sound ha.reachable).symm⟩
    have hn : x.succ ≠ y.succ := fun he => ha.ne (Fin.succ_inj.mp he)
    refine ⟨hn, ?_⟩
    rcases (local_adj_iff hF a b).mp ha with ⟨hx, hxy⟩ | ⟨hy, hyx⟩
    · left
      change attachParent hF a.val.succ = b.val.succ
      rw [attachParent_of_mem hF a]
      simp [localAttach, hx, hxy]
    · right
      change attachParent hF b.val.succ = a.val.succ
      rw [attachParent_of_mem hF b]
      simp [localAttach, hy, hyx]

private theorem attach_adj_root (hF : F.IsAcyclic) (x : Fin n) :
    (attachTree hF).graph.Adj x.succ 0 ↔ ComponentMaximum F x := by
  classical
  let c := F.connectedComponentMk x
  let a : c := ⟨x,rfl⟩
  change (x.succ ≠ 0 ∧ ((attachTree hF).parent x.succ = 0 ∨
    (attachTree hF).parent 0 = x.succ)) ↔ _
  rw [(attachTree hF).parent_zero, or_iff_left (Ne.symm (Fin.succ_ne_zero x)),
    and_iff_right (Fin.succ_ne_zero x)]
  exact (attach_parent_zero_iff hF a).trans (maximumVertex_iff a)

end AttachRoot

/-! ## The graph equivalence and the count -/

private theorem eq_of_deleteRoot_eq_and_root_adj_iff {G H : SimpleGraph (Label n)}
    (hd : deleteRoot G = deleteRoot H)
    (hr : ∀ x : Fin n, G.Adj x.succ 0 ↔ H.Adj x.succ 0) : G = H := by
  ext x y
  refine Fin.cases ?_ (fun a => ?_) x
  · refine Fin.cases ?_ (fun b => ?_) y
    · simp
    · exact ⟨fun h => ((hr b).mp h.symm).symm, fun h => ((hr b).mpr h.symm).symm⟩
  · refine Fin.cases (hr a) (fun b => ?_) y
    change (deleteRoot G).Adj a b ↔ (deleteRoot H).Adj a b
    rw [hd]

private theorem toForest_fromForest (F : Forests n) : toForest (fromForest F) = F :=
  Subtype.ext (delete_attach F.property.1)

private theorem fromForest_toForest (T : ParentTrees n) : fromForest (toForest T) = T := by
  apply Subtype.ext
  apply Tree.graph_injective
  let F := toForest T
  change (attachTree F.property.1).graph = T.val.graph
  apply eq_of_deleteRoot_eq_and_root_adj_iff (delete_attach F.property.1)
  intro x
  exact (attach_adj_root F.property.1 x).trans
    (root_adj_iff_maximum T.val ((parentDepthSum_eq_two T.val).mp T.property).2 x).symm

private noncomputable def parentForestEquiv (n : ℕ) : ParentTrees n ≃ Forests n where
  toFun := toForest
  invFun := fromForest
  left_inv := fromForest_toForest
  right_inv := toForest_fromForest

/-- Delete the fixed root of a depth-sum-two tree. The inverse joins the
root to the maximum label in each connected component. -/
noncomputable def recordDepthTwoEquiv (n : ℕ) : Trees n ≃ Forests n :=
  (parentEquiv n).symm.trans (parentForestEquiv n)

/-- The number of trees in the depth-two column equals the number of two-component forests. -/
theorem card_eq (n : ℕ) : Nat.card (Trees n) = Nat.card (Forests n) :=
  Nat.card_congr (recordDepthTwoEquiv n)

end DuchiLillo.DepthTwo
