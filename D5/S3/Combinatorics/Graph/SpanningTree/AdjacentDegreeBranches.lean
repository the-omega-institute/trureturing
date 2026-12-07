/- GID: D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeBranches
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeBranches
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees]
   utility: none
   digest: Branch decomposition around a tight edge of a bounded partial tree. -/

import D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreePartialTrees

/-! # Branches at a tight edge and boundary exchanges -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

noncomputable local instance (priority := 2000) (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

open private degree_delete_edge degree_sup_edge reachable_of_replacement attach_le isTree_attach
  degree_attach_some degree_attach_none liftOld_adj_some from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

open private extendCarrier maximal_tree_no_extension from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreePartialTrees

-- After deleting a tree edge, every vertex still reaches one of its endpoints.
private theorem reaches_cut_endpoint {T : SimpleGraph V} (hT : T.IsTree) (y c v : V) :
    (T.deleteEdges {s(y, c)}).Reachable v y ∨ (T.deleteEdges {s(y, c)}).Reachable v c := by
  let D := T.deleteEdges {s(y, c)}
  have along {u t : V} (p : T.Walk u t) (ht : t = y) :
      D.Reachable u y ∨ D.Reachable u c := by
    induction p with
    | nil => exact Or.inl (ht ▸ Reachable.rfl)
    | @cons i j _ hij _ ih =>
      by_cases h : s(i, j) = s(y, c)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl Reachable.rfl
        · exact Or.inr Reachable.rfl
      · have hij' : D.Adj i j := deleteEdges_adj.mpr ⟨hij, h⟩
        exact (ih ht).imp (hij'.reachable.trans ·) (hij'.reachable.trans ·)
  obtain ⟨p⟩ := hT.connected v y
  exact along p rfl

-- Replacing an edge by any edge crossing its cut gives a tree on the same vertices.
private theorem isTree_swap_across_cut {T : SimpleGraph V} (hT : T.IsTree) {y c a z : V}
    (hsep : ¬ (T.deleteEdges {s(y, c)}).Reachable a z) :
    (T.deleteEdges {s(y, c)} ⊔ edge a z).IsTree := by
  let D := T.deleteEdges {s(y, c)}
  let R := D ⊔ edge a z
  have haz : R.Adj a z := Or.inr ((edge_adj ..).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, fun h => hsep (h ▸ Reachable.rfl)⟩)
  have across {u v : V} (hu : D.Reachable u y) (hv : D.Reachable v c)
      (huv : R.Reachable u v) : R.Reachable y c :=
    ((hu.symm.mono le_sup_left).trans huv).trans (hv.mono le_sup_left)
  have hyc' : R.Reachable y c := by
    rcases reaches_cut_endpoint hT y c a with ha | ha
    · rcases reaches_cut_endpoint hT y c z with hz | hz
      · exact (hsep (ha.trans hz.symm)).elim
      · exact across ha hz haz.reachable
    · rcases reaches_cut_endpoint hT y c z with hz | hz
      · exact across hz ha haz.symm.reachable
      · exact (hsep (ha.trans hz.symm)).elim
  have hreplace : ∀ ⦃i j⦄, T.Adj i j → R.Reachable i j := by
    intro i j hij
    by_cases he : s(i, j) = s(y, c)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hyc'
      · exact hyc'.symm
    · exact (show R.Adj i j from Or.inl (deleteEdges_adj.mpr ⟨hij, he⟩)).reachable
  exact {
    preconnected := fun i j => reachable_of_replacement hreplace (hT.connected i j)
    nonempty := ⟨y⟩
    isAcyclic := (hT.isAcyclic.anti (deleteEdges_le _)).sup_edge_of_not_reachable hsep }

-- The outside attachment compensates the deletion at y. Only the old leaf and,
-- when it is different from c, the target can gain degree.
private theorem no_boundary_leaf_swap [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {y c a z : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hyc : T.Adj y c) (ha : T.degree a = 1) (hay : a ≠ y) (hzy : z ≠ y)
    (hsep : ¬ (T.deleteEdges {s(y, c)}).Reachable a z)
    (hz : z = c ∨ (T.degree z < k ∧ ∀ v, T.Adj z v → T.degree z + T.degree v < k + 2)) :
    ¬ G.Adj a.val z.val := by
  intro haz
  let D := T.deleteEdges {s(y, c)}
  let R := D ⊔ edge a z
  let S := R.map Function.Embedding.some ⊔ edge none (some y)
  let H := G.comap (extendCarrier hw)
  have hR : R.IsTree := isTree_swap_across_cut hT.2.1 hsep
  have hRG : R ≤ G.induce (X : Set V) :=
    sup_le ((deleteEdges_le _).trans hT.1)
      ((edge_le_iff (G := G.induce (X : Set V))).mpr (Or.inr haz))
  have hRH : R.map Function.Embedding.some ≤ H :=
    (map_le_iff_le_comap (f := Function.Embedding.some)).mpr (fun _ _ h => hRG h)
  apply maximal_tree_no_extension hw hmax
  refine ⟨S, attach_le hRH hyw.symm, isTree_attach R hR y, ?_⟩
  have haz' : a ≠ z := fun h => haz.ne (congrArg Subtype.val h)
  have hd (v : (↑X : Type _)) :
      S.degree (some v) + (if v = c then 1 else 0) =
        T.degree v + (if v = a ∨ v = z then 1 else 0) := by
    have hcut := degree_delete_edge T hyc v
    have hadd := degree_sup_edge D haz' (fun h => hsep h.reachable) v
    have hout := degree_attach_some R y v
    change D.degree v + _ = _ at hcut
    change R.degree v = _ at hadd
    change S.degree (some v) = _ at hout
    by_cases hv : v = y
    · subst v
      simp [hyc.ne, hay.symm, hzy.symm] at hcut hadd hout ⊢
      omega
    · simp only [hv, false_or] at hcut
      rw [hout, ite_eq_right hv, Nat.add_zero, hadd, Nat.add_right_comm, hcut]
      by_cases h : v = a ∨ v = z <;> simp [h]
  have hleaf : S.degree (some a) ≤ 2 := by
    have h := hd a
    simp [ha] at h
    omega
  have hcap (v : (↑X : Type _)) : S.degree (some v) ≤ k := by
    by_cases hva : v = a
    · exact hva ▸ hleaf.trans hk
    have h := hd v
    by_cases hvz : v = z
    · subst v
      rcases hz with rfl | ⟨hlt, _⟩
      · simp at h
        exact h.trans_le (hdeg _)
      · simp [hva] at h
        omega
    · simp [hva, hvz] at h
      have := hdeg v
      omega
  have hstable {v : (↑X : Type _)} (hva : v ≠ a) (hvz : v ≠ z) :
      S.degree (some v) ≤ T.degree v := by
    have h := hd v
    simp [hva, hvz] at h
    omega
  have htarget {v : (↑X : Type _)} (hv : v ≠ a) (hzv : T.Adj z v) :
      S.degree (some z) + S.degree (some v) ≤ k + 2 := by
    have hv' := hstable hv hzv.ne.symm
    have h := hd z
    rcases hz with rfl | ⟨_, hslack⟩
    · simp at h
      have := hT.2.2 hzv
      omega
    · simp at h
      have := hslack v hzv
      omega
  have hold {i j : (↑X : Type _)} (hij : T.Adj i j) :
      S.degree (some i) + S.degree (some j) ≤ k + 2 := by
    by_cases hi : i = a
    · subst i
      have := hcap j
      omega
    by_cases hj : j = a
    · subst j
      have := hcap i
      omega
    by_cases hiz : i = z
    · subst i
      exact htarget hj hij
    by_cases hjz : j = z
    · subst j
      simpa [Nat.add_comm] using htarget hi hij.symm
    exact (Nat.add_le_add (hstable hi hiz) (hstable hj hjz)).trans (hT.2.2 hij)
  have hnone : S.degree none = 1 := degree_attach_none R y
  have hnew {i j : (↑X : Type _)} (hij : R.Adj i j) :
      S.degree (some i) + S.degree (some j) ≤ k + 2 := by
    rcases hij with hij | hij
    · exact hold (deleteEdges_adj.mp hij).1
    · have hchord : S.degree (some a) + S.degree (some z) ≤ k + 2 := by
        have := hcap z
        omega
      rcases ((edge_adj ..).mp hij).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hchord
      · simpa [Nat.add_comm] using hchord
  rintro (_ | i) (_ | j) hij
  · exact (hij.ne rfl).elim
  · have := hcap j
    omega
  · have := hcap i
    omega
  · apply hnew
    rcases hij with hij | hij
    · exact liftOld_adj_some.mp hij
    · simp [edge_adj] at hij

-- An edge with tight degree sum has two nonleaf endpoints. A vertex of degree k
-- with only slack incident edges would have only leaf neighbors.
private theorem degree_lt_of_slack_at_tight_edge [Fintype V] {T : SimpleGraph V} {k : ℕ}
    (hT : T.IsTree) (hdeg : ∀ v, T.degree v ≤ k) {x y z : V} (hxy : T.Adj x y)
    (htight : T.degree x + T.degree y = k + 2)
    (hz : ∀ v, T.Adj z v → T.degree z + T.degree v < k + 2) : T.degree z < k := by
  by_contra! hn
  have hleaf {v : V} (hv : T.Adj z v) : T.degree v = 1 := by
    have hp := (T.degree_pos_iff_exists_adj v).mpr ⟨z, hv.symm⟩
    have hs := hz v hv
    omega
  have closed {u v : V} (huv : T.Adj u v) (hu : u = z ∨ T.Adj z u) :
      v = z ∨ T.Adj z v := by
    rcases hu with rfl | hu
    · exact Or.inr huv
    · exact Or.inl ((degree_eq_one_iff_existsUnique_adj.mp (hleaf hu)).unique huv hu.symm)
  have along {u v : V} (p : T.Walk u v) (hu : u = z ∨ T.Adj z u) :
      v = z ∨ T.Adj z v := by
    induction p with
    | nil => exact hu
    | cons huv _ ih => exact ih (closed huv hu)
  obtain ⟨p⟩ := hT.connected z x
  rcases along p (Or.inl rfl) with rfl | hzx
  · exact (Nat.lt_irrefl _ (htight ▸ hz y hxy))
  · have := hleaf hzx
    have := hdeg y
    omega

private abbrev awayFromEdge (x y : V) : Set V := {v | v ≠ x ∧ v ≠ y}

-- An index records the end of the central edge and its neighbor in the branch.
private abbrev BranchIndex [Fintype V] (T : SimpleGraph V) (x y : V) :=
  (↑((T.neighborFinset x).erase y) : Type _) ⊕ (↑((T.neighborFinset y).erase x) : Type _)

private def branchHead [Fintype V] {T : SimpleGraph V} {x y : V} :
    BranchIndex T x y → V
  | .inl _ => x
  | .inr _ => y

private def branchRoot [Fintype V] {T : SimpleGraph V} {x y : V} :
    BranchIndex T x y → awayFromEdge x y
  | .inl u => ⟨u, ((T.mem_neighborFinset x u).mp (Finset.mem_erase.mp u.property).2).ne.symm,
      (Finset.mem_erase.mp u.property).1⟩
  | .inr u => ⟨u, (Finset.mem_erase.mp u.property).1,
      ((T.mem_neighborFinset y u).mp (Finset.mem_erase.mp u.property).2).ne.symm⟩

private theorem branchHead_eq_or [Fintype V] {T : SimpleGraph V} {x y : V}
    (i : BranchIndex T x y) : branchHead i = x ∨ branchHead i = y := by
  cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem branchHead_adj_root [Fintype V] {T : SimpleGraph V} {x y : V}
    (i : BranchIndex T x y) : T.Adj (branchHead i) (branchRoot i).val := by
  rcases i with u | u
  · exact (T.mem_neighborFinset x u).mp (Finset.mem_erase.mp u.property).2
  · exact (T.mem_neighborFinset y u).mp (Finset.mem_erase.mp u.property).2

-- Two different attachments would leave a route around one of the tree's bridges.
private theorem branch_attachment_unique {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    (hxy : T.Adj x y) {a b : V} (ha : a = x ∨ a = y) (hb : b = x ∨ b = y)
    {u v : awayFromEdge x y} (hau : T.Adj a u.val) (hbv : T.Adj b v.val)
    (hvu : (T.induce (awayFromEdge x y)).Reachable v u) : a = b ∧ u = v := by
  have hnb {z : V} (hz : z ∈ awayFromEdge x y) : z ≠ a := by
    rcases ha with rfl | rfl
    · exact hz.1
    · exact hz.2
  have hub : u.val ≠ b := by
    rcases hb with rfl | rfl
    · exact u.property.1
    · exact u.property.2
  let D := T.deleteEdges ({s(a, u.val)} : Set (Sym2 V))
  let hmap : T.induce (awayFromEdge x y) →g D :=
    ⟨Subtype.val, fun {s t} hst => deleteEdges_adj.mpr ⟨hst, by
      intro he
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
      · exact hnb s.property h.1
      · exact hnb t.property h.2⟩⟩
  have hab : D.Reachable a b := by
    rcases eq_or_ne a b with rfl | hab
    · exact Reachable.rfl
    · have h : T.Adj a b := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hxy
        · exact hxy.symm
        · exact (hab rfl).elim
      exact (deleteEdges_adj.mpr ⟨h, by
        intro he
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
        · exact hub h.2.symm
        · exact hnb u.property h.1.symm⟩ : D.Adj a b).reachable
  by_contra hne
  have hbv' : D.Adj b v.val := deleteEdges_adj.mpr ⟨hbv, by
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
    · exact hne ⟨h.1.symm, Subtype.ext h.2.symm⟩
    · exact hnb v.property h.2⟩
  have hbridge : T.IsBridge s(a, u.val) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hau
  have hvu' : D.Reachable v.val u.val := hvu.map hmap
  exact isBridge_iff.mp hbridge (hab.trans (hbv'.reachable.trans hvu'))

private theorem branch_component_has_attachment {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (C : (T.induce (awayFromEdge x y)).ConnectedComponent) :
    ∃ (a : V) (u : awayFromEdge x y), (a = x ∨ a = y) ∧ u ∈ C.supp ∧ T.Adj a u.val := by
  have findAttachment {v w : V} (p : T.Walk v w) (hw : w = x) (hv : v ∈ awayFromEdge x y)
      (hc : (⟨v, hv⟩ : awayFromEdge x y) ∈ C.supp) :
      ∃ (a : V) (u : awayFromEdge x y), (a = x ∨ a = y) ∧ u ∈ C.supp ∧ T.Adj a u.val := by
    induction p with
    | nil => exact (hv.1 hw).elim
    | @cons u v _ huv _ ih =>
        by_cases hv' : v ∈ awayFromEdge x y
        · have h : (T.induce (awayFromEdge x y)).Adj ⟨u, hv⟩ ⟨v, hv'⟩ := huv
          exact ih hw hv' (C.mem_supp_of_adj_mem_supp hc h)
        · have h : v = x ∨ v = y := by
            simpa only [awayFromEdge, Set.mem_ofPred_eq, not_and_or, not_not] using hv'
          exact ⟨v, ⟨u, hv⟩, h, hc, huv.symm⟩
  obtain ⟨u, hu⟩ := C.nonempty_supp
  obtain ⟨p⟩ := hT.connected u.val x
  exact findAttachment p rfl u.property hu

-- The component map sends an attachment to the component containing its root.
private noncomputable def branchComponentEquiv [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) :
    BranchIndex T x y ≃ (T.induce (awayFromEdge x y)).ConnectedComponent := by
  let component (i : BranchIndex T x y) :=
    (T.induce (awayFromEdge x y)).connectedComponentMk (branchRoot i)
  apply Equiv.ofBijective component
  constructor
  · intro i j hij
    obtain ⟨hh, hr⟩ := branch_attachment_unique hT hxy (branchHead_eq_or i) (branchHead_eq_or j)
      (branchHead_adj_root i) (branchHead_adj_root j) (ConnectedComponent.exact hij.symm)
    have he := congrArg Subtype.val hr
    rcases i with a | a <;> rcases j with b | b
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (hxy.ne hh).elim
    · exact (hxy.ne hh.symm).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  · intro C
    obtain ⟨a, u, ha, hu, hau⟩ := branch_component_has_attachment hT C
    rcases ha with ha | ha
    · subst a
      let r : (↑((T.neighborFinset x).erase y) : Type _) :=
        ⟨u.val, Finset.mem_erase.mpr ⟨u.property.2, (T.mem_neighborFinset x u).mpr hau⟩⟩
      exact ⟨Sum.inl r, hu⟩
    · subst a
      let r : (↑((T.neighborFinset y).erase x) : Type _) :=
        ⟨u.val, Finset.mem_erase.mpr ⟨u.property.1, (T.mem_neighborFinset y u).mpr hau⟩⟩
      exact ⟨Sum.inr r, hu⟩

private theorem card_branchIndex_of_tight [Fintype V] {T : SimpleGraph V} {x y : V}
    (hxy : T.Adj x y) {k : ℕ} (htight : T.degree x + T.degree y = k + 2) :
    Fintype.card (BranchIndex T x y) = k := by
  unfold BranchIndex
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    Finset.card_erase_of_mem ((T.mem_neighborFinset x y).mpr hxy),
    Finset.card_erase_of_mem ((T.mem_neighborFinset y x).mpr hxy.symm),
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  have hx := (T.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩
  have hy := (T.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩
  omega

-- Use the original vertex type for finset arithmetic and edge exchanges.
private noncomputable def branchVertices [Fintype V] {T : SimpleGraph V} {x y : V}
    (C : (T.induce (awayFromEdge x y)).ConnectedComponent) : Finset V :=
  Finset.univ.filter fun v => ∃ hv : v ∈ awayFromEdge x y, (⟨v, hv⟩ : awayFromEdge x y) ∈ C.supp

private theorem mem_branchVertices [Fintype V] {T : SimpleGraph V} {x y : V}
    {C : (T.induce (awayFromEdge x y)).ConnectedComponent} {v : V} :
    v ∈ branchVertices C ↔ ∃ hv : v ∈ awayFromEdge x y, (⟨v, hv⟩ : awayFromEdge x y) ∈ C.supp := by
  simp [branchVertices]

-- Every remaining vertex belongs to exactly one of the indexed branch finsets.
private theorem existsUnique_branch_of_ne [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) {v : V} (hx : v ≠ x) (hy : v ≠ y) :
    ∃! i : BranchIndex T x y, v ∈ branchVertices (branchComponentEquiv hT hxy i) := by
  let u : awayFromEdge x y := ⟨v, hx, hy⟩
  let C := (T.induce (awayFromEdge x y)).connectedComponentMk u
  let e := branchComponentEquiv hT hxy
  refine ⟨e.symm C, mem_branchVertices.mpr ⟨u.property, e.apply_symm_apply C |>.symm⟩, ?_⟩
  intro j hj
  obtain ⟨_, h⟩ := mem_branchVertices.mp hj
  exact e.injective (h.symm.trans (e.apply_symm_apply C).symm)

private theorem branch_crossing_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    (hxy : T.Adj x y) (i : BranchIndex T x y) {a v : V}
    (hv : v ∈ branchVertices (branchComponentEquiv hT hxy i))
    (ha : a ∉ branchVertices (branchComponentEquiv hT hxy i)) :
    T.Adj a v ↔ a = branchHead i ∧ v = (branchRoot i).val := by
  obtain ⟨hv', hvC⟩ := mem_branchVertices.mp hv
  constructor
  · intro hav
    have ha' : a = x ∨ a = y := by
      by_contra h
      push Not at h
      have hadj : (T.induce (awayFromEdge x y)).Adj ⟨v, hv'⟩ ⟨a, h⟩ := hav.symm
      exact ha (mem_branchVertices.mpr
        ⟨h, (branchComponentEquiv hT hxy i).mem_supp_of_adj_mem_supp hvC hadj⟩)
    have hr : branchRoot i ∈ (branchComponentEquiv hT hxy i).supp := rfl
    obtain ⟨he, hr'⟩ := branch_attachment_unique hT hxy ha' (branchHead_eq_or i)
      hav (branchHead_adj_root i) ((branchComponentEquiv hT hxy i).reachable_of_mem_supp hr hvC)
    exact ⟨he, congrArg Subtype.val hr'⟩
  · rintro ⟨rfl, rfl⟩
    exact branchHead_adj_root i

private theorem branch_exists_leaf [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    (hxy : T.Adj x y) (i : BranchIndex T x y) :
    ∃ u ∈ branchVertices (branchComponentEquiv hT hxy i), T.degree u = 1 := by
  let C := branchComponentEquiv hT hxy i
  let r : C := ⟨branchRoot i, rfl⟩
  let : Fintype C := Fintype.ofFinite C
  have memBranch (u : C) : u.val.val ∈ branchVertices C :=
    mem_branchVertices.mpr ⟨u.val.property, u.property⟩
  by_cases h : Nontrivial C
  · let : Nontrivial C := h
    have hC := (hT.isAcyclic.induce (awayFromEdge x y)).isTree_connectedComponent C
    obtain ⟨a, b, hab, ha, hb⟩ := hC.exists_ne_and_degree_eq_one
    obtain ⟨u, hur, hu⟩ : ∃ u : C, u ≠ r ∧ C.toSimpleGraph.degree u = 1 := by
      by_cases h : a = r
      · exact ⟨b, h ▸ hab.symm, hb⟩
      · exact ⟨a, h, ha⟩
    refine ⟨u.val.val, memBranch u, degree_eq_one_iff_existsUnique_adj.mpr ?_⟩
    obtain ⟨v, huv, hv⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
    refine ⟨v.val.val, huv, fun w huw => ?_⟩
    have hw : w ∈ branchVertices C := by
      by_contra hw
      have he := (branch_crossing_iff hT hxy i (memBranch u) hw).mp huw.symm
      exact hur (Subtype.ext (Subtype.ext he.2))
    obtain ⟨hw', hwC⟩ := mem_branchVertices.mp hw
    exact congrArg (fun z : C => z.val.val) (hv ⟨⟨w, hw'⟩, hwC⟩ huw)
  · have : Subsingleton C := not_nontrivial_iff_subsingleton.mp h
    refine ⟨r.val.val, memBranch r, degree_eq_one_iff_existsUnique_adj.mpr
      ⟨branchHead i, (branchHead_adj_root i).symm, ?_⟩⟩
    intro w hrw
    by_cases hw : w ∈ branchVertices C
    · obtain ⟨hw', hwC⟩ := mem_branchVertices.mp hw
      have he : (⟨⟨w, hw'⟩, hwC⟩ : C) = r := Subsingleton.elim _ _
      exact (hrw.ne (congrArg (fun z : C => z.val.val) he).symm).elim
    · exact ((branch_crossing_iff hT hxy i (memBranch r) hw).mp hrw.symm).1

-- A choice of one original tree leaf in each branch gives distinct leaves.
private theorem exists_branch_leaves [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    (hxy : T.Adj x y) :
    ∃ u : BranchIndex T x y → V, Function.Injective u ∧
      ∀ i, u i ∈ branchVertices (branchComponentEquiv hT hxy i) ∧ T.degree (u i) = 1 := by
  choose u hu hleaf using branch_exists_leaf hT hxy
  refine ⟨u, ?_, fun i => ⟨hu i, hleaf i⟩⟩
  intro i j hij
  obtain ⟨hv, _⟩ := mem_branchVertices.mp (hu i)
  obtain ⟨b, _, hb⟩ := existsUnique_branch_of_ne hT hxy hv.1 hv.2
  exact (hb i (hu i)).trans (hb j (hij ▸ hu j)).symm

-- The stem and the paths within a branch survive deletion of the central edge.
private theorem branch_reachable_after_central_cut [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hyx : T.Adj y x) (i : BranchIndex T x y) {v : V}
    (hv : v ∈ branchVertices (branchComponentEquiv hT hyx.symm i)) :
    (T.deleteEdges {s(y, x)}).Reachable (branchHead i) v := by
  let D := T.deleteEdges {s(y, x)}
  let f : T.induce (awayFromEdge x y) →g D :=
    ⟨Subtype.val, fun {a b} hab => deleteEdges_adj.mpr ⟨hab, by
      intro he
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
      · exact a.property.2 h.1
      · exact a.property.1 h.1⟩⟩
  have hstem : D.Adj (branchHead i) (branchRoot i).val :=
    deleteEdges_adj.mpr ⟨branchHead_adj_root i, by
      intro he
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
      · exact (branchRoot i).property.1 h.2
      · exact (branchRoot i).property.2 h.2⟩
  obtain ⟨_, hv'⟩ := mem_branchVertices.mp hv
  exact hstem.reachable.trans
    (((branchComponentEquiv hT hyx.symm i).reachable_of_mem_supp rfl hv').map f)

private theorem not_reachable_across_branch_stem [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) (i : BranchIndex T x y) {a z : V}
    (ha : a ∈ branchVertices (branchComponentEquiv hT hxy i))
    (hz : z ∉ branchVertices (branchComponentEquiv hT hxy i)) :
    ¬ (T.deleteEdges {s(branchHead i, (branchRoot i).val)}).Reachable a z := by
  let B := branchVertices (branchComponentEquiv hT hxy i)
  let D := T.deleteEdges {s(branchHead i, (branchRoot i).val)}
  have closed {u v : V} (huv : D.Adj u v) (hv : v ∈ B) : u ∈ B := by
    by_contra hu
    obtain ⟨rfl, rfl⟩ := (branch_crossing_iff hT hxy i hv hu).mp (deleteEdges_adj.mp huv).1
    exact (deleteEdges_adj.mp huv).2 rfl
  have along {u v : V} (p : D.Walk u v) (hv : v ∈ B) : u ∈ B := by
    induction p with
    | nil => exact hv
    | cons huv _ ih => exact closed huv (ih hv)
  intro h
  obtain ⟨p⟩ := h.symm
  exact hz (along p ha)

-- An external incidence into a y-side branch forces tightness and misses its root.
private theorem boundary_incidence_y_branch [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    {i j : BranchIndex T x y} (hij : i ≠ j) (hj : branchHead j = y)
    {a z : (↑X : Type _)} (ha : T.degree a = 1)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (haz : G.Adj a.val z.val) :
    z ≠ (branchRoot j).val ∧ ∃ v, T.Adj z v ∧ T.degree z + T.degree v = k + 2 := by
  let B := branchVertices (branchComponentEquiv hT.2.1 hxy j)
  let c := (branchRoot j).val
  obtain ⟨ha', _⟩ := mem_branchVertices.mp hai
  obtain ⟨hz', _⟩ := mem_branchVertices.mp hzj
  have haB : a ∉ B := by
    intro haB
    obtain ⟨b, _, hb⟩ := existsUnique_branch_of_ne hT.2.1 hxy ha'.1 ha'.2
    exact hij ((hb i hai).trans (hb j haB).symm)
  have hsep : ¬ (T.deleteEdges {s(y, c)}).Reachable a z := by
    have h := not_reachable_across_branch_stem hT.2.1 hxy j hzj haB
    rw [hj] at h
    exact fun haz => h haz.symm
  have hyc : T.Adj y c := hj ▸ branchHead_adj_root j
  have obstruction := no_boundary_leaf_swap hk hT hdeg hmax hw hyw hyc ha ha'.2 hz'.2 hsep
  refine ⟨fun he => obstruction (Or.inl he) haz, ?_⟩
  by_contra! hn
  have hslack (v : (↑X : Type _)) (hzv : T.Adj z v) : T.degree z + T.degree v < k + 2 :=
    lt_of_le_of_ne (hT.2.2 hzv) (hn v hzv)
  exact obstruction (Or.inr ⟨degree_lt_of_slack_at_tight_edge hT.2.1 hdeg hxy htight hslack,
    hslack⟩) haz

-- An incidence from a y-side leaf into an x-side branch forces tightness.
private theorem boundary_incidence_x_branch [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    {i j : BranchIndex T x y} (hi : branchHead i = y) (hj : branchHead j = x)
    {a z : (↑X : Type _)} (ha : T.degree a = 1)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (haz : G.Adj a.val z.val) :
    ∃ v, T.Adj z v ∧ T.degree z + T.degree v = k + 2 := by
  obtain ⟨ha', _⟩ := mem_branchVertices.mp hai
  obtain ⟨hz', _⟩ := mem_branchVertices.mp hzj
  let D := T.deleteEdges {s(y, x)}
  have hya : D.Reachable y a := hi ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm i hai
  have hxz : D.Reachable x z := hj ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm j hzj
  have hbridge := isBridge_iff.mp
    ((isAcyclic_iff_forall_adj_isBridge.mp hT.2.1.isAcyclic) hxy.symm)
  have hsep : ¬ D.Reachable a z := fun h => hbridge (hya.trans (h.trans hxz.symm))
  by_contra! hn
  have hslack (v : (↑X : Type _)) (hzv : T.Adj z v) : T.degree z + T.degree v < k + 2 :=
    lt_of_le_of_ne (hT.2.2 hzv) (hn v hzv)
  exact no_boundary_leaf_swap hk hT hdeg hmax hw hyw hxy.symm ha ha'.2 hz'.2 hsep
    (Or.inr ⟨degree_lt_of_slack_at_tight_edge hT.2.1 hdeg hxy htight hslack, hslack⟩) haz

private theorem not_reachable_across_tree_cut {T : SimpleGraph V} (hT : T.IsTree)
    {x y a b : V} (hxy : T.Adj x y)
    (ha : (T.deleteEdges {s(x, y)}).Reachable x a)
    (hb : (T.deleteEdges {s(x, y)}).Reachable y b) :
    ¬ (T.deleteEdges {s(x, y)}).Reachable a b := by
  intro h
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy)
    (ha.trans (h.trans hb.symm))

private theorem no_y_side_leaf_adj_x [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) {i : BranchIndex T x y} (hi : branchHead i = y)
    {a : (↑X : Type _)} (ha : T.degree a = 1)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i)) :
    ¬ G.Adj a.val x.val := by
  have hay : a ≠ y := (mem_branchVertices.mp hai).choose.2
  have hreach := hi ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm i hai
  exact no_boundary_leaf_swap hk hT hdeg hmax hw hyw hxy.symm ha hay hxy.ne
    (not_reachable_across_tree_cut hT.2.1 hxy.symm hreach Reachable.rfl) (Or.inl rfl)

private theorem degree_swap_across_cut [Fintype V] {T : SimpleGraph V} {x y a b : V}
    (hxy : T.Adj x y) (hsep : ¬ (T.deleteEdges {s(x, y)}).Reachable a b) (v : V) :
    (T.deleteEdges {s(x, y)} ⊔ edge a b).degree v + (if v = x ∨ v = y then 1 else 0) =
      T.degree v + (if v = a ∨ v = b then 1 else 0) := by
  have hab : a ≠ b := fun h => hsep (h ▸ Reachable.rfl)
  rw [degree_sup_edge _ hab (fun h => hsep h.reachable), Nat.add_right_comm,
    degree_delete_edge T hxy v]

-- Retained edges with neither endpoint in P keep their old degree-sum bound.
private theorem degree_sum_le_after_leaf_exchange [Fintype V] {T : SimpleGraph V} {k : ℕ}
    (hT : AdjacentDegreeBound k T) {d : V → ℕ} (P : V → Prop)
    (hcap : ∀ v, d v ≤ k) (hsmall : ∀ v, P v → d v ≤ 2)
    (hstable : ∀ v, ¬ P v → d v ≤ T.degree v)
    {v z : V} (he : T.Adj v z ∨ P v ∨ P z) : d v + d z ≤ k + 2 := by
  by_cases hv : P v
  · exact Nat.add_le_add (hsmall v hv) (hcap z) |>.trans_eq (Nat.add_comm 2 k)
  by_cases hz : P z
  · exact Nat.add_le_add (hcap v) (hsmall z hz)
  exact (Nat.add_le_add (hstable v hv) (hstable z hz)).trans
    (hT (he.resolve_right (not_or.mpr ⟨hv, hz⟩)))

-- Replacing the edge az by a leaf incidence at z must turn a into a leaf.
private theorem degree_eq_two_of_leaf_adj_across_cut [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {a z u : (↑X : Type _)} (haz : T.Adj a z) (ha : 2 ≤ T.degree a)
    (hu : T.degree u = 1) (huz : G.Adj u.val z.val)
    (hsep : ¬ (T.deleteEdges {s(a, z)}).Reachable u z) :
    T.degree a = 2 := by
  let R := T.deleteEdges {s(a, z)} ⊔ edge u z
  have hua : u ≠ a := fun h => by rw [h] at hu; omega
  have huz' : u ≠ z := fun h => hsep (h ▸ Reachable.rfl)
  have hdegree (v : (↑X : Type _)) :
      R.degree v + (if v = a then 1 else 0) = T.degree v + (if v = u then 1 else 0) := by
    have h := degree_swap_across_cut haz hsep v
    change R.degree v + _ = _ at h
    by_cases hv : v = z
    · subst v
      simp [haz.ne.symm, huz'.symm] at h ⊢
      omega
    · simpa [hv] using h
  have huR : R.degree u = 2 := by simpa [hua, hu] using hdegree u
  have hstable (v : (↑X : Type _)) (hv : v ≠ u) : R.degree v ≤ T.degree v := by
    have h := hdegree v
    simp [hv] at h
    omega
  have hcap (v : (↑X : Type _)) : R.degree v ≤ k := by
    by_cases hv : v = u
    · rwa [hv, huR]
    · exact (hstable v hv).trans (hdeg v)
  have hbound : AdjacentDegreeBound k R := by
    intro v w hvw
    apply degree_sum_le_after_leaf_exchange hT.2.2 (fun v => v = u) hcap
      (fun v hv => hv ▸ huR.le) hstable
    rcases hvw with hvw | hvw
    · exact Or.inl (deleteEdges_adj.mp hvw).1
    · rcases ((edge_adj ..).mp hvw).1 with h | h
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h.2)
  have hR : IsBoundedTreeOn G k X R :=
    ⟨sup_le ((deleteEdges_le _).trans hT.1)
      ((edge_le_iff (G := G.induce (X : Set V))).mpr (Or.inr huz)),
      isTree_swap_across_cut hT.2.1 hsep, hbound⟩
  by_contra hne
  have haR : 2 ≤ R.degree a := by
    have h := hdegree a
    simp [hua.symm] at h
    omega
  have hleaves : leaves R ⊆ (leaves T).erase u := by
    intro v hv
    have hvR := (Finset.mem_filter.mp hv).2
    have hvu : v ≠ u := fun he => by rw [he, huR] at hvR; omega
    have hva : v ≠ a := fun he => by rw [he] at hvR; omega
    exact Finset.mem_erase.mpr ⟨hvu, by simpa [hva, hvu, hvR] using (hdegree v).symm⟩
  exact (not_lt_of_ge (hmin R hR))
    ((Finset.card_le_card hleaves).trans_lt (Finset.card_erase_lt_of_mem (by simp [hu])))

-- Rerouting xy to an x-side leaf would force x to have degree two.
private theorem no_x_side_leaf_adj_y_of_degree_ge_three [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {x y : (↑X : Type _)} (hxy : T.Adj x y) (hx : 3 ≤ T.degree x)
    {i : BranchIndex T x y} (hi : branchHead i = x)
    {a : (↑X : Type _)} (ha : T.degree a = 1)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i)) :
    ¬ G.Adj a.val y.val := by
  intro hay
  have hreach := hi ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm i hai
  have hsep : ¬ (T.deleteEdges {s(x, y)}).Reachable a y := by
    rw [Sym2.eq_swap]
    exact fun h => not_reachable_across_tree_cut hT.2.1 hxy.symm Reachable.rfl hreach h.symm
  have := degree_eq_two_of_leaf_adj_across_cut hk hT hdeg hmin hxy (by omega) ha hay hsep
  omega

end D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
