/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCoreChoices
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCoreChoices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Canonical representatives and outside-neighbor choices for tree visibility layers. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerGeometry

/-! Slide each token to the unique outside endpoint of its region's edge to the branch hull.
Conversely, attach a qualifying choice of outside neighbors to any connected induced core. -/

set_option autoImplicit false

open SimpleGraph

namespace D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayer

section

/-! ## Inward slides to the attachment edge -/

open D5.S3.Combinatorics.Graph.MutualVisibility (Visible Configuration)

variable {V : Type*}

private def OutsideRegion (H : SimpleGraph V) (K : Set V)
    (c : (Outside H K).ConnectedComponent) : Set V :=
  {x | ∃ hx : x ∉ K, (Outside H K).connectedComponentMk ⟨x, hx⟩ = c}

private theorem outsideRegion_crossing {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    {c : (Outside H K).ConnectedComponent}
    {e : K × {z : V // z ∉ K}}
    (he : H.Adj e.1.val e.2.val ∧ (Outside H K).connectedComponentMk e.2 = c)
    {u v : V} (huv : H.Adj u v) (hu : u ∈ OutsideRegion H K c)
    (hv : v ∉ OutsideRegion H K c) : u = e.2.val ∧ v = e.1.val := by
  classical
  obtain ⟨huK, huc⟩ := hu
  have hvK : v ∈ K := by
    by_contra hvK
    have ha : (Outside H K).Adj ⟨u, huK⟩ ⟨v, hvK⟩ := huv
    exact hv ⟨hvK, (ConnectedComponent.sound ha.reachable).symm.trans huc⟩
  obtain ⟨f, _, hf⟩ := outside_attachment_existsUnique hH hk hK c
  have hpair : (⟨v, hvK⟩, ⟨u, huK⟩) = e :=
    (hf _ ⟨huv.symm, huc⟩).trans (hf _ he).symm
  exact ⟨congrArg (fun p => p.2.val) hpair, congrArg (fun p => p.1.val) hpair⟩

private theorem crossing_edge_mem {H : SimpleGraph V} {C : Set V} {a b u v : V}
    (hedge : ∀ {x y}, H.Adj x y → x ∈ C → y ∉ C → x = b ∧ y = a)
    (p : H.Walk u v) (hu : u ∈ C) (hv : v ∉ C) : s(b, a) ∈ p.edges := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z hxy p ih =>
    rw [Walk.edges_cons]
    by_cases hy : y ∈ C
    · exact List.mem_cons_of_mem _ (ih hy hv)
    · obtain ⟨rfl, rfl⟩ := hedge hxy hu hy
      exact List.mem_cons_self

private theorem path_avoids_pendant_region {H : SimpleGraph V} {C : Set V} {a b u v : V}
    (hedge : ∀ {x y}, H.Adj x y → x ∈ C → y ∉ C → x = b ∧ y = a)
    {p : H.Walk u v} (hp : p.IsPath) (hu : u ∉ C) (hv : v ∉ C) :
    ∀ w ∈ p.support, w ∉ C := by
  classical
  intro w hw hwC
  have hleft := crossing_edge_mem hedge (p.takeUntil w hw).reverse hwC hu
  rw [Walk.edges_reverse, List.mem_reverse] at hleft
  have hright := crossing_edge_mem hedge (p.dropUntil w hw) hwC hv
  exact (List.disjoint_left.mp (hp.isTrail.disjoint_edges_takeUntil_dropUntil hw)) hleft hright

private theorem tree_path_unique {H : SimpleGraph V} (hH : H.IsTree)
    {u v : V} {p q : H.Walk u v} (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hH.isAcyclic.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩)

variable [DecidableEq V]

private theorem inward_path_is_suffix {H : SimpleGraph V} (hH : H.IsTree)
    {C : Set V} {a b x y t : V}
    (hedge : ∀ {u v}, H.Adj u v → u ∈ C → v ∉ C → u = b ∧ v = a)
    (hx : x ∈ C) (ht : t ∉ C)
    {r : H.Walk x b} (hr : r.IsPath) (hy : y ∈ r.support)
    {p : H.Walk x t} (hp : p.IsPath) :
    ∃ h : y ∈ p.support, ∀ (q : H.Walk y t), q.IsPath → q = p.dropUntil y h := by
  classical
  have hb := p.fst_mem_support_of_mem_edges (crossing_edge_mem hedge p hx ht)
  have heq := tree_path_unique hH hr (hp.takeUntil hb)
  have hyp := p.support_takeUntil_subset_support hb (heq ▸ hy)
  exact ⟨hyp, fun q hq => tree_path_unique hH hq (hp.dropUntil hyp)⟩

private theorem visible_inward_of_pendant_path {H : SimpleGraph V} (hH : H.IsTree)
    {C : Set V} {a b x y : V} {R : Finset V}
    (hedge : ∀ {u v}, H.Adj u v → u ∈ C → v ∉ C → u = b ∧ v = a)
    (hx : x ∈ C) (hyC : y ∈ C) (hR : ∀ t ∈ R, t ∉ C)
    (hS : Visible H (insert x R))
    {r : H.Walk x b} (hr : r.IsPath) (hy : y ∈ r.support) :
    Visible H (insert y R) := by
  classical
  have moved (t : V) (ht : t ∈ R) :
      ∃ q : H.Walk y t, q.length = H.dist y t ∧
        ∀ z ∈ q.support, z ∈ insert y R → z = y ∨ z = t := by
    have hxt : x ≠ t := fun he => hR t ht (he ▸ hx)
    obtain ⟨p, hdist, hp⟩ := hS x (Finset.mem_insert_self _ _) t
      (Finset.mem_insert_of_mem ht) hxt
    obtain ⟨hyp, _⟩ := inward_path_is_suffix hH hedge hx (hR t ht) hr hy
      (p.isPath_of_length_eq_dist hdist)
    refine ⟨p.dropUntil y hyp, length_eq_dist_of_subwalk hdist (p.isSubwalk_dropUntil hyp), ?_⟩
    intro z hz hzt
    rcases Finset.mem_insert.mp hzt with rfl | hzR
    · exact Or.inl rfl
    · have hzp := p.support_dropUntil_subset_support hyp hz
      exact Or.inr ((hp z hzp (Finset.mem_insert_of_mem hzR)).resolve_left
        (fun he => hR z hzR (he.symm ▸ hx)))
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with he | huR
  · subst u
    exact moved v ((Finset.mem_insert.mp hv).resolve_left huv.symm)
  rcases Finset.mem_insert.mp hv with he | hvR
  · subst v
    obtain ⟨q, hd, hq⟩ := moved u huR
    refine ⟨q.reverse, by rw [Walk.length_reverse, hd, SimpleGraph.dist_comm], ?_⟩
    intro z hz hzS
    exact (hq z (by simpa using hz) hzS).symm
  obtain ⟨p, hd, hp⟩ := hS u (Finset.mem_insert_of_mem huR) v
    (Finset.mem_insert_of_mem hvR) huv
  refine ⟨p, hd, ?_⟩
  intro z hz hzS
  rcases Finset.mem_insert.mp hzS with he | hzR
  · exact (path_avoids_pendant_region hedge (p.isPath_of_length_eq_dist hd)
      (hR u huR) (hR v hvR) z hz (he.symm ▸ hyC)).elim
  · exact hp z hz (Finset.mem_insert_of_mem hzR)

omit [DecidableEq V] in
private noncomputable def outsideAttachment {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    (c : (Outside H K).ConnectedComponent) : K × {z : V // z ∉ K} :=
  (outside_attachment_existsUnique hH hk hK c).exists.choose

omit [DecidableEq V] in
private theorem outsideAttachment_spec {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    (c : (Outside H K).ConnectedComponent) :
    H.Adj (outsideAttachment hH hk hK c).1.val (outsideAttachment hH hk hK c).2.val ∧
      (Outside H K).connectedComponentMk (outsideAttachment hH hk hK c).2 = c :=
  (outside_attachment_existsUnique hH hk hK c).exists.choose_spec

omit [DecidableEq V] in
private theorem outsideRegion_path_exists {H : SimpleGraph V} {K : Set V}
    {c : (Outside H K).ConnectedComponent} {x b : V}
    (hx : x ∈ OutsideRegion H K c) (hb : b ∈ OutsideRegion H K c) :
    ∃ p : H.Walk x b, p.IsPath ∧ ∀ w ∈ p.support, w ∈ OutsideRegion H K c := by
  classical
  obtain ⟨hxK, hxc⟩ := hx
  obtain ⟨hbK, hbc⟩ := hb
  obtain ⟨q, hq⟩ := (ConnectedComponent.exact (hxc.trans hbc.symm)).exists_isPath
  let f := (SimpleGraph.Embedding.induce (G := H) {z : V | z ∉ K}).toHom
  refine ⟨q.map f, hq.map Subtype.val_injective, ?_⟩
  intro w hw
  have hm : w ∈ q.support.map f := (Walk.support_map f q) ▸ hw
  obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
  change z.val = w at he
  subst w
  exact ⟨z.property, (ConnectedComponent.sound (q.takeUntil z hz).reachable).symm.trans hxc⟩

omit [DecidableEq V] in
private noncomputable def attachmentVertex {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected) (x : V) : V := by
  classical
  exact if hx : x ∉ K then
    (outsideAttachment hH hk hK ((Outside H K).connectedComponentMk ⟨x, hx⟩)).2.val
  else x

omit [DecidableEq V] in
private theorem attachmentVertex_of_mem_region {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    {c : (Outside H K).ConnectedComponent} {x : V} (hx : x ∈ OutsideRegion H K c) :
    attachmentVertex hH hk hK x = (outsideAttachment hH hk hK c).2.val := by
  classical
  obtain ⟨hxK, hxc⟩ := hx
  simp only [attachmentVertex, dite_eq_left hxK, hxc]

omit [DecidableEq V] in
private theorem outsideOccupancy_pos_iff {H : SimpleGraph V} {K : Set V} {S : Finset V}
    {c : (Outside H K).ConnectedComponent} :
    0 < outsideOccupancy H K S c ↔ ∃ x ∈ S, x ∈ OutsideRegion H K c := by
  classical
  change 0 < (S.filter fun z => ∃ hz : z ∉ K,
    (Outside H K).connectedComponentMk ⟨z, hz⟩ = c).card ↔ _
  simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter, OutsideRegion, Set.mem_ofPred_eq]

omit [DecidableEq V] in
private theorem outsideRegion_unique_token {H : SimpleGraph V} {K : Set V} {S : Finset V}
    {c : (Outside H K).ConnectedComponent} (hc : outsideOccupancy H K S c ≤ 1)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxC : x ∈ OutsideRegion H K c) (hyC : y ∈ OutsideRegion H K c) : x = y := by
  classical
  change (S.filter fun z => ∃ hz : z ∉ K,
    (Outside H K).connectedComponentMk ⟨z, hz⟩ = c).card ≤ 1 at hc
  exact Finset.card_le_one.mp hc _ (Finset.mem_filter.mpr ⟨hx, hxC⟩)
    _ (Finset.mem_filter.mpr ⟨hy, hyC⟩)

omit [DecidableEq V] in
private theorem tree_path_length_eq_dist {H : SimpleGraph V} (hH : H.IsTree)
    {x y : V} {p : H.Walk x y} (hp : p.IsPath) : p.length = H.dist x y := by
  obtain ⟨q, hq, hd⟩ := hH.connected.exists_path_of_dist x y
  exact tree_path_unique hH hp hq ▸ hd

private theorem exists_inward_slide {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    {c : (Outside H K).ConnectedComponent} {R : Finset V} {x : V}
    (hx : x ∈ OutsideRegion H K c) (hR : ∀ t ∈ R, t ∉ OutsideRegion H K c)
    (hS : Visible H (insert x R)) (hne : x ≠ attachmentVertex hH hk hK x) :
    ∃ y ∈ OutsideRegion H K c, H.Adj x y ∧ Visible H (insert y R) ∧
      H.dist y (attachmentVertex hH hk hK y) + 1 =
        H.dist x (attachmentVertex hH hk hK x) := by
  classical
  let e := outsideAttachment hH hk hK c
  have he := outsideAttachment_spec hH hk hK c
  obtain ⟨p, hp, hsupport⟩ := outsideRegion_path_exists hx ⟨e.2.property, he.2⟩
  have hbx : attachmentVertex hH hk hK x = e.2.val :=
    attachmentVertex_of_mem_region hH hk hK hx
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne (hbx ▸ hne)
  let y := p.snd
  have hyp : y ∈ p.support := List.mem_of_mem_tail (p.snd_mem_tail_support hnil)
  have hy := hsupport y hyp
  refine ⟨y, hy, p.adj_snd hnil, visible_inward_of_pendant_path hH
    (outsideRegion_crossing hH hk hK he) hx hy hR hS hp hyp, ?_⟩
  rw [hbx, attachmentVertex_of_mem_region hH hk hK hy,
    ← tree_path_length_eq_dist hH hp, ← tree_path_length_eq_dist hH hp.tail]
  exact p.length_tail_add_one hnil

/-- A visible configuration of cardinality `k`. -/
abbrev LayerVertex (H : SimpleGraph V) (k : ℕ) :=
  {S : Configuration H // S.val.card = k}

private noncomputable def attachmentConfiguration {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    (S : Finset V) : Finset V :=
  S.image (attachmentVertex hH hk hK)

private noncomputable def attachmentDistance {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    (S : Finset V) : ℕ :=
  ∑ x ∈ S, H.dist x (attachmentVertex hH hk hK x)

private theorem attachmentConfiguration_eq_of_occupancy {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    {S T : Finset V} (hS : ∀ x ∈ S, x ∉ K) (hT : ∀ x ∈ T, x ∉ K)
    (hOcc : ∀ c, outsideOccupancy H K S c = outsideOccupancy H K T c) :
    attachmentConfiguration hH hk hK S = attachmentConfiguration hH hk hK T := by
  classical
  have subset {A B : Finset V} (hA : ∀ x ∈ A, x ∉ K)
      (hAB : ∀ c, outsideOccupancy H K A c = outsideOccupancy H K B c) :
      attachmentConfiguration hH hk hK A ⊆ attachmentConfiguration hH hk hK B := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    let c := (Outside H K).connectedComponentMk ⟨x, hA x hx⟩
    have hxC : x ∈ OutsideRegion H K c := ⟨hA x hx, rfl⟩
    have hpos := outsideOccupancy_pos_iff.mpr ⟨x, hx, hxC⟩
    obtain ⟨y, hy, hyC⟩ := outsideOccupancy_pos_iff.mp (hAB c ▸ hpos)
    exact Finset.mem_image.mpr ⟨y, hy, (attachmentVertex_of_mem_region hH hk hK hyC).trans
      (attachmentVertex_of_mem_region hH hk hK hxC).symm⟩
  exact Finset.Subset.antisymm (subset hS hOcc) (subset hT fun c => (hOcc c).symm)

private theorem layer_adj_insert {H : SimpleGraph V} {k : ℕ} {p q : LayerVertex H k}
    {x y : V} {R : Finset V} (hxy : H.Adj x y) (hx : x ∉ R) (hy : y ∉ R)
    (hp : p.val.val = insert x R) (hq : q.val.val = insert y R) : (Layer H k).Adj p q := by
  have hi : p.val.val ∩ q.val.val = R := by
    rw [hp, hq]
    ext t
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨he | ht, he' | ht'⟩
      · exact (hxy.ne (he.symm.trans he')).elim
      · exact ht'
      · exact ht
      · exact ht
    · exact fun ht => ⟨Or.inr ht, Or.inr ht⟩
  exact (layer_adj_iff_slide p q).mpr ⟨x, y, hxy, hi.symm ▸ hx, hi.symm ▸ hy,
    hp.trans (congrArg (insert x) hi.symm), hq.trans (congrArg (insert y) hi.symm)⟩

private theorem exists_layer_attachment_step {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    {k : ℕ} (p : LayerVertex H k) (hP : ∀ x ∈ p.val.val, x ∉ K)
    (hOcc : ∀ c, outsideOccupancy H K p.val.val c ≤ 1)
    {x : V} (hx : x ∈ p.val.val) (hne : x ≠ attachmentVertex hH hk hK x) :
    ∃ q : LayerVertex H k, (Layer H k).Adj p q ∧ (∀ z ∈ q.val.val, z ∉ K) ∧
      (∀ c, outsideOccupancy H K p.val.val c = outsideOccupancy H K q.val.val c) ∧
      attachmentDistance hH hk hK q.val.val + 1 = attachmentDistance hH hk hK p.val.val := by
  classical
  let R := p.val.val.erase x
  let c := (Outside H K).connectedComponentMk ⟨x, hP x hx⟩
  have hxC : x ∈ OutsideRegion H K c := ⟨hP x hx, rfl⟩
  have hp : p.val.val = insert x R := (Finset.insert_erase hx).symm
  have hxR : x ∉ R := Finset.notMem_erase _ _
  have hR (t : V) (ht : t ∈ R) : t ∉ OutsideRegion H K c := by
    intro htC
    exact (Finset.mem_erase.mp ht).1
      (outsideRegion_unique_token (hOcc c) (Finset.mem_of_mem_erase ht) hx htC hxC)
  obtain ⟨y, hyC, hxy, hvisible, hd⟩ :=
    exists_inward_slide hH hk hK hxC hR (hp ▸ p.val.property) hne
  have hyR : y ∉ R := fun hy => hR y hy hyC
  have hyK : y ∉ K := hyC.choose
  have hcard : (insert y R).card = k := by
    rw [Finset.card_insert_of_notMem hyR, ← Finset.card_insert_of_notMem hxR, ← hp]
    exact p.property
  let q : LayerVertex H k := ⟨⟨insert y R, hvisible⟩, hcard⟩
  refine ⟨q, layer_adj_insert hxy hxR hyR hp rfl, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzR
    · exact hyK
    · exact hP z (Finset.mem_of_mem_erase hzR)
  · intro d
    rw [hp]
    exact outsideOccupancy_eq_of_slide hxy (hP x hx) hyK hxR hyR d
  · change attachmentDistance hH hk hK (insert y R) + 1 = attachmentDistance hH hk hK p.val.val
    rw [hp]
    simp only [attachmentDistance, Finset.sum_insert hxR, Finset.sum_insert hyR]
    omega

private theorem layer_walk_to_attachmentConfiguration {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    {k : ℕ} (p : LayerVertex H k) (hP : ∀ x ∈ p.val.val, x ∉ K)
    (hOcc : ∀ c, outsideOccupancy H K p.val.val c ≤ 1) :
    ∃ q : LayerVertex H k, q.val.val = attachmentConfiguration hH hk hK p.val.val ∧
      ∃ w : (Layer H k).Walk p q, w.length = attachmentDistance hH hk hK p.val.val := by
  classical
  generalize hn : attachmentDistance hH hk hK p.val.val = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hfixed : ∀ x ∈ p.val.val, x = attachmentVertex hH hk hK x
    · have he : p.val.val = attachmentConfiguration hH hk hK p.val.val := by
        ext x
        constructor
        · exact fun hx => Finset.mem_image.mpr ⟨x, hx, (hfixed x hx).symm⟩
        · intro hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
          exact ((hfixed y hy).trans hyx) ▸ hy
      have hzero : attachmentDistance hH hk hK p.val.val = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [← hfixed x hx, SimpleGraph.dist_self]
      exact ⟨p, he, Walk.nil, hn ▸ hzero.symm⟩
    · push Not at hfixed
      obtain ⟨x, hx, hne⟩ := hfixed
      obtain ⟨q, hadj, hQ, hPQ, hd⟩ := exists_layer_attachment_step hH hk hK p hP hOcc hx hne
      have hlt : attachmentDistance hH hk hK q.val.val < n := by omega
      obtain ⟨r, hr, w, hw⟩ := ih _ hlt q hQ (fun c => hPQ c ▸ hOcc c) rfl
      have he := attachmentConfiguration_eq_of_occupancy hH hk hK hP hQ hPQ
      exact ⟨r, hr.trans he.symm, Walk.cons hadj w, by rw [Walk.length_cons, hw, hd, hn]⟩

variable [Fintype V]

private theorem branchVertices_nonempty_of_hull_nonempty {H : SimpleGraph V}
    {S : Finset V} (hK : (pathHull H (branchVertices H S)).Nonempty) :
    (branchVertices H S).Nonempty := by
  obtain ⟨_, a, ha, _⟩ := hK
  exact ⟨a, ha⟩

private theorem layer_walk_to_branchHull_attachment {H : SimpleGraph V} (hH : H.IsTree) {k : ℕ}
    (p : LayerVertex H k) (hk : (pathHull H (branchVertices H p.val.val)).Nonempty) :
    ∃ q : LayerVertex H k,
      q.val.val = attachmentConfiguration hH hk
        (pathHull_induce_preconnected hH (branchVertices H p.val.val)) p.val.val ∧
      ∃ w : (Layer H k).Walk p q,
        w.length = attachmentDistance hH hk
          (pathHull_induce_preconnected hH (branchVertices H p.val.val)) p.val.val := by
  apply layer_walk_to_attachmentConfiguration
  · exact fun x hx hxK => Set.disjoint_left.mp (branchHull_disjoint_tokens hH p.val.property) hxK hx
  · exact branchHull_outsideOccupancy_le_one hH p.val.property
      (branchVertices_nonempty_of_hull_nonempty hk)

end

section

/-! ## Realization and classification by local neighbor choices -/

open D5.S3.Combinatorics.Graph.MutualVisibility (Visible)

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The degree of a vertex in the graph induced by the core. -/
noncomputable def coreDegree (H : SimpleGraph V) (K : Set V) (v : K) : ℕ :=
  Nat.card ((H.induce K).neighborSet v)

/-- The minimum attachment count is three at a singleton, two at a leaf and zero elsewhere. -/
def attachmentMinimum (d : ℕ) : ℕ := if d ≤ 1 then 3 - d else 0

/-- Each chosen vertex is a neighbor outside the core at its specified core vertex. -/
def OutsideNeighborChoices (H : SimpleGraph V) (K : Set V) (A : K → Finset V) : Prop :=
  ∀ v : K, ∀ x ∈ A v, x ∉ K ∧ H.Adj v.val x

/-- The union of the neighbors selected at the vertices of a core. -/
noncomputable def chosenNeighbors {K : Set V} (A : K → Finset V) : Finset V := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  exact Finset.univ.biUnion A

private theorem mem_chosenNeighbors {K : Set V} {A : K → Finset V} {x : V} :
    x ∈ chosenNeighbors A ↔ ∃ v : K, x ∈ A v := by
  classical
  simp [chosenNeighbors]

omit [DecidableEq V] in
private theorem pathHull_eq_of_degree_le_one {H : SimpleGraph V} (hH : H.IsTree)
    {L : Set V} (hL : L.Nonempty) (hpre : (H.induce L).Preconnected) {B : Finset V}
    (hB : (↑B : Set V) ⊆ L) (hleaf : ∀ v : L, coreDegree H L v ≤ 1 → v.val ∈ B) :
    pathHull H B = L := by
  classical
  let G := H.induce L
  have hsub := pathHull_least hH hB hpre
  let : Nonempty L := hL.to_subtype
  have htree : G.IsTree := ⟨⟨hpre⟩, hH.isAcyclic.induce L⟩
  apply Set.Subset.antisymm hsub
  intro x hx
  by_contra hxB
  obtain ⟨r, hr⟩ : ∃ r : L, (pathHull H B).Nonempty → r.val ∈ pathHull H B := by
    by_cases h : (pathHull H B).Nonempty
    · obtain ⟨r, hr⟩ := h
      exact ⟨⟨r, hsub hr⟩, fun _ => hr⟩
    · obtain ⟨r, hr⟩ := hL
      exact ⟨⟨r, hr⟩, fun hn => (h hn).elim⟩
  let U : Finset L := Finset.univ.filter (fun v => v.val ∉ pathHull H B)
  obtain ⟨v, hvU, hmax⟩ := Finset.exists_max_image U (G.dist r)
    (show U.Nonempty from ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩⟩)
  have hv : v.val ∉ pathHull H B := (Finset.mem_filter.mp hvU).2
  obtain ⟨p, hp, hpdist⟩ := htree.connected.exists_path_of_dist r v
  have hparent {w : L} (hw : G.Adj v w) : w = p.penultimate := by
    have hle : G.dist r w ≤ G.dist r v := by
      by_contra! hlt
      by_cases hwB : w.val ∈ pathHull H B
      · have hrB := hr ⟨_, hwB⟩
        have hn : w ∉ p.support := by
          intro hm
          exact (not_le_of_gt hlt) ((G.dist_le (p.takeUntil w hm)).trans
            ((p.length_takeUntil_le_length hm).trans_eq hpdist))
        let f := (SimpleGraph.Embedding.induce (G := H) L).toHom
        have hpw := (hp.concat hn hw).map (f := f) Subtype.val_injective
        have hmem : v.val ∈ ((p.concat hw).map f).support := by
          rw [Walk.support_map]
          exact List.mem_map.mpr ⟨v, p.support_subset_support_concat _ p.end_mem_support, rfl⟩
        have hh : v.val ∈ pathHull H B := by
          obtain ⟨q, hq⟩ := (pathHull_induce_preconnected hH B ⟨r.val, hrB⟩
            ⟨w.val, hwB⟩).exists_isPath
          let j := (SimpleGraph.Embedding.induce (G := H) (pathHull H B)).toHom
          have he : q.map j = (p.concat hw).map f := congrArg Subtype.val
            ((hH.isAcyclic.subsingleton_path _ _).elim
              ⟨_, hq.map Subtype.val_injective⟩ ⟨_, hpw⟩)
          have hqmem : v.val ∈ (q.map j).support := he ▸ hmem
          rw [Walk.support_map] at hqmem
          obtain ⟨t, _, ht⟩ := List.mem_map.mp hqmem
          exact ht ▸ t.property
        exact hv hh
      · exact (not_le_of_gt hlt) (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB⟩))
    have hlt : G.dist r w < G.dist r v :=
      lt_of_le_of_ne hle (htree.dist_ne_of_adj r hw).symm
    obtain ⟨q, hq, hqdist⟩ := htree.connected.exists_path_of_dist r w
    have hn : v ∉ q.support := by
      intro hm
      exact (not_le_of_gt hlt) ((G.dist_le (q.takeUntil v hm)).trans
        ((q.length_takeUntil_le_length hm).trans_eq hqdist))
    apply htree.isAcyclic.eq_penultimate_of_adj_end hp hw
    have he : p = q.concat hw.symm := congrArg Subtype.val
      ((htree.isAcyclic.subsingleton_path _ _).elim ⟨_, hp⟩ ⟨_, hq.concat hn hw.symm⟩)
    exact he ▸ q.support_subset_support_concat _ q.end_mem_support
  have hd : coreDegree H L v ≤ 1 := by
    rw [coreDegree, Nat.card_eq_fintype_card, Fintype.card_le_one_iff]
    intro a b
    exact Subtype.ext ((hparent a.property).trans (hparent b.property).symm)
  exact hv (subset_pathHull H B (hleaf v hd))

omit [DecidableEq V] [Fintype V] in
private theorem path_internal_neighbors {H : SimpleGraph V} {L : Set V}
    {a b v : V} {p : H.Walk a b} (hp : p.IsPath) (hs : ∀ z ∈ p.support, z ∈ L)
    (hv : v ∈ p.support) (ha : v ≠ a) (hb : v ≠ b) :
    ∃ x ∈ L, ∃ y ∈ L, H.Adj v x ∧ H.Adj v y ∧ x ≠ y := by
  obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hi0 : 0 < i := by
    by_contra! hn
    have he : i = 0 := by omega
    exact ha (by simpa [he] using hi.symm)
  have hil : i < p.length := by
    by_contra! hn
    have he : i = p.length := by omega
    exact hb (by simpa [he] using hi.symm)
  have hprev : i - 1 + 1 = i := by omega
  refine ⟨p.getVert (i - 1), hs _ (p.getVert_mem_support _),
    p.getVert (i + 1), hs _ (p.getVert_mem_support _), ?_, ?_, ?_⟩
  · simpa only [hprev, hi] using (p.adj_getVert_succ (i := i - 1) (by omega)).symm
  · simpa only [hi] using p.adj_getVert_succ hil
  · intro he
    have he' := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
      (show i + 1 ≤ p.length by omega) he
    omega

private noncomputable def tokensAt (H : SimpleGraph V) (S : Finset V) (v : V) : Finset V := by
  classical
  exact S.filter (H.Adj v)

omit [DecidableEq V] [Fintype V] in
private theorem mem_tokensAt {H : SimpleGraph V} {S : Finset V} {v x : V} :
    x ∈ tokensAt H S v ↔ x ∈ S ∧ H.Adj v x := by
  classical
  simp [tokensAt]

omit [DecidableEq V] [Fintype V] in
private theorem attachment_pair_eq {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    {v w : K} {x y : {z : V // z ∉ K}} (hv : H.Adj v.val x.val)
    (hw : H.Adj w.val y.val) (hr : (Outside H K).Reachable x y) :
    (v, x) = (w, y) := by
  obtain ⟨e, _, he⟩ := outside_attachment_existsUnique hH hk hK
    ((Outside H K).connectedComponentMk y)
  exact (he (v, x) ⟨hv, ConnectedComponent.sound hr⟩).trans (he (w, y) ⟨hw, rfl⟩).symm

omit [DecidableEq V] [Fintype V] in
private theorem attached_tree {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected) {S : Finset V}
    (hAttach : ∀ x ∈ S, ∃ v : K, H.Adj v.val x) :
    (H.induce (K ∪ (↑S : Set V))).IsTree := by
  let L := K ∪ (↑S : Set V)
  let f := H.induceHomOfLE (Set.subset_union_left (s := K) (t := (↑S : Set V)))
  have hAnchor (x : L) : ∃ v : K, (H.induce L).Reachable x (f v) := by
    rcases x.property with hx | hx
    · exact ⟨⟨x.val, hx⟩, Reachable.rfl⟩
    · obtain ⟨v, hv⟩ := hAttach x.val hx
      exact ⟨v, (show (H.induce L).Adj x (f v) from hv.symm).reachable⟩
  let : Nonempty L := ⟨f hk.to_subtype.some⟩
  refine ⟨⟨fun x y => ?_⟩, hH.isAcyclic.induce L⟩
  obtain ⟨u, hu⟩ := hAnchor x
  obtain ⟨v, hv⟩ := hAnchor y
  exact hu.trans (((hK u v).map f.toHom).trans hv.symm)

omit [DecidableEq V] [Fintype V] in
private theorem attached_unique_neighbor {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected) {S : Finset V}
    (hOut : ∀ x ∈ S, x ∉ K) (hAttach : ∀ x ∈ S, ∃ v : K, H.Adj v.val x)
    {x : V} (hx : x ∈ S) :
    ∃ v : K, H.Adj x v.val ∧ ∀ y ∈ K ∪ (↑S : Set V), H.Adj x y → y = v.val := by
  obtain ⟨v, hv⟩ := hAttach x hx
  refine ⟨v, hv.symm, fun y hy hxy => ?_⟩
  rcases hy with hy | hy
  · have he := attachment_pair_eq hH hk hK (v := ⟨y, hy⟩) hxy.symm hv
      (Reachable.rfl (G := Outside H K) (u := ⟨x, hOut x hx⟩))
    exact congrArg (fun e : K × {z : V // z ∉ K} => e.1.val) he
  · obtain ⟨w, hw⟩ := hAttach y hy
    have hadj : (Outside H K).Adj ⟨x, hOut x hx⟩ ⟨y, hOut y hy⟩ := hxy
    have he := attachment_pair_eq hH hk hK hv hw hadj.reachable
    exact (hxy.ne (congrArg (fun e : K × {z : V // z ∉ K} => e.2.val) he)).elim

omit [DecidableEq V] in
private theorem attached_degree {H : SimpleGraph V}
    {K : Set V} {S : Finset V} (hOut : ∀ x ∈ S, x ∉ K) (v : K) :
    coreDegree H (K ∪ (↑S : Set V)) ⟨v.val, Or.inl v.property⟩ =
      coreDegree H K v + (tokensAt H S v.val).card := by
  classical
  let U : Set V := {x | x ∈ K ∧ H.Adj v.val x}
  let W : Set V := (↑(tokensAt H S v.val) : Set V)
  change Nat.card ((H.induce (K ∪ (↑S : Set V))).neighborSet
    ⟨v.val, Or.inl v.property⟩) = Nat.card ((H.induce K).neighborSet v) + _
  have hd : Disjoint U W := Set.disjoint_left.mpr fun x hx hW =>
    hOut x (mem_tokensAt.mp hW).1 hx.1
  let e : ((H.induce (K ∪ (↑S : Set V))).neighborSet
      ⟨v.val, Or.inl v.property⟩) ≃ (U ∪ W : Set V) :=
    { toFun := fun x => ⟨x.val.val, x.val.property.elim
        (fun hx => Or.inl ⟨hx, x.property⟩)
        (fun hx => Or.inr (mem_tokensAt.mpr ⟨hx, x.property⟩))⟩
      invFun := fun x => ⟨⟨x.val, x.property.elim
        (fun hx => Or.inl hx.1) (fun hx => Or.inr (mem_tokensAt.mp hx).1)⟩,
        x.property.elim (fun hx => hx.2) (fun hx => (mem_tokensAt.mp hx).2)⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun x => Subtype.ext rfl }
  let eK : (H.induce K).neighborSet v ≃ U :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun x => Subtype.ext rfl }
  rw [Nat.card_congr (e.trans (Equiv.Set.union hd)), Nat.card_sum, ← Nat.card_congr eK]
  simp [W, Nat.card_eq_fintype_card]

omit [DecidableEq V] [Fintype V] in
private theorem steiner_adj_iff_hull {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} {v w : V} :
    (steiner H S).Adj v w ↔ v ∈ pathHull H S ∧ w ∈ pathHull H S ∧ H.Adj v w := by
  classical
  constructor
  · rintro ⟨a, ha, b, hb, p, hp, he⟩
    exact ⟨⟨a, ha, b, hb, p, hp, p.fst_mem_support_of_mem_edges he⟩,
      ⟨a, ha, b, hb, p, hp, p.snd_mem_support_of_mem_edges he⟩, p.adj_of_mem_edges he⟩
  · rintro ⟨hv, hw, hadj⟩
    have reach {x y : V} (hx : x ∈ S) (hy : y ∈ S) {p : H.Walk x y}
        (hp : p.IsPath) {z : V} (hz : z ∈ p.support) :
        (steiner H S).Reachable x z := by
      have hedge : ∀ e ∈ p.edges, e ∈ (steiner H S).edgeSet := by
        intro e he
        induction e using Sym2.ind
        exact ⟨x, hx, y, hy, p, hp, he⟩
      let q := p.transfer (steiner H S) hedge
      have hq : z ∈ q.support := by simpa [q, Walk.support_transfer] using hz
      exact (q.takeUntil z hq).reachable
    obtain ⟨a, ha, b, hb, p, hp, hvp⟩ := hv
    obtain ⟨c, hc, d, hd, q, hq, hwq⟩ := hw
    obtain ⟨r, hr⟩ := hH.connected.exists_isPath a c
    have hreach := (reach ha hb hp hvp).symm.trans
      ((reach ha hc hr r.end_mem_support).trans (reach hc hd hq hwq))
    obtain ⟨s, hs⟩ := hreach.exists_isPath
    have hsub : steiner H S ≤ H := fun _ _ ⟨_, _, _, _, t, _, he⟩ => t.adj_of_mem_edges he
    have he : s.mapLe hsub = hadj.toWalk := congrArg Subtype.val
      ((hH.isAcyclic.subsingleton_path _ _).elim ⟨_, hs.mapLe hsub⟩ ⟨_, Walk.IsPath.of_adj hadj⟩)
    have hedge : s(v, w) ∈ s.edges := by
      rw [← Walk.edges_mapLe_eq_edges (h := hsub), he]
      simp
    exact s.adj_of_mem_edges hedge

omit [DecidableEq V] [Fintype V] in
private theorem steiner_degree_eq_hull_degree {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} {L : Set V} (hL : pathHull H S = L) (v : L) :
    Nat.card ((steiner H S).neighborSet v.val) = coreDegree H L v := by
  have hv : v.val ∈ pathHull H S := hL.symm ▸ v.property
  apply Nat.card_congr
  exact
    { toFun := fun x => by
        obtain ⟨_, hx, hxv⟩ := (steiner_adj_iff_hull hH).mp x.property
        exact ⟨⟨x.val, hL ▸ hx⟩, hxv⟩
      invFun := fun x => ⟨x.val.val, (steiner_adj_iff_hull hH).mpr
        ⟨hv, hL.symm ▸ x.val.property, x.property⟩⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (Subtype.ext rfl) }

omit [DecidableEq V] [Fintype V] in
private theorem attached_token_degree {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected) {S : Finset V}
    (hOut : ∀ x ∈ S, x ∉ K) (hAttach : ∀ x ∈ S, ∃ v : K, H.Adj v.val x)
    {x : V} (hx : x ∈ S) :
    coreDegree H (K ∪ (↑S : Set V)) ⟨x, Or.inr hx⟩ = 1 := by
  obtain ⟨v, hv, huni⟩ := attached_unique_neighbor hH hk hK hOut hAttach hx
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨⟨v.val, Or.inl v.property⟩, hv⟩, fun w => ?_⟩
  exact Subtype.ext (Subtype.ext (huni _ w.val.property w.property))

private theorem attached_of_choices {H : SimpleGraph V} {K : Set V}
    {A : K → Finset V} (hA : OutsideNeighborChoices H K A) :
    (∀ x ∈ chosenNeighbors A, x ∉ K) ∧
    (∀ x ∈ chosenNeighbors A, ∃ v : K, H.Adj v.val x) := by
  constructor
  · intro x hx
    obtain ⟨v, hv⟩ := mem_chosenNeighbors.mp hx
    exact (hA v x hv).1
  · intro x hx
    obtain ⟨v, hv⟩ := mem_chosenNeighbors.mp hx
    exact ⟨v, (hA v x hv).2⟩

private theorem tokensAt_chosenNeighbors {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    {A : K → Finset V} (hA : OutsideNeighborChoices H K A) (v : K) :
    tokensAt H (chosenNeighbors A) v.val = A v := by
  ext x
  rw [mem_tokensAt, mem_chosenNeighbors]
  constructor
  · rintro ⟨⟨w, hw⟩, hv⟩
    obtain ⟨hxK, hwx⟩ := hA w x hw
    have he := attachment_pair_eq hH hk hK hv hwx
      (Reachable.rfl (G := Outside H K) (u := ⟨x, hxK⟩))
    have heq : w = v := (congrArg Prod.fst he).symm
    exact heq ▸ hw
  · intro hx
    exact ⟨⟨v, hx⟩, (hA v x hx).2⟩

omit [DecidableEq V] in
private theorem attached_hull_of_threshold {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected) {S : Finset V}
    (hOut : ∀ x ∈ S, x ∉ K) (hAttach : ∀ x ∈ S, ∃ v : K, H.Adj v.val x)
    (hMin : ∀ v : K, attachmentMinimum (coreDegree H K v) ≤ (tokensAt H S v.val).card) :
    (H.induce (K ∪ (↑S : Set V))).IsTree ∧ pathHull H S = K ∪ (↑S : Set V) ∧
    (∀ v : {x // x ∈ K ∪ (↑S : Set V)}, coreDegree H _ v = 1 ↔ v.val ∈ S) := by
  let L := K ∪ (↑S : Set V)
  have htree := attached_tree hH hk hK hAttach
  have hlarge (v : K) : 2 ≤ coreDegree H L ⟨v.val, Or.inl v.property⟩ := by
    rw [attached_degree hOut]
    have h := hMin v
    unfold attachmentMinimum at h
    split at h <;> omega
  have hleaf (v : L) (hd : coreDegree H L v ≤ 1) : v.val ∈ S := by
    rcases v.property with hv | hv
    · exact (not_le_of_gt (hlarge ⟨v.val, hv⟩) hd).elim
    · exact hv
  have hHull := pathHull_eq_of_degree_le_one hH (hk.mono Set.subset_union_left)
    htree.connected.preconnected Set.subset_union_right hleaf
  refine ⟨htree, hHull, fun v => ⟨fun hv => hleaf v (le_of_eq hv), fun hv => ?_⟩⟩
  exact attached_token_degree hH hk hK hOut hAttach hv

theorem realize_outsideNeighborChoices {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    {A : K → Finset V} (hA : OutsideNeighborChoices H K A)
    (hMin : ∀ v : K, attachmentMinimum (coreDegree H K v) ≤ (A v).card) :
    let S := chosenNeighbors A
    let L := K ∪ (↑S : Set V)
    (H.induce L).IsTree ∧
    (∀ v : L, coreDegree H L v = 1 ↔ v.val ∈ S) ∧
    pathHull H S = L ∧
    (∀ v w : V, (steiner H S).Adj v w ↔ v ∈ L ∧ w ∈ L ∧ H.Adj v w) ∧
    Visible H S ∧ pathHull H (branchVertices H S) = K ∧ 3 ≤ S.card := by
  dsimp only
  let S := chosenNeighbors A
  let L := K ∪ (↑S : Set V)
  obtain ⟨hOut, hAttach⟩ := attached_of_choices hA
  have hMin' (v : K) : attachmentMinimum (coreDegree H K v) ≤ (tokensAt H S v.val).card := by
    rw [tokensAt_chosenNeighbors hH hk hK hA]
    exact hMin v
  obtain ⟨htree, hHull, hleaf⟩ := attached_hull_of_threshold hH hk hK hOut hAttach hMin'
  change pathHull H S = L at hHull
  have hVis : Visible H S := by
    apply (visible_iff_occupied_card_le_one hH).mpr
    intro x hx
    have hxL : x ∈ L := Or.inr hx
    have hdeg := steiner_degree_eq_hull_degree hH hHull ⟨x, hxL⟩
    rw [steiner_degree_eq_occupied_card hH (hHull.symm ▸ hxL), (hleaf ⟨x, hxL⟩).mpr hx] at hdeg
    exact le_of_eq hdeg
  have hsub : (↑(branchVertices H S) : Set V) ⊆ K := by
    intro x hx
    have hdegree := (mem_branchVertices_iff_steiner_degree hH).mp hx
    have hxL : x ∈ L := by
      by_contra hnot
      classical
      let : IsEmpty ((steiner H S).neighborSet x) := ⟨fun y =>
        hnot (hHull ▸ ((steiner_adj_iff_hull hH).mp y.property).1)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty] at hdegree
      omega
    rcases hxL with hxK | hxS
    · exact hxK
    · rw [steiner_degree_eq_hull_degree hH hHull ⟨x, Or.inr hxS⟩,
        (hleaf ⟨x, Or.inr hxS⟩).mpr hxS] at hdegree
      omega
  have hbranch : pathHull H (branchVertices H S) = K := by
    apply pathHull_eq_of_degree_le_one hH hk hK hsub
    intro v hv
    apply (mem_branchVertices_iff_steiner_degree hH).mpr
    rw [steiner_degree_eq_hull_degree hH hHull ⟨v.val, Or.inl v.property⟩, attached_degree hOut]
    rw [tokensAt_chosenNeighbors hH hk hK hA]
    have h := hMin v
    rw [attachmentMinimum, ite_eq_left hv] at h
    omega
  have hnon : (branchVertices H S).Nonempty := by
    obtain ⟨_, hx⟩ := hk
    have hx' := hbranch.symm ▸ hx
    obtain ⟨u, hu, _⟩ := hx'
    exact ⟨u, hu⟩
  refine ⟨htree, hleaf, hHull, fun v w => ?_, hVis, hbranch,
    (branchVertices_nonempty_iff_three_le_card hH hVis).mp hnon⟩
  rw [steiner_adj_iff_hull hH, hHull]

private theorem branch_of_core_degree_le_one {H : SimpleGraph V} {S : Finset V} {K : Set V}
    (hK : pathHull H (branchVertices H S) = K) (v : K) (hv : coreDegree H K v ≤ 1) :
    v.val ∈ branchVertices H S := by
  by_contra hn
  have hm : v.val ∈ pathHull H (branchVertices H S) := hK.symm ▸ v.property
  obtain ⟨a, ha, b, hb, p, hp, hvp⟩ := hm
  have hs : ∀ z ∈ p.support, z ∈ K := fun z hz =>
    hK ▸ (show z ∈ pathHull H (branchVertices H S) from ⟨a, ha, b, hb, p, hp, hz⟩)
  obtain ⟨x, hx, y, hy, hvx, hvy, hxy⟩ := path_internal_neighbors hp hs hvp
    (fun h => hn (h.symm ▸ ha)) (fun h => hn (h.symm ▸ hb))
  classical
  rw [coreDegree, Nat.card_eq_fintype_card, Fintype.card_le_one_iff] at hv
  exact hxy (congrArg (fun w : (H.induce K).neighborSet v => w.val.val)
    (hv ⟨⟨x, hx⟩, hvx⟩ ⟨⟨y, hy⟩, hvy⟩))

private theorem attachmentMinimum_le_of_branchHull {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected) {S : Finset V}
    (hOut : ∀ x ∈ S, x ∉ K) (hAttach : ∀ x ∈ S, ∃ v : K, H.Adj v.val x)
    (hBranch : pathHull H (branchVertices H S) = K) :
    pathHull H S = K ∪ (↑S : Set V) ∧
    ∀ v : K, attachmentMinimum (coreDegree H K v) ≤ (tokensAt H S v.val).card := by
  have htree := attached_tree hH hk hK hAttach
  have hsub : (↑(branchVertices H S) : Set V) ⊆ pathHull H S := by
    intro b hb
    have hd := (mem_branchVertices_iff_steiner_degree hH).mp hb
    have hn : Nonempty ((steiner H S).neighborSet b) :=
      (Nat.card_pos_iff.mp (by omega : 0 < Nat.card ((steiner H S).neighborSet b))).1
    exact ((steiner_adj_iff_hull hH).mp hn.some.property).1
  have hcore : K ⊆ pathHull H S := by
    rw [← hBranch]
    exact pathHull_least hH hsub (pathHull_induce_preconnected hH S)
  have hHull : pathHull H S = K ∪ (↑S : Set V) :=
    Set.Subset.antisymm
      (pathHull_least hH Set.subset_union_right htree.connected.preconnected)
      (Set.union_subset hcore (subset_pathHull H S))
  refine ⟨hHull, fun v => ?_⟩
  unfold attachmentMinimum
  split
  next hv =>
    have hd := (mem_branchVertices_iff_steiner_degree hH).mp
      (branch_of_core_degree_le_one hBranch v hv)
    rw [steiner_degree_eq_hull_degree hH hHull ⟨v.val, Or.inl v.property⟩, attached_degree hOut] at hd
    omega
  next => exact Nat.zero_le _

omit [DecidableEq V] [Fintype V] in
private theorem attachmentVertex_eq_of_adj {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    {x : V} (hx : x ∉ K) (v : K) (hv : H.Adj v.val x) :
    attachmentVertex hH hk hK x = x := by
  let c := (Outside H K).connectedComponentMk ⟨x, hx⟩
  have hspec := outsideAttachment_spec hH hk hK c
  have he := attachment_pair_eq hH hk hK hspec.1 hv (ConnectedComponent.exact hspec.2)
  exact (attachmentVertex_of_mem_region hH hk hK ⟨hx, rfl⟩).trans
    (congrArg (fun e : K × {z : V // z ∉ K} => e.2.val) he)

omit [Fintype V] in
private theorem attachmentConfiguration_eq_self_of_attached {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected) {S : Finset V}
    (hOut : ∀ x ∈ S, x ∉ K) (hAttach : ∀ x ∈ S, ∃ v : K, H.Adj v.val x) :
    attachmentConfiguration hH hk hK S = S := by
  have hfix (x : V) (hx : x ∈ S) : attachmentVertex hH hk hK x = x := by
    obtain ⟨v, hv⟩ := hAttach x hx
    exact attachmentVertex_eq_of_adj hH hk hK (hOut x hx) v hv
  ext x
  change x ∈ S.image _ ↔ x ∈ S
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
    exact ((hfix y hy).symm.trans he) ▸ hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, hfix x hx⟩

omit [Fintype V] in
private theorem attachmentConfiguration_is_attached {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected) {S : Finset V}
    (hOut : ∀ x ∈ S, x ∉ K) :
    ∀ x ∈ attachmentConfiguration hH hk hK S, x ∉ K ∧ ∃ v : K, H.Adj v.val x := by
  intro x hx
  change x ∈ S.image _ at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  let c := (Outside H K).connectedComponentMk ⟨y, hOut y hy⟩
  have hyc : y ∈ OutsideRegion H K c := ⟨hOut y hy, rfl⟩
  rw [attachmentVertex_of_mem_region hH hk hK hyc]
  exact ⟨(outsideAttachment hH hk hK c).2.property,
    (outsideAttachment hH hk hK c).1, (outsideAttachment_spec hH hk hK c).1⟩

private theorem canonical_layer_representative_threshold {H : SimpleGraph V} (hH : H.IsTree)
    {k : ℕ} (hk : 3 ≤ k) (p : LayerVertex H k) :
    let K := pathHull H (branchVertices H p.val.val)
    ∃ (hNonempty : K.Nonempty) (q : LayerVertex H k),
      q.val.val = attachmentConfiguration hH hNonempty
        (pathHull_induce_preconnected hH (branchVertices H p.val.val)) p.val.val ∧
      (Layer H k).Reachable p q ∧
      pathHull H (branchVertices H q.val.val) = K ∧
      OutsideNeighborChoices H K (fun v => tokensAt H q.val.val v.val) ∧
      chosenNeighbors (fun v : K => tokensAt H q.val.val v.val) = q.val.val ∧
      ∀ v : K, attachmentMinimum (coreDegree H K v) ≤ (tokensAt H q.val.val v.val).card := by
  dsimp only
  let K := pathHull H (branchVertices H p.val.val)
  have hpre : (H.induce K).Preconnected := pathHull_induce_preconnected hH _
  obtain ⟨x, hx⟩ := (branchVertices_nonempty_iff_three_le_card hH p.val.property).mpr
    (p.property.symm ▸ hk)
  have hNonempty : K.Nonempty := ⟨x, subset_pathHull H _ hx⟩
  obtain ⟨q, hq, w, _⟩ := layer_walk_to_branchHull_attachment hH p hNonempty
  have hBranch : pathHull H (branchVertices H q.val.val) = K :=
    (layer_component_branch_signature hH (ConnectedComponent.sound w.reachable)).2.1.symm
  have hP : ∀ z ∈ p.val.val, z ∉ K := fun z hz hzk =>
    Set.disjoint_left.mp (branchHull_disjoint_tokens hH p.val.property) hzk hz
  have hAtt := attachmentConfiguration_is_attached hH hNonempty hpre hP
  have hQ (y : V) (hy : y ∈ q.val.val) : y ∉ K ∧ ∃ v : K, H.Adj v.val y :=
    hAtt y (hq ▸ hy)
  have hA : OutsideNeighborChoices H K (fun v => tokensAt H q.val.val v.val) := by
    intro v y hy
    obtain ⟨hy, hAdj⟩ := mem_tokensAt.mp hy
    exact ⟨(hQ y hy).1, hAdj⟩
  have hRecover : chosenNeighbors (fun v : K => tokensAt H q.val.val v.val) = q.val.val := by
    ext y
    rw [mem_chosenNeighbors]
    constructor
    · rintro ⟨v, hv⟩
      exact (mem_tokensAt.mp hv).1
    · intro hy
      obtain ⟨v, hv⟩ := (hQ y hy).2
      exact ⟨v, mem_tokensAt.mpr ⟨hy, hv⟩⟩
  have hMin := attachmentMinimum_le_of_branchHull hH hNonempty hpre
    (fun y hy => (hQ y hy).1) (fun y hy => (hQ y hy).2) hBranch
  exact ⟨hNonempty, q, hq, w.reachable, hBranch, hA, hRecover, hMin.2⟩

open scoped BigOperators in

theorem card_chosenNeighbors_eq_sum {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    {A : K → Finset V} (hA : OutsideNeighborChoices H K A) :
    (chosenNeighbors A).card = ∑ v ∈ @Finset.univ K (Fintype.ofFinite K), (A v).card := by
  classical
  unfold chosenNeighbors
  apply Finset.card_biUnion
  intro v _ w _ hvw
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have he := attachment_pair_eq hH hk hK (hA v x hx).2 (hA w x hy).2
    (Reachable.rfl (G := Outside H K) (u := ⟨x, (hA v x hx).1⟩))
  exact hvw (congrArg Prod.fst he)

/-- A connected induced core with qualifying local choices totaling `k` distinct neighbors. -/
structure CoreChoice (H : SimpleGraph V) (k : ℕ) where
  core : Set V
  nonempty : core.Nonempty
  preconnected : (H.induce core).Preconnected
  choices : core → Finset V
  outside : OutsideNeighborChoices H core choices
  minimum : ∀ v : core, attachmentMinimum (coreDegree H core v) ≤ (choices v).card
  card_eq : (chosenNeighbors choices).card = k

private noncomputable def choiceLayerVertex {H : SimpleGraph V} {k : ℕ} (hH : H.IsTree)
    (C : CoreChoice H k) : LayerVertex H k :=
  ⟨⟨chosenNeighbors C.choices, (realize_outsideNeighborChoices hH C.nonempty C.preconnected
    C.outside C.minimum).2.2.2.2.1⟩, C.card_eq⟩

private theorem choiceComponent_bijective {H : SimpleGraph V} {k : ℕ} (hH : H.IsTree) (hk : 3 ≤ k) :
    Function.Bijective (fun C : CoreChoice H k => (Layer H k).connectedComponentMk
      (choiceLayerVertex hH C)) := by
  constructor
  · intro C D hc
    have hC := (realize_outsideNeighborChoices hH C.nonempty C.preconnected C.outside C.minimum).2.2.2.2.2.1
    have hD := (realize_outsideNeighborChoices hH D.nonempty D.preconnected D.outside D.minimum).2.2.2.2.2.1
    have hsig := (layer_component_branch_signature hH hc).2
    change pathHull H (branchVertices H (chosenNeighbors C.choices)) = _ ∧ _ at hsig
    have hcore : C.core = D.core := hC.symm.trans (hsig.1.trans hD)
    rcases C with ⟨K, hK₀, hK₁, A, hA, hMinA, hcardA⟩
    rcases D with ⟨L, hL₀, hL₁, B, hB, hMinB, hcardB⟩
    dsimp only at hcore
    subst L
    have hOcc : ∀ c : (Outside H K).ConnectedComponent,
        outsideOccupancy H K (chosenNeighbors A) c = outsideOccupancy H K (chosenNeighbors B) c := by
      have he := hsig.2
      change ∀ c : (Outside H (pathHull H (branchVertices H (chosenNeighbors A)))).ConnectedComponent,
        outsideOccupancy H (pathHull H (branchVertices H (chosenNeighbors A))) (chosenNeighbors A) c =
        outsideOccupancy H (pathHull H (branchVertices H (chosenNeighbors A))) (chosenNeighbors B) c at he
      rwa [hC] at he
    obtain ⟨hOutA, hAttA⟩ := attached_of_choices hA
    obtain ⟨hOutB, hAttB⟩ := attached_of_choices hB
    have he := attachmentConfiguration_eq_of_occupancy hH hK₀ hK₁ hOutA hOutB hOcc
    rw [attachmentConfiguration_eq_self_of_attached hH hK₀ hK₁ hOutA hAttA,
      attachmentConfiguration_eq_self_of_attached hH hK₀ hK₁ hOutB hAttB] at he
    have hAB : A = B := by
      funext v
      rw [← tokensAt_chosenNeighbors hH hK₀ hK₁ hA v,
        ← tokensAt_chosenNeighbors hH hK₀ hK₁ hB v, he]
    subst B
    rfl
  · intro c
    obtain ⟨p, rfl⟩ := Quot.exists_rep c
    obtain ⟨hNonempty, q, _, hw, _, hA, hRecover, hMin⟩ :=
      canonical_layer_representative_threshold hH hk p
    let C : CoreChoice H k := {
      core := pathHull H (branchVertices H p.val.val)
      nonempty := hNonempty
      preconnected := pathHull_induce_preconnected hH _
      choices := fun v => tokensAt H q.val.val v.val
      outside := hA
      minimum := hMin
      card_eq := (congrArg Finset.card hRecover).trans q.property }
    refine ⟨C, ?_⟩
    have he : choiceLayerVertex hH C = q := Subtype.ext (Subtype.ext hRecover)
    change (Layer H k).connectedComponentMk (choiceLayerVertex hH C) = (Layer H k).connectedComponentMk p
    rw [he]
    exact (ConnectedComponent.sound hw).symm

/-- For `k ≥ 3`, local choices are equivalent to actual components of the slide layer. -/
noncomputable def coreChoiceEquivLayerComponents {H : SimpleGraph V} {k : ℕ}
    (hH : H.IsTree) (hk : 3 ≤ k) : CoreChoice H k ≃ (Layer H k).ConnectedComponent :=
  Equiv.ofBijective _ (choiceComponent_bijective hH hk)

end

end D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayer
