/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/BadCutReplacement
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rooted sector paths and strict replacements at bad cuts. -/

import D5.S3.Combinatorics.Graph.CutVertexChains.CoreGeometry

/-! # Rooted sector paths and strict replacements at bad cuts -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open Finset SimpleGraph
open UnicyclicMinimization
open scoped Sym2

universe u

namespace Implementation

private noncomputable def onePointMap {A B X A' B' X' : Type*}
    (p : OnePoint A B X) (q : OnePoint A' B' X') (e : A ≃ A') (f : B ≃ B')
    (x : X) : X' := by
  classical
  exact if hx : x ∈ Set.range p.left then q.left (e hx.choose)
    else q.right (f ((p.cover x).resolve_left hx).choose)

private theorem onePointMap_left {A B X A' B' X' : Type*}
    (p : OnePoint A B X) (q : OnePoint A' B' X') (e : A ≃ A') (f : B ≃ B')
    (a : A) : onePointMap p q e f (p.left a) = q.left (e a) := by
  unfold onePointMap
  rw [dite_eq_left (show p.left a ∈ Set.range p.left from ⟨a, rfl⟩)]
  congr 2
  exact p.left.injective (Exists.choose_spec (p := fun a' => p.left a' = p.left a) ⟨a, rfl⟩)

private theorem onePointMap_right {A B X A' B' X' : Type*}
    (p : OnePoint A B X) (q : OnePoint A' B' X') (e : A ≃ A') (f : B ≃ B')
    (he : e p.a = q.a) (hf : f p.b = q.b)
    (b : B) : onePointMap p q e f (p.right b) = q.right (f b) := by
  unfold onePointMap
  split
  next h =>
    obtain ⟨ha, hb⟩ := (p.identify h.choose b).mp h.choose_spec
    rw [ha, hb, he, hf, q.root_eq]
  next h =>
    exact congrArg (q.right ∘ f) (p.right.injective ((p.cover _).resolve_left h).choose_spec)

/-- Root-preserving isomorphisms of the pieces assemble across a one-point gluing. -/
private noncomputable def onePointIso {A B X A' B' X' : Type*}
    (p : OnePoint A B X) (q : OnePoint A' B' X')
    {H : SimpleGraph A} {K : SimpleGraph B} {H' : SimpleGraph A'} {K' : SimpleGraph B'}
    (e : H ≃g H') (f : K ≃g K') (he : e p.a = q.a) (hf : f p.b = q.b) :
    p.graph H K ≃g q.graph H' K' := by
  let g := onePointMap p q e.toEquiv f.toEquiv
  let h := onePointMap q p e.toEquiv.symm f.toEquiv.symm
  have ge (a : A) : g (p.left a) = q.left (e a) :=
    onePointMap_left p q e.toEquiv f.toEquiv a
  have gf (b : B) : g (p.right b) = q.right (f b) :=
    onePointMap_right p q e.toEquiv f.toEquiv he hf b
  have he' (a : A') : h (q.left a) = p.left (e.symm a) :=
    onePointMap_left q p e.toEquiv.symm f.toEquiv.symm a
  have hf' (b : B') : h (q.right b) = p.right (f.symm b) :=
    onePointMap_right q p e.toEquiv.symm f.toEquiv.symm
      (e.symm_apply_eq.mpr he.symm) (f.symm_apply_eq.mpr hf.symm) b
  have hleft : Function.LeftInverse h g := by
    intro x
    rcases p.cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · change h (g (p.left a)) = _
      rw [ge, he', RelIso.symm_apply_apply]
    · change h (g (p.right b)) = _
      rw [gf, hf', RelIso.symm_apply_apply]
  have hright : Function.RightInverse h g := by
    intro x
    rcases q.cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · change g (h (q.left a)) = _
      rw [he', ge, RelIso.apply_symm_apply]
    · change g (h (q.right b)) = _
      rw [hf', gf, RelIso.apply_symm_apply]
  refine ⟨⟨g, h, hleft, hright⟩, ?_⟩
  intro x y
  change (q.graph H' K').Adj (g x) (g y) ↔ (p.graph H K).Adj x y
  simp only [OnePoint.graph, SimpleGraph.sup_adj, SimpleGraph.map_adj]
  constructor
  · rintro (⟨a, b, hab, hx, hy⟩ | ⟨a, b, hab, hx, hy⟩)
    · exact Or.inl ⟨e.symm a, e.symm b, e.symm.map_rel_iff.mpr hab,
        (he' a).symm.trans ((congrArg h hx).trans (hleft x)),
        (he' b).symm.trans ((congrArg h hy).trans (hleft y))⟩
    · exact Or.inr ⟨f.symm a, f.symm b, f.symm.map_rel_iff.mpr hab,
        (hf' a).symm.trans ((congrArg h hx).trans (hleft x)),
        (hf' b).symm.trans ((congrArg h hy).trans (hleft y))⟩
  · rintro (⟨a, b, hab, hx, hy⟩ | ⟨a, b, hab, hx, hy⟩)
    · exact Or.inl ⟨e a, e b, e.map_rel_iff.mpr hab,
        (ge a).symm.trans (congrArg g hx), (ge b).symm.trans (congrArg g hy)⟩
    · exact Or.inr ⟨f a, f b, f.map_rel_iff.mpr hab,
        (gf a).symm.trans (congrArg g hx), (gf b).symm.trans (congrArg g hy)⟩

private theorem onePointIso_left {A B X A' B' X' : Type*}
    (p : OnePoint A B X) (q : OnePoint A' B' X')
    {H : SimpleGraph A} {K : SimpleGraph B} {H' : SimpleGraph A'} {K' : SimpleGraph B'}
    (e : H ≃g H') (f : K ≃g K') (he : e p.a = q.a) (hf : f p.b = q.b) (a : A) :
    onePointIso p q e f he hf (p.left a) = q.left (e a) :=
  onePointMap_left p q e.toEquiv f.toEquiv a

theorem isCut_congr_iso {A B : Type*} {H : SimpleGraph A} {K : SimpleGraph B}
    (e : H ≃g K) (a : A) : Score.IsCut H a ↔ Score.IsCut K (e a) := by
  have h : Set.BijOn e ({a} : Set A) {e a} :=
    ⟨by simp [Set.MapsTo], e.injective.injOn, by simp [Set.SurjOn]⟩
  exact not_congr (e.induce (h.compl e.bijective)).connected_iff

private theorem extendPath_wedge {B : Type*} (K : SimpleGraph B) (r : B) (l : ℕ) :
    ∃ p : OnePoint (Fin (l + 1)) B (Score.Layer B l),
      p.a = Fin.last l ∧ p.b = r ∧ p.left 0 = Score.tip r l ∧
      p.graph (pathGraph (l + 1)) K = Score.extendPath K r l := by
  induction l with
  | zero =>
    let p : OnePoint (Fin 1) B B :=
      { left := ⟨fun _ => r, fun _ _ _ => Subsingleton.elim _ _⟩
        right := Function.Embedding.refl _
        a := 0
        b := r
        identify := fun i b => by
          have hi : i = 0 := Subsingleton.elim _ _
          change r = b ↔ i = 0 ∧ b = r
          simp [hi, eq_comm]
        cover := fun b => Or.inr ⟨b, rfl⟩ }
    refine ⟨p, rfl, rfl, rfl, ?_⟩
    ext x y
    rw [OnePoint.graph, sup_adj, map_adj, map_adj]
    exact ⟨fun h => h.elim (fun ⟨i, j, h, _, _⟩ =>
      (h.ne (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))).elim)
      (fun ⟨_, _, h, hx, hy⟩ => hx ▸ hy ▸ h), fun h => Or.inr ⟨x, y, h, rfl, rfl⟩⟩
  | succ l ih =>
    obtain ⟨p, hpa, hpb, htip, hp⟩ := ih
    let f : Fin (l + 2) → Option (Score.Layer B l) :=
      Fin.cases none (fun i => some (p.left i))
    have fzero : f 0 = none := Fin.cases_zero ..
    have fsucc (i : Fin (l + 1)) : f i.succ = some (p.left i) := Fin.cases_succ ..
    have hlast : (Fin.last l).succ = Fin.last (l + 1) := Fin.ext rfl
    let q : OnePoint (Fin (l + 2)) B (Option (Score.Layer B l)) :=
      { left := ⟨f, by
          intro i j
          refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
          · intro _
            rfl
          · simp [fzero, fsucc]
          · simp [fzero, fsucc]
          · simp [fsucc, p.left.injective.eq_iff]⟩
        right := ⟨fun b => some (p.right b), fun _ _ h => p.right.injective (Option.some.inj h)⟩
        a := Fin.last (l + 1)
        b := r
        identify := fun i b => by
          refine Fin.cases ?_ (fun j => ?_) i
          · change none = some (p.right b) ↔ (0 : Fin (l + 2)) = Fin.last (l + 1) ∧ b = r
            simp
          · change f j.succ = some (p.right b) ↔ j.succ = Fin.last (l + 1) ∧ b = r
            rw [fsucc, Option.some.injEq, p.identify, hpa, hpb, ← hlast, Fin.succ_inj]
        cover := fun x => by
          cases x with
          | none => exact Or.inl ⟨0, fzero⟩
          | some x =>
            rcases p.cover x with ⟨a, ha⟩ | ⟨b, hb⟩
            · exact Or.inl ⟨a.succ, (fsucc a).trans (congrArg some ha)⟩
            · exact Or.inr ⟨b, congrArg some hb⟩ }
    have hnext (i j : Fin (l + 1)) :
        (pathGraph (l + 2)).Adj i.succ j.succ ↔ (pathGraph (l + 1)).Adj i j := by
      simp only [pathGraph_adj, Fin.val_succ]
      omega
    have hfirst (i : Fin (l + 1)) : (pathGraph (l + 2)).Adj 0 i.succ ↔ i = 0 := by
      simp only [pathGraph_adj, Fin.val_succ, Fin.val_zero, Fin.ext_iff]
      omega
    refine ⟨q, rfl, rfl, rfl, ?_⟩
    ext x y
    change (q.graph (pathGraph (l + 2)) K).Adj x y ↔
      (Score.addLeaf (Score.extendPath K r l) (Score.tip r l)).Adj x y
    rw [← hp, ← htip]
    constructor
    · rintro (h | h)
      · obtain ⟨i, j, hij, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
        change (Score.addLeaf _ (p.left 0)).Adj (f i) (f j)
        revert hij
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · exact fun h => (h.ne rfl).elim
        · intro h
          rw [fzero, fsucc, (hfirst _).mp h]
          rfl
        · intro h
          rw [fzero, fsucc, (hfirst _).mp h.symm]
          rfl
        · simp only [fsucc]
          exact fun h => Or.inl (map_adj_apply.mpr ((hnext _ _).mp h))
      · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
        exact Or.inr (map_adj_apply.mpr hab)
    · cases x with
      | none =>
        cases y with
        | none => exact False.elim
        | some y =>
          intro h
          change y = p.left 0 at h
          subst y
          exact Or.inl ((map_adj _ _ _ _).mpr
            ⟨0, (0 : Fin (l + 1)).succ, (hfirst _).mpr rfl, fzero, fsucc 0⟩)
      | some x =>
        cases y with
        | none =>
          intro h
          change x = p.left 0 at h
          subst x
          exact Or.inl ((map_adj _ _ _ _).mpr
            ⟨(0 : Fin (l + 1)).succ, 0, ((hfirst _).mpr rfl).symm, fsucc 0, fzero⟩)
        | some y =>
          rintro (h | h)
          · obtain ⟨i, j, hij, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
            exact Or.inl ((map_adj _ _ _ _).mpr
              ⟨i.succ, j.succ, (hnext _ _).mpr hij, fsucc _, fsucc _⟩)
          · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
            exact Or.inr (map_adj_apply.mpr hab)

/-- An outward core sector consists of the actual cut path
and the normalized flower of its terminal cut. The entry cut stays at the tip. -/
theorem outward_sector_gadgetPath_aux {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {x : V} (hx : InTwoBags D.bag x)
    {i : D.Index} (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    {b c : D.coreNodes}
    (hends : (b.val = .inl x ∧ c.val = .inr i) ∨ (b.val = .inr i ∧ c.val = .inl x))
    (hsector : CoreSectorPath D b c)
    (hFlowers : ∀ v : actualCuts D,
      ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) :
    ∃ (t : V) (ht : InTwoBags D.bag t) (l : ℕ),
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D t ht) = 1 ∧
      (c.val = .inr i → 1 ≤ l) ∧ 1 ≤ flowerMass D t ∧
      Nat.card (D.sectorVertices x i c.val) = flowerMass D t + l + 1 ∧
      Nat.card (CutAway (G.induce (D.sectorVertices x i c.val)) ⟨x, Set.mem_insert _ _⟩) = l ∧
      ∃ e : G.induce (D.sectorVertices x i c.val) ≃g gadgetPath (flowerMass D t) l,
        e ⟨x, Set.mem_insert _ _⟩ = gadgetPathRoot (flowerMass D t) l := by
  classical
  let : Finite D.Index := D.finiteIndex
  have hbc : (coreGraph D).Adj b c := by
    change (incidenceGraph D.bag).Adj b.val c.val
    rcases hends with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> rw [hb, hc] <;> exact hxi
  obtain ⟨n, ⟨a⟩⟩ := hsector.path
  obtain ⟨e, he⟩ := BlockIncidence.exists_path_iso_at_zero a hsector.entry_degree
  have bridges (j : D.Index) (hj : D.IsInnerBlock j)
      (h : (⟨.inr j, hj⟩ : D.coreNodes) ∈ D.outwardCore b c) :
      ∃ v w, InTwoBags D.bag v ∧ InTwoBags D.bag w ∧ D.bag j = {v, w} ∧ G.Adj v w := by
    obtain ⟨v, w, _, hv, hw, hbag, hed, _⟩ := hsector.bridges j hj h
    exact ⟨v, w, hv, hw, hbag, hed⟩
  have noLeaf ⦃v : V⦄ (hv : InTwoBags D.bag v)
      (hm : coreCut D v hv ∈ D.outwardCore b c) ⦃a a' : D.coreNodes⦄ (hne : a ≠ a')
      (ha : (coreGraph D).Adj (coreCut D v hv) a)
      (ha' : (coreGraph D).Adj (coreCut D v hv) a') (j : D.Index) : ¬ D.IsLeafAt v j := by
    intro hj
    apply hsector.good _ hm
    refine Or.inr ⟨?_, j, hj⟩
    rw [← (Set.ncard_pair_eq_two_iff.mpr hne)]
    exact Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨ha, Set.singleton_subset_iff.mpr ha'⟩)
  obtain ⟨t, l, f, p, hentry, hlast, hpt, htcore, ⟨j, hj⟩, hleft, hright, hgraph⟩ :=
    D.outwardCore_project hG hx hi hxi hends e
      (congrArg Subtype.val he) bridges noLeaf
  let z := (e (Fin.last n)).val
  have ht : InTwoBags D.bag t := by
    have hz := z.property
    change z.val = .inl t at htcore
    rwa [htcore] at hz
  have htz : coreCut D t ht = z := Subtype.ext htcore.symm
  have hdeg : OneJoinedPathTrees.degree (coreGraph D) (coreCut D t ht) = 1 := by
    have hgood : ¬ badCoreNode D (coreCut D t ht) :=
      hsector.good _ (htz.symm ▸ (e (Fin.last n)).property)
    have hlt : ¬ 2 ≤ OneJoinedPathTrees.degree (coreGraph D) (coreCut D t ht) :=
      fun h => hgood (Or.inr ⟨h, j, hj⟩)
    let : Nontrivial D.coreNodes := ⟨⟨b, c, hbc.ne⟩⟩
    obtain ⟨w, hw⟩ := (D.core_isTree hx).connected.preconnected.exists_adj_of_nontrivial
      (coreCut D t ht)
    have hpos : 0 < OneJoinedPathTrees.degree (coreGraph D) (coreCut D t ht) :=
      (Set.ncard_pos (s := (coreGraph D).neighborSet (coreCut D t ht))).mpr ⟨w, hw⟩
    omega
  have hl (hc : c.val = .inr i) : 1 ≤ l := by
    have hb : b.val = .inl x :=
      (hends.resolve_right fun h => Sum.inr_ne_inl (hc.symm.trans h.2)).1
    have htx : t ≠ x := by
      intro h
      have hbz : b = z := Subtype.ext (hb.trans (htcore.trans (congrArg Sum.inl h)).symm)
      have hreach : ((coreGraph D).deleteEdges {s(b, c)}).Reachable c b := by
        have hz : ((coreGraph D).deleteEdges {s(b, c)}).Reachable c z := (e (Fin.last n)).property
        rwa [← hbz] at hz
      exact (SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
        (D.core_isTree hx).isAcyclic hbc)) hreach.symm
    by_contra h
    have heq : (0 : Fin (l + 1)) = Fin.last l := Fin.ext (by simp; omega)
    have hpa := congrArg Subtype.val p.root_eq
    rw [hleft, hpt, ← hlast, ← heq, hentry] at hpa
    exact htx hpa.symm
  obtain ⟨g, hg⟩ := hFlowers ⟨t, ht⟩
  let m := flowerMass D t
  obtain ⟨q, hqa, hqb, hzero, hq⟩ := extendPath_wedge (gadget m) (gadgetRoot m) l
  have hpb : g p.b = q.b := by
    rw [hqb, ← hg]
    apply congrArg g
    apply Subtype.ext
    exact (hright p.b).symm.trans hpt
  have hpa : f.symm p.a = q.a := by rw [hqa, ← hlast, f.symm_apply_apply]
  let iso := onePointIso p q f.symm g hpa hpb
  have hm := flowerMass_pos_of_leaf D hj
  let iso' : G.induce (D.sectorVertices x i c.val) ≃g gadgetPath m l :=
    { toEquiv := iso.toEquiv
      map_rel_iff' := by
        intro v w
        change (gadgetPath m l).Adj (iso v) (iso w) ↔
          (G.induce (D.sectorVertices x i c.val)).Adj v w
        rw [← show q.graph (pathGraph (l + 1)) (gadget m) = gadgetPath m l from hq, hgraph]
        exact iso.map_rel_iff }
  have hroot : (⟨x, Set.mem_insert _ _⟩ : D.sectorVertices x i c.val) = p.left (f 0) :=
    Subtype.ext ((hleft _).trans hentry).symm
  let entry : D.sectorVertices x i c.val := ⟨x, Set.mem_insert _ _⟩
  have htip : iso' entry = gadgetPathRoot m l :=
    (congrArg iso hroot).trans ((onePointIso_left p q f.symm g hpa hpb _).trans
      ((congrArg q.left (f.symm_apply_apply _)).trans hzero))
  have hc : Nat.card (CutAway (G.induce (D.sectorVertices x i c.val)) entry) =
      Nat.card (CutAway (gadgetPath m l) (gadgetPathRoot m l)) := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv iso'.toEquiv fun a => ?_
    change (Score.IsCut (G.induce (D.sectorVertices x i c.val)) a ∧ a ≠ entry) ↔
      (Score.IsCut (gadgetPath m l) (iso' a) ∧ iso' a ≠ gadgetPathRoot m l)
    rw [← htip, iso'.injective.ne_iff]
    exact and_congr_left' (isCut_congr_iso iso' a)
  exact ⟨t, ht, l, hdeg, hl, hm, (Nat.card_congr iso'.toEquiv).trans (gadgetPath_card m l),
    hc.trans (gadgetPath_cutAway hm l), iso', htip⟩

/-- An outward sector at a deepest bad cut consists of the actual cut path
and the normalized flower of its terminal cut. The entry cut stays at the tip. -/
private theorem outward_sector_gadgetPath {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {x : V} (hx : InTwoBags D.bag x)
    {i : D.Index} (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    (hsector : CoreSectorPath D (coreCut D x hx) ⟨.inr i, hi⟩)
    (hFlowers : ∀ v : actualCuts D,
      ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) :
    ∃ (t : V) (ht : InTwoBags D.bag t) (l : ℕ),
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D t ht) = 1 ∧
      1 ≤ l ∧ 1 ≤ flowerMass D t ∧
      Nat.card (D.blockSide x i) = flowerMass D t + l + 1 ∧
      Nat.card (CutAway (G.induce (D.blockSide x i)) ⟨x, Set.mem_insert _ _⟩) = l ∧
      ∃ e : G.induce (D.blockSide x i) ≃g gadgetPath (flowerMass D t) l,
        e ⟨x, Set.mem_insert _ _⟩ = gadgetPathRoot (flowerMass D t) l := by
  obtain ⟨t, ht, l, hdeg, hl, hm, hcard, hcut, e, he⟩ :=
    outward_sector_gadgetPath_aux D hG hx hi hxi (Or.inl ⟨rfl, rfl⟩) hsector hFlowers
  exact ⟨t, ht, l, hdeg, hl rfl, hm, hcard, hcut, e, he⟩

theorem rootedCount_congr_iso {A B : Type*} {H : SimpleGraph A} {K : SimpleGraph B}
    (e : H ≃g K) (a : A) : rootedCount H a = rootedCount K (e a) := by
  unfold rootedCount connectedSetsCard
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e.toEquiv.setCongr fun S => ?_
  have h : Set.BijOn e S (e.toEquiv.setCongr S) := e.toEquiv.bijOn_image
  exact and_congr (e.induce h).connected_iff (by
    change a ∈ S ↔ e a ∈ e '' S
    exact ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨b, hb, he⟩ => e.injective he ▸ hb⟩)

private theorem connected_left_of_glued {A B X : Type*} (p : OnePoint A B X)
    {H : SimpleGraph A} {K : SimpleGraph B} (h : (p.graph H K).Connected) : H.Connected := by
  have hs := p.connected_left H K ((p.graph H K).induceUnivIso.connected_iff.mpr h)
    ⟨p.a, Set.mem_univ _⟩
  rw [Set.preimage_univ] at hs
  exact H.induceUnivIso.connected_iff.mp hs

/-- Restrict an induced gluing to a vertex set containing its whole right piece. -/
theorem restrict_induced_gluing {V : Type*} {G : SimpleGraph V} {A B S : Set V}
    (p : OnePoint A B V) (hl : ∀ a, p.left a = a.val) (hr : ∀ b, p.right b = b.val)
    (hG : G = p.graph (G.induce A) (G.induce B)) (hBS : B ⊆ S) :
    ∃ q : OnePoint (↑(A ∩ S : Set V)) B S,
      q.a.val = p.a.val ∧ q.b = p.b ∧ (∀ a, (q.left a).val = a.val) ∧
      G.induce S = q.graph (G.induce (A ∩ S)) (G.induce B) := by
  have haS : p.a.val ∈ S := by
    rw [← hl p.a, p.root_eq, hr]
    exact hBS p.b.property
  have hAS : A ∩ S ⊆ S := fun _ hv => hv.2
  let q : OnePoint (↑(A ∩ S : Set V)) B S :=
    { left := ⟨Set.inclusion hAS, Set.inclusion_injective _⟩
      right := ⟨Set.inclusion hBS, Set.inclusion_injective _⟩
      a := ⟨p.a.val, p.a.property, haS⟩
      b := p.b
      identify a b := by
        change Set.inclusion hAS a = Set.inclusion hBS b ↔
          a = (⟨p.a.val, p.a.property, haS⟩ : ↑(A ∩ S : Set V)) ∧ b = p.b
        have hi := p.identify (⟨a.val, a.property.1⟩ : A) b
        rw [hl, hr] at hi
        exact Subtype.ext_iff.trans (hi.trans (and_congr_left' (by simp only [Subtype.ext_iff])))
      cover v := by
        rcases p.cover v.val with ⟨a, ha⟩ | ⟨b, hb⟩
        · rw [hl] at ha
          exact Or.inl ⟨⟨v.val, ha ▸ a.property, v.property⟩, rfl⟩
        · rw [hr] at hb
          exact Or.inr ⟨b, Subtype.ext hb⟩ }
  refine ⟨q, rfl, rfl, fun _ => rfl, ?_⟩
  ext v w
  change G.Adj v.val w.val ↔ (q.graph (G.induce (A ∩ S)) (G.induce B)).Adj v w
  simp only [OnePoint.graph, sup_adj, map_adj]
  constructor
  · intro h
    have h' : (p.graph (G.induce A) (G.induce B)).Adj v.val w.val := hG ▸ h
    simp only [OnePoint.graph, sup_adj, map_adj] at h'
    rcases h' with ⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩
    · rw [hl] at ha hb
      have hab' : G.Adj a.val b.val := hab
      exact Or.inl ⟨⟨v.val, ha ▸ a.property, v.property⟩,
        ⟨w.val, hb ▸ b.property, w.property⟩, by
          change G.Adj v.val w.val
          rwa [← ha, ← hb], rfl, rfl⟩
    · rw [hr] at ha hb
      exact Or.inr ⟨a, b, hab, Subtype.ext ha, Subtype.ext hb⟩
  · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩) <;> exact hab

private theorem strict_replace_of_rooted_arms {V W A B Y : Type u}
    [Finite V] [Finite W] [Finite A] [Finite B] [Finite Y] [Nontrivial W]
    {G : SimpleGraph V} (outside : SimpleGraph W) (hOutside : outside.Connected)
    {first : SimpleGraph A} {second : SimpleGraph B} {l k p q : ℕ}
    (inner : OnePoint W A Y) (outer : OnePoint Y B V)
    (hroot : outer.a = inner.left inner.a)
    (hG : G = outer.graph (inner.graph outside first) second)
    (e : first ≃g gadgetPath p l) (f : second ≃g gadgetPath q k)
    (he : e inner.b = gadgetPathRoot p l) (hf : f outer.b = gadgetPathRoot q k)
    (hl : 1 ≤ l) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hR : 3 ≤ (rootedCount outside inner.a : ℚ))
    (hRp : triangular (p : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1)
    (hRq : k ≠ 0 → triangular (q : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1) :
    ∃ (X : Type u) (_ : Finite X) (H : SimpleGraph X),
      H.Connected ∧ Nat.card X = Nat.card V ∧ cutCount H = cutCount G ∧
      connectedSetCount H < connectedSetCount G := by
  let i := joinAt inner.a (gadgetPathRoot p l)
  let o := joinAt (i.left i.a) (gadgetPathRoot q k)
  let n := joinAt inner.a (gadgetPathRoot (p + q) (l + k))
  let e' := onePointIso inner i (Iso.refl (G := outside)) e rfl he
  have he' : e' outer.a = o.a := by
    rw [hroot]
    exact onePointIso_left inner i (Iso.refl (G := outside)) e rfl he inner.a
  let f' := onePointIso outer o e' f he' hf
  let H := n.graph outside (gadgetPath (p + q) (l + k))
  have hc : H.Connected :=
    n.connected _ _ hOutside (Score.extendPath_connected (gadget_connected _) _ _)
  obtain ⟨hn, hk, hs⟩ := replace_gadget_paths_at_cut outside hOutside i o n
    rfl rfl rfl rfl rfl hl hp hq hR hRp hRq
  refine ⟨_, inferInstance, H, hc, hn.trans (Nat.card_congr f'.toEquiv).symm, ?_, ?_⟩
  · rw [hG]
    have hcount : cutCount (outer.graph (inner.graph outside first) second) =
        cutCount (o.graph (i.graph outside (gadgetPath p l)) (gadgetPath q k)) :=
      Nat.card_congr (Equiv.subtypeEquiv f'.toEquiv (isCut_congr_iso f'))
    exact hk.trans hcount.symm
  · rw [hG]
    exact hs.trans_eq (connectedSetCount_iso f').symm

private theorem flower_subset_vertexSide {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {x r : V} (hx : InTwoBags D.bag x)
    {i : D.Index} (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    (hr : r ∈ D.vertexSide x i) : D.flower r ⊆ D.vertexSide x i := by
  let p := D.edgeSeparation hG hxi ((D.cut_iff x).mpr hx)
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | ⟨j, hj, hvj⟩
  · exact hr
  have he : (D.deleteIncidenceEdge x i).Adj (.inl r) (.inr j) := by
    apply deleteEdges_adj.mpr
    refine ⟨hj.1, fun h => ?_⟩
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with h | h
    · exact hj.2 (Sum.inr.inj h.2 ▸ hi)
    · cases h.1
  exact p.vertex_bag_subset (hr.trans he.reachable) hvj

theorem terminal_flower_retained {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {x r : V}
    (hx : InTwoBags D.bag x) (hr : InTwoBags D.bag r)
    {i : D.Index} (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    (hout : (coreGraph D).dist (coreCut D r hr) (coreCut D x hx) <
      (coreGraph D).dist (coreCut D r hr) ⟨.inr i, hi⟩) :
    D.flower r ⊆ D.vertexSide x i := by
  let b := coreCut D x hx
  let c : D.coreNodes := ⟨.inr i, hi⟩
  let root := coreCut D r hr
  have hT := D.core_isTree hx
  have hbc : (coreGraph D).Adj b c := hxi
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hbc
  have hn : ¬ ((coreGraph D).deleteEdges {s(b, c)}).Reachable c root := by
    intro h
    have hh := dist_lt_of_mem_bridge_sector hT hbc hout h
    rw [dist_self] at hh
    omega
  have hc : ((coreGraph D).deleteEdges {s(b, c)}).Reachable b root := by
    by_contra h
    exact hn ((Set.ext_iff.mp (BridgeSplit.ofBridge_compl_eq hT.connected hbc hb) root).mp h)
  exact flower_subset_vertexSide D hG hx hi hxi
    ((D.core_delete_reachable_iff hx hi hxi b root).mp hc)

/-- Connected sets through the actual outside root can follow a path to the
retained terminal flower. The singleton at the outside root supplies an extra set. -/
theorem retained_rooted_ge_terminal {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {S : Set V} (hS : (G.induce S).Connected)
    (x : S) (hxc : InTwoBags D.bag x.val) {r : V} (hr : InTwoBags D.bag r) (hxr : x.val ≠ r)
    (hInner : ∃ i, r ∈ D.bag i ∧ D.IsInnerBlock i) (hLeaf : ∃ i, D.IsLeafAt r i)
    (hsub : D.flower r ⊆ S)
    (e : G.induce (D.flower r) ≃g gadget (flowerMass D r))
    (he : e ⟨r, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D r)) :
    2 + triangular (flowerMass D r : ℚ) ≤ (rootedCount (G.induce S) x : ℚ) := by
  let p := D.flowerSeparation hG hr hInner hLeaf
  obtain ⟨q, hqa, hqb, hleft, hgraph⟩ :=
    restrict_induced_gluing p.onePoint (fun _ => rfl) (fun _ => rfl) p.graph_eq hsub
  have hxF : x.val ∉ D.flower r := fun h => flower_mem_not_cut D hr h hxr hxc
  let a : ↑(D.flowerOutside r ∩ S : Set V) :=
    ⟨x.val, Set.mem_insert_of_mem _ hxF, x.property⟩
  have ha : a ≠ q.a := fun h => hxr ((congrArg Subtype.val h).trans
    (hqa.trans (show p.onePoint.a.val = r from rfl)))
  have hx : q.left a = x := Subtype.ext (hleft a)
  have hconn := connected_left_of_glued q (hgraph ▸ hS)
  have hbound := outside_rooted_lower_bound q (G.induce (D.flower r)) hconn ha
  rw [hx, ← hgraph, hqb, rootedCount_congr_iso e, show e p.onePoint.b = _ from he] at hbound
  have hcast :
      (rootedCount (gadget (flowerMass D r)) (gadgetRoot (flowerMass D r)) : ℚ) + 1 ≤
        (rootedCount (G.induce S) x : ℚ) := by exact_mod_cast hbound
  rw [(gadget_hasArmCounts (flowerMass D r)).rooted] at hcast
  simp only [armRooted, Nat.cast_zero, zero_add] at hcast
  linarith only [hcast]

theorem outward_neighbor_of_ne_first {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {r b c : W} {p : T.Walk b r} (hp : p.IsPath)
    (hbc : T.Adj b c) (hne : c ≠ p.snd) : T.dist r b < T.dist r c := by
  rcases hT.dist_eq_dist_add_one_of_adj r hbc with h | h
  · have hnear : T.dist r c < T.dist r b := by omega
    have hn : ¬ (T.deleteEdges {s(c, b)}).Reachable b r := by
      intro hbr
      have hh := dist_lt_of_mem_bridge_sector hT hbc.symm hnear hbr
      rw [dist_self] at hh
      omega
    have he := p.mem_edges_of_not_reachable_deleteEdges hn
    rw [Sym2.eq_swap] at he
    exact (hne (hp.eq_snd_of_mem_edges he)).elim
  · omega

private theorem replace_at_cut_of_retained_flower
    {V B Y : Type u} [Finite V] [Finite B] [Finite Y] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {S : Set V}
    {x r : V} (hx : InTwoBags D.bag x) (hr : InTwoBags D.bag r) (hxr : x ≠ r)
    (hInner : ∃ i, r ∈ D.bag i ∧ D.IsInnerBlock i) (hLeaf : ∃ i, D.IsLeafAt r i)
    (hsub : D.flower r ⊆ S) (hm : 1 ≤ flowerMass D r)
    (g : G.induce (D.flower r) ≃g gadget (flowerMass D r))
    (hg : g ⟨r, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D r))
    {i : D.Index} {second : SimpleGraph B} {l k p q : ℕ}
    (inner : OnePoint S (D.blockSide x i) Y) (outer : OnePoint Y B V)
    (hroot : outer.a = inner.left inner.a) (hentry : inner.a.val = x)
    (hgraph : G = outer.graph (inner.graph (G.induce S) (G.induce (D.blockSide x i))) second)
    (e : G.induce (D.blockSide x i) ≃g gadgetPath p l) (f : second ≃g gadgetPath q k)
    (he : e inner.b = gadgetPathRoot p l) (hf : f outer.b = gadgetPathRoot q k)
    (hl : 1 ≤ l) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpm : p ≤ flowerMass D r) (hqm : k ≠ 0 → q ≤ flowerMass D r) :
    ∃ (X : Type u) (_ : Finite X) (H : SimpleGraph X),
      H.Connected ∧ Nat.card X = Nat.card V ∧ cutCount H = cutCount G ∧
      connectedSetCount H < connectedSetCount G := by
  have hS := connected_left_of_glued inner (connected_left_of_glued outer (hgraph ▸ hG))
  have hrS : r ∈ S := hsub (Set.mem_insert _ _)
  have : Nontrivial S := ⟨⟨inner.a, ⟨r, hrS⟩, fun h => hxr (hentry.symm.trans
    (congrArg Subtype.val h))⟩⟩
  have hcut : InTwoBags D.bag inner.a.val := by simpa only [hentry] using hx
  have hne : inner.a.val ≠ r := by simpa only [hentry] using hxr
  have hbound := retained_rooted_ge_terminal D hG hS inner.a hcut hr hne hInner hLeaf hsub g hg
  have hR : 3 ≤ (rootedCount (G.induce S) inner.a : ℚ) := by
    have hm' : (1 : ℚ) ≤ (flowerMass D r : ℚ) := by exact_mod_cast hm
    linarith only [hbound, hm', mass_le_triangular (flowerMass D r)]
  have hmono (m : ℕ) (hle : m ≤ flowerMass D r) :
      triangular (m : ℚ) ≤ (rootedCount (G.induce S) inner.a : ℚ) - 1 := by
    have hle' : (m : ℚ) ≤ (flowerMass D r : ℚ) := by exact_mod_cast hle
    have ht : triangular (m : ℚ) ≤ triangular (flowerMass D r : ℚ) := by
      unfold triangular
      gcongr
    linarith only [hbound, ht]
  exact strict_replace_of_rooted_arms (G.induce S) hS inner outer hroot hgraph
    e f he hf hl hp hq hR (hmono p hpm) (fun h => hmono q (hqm h))

/-- A deepest bad cut admits a strict replacement in its original order and
cut-count class. The retained coefficient comes from the largest terminal flower. -/
private theorem deepest_bad_cut_strict_replacement {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 2 ≤ cutCount G)
    {r x : V} (hr : InTwoBags D.bag r) (hx : InTwoBags D.bag x)
    (hrdeg : OneJoinedPathTrees.degree (coreGraph D) (coreCut D r hr) = 1)
    (hm : 1 ≤ flowerMass D r)
    (hLargest : ∀ v (hv : InTwoBags D.bag v),
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D v hv) = 1 →
      flowerMass D v ≤ flowerMass D r)
    (hFlowers : ∀ v : actualCuts D,
      ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val))
    (hbad : badCoreNode D (coreCut D x hx))
    (hmax : ∀ y, badCoreNode D y → (coreGraph D).dist (coreCut D r hr) y ≤
      (coreGraph D).dist (coreCut D r hr) (coreCut D x hx)) :
    ∃ (X : Type u) (_ : Finite X) (H : SimpleGraph X),
      H.Connected ∧ Nat.card X = Nat.card V ∧ cutCount H = cutCount G ∧
      connectedSetCount H < connectedSetCount G := by
  classical
  let : Finite D.Index := D.finiteIndex
  let T := coreGraph D
  let b := coreCut D x hx
  let root := coreCut D r hr
  have hT := D.core_isTree hr
  change 3 ≤ OneJoinedPathTrees.degree T b ∨
    (2 ≤ OneJoinedPathTrees.degree T b ∧ ∃ i, D.IsLeafAt x i) at hbad
  have hdeg : 2 ≤ OneJoinedPathTrees.degree T b :=
    hbad.elim (fun h => by omega) And.left
  have hbr : b ≠ root := fun h => by
    rw [h, show OneJoinedPathTrees.degree T root = 1 from hrdeg] at hdeg
    omega
  have hxr : x ≠ r := fun h => hbr (Subtype.ext (congrArg Sum.inl h))
  have hinner := (core_flowers D hr hc).1
  obtain ⟨v, hv, _, hrLeaf⟩ := coreLeaf_cut D root hrdeg
  have hrLeaf' : ∃ i, D.IsLeafAt r i :=
    (show r = v from Sum.inl.inj hv).symm ▸ hrLeaf
  obtain ⟨g, hg⟩ := hFlowers ⟨r, hr⟩
  obtain ⟨path, hpath⟩ := hT.connected.exists_isPath b root
  let children := T.neighborSet b \ {path.snd}
  have hchildren : children.ncard + 1 = OneJoinedPathTrees.degree T b :=
    Set.ncard_sdiff_singleton_add_one (path.adj_snd (Walk.not_nil_of_ne hbr))
  have arm (c : T.neighborSet b) (hne : c.val ≠ path.snd) :
      ∃ (i : D.Index) (_ : D.IsInnerBlock i), c.val.val = .inr i ∧ x ∈ D.bag i ∧
        D.flower r ⊆ D.vertexSide x i ∧
        ∃ (l p : ℕ), 1 ≤ l ∧ 1 ≤ p ∧ p ≤ flowerMass D r ∧
          ∃ e : G.induce (D.blockSide x i) ≃g gadgetPath p l,
            e ⟨x, Set.mem_insert _ _⟩ = gadgetPathRoot p l := by
    have ha : T.Adj b c.val := c.property
    have hout := outward_neighbor_of_ne_first hT hpath ha hne
    rcases c with ⟨⟨w | i, hi⟩, hxi⟩
    · exact False.elim hxi
    obtain ⟨t, ht, l, hdeg', hl, hp, _, _, e, he⟩ :=
      outward_sector_gadgetPath D hG hx hi hxi
        (deepest_core_sector D hT hmax hxi hout) hFlowers
    exact ⟨i, hi, rfl, hxi, terminal_flower_retained D hG hx hr hi hxi hout, l, flowerMass D t,
      hl, hp, hLargest t ht hdeg', e, he⟩
  obtain ⟨c, hc⟩ := (Set.ncard_pos (s := children)).mp (by omega)
  obtain ⟨i, hi, hic, hxi, hRi, l, p, hl, hp, hpm, e, he⟩ :=
    arm ⟨c, hc.1⟩ (fun he => hc.2 (Set.mem_singleton_iff.mpr he))
  rcases hbad with hbranch | ⟨_, hxLeaf⟩
  · obtain ⟨d, hd, hdc⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < children.ncard by omega) c
    obtain ⟨j, _, hjd, hxj, hRj, k, q, _, hq, hqm, f, hf⟩ :=
      arm ⟨d, hd.1⟩ (fun he => hd.2 (Set.mem_singleton_iff.mpr he))
    have hij : i ≠ j := fun h => hdc (Subtype.ext (hjd.trans (h ▸ hic).symm))
    obtain ⟨inner, outer, hroot, hentry, hleft, hright, houterLeft, houterRight, hgraph⟩ :=
      D.two_blockSides_onePoint hG hx hxi hxj hij
    have hiRoot : inner.b = ⟨x, Set.mem_insert _ _⟩ := by
      apply Subtype.ext
      have hh := congrArg Subtype.val inner.root_eq
      rw [hleft, hright, hentry] at hh
      exact hh.symm
    have hoRoot : outer.b = ⟨x, Set.mem_insert _ _⟩ := by
      apply Subtype.ext
      exact (houterRight outer.b).symm.trans (outer.root_eq.symm.trans
        ((houterLeft outer.a).trans
          ((congrArg Subtype.val hroot).trans ((hleft inner.a).trans hentry))))
    exact replace_at_cut_of_retained_flower D hG (S := D.vertexSide x i ∩ D.vertexSide x j)
      hx hr hxr (hinner r hr) hrLeaf'
      (fun _ hv => ⟨hRi hv, hRj hv⟩) hm g hg inner outer hroot hentry hgraph
      e f (hiRoot.symm ▸ he) (hoRoot.symm ▸ hf) hl hp hq hpm (fun _ => hqm)
  · let s := D.edgeSeparation hG hxi ((D.cut_iff x).mpr hx)
    let F := D.flowerSeparation hG hx (hinner x hx) hxLeaf
    have hB : D.blockSide x i ⊆ D.flowerOutside x := by
      intro y hy
      by_cases h : y = x
      · exact h.symm ▸ Set.mem_insert _ _
      · apply Set.mem_insert_of_mem
        intro hyF
        have hv := flower_subset_vertexSide D hG hx hi hxi (Reachable.rfl) hyF
        exact h (Set.mem_singleton_iff.mp (s.overlap ▸
          (show y ∈ D.vertexSide x i ∩ D.blockSide x i from ⟨hv, hy⟩)))
    obtain ⟨inner, hentry, hbi, hleft, hgraph⟩ :=
      restrict_induced_gluing s.onePoint s.left_apply s.right_apply s.graph_eq hB
    have hentry' : inner.a.val = x := hentry.trans
      ((s.left_apply s.onePoint.a).symm.trans s.root)
    have hroot : F.onePoint.a = inner.left inner.a :=
      Subtype.ext ((show F.onePoint.a.val = x from rfl).trans ((hleft _).trans hentry').symm)
    have hRet : D.flower r ⊆ D.vertexSide x i ∩ D.flowerOutside x := by
      intro y hy
      refine ⟨hRi hy, Set.mem_insert_of_mem _ ?_⟩
      intro hyx
      have hyr : y ≠ r := fun h => flower_mem_not_cut D hx hyx
        (fun h' => hxr (h'.symm.trans h)) (h.symm ▸ hr)
      have hyx' : y ≠ x := fun h => flower_mem_not_cut D hr hy
        (fun h' => hxr (h.symm.trans h')) (h.symm ▸ hx)
      obtain ⟨a, ha, hya⟩ := (Set.mem_insert_iff.mp hy).resolve_left hyr
      obtain ⟨a', ha', hya'⟩ := (Set.mem_insert_iff.mp hyx).resolve_left hyx'
      have haa' : a = a' := by
        by_contra h
        exact flower_mem_not_cut D hr hy hyr ⟨a, a', h, hya, hya'⟩
      exact ha.2 ⟨r, x, hxr.symm, ha.1, haa'.symm ▸ ha'.1, hr, hx⟩
    obtain ⟨f, hf⟩ := hFlowers ⟨x, hx⟩
    obtain ⟨j, hj⟩ := hxLeaf
    have hb : inner.b.val = x := by
      rw [hbi, ← s.right_apply, ← s.onePoint.root_eq, s.root]
    have hg' : G = F.onePoint.graph
        (inner.graph (G.induce (D.vertexSide x i ∩ D.flowerOutside x))
          (G.induce (D.blockSide x i))) (G.induce (D.flower x)) := F.graph_eq.trans
        (congrArg (fun H => F.onePoint.graph H (G.induce (D.flower x))) hgraph)
    exact replace_at_cut_of_retained_flower D hG hx hr hxr (hinner r hr) hrLeaf' (k := 0)
      hRet hm g hg inner F.onePoint hroot hentry' hg' e f
      ((Subtype.ext hb : inner.b = ⟨x, Set.mem_insert _ _⟩).symm ▸ he)
      hf hl hp (flowerMass_pos_of_leaf D hj) hpm (fun h => (h rfl).elim)

/-- In a minimizer, the deepest obstruction to an endpoint-flower chain
must be an inner block of order at least three. -/
theorem minimizer_core_path_or_deepest_bad_block
    {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H) :
    ∃ r : actualCuts D,
      let root := coreCut D r.val r.property
      OneJoinedPathTrees.degree (coreGraph D) root = 1 ∧
      1 ≤ flowerMass D r.val ∧
      (∀ v : actualCuts D,
        OneJoinedPathTrees.degree (coreGraph D) (coreCut D v.val v.property) = 1 →
        flowerMass D v.val ≤ flowerMass D r.val) ∧
      (∀ v : actualCuts D, ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) ∧
      ((∀ x, ¬ badCoreNode D x) ∧
        (∃ e : pathGraph (cutCount G) ≃g G.induce (actualCuts D),
          EndpointFlowerCover D (e ⟨0, by omega⟩) (e ⟨cutCount G - 1, by omega⟩)) ∨
        ∃ (i : D.Index) (hi : D.IsInnerBlock i),
          let b : D.coreNodes := ⟨.inr i, hi⟩
          3 ≤ Nat.card (D.bag i) ∧
          (∀ x, badCoreNode D x → (coreGraph D).dist root x ≤ (coreGraph D).dist root b) ∧
          ∀ c, (coreGraph D).Adj b c → (coreGraph D).dist root b < (coreGraph D).dist root c →
            CoreSectorPath D b c) := by
  obtain ⟨r, hr, hm, hLargest, hFlowers, hgood | ⟨⟨x | i, h⟩, hb, hmax, hout⟩⟩ :=
    minimizer_rooted_core_dichotomy D hG hc hmin
  · exact ⟨r, hr, hm, hLargest, hFlowers, Or.inl hgood⟩
  · obtain ⟨W, hW, H, hH, hn, hk, hlt⟩ :=
      deepest_bad_cut_strict_replacement D hG (by omega) r.property h hr hm
        (fun v hv => hLargest ⟨v, hv⟩) hFlowers hb hmax
    exact False.elim ((hmin W H hH hn hk).not_gt hlt)
  · exact ⟨r, hr, hm, hLargest, hFlowers, Or.inr ⟨i, h, hb, hmax, hout⟩⟩

end Implementation

end D5.S3.Combinatorics.Graph.CutVertexChains
