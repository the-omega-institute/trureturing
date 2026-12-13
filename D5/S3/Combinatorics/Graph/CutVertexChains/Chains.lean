/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/Chains
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Ordered chains and the classification of obstruction-free cores. -/

import D5.S3.Combinatorics.Graph.CutVertexChains.CoreGeometry

/-! # Ordered chains and the classification of obstruction-free cores -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open Finset SimpleGraph
open UnicyclicMinimization
open scoped Sym2

universe u

open Implementation

abbrev ChainVertex (p l q : ℕ) :=
  GadgetPathVertex p l ⊕ {v : GadgetVertex q // v ≠ gadgetRoot q}

/-- The source's `Ch(p + 1, l + 1, q + 1)`. The two rooted end gadgets are
an edge for mass one, two pendant edges for mass two, and a cycle otherwise.
The joining path has `l` edges, so for `l = 0` the two roots coincide. -/
noncomputable def chain (p l q : ℕ) : SimpleGraph (ChainVertex p l q) :=
  (joinAt (gadgetPathRoot p l) (gadgetRoot q)).graph (gadgetPath p l) (gadget q)

namespace Implementation

/-- Gluing the far gadget onto an arm gives the paper's chain with parameters
`(p + 1, l + 1, q + 1)`, including the case of one shared cut vertex. -/
theorem chain_parameters {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (l : ℕ) :
    (chain p l q).Connected ∧ Nat.card (ChainVertex p l q) = p + l + q + 1 ∧
      cutCount (chain p l q) = l + 1 ∧
      (connectedSetCount (chain p l q) : ℚ) =
        (l.choose 2 : ℚ) + 2 * l + 1 + ((l : ℚ) + 2) * (triangular p + triangular q) +
          triangular p * triangular q - penalty p - penalty q := by
  classical
  let seam := joinAt (gadgetPathRoot p l) (gadgetRoot q)
  let := Fintype.ofFinite (GadgetPathVertex p l)
  let := Fintype.ofFinite (GadgetVertex q)
  have : Finite (GadgetPathVertex p l ⊕ {v : GadgetVertex q // v ≠ gadgetRoot q}) :=
    Finite.of_fintype _
  have hA : (gadgetPath p l).Connected := Score.extendPath_connected (gadget_connected p) _ _
  have hB := gadget_connected q
  have : Nontrivial (GadgetPathVertex p l) := gadgetPath_nontrivial hp l
  have : Nontrivial (GadgetVertex q) := gadgetPath_nontrivial hq 0
  have hcut : Nat.card (CutAway (gadget q) (gadgetRoot q)) = 0 := by
    exact gadgetPath_cutAway hq 0
  refine ⟨seam.connected _ _ hA hB, ?_, ?_, ?_⟩
  · have h : Nat.card (ChainVertex p l q) + 1 =
        Nat.card (GadgetPathVertex p l) + Nat.card (GadgetVertex q) := onePoint_card seam
    have hP := gadgetPath_card p l
    have hqcard : Nat.card (GadgetVertex q) = q + 0 + 1 := gadgetPath_card q 0
    rw [hP, hqcard] at h
    omega
  · change cutCount (seam.graph (gadgetPath p l) (gadget q)) = l + 1
    rw [cutCount_eq_away_add_one _ _ (seam.not_connected_delete_root _ _),
      onePoint_cutAway seam hA hB]
    change Nat.card (CutAway (gadgetPath p l) (gadgetPathRoot p l)) +
      Nat.card (CutAway (gadget q) (gadgetRoot q)) + 1 = l + 1
    rw [gadgetPath_cutAway hp, hcut, Nat.add_zero]
  · have h₁ : HasArmCounts (gadgetPath p l) (gadgetPathRoot p l) l p :=
      gadget_path_hasArmCounts p l
    have h₂ := gadget_hasArmCounts q
    change (connectedSetCount (seam.graph (gadgetPath p l) (gadget q)) : ℚ) = _
    rw [seam.connectedSetCount_graph]
    push_cast
    change (rootedCount (gadgetPath p l) (gadgetPathRoot p l) : ℚ) *
        (rootedCount (gadget q) (gadgetRoot q) : ℚ) +
        (connectedSetsCard (gadgetPath p l) (fun S => gadgetPathRoot p l ∉ S) : ℚ) +
        (connectedSetsCard (gadget q) (fun S => gadgetRoot q ∉ S) : ℚ) = _
    rw [h₁.rooted, h₁.avoiding, h₂.rooted, h₂.avoiding, Nat.cast_choose_two]
    simp only [armRooted, armAvoiding, Nat.cast_zero, zero_add, triangular]
    ring

open AttachmentPath (layerEquiv layerEquiv_old fresh extendPath_adj_old
  extendPath_adj_fresh_old extendPath_adj_fresh_fresh tip_succ_eq)

/-- Coordinates for a path attached to a rooted graph in an ambient vertex type. -/
private theorem extendPath_embedding {A X : Type*} (H : SimpleGraph A) (r : A) (l : ℕ)
    (f : A ↪ X) (s : Fin (l + 1) ↪ X) (hroot : f r = s 0)
    (hseam : ∀ a i, f a = s i → i = 0) :
    ∃ k : Score.Layer A l ↪ X,
      k (Score.tip r l) = s (Fin.last l) ∧
      Set.range k = Set.range f ∪ Set.range s ∧
      (Score.extendPath H r l).map k = H.map f ⊔ (SimpleGraph.pathGraph (l + 1)).map s := by
  let coord := layerEquiv A l
  let g : A ⊕ Fin l → X := Sum.elim f (fun i => s i.succ)
  have hg : Function.Injective g := by
    intro x y h
    rcases x with a | i <;> rcases y with b | j
    · exact congrArg Sum.inl (f.injective h)
    · exact (Fin.succ_ne_zero _ (hseam a j.succ h)).elim
    · exact (Fin.succ_ne_zero _ (hseam b i.succ h.symm)).elim
    · exact congrArg Sum.inr (Fin.succ_injective _ (s.injective h))
  let k : Score.Layer A l ↪ X := ⟨g ∘ coord.symm, hg.comp coord.symm.injective⟩
  have old (a : A) : k (Score.old l a) = f a := by
    rw [← layerEquiv_old]
    change g (coord.symm (coord (.inl a))) = f a
    rw [coord.symm_apply_apply]
    rfl
  have new (i : Fin l) : k (fresh i) = s i.succ := by
    change g (coord.symm (coord (.inr i))) = s i.succ
    rw [coord.symm_apply_apply]
    rfl
  refine ⟨k, ?_, ?_, ?_⟩
  · cases l with
    | zero => exact hroot
    | succ n =>
      rw [tip_succ_eq, new]
      rfl
  · ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨a | i, rfl⟩ := coord.surjective x
      · exact Or.inl ⟨a, by simpa only [coord, layerEquiv_old] using (old a).symm⟩
      · exact Or.inr ⟨i.succ, new i |>.symm⟩
    · rintro (⟨a, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨_, old a⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact ⟨_, (old r).trans hroot⟩
        · exact ⟨_, new j⟩
  · ext v w
    simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj]
    have cross (i : Fin l) (a : A)
        (h : (Score.extendPath H r l).Adj (fresh i) (Score.old l a)) :
        (SimpleGraph.pathGraph (l + 1)).Adj i.succ 0 ∧ a = r := by
      obtain ⟨hi, ha⟩ := (extendPath_adj_fresh_old H r l i a).mp h
      exact ⟨SimpleGraph.pathGraph_adj.mpr (Or.inr (by simpa using hi)), ha⟩
    have cross' (i : Fin l) (h : (SimpleGraph.pathGraph (l + 1)).Adj i.succ 0) :
        (Score.extendPath H r l).Adj (fresh i) (Score.old l r) := by
      apply (extendPath_adj_fresh_old H r l i r).mpr
      have hi := SimpleGraph.pathGraph_adj.mp h
      simp only [Fin.val_succ, Fin.val_zero] at hi
      exact ⟨by omega, rfl⟩
    constructor
    · rintro ⟨x, y, h, rfl, rfl⟩
      obtain ⟨a | i, rfl⟩ := coord.surjective x <;>
        obtain ⟨b | j, rfl⟩ := coord.surjective y <;>
        simp only [coord, layerEquiv_old] at h ⊢
      · exact Or.inl ⟨a, b, (extendPath_adj_old H r l a b).mp h,
          (old a).symm, (old b).symm⟩
      · obtain ⟨hj, ha⟩ := cross j a h.symm
        exact Or.inr ⟨0, j.succ, hj.symm, ((old a).trans ((congrArg f ha).trans hroot)).symm,
          (new j).symm⟩
      · obtain ⟨hi, hb⟩ := cross i b h
        exact Or.inr ⟨i.succ, 0, hi, (new i).symm,
          ((old b).trans ((congrArg f hb).trans hroot)).symm⟩
      · have hij := (extendPath_adj_fresh_fresh H r l i j).mp h
        exact Or.inr ⟨i.succ, j.succ, SimpleGraph.pathGraph_adj.mpr (by
          simp only [Fin.val_succ]
          omega), (new i).symm, (new j).symm⟩
    · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
      · exact ⟨_, _, (extendPath_adj_old H r l a b).mpr h, old a, old b⟩
      · revert h
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · exact fun h => (h.ne rfl).elim
        · exact fun h => ⟨_, _, (cross' j h.symm).symm, (old r).trans hroot, new j⟩
        · exact fun h => ⟨_, _, cross' i h, new i, (old r).trans hroot⟩
        · intro h
          have hij := SimpleGraph.pathGraph_adj.mp h
          simp only [Fin.val_succ] at hij
          exact ⟨_, _, (extendPath_adj_fresh_fresh H r l i j).mpr (by omega), new i, new j⟩


/-- The one-point gluing is realized by pieces whose images cover the ambient
graph and intersect at the specified root. -/
theorem joinAt_iso_of_cover {A B X : Type*} {H : SimpleGraph A}
    {K : SimpleGraph B} {G : SimpleGraph X} (a : A) (b : B)
    (f : A ↪ X) (g : B ↪ X) (hroot : f a = g b)
    (hseam : ∀ x y, f x = g y → x = a ∧ y = b)
    (hcover : ∀ v, v ∈ Set.range f ∪ Set.range g)
    (hedges : G = H.map f ⊔ K.map g) :
    Nonempty ((joinAt a b).graph H K ≃g G) := by
  classical
  let j := joinAt a b
  let k : A ⊕ {y : B // y ≠ b} → X := Sum.elim f (fun y => g y.val)
  have hl (x : A) : k (j.left x) = f x := rfl
  have hr (y : B) : k (j.right y) = g y := by
    by_cases hy : y = b
    · subst y
      simpa [j, joinAt, k] using hroot
    · simp [j, joinAt, k, hy]
  have hk : Function.Bijective k := by
    constructor
    · intro x y h
      rcases x with x | x <;> rcases y with y | y
      · exact congrArg Sum.inl (f.injective h)
      · exact (y.property (hseam _ _ h).2).elim
      · exact (x.property (hseam _ _ h.symm).2).elim
      · exact congrArg Sum.inr (Subtype.ext (g.injective h))
    · intro v
      rcases hcover v with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact ⟨j.left x, (hl x).trans hx⟩
      · exact ⟨j.right y, (hr y).trans hy⟩
  refine ⟨{ toEquiv := Equiv.ofBijective k hk, map_rel_iff' := ?_ }⟩
  intro u v
  change G.Adj (k u) (k v) ↔ (j.graph H K).Adj u v
  rw [hedges, OnePoint.graph]
  simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj, ← hl, ← hr, hk.1.eq_iff]

/-- The three induced pieces with their exact seams realize the literal chain. -/
private theorem chain_iso_of_endpoint_cover {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) {p q l : ℕ}
    (e : SimpleGraph.pathGraph (l + 1) ≃g G.induce (actualCuts D))
    (hcover : EndpointFlowerCover D (e 0) (e (Fin.last l)))
    (el : gadget p ≃g G.induce (D.flower (e 0).val))
    (er : gadget q ≃g G.induce (D.flower (e (Fin.last l)).val))
    (hl : (el (gadgetRoot p)).val = (e 0).val)
    (hr : (er (gadgetRoot q)).val = (e (Fin.last l)).val) :
    Nonempty (chain p l q ≃g G) := by
  let L := D.flower (e 0).val
  let R := D.flower (e (Fin.last l)).val
  let C := actualCuts D
  let f : GadgetVertex p ↪ V := el.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  let g : GadgetVertex q ↪ V := er.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  let s : Fin (l + 1) ↪ V := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have leftSeam (x : GadgetVertex p) (i : Fin (l + 1)) (h : f x = s i) : i = 0 := by
    have hm : s i ∈ L ∩ C := ⟨h ▸ (el x).property, (e i).property⟩
    rw [hcover.left_seam] at hm
    exact e.injective (Subtype.ext (Set.mem_singleton_iff.mp hm))
  obtain ⟨k, htip, hk, hpath⟩ := extendPath_embedding (gadget p) (gadgetRoot p) l f s hl leftSeam
  have rightSeam (x : GadgetPathVertex p l) (y : GadgetVertex q) (h : k x = g y) :
      x = gadgetPathRoot p l ∧ y = gadgetRoot q := by
    have hm : g y ∈ Set.range f ∪ Set.range s := hk ▸ ⟨x, h⟩
    rcases hm with ⟨z, hz⟩ | ⟨i, hi⟩
    · have hL : f z ∈ L := (el z).property
      have hR : g y ∈ R := (er y).property
      exact (Set.disjoint_left.mp hcover.disjoint (hz ▸ hL) hR).elim
    · have hiC : s i ∈ C := (e i).property
      have hy : g y ∈ R ∩ C := ⟨(er y).property, hi ▸ hiC⟩
      rw [hcover.right_seam] at hy
      have he : g y = s (Fin.last l) := Set.mem_singleton_iff.mp hy
      exact ⟨k.injective (h.trans (he.trans htip.symm)), g.injective (he.trans hr.symm)⟩
  have ranges {A : Type} {H : SimpleGraph A} {T : Set V} (i : H ≃g G.induce T) :
      Set.range (i.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)) = T := by
    ext v
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (i x).property,
      fun hv => ⟨i.symm ⟨v, hv⟩, congrArg Subtype.val (i.apply_symm_apply ⟨v, hv⟩)⟩⟩
  have maps {A : Type} {H : SimpleGraph A} {T : Set V} (i : H ≃g G.induce T)
      (v w : V) :
      (H.map (i.toEquiv.toEmbedding.trans (Function.Embedding.subtype _))).Adj v w ↔
        G.Adj v w ∧ v ∈ T ∧ w ∈ T := by
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨x, y, hadj, rfl, rfl⟩
      exact ⟨i.map_rel_iff.mpr hadj, (i x).property, (i y).property⟩
    · rintro ⟨hadj, hv, hw⟩
      exact ⟨i.symm ⟨v, hv⟩, i.symm ⟨w, hw⟩, i.symm.map_rel_iff.mpr hadj,
        congrArg Subtype.val (i.apply_symm_apply ⟨v, hv⟩),
        congrArg Subtype.val (i.apply_symm_apply ⟨w, hw⟩)⟩
  apply joinAt_iso_of_cover (gadgetPathRoot p l) (gadgetRoot q) k g
    (htip.trans hr.symm) rightSeam
  · intro v
    simp only [hk, f, g, s, ranges el, ranges e, ranges er]
    rcases hcover.vertices v with hc | hL | hR
    · exact Or.inl (Or.inr hc)
    · exact Or.inl (Or.inl hL)
    · exact Or.inr hR
  · change G = (Score.extendPath (gadget p) (gadgetRoot p) l).map k ⊔ (gadget q).map g
    rw [hpath]
    ext v w
    simp only [f, g, s, SimpleGraph.sup_adj, maps el, maps e, maps er]
    constructor
    · intro h
      rcases hcover.edges h with hc | hL | hR
      · exact Or.inl (Or.inr ⟨h, hc⟩)
      · exact Or.inl (Or.inl ⟨h, hL⟩)
      · exact Or.inr ⟨h, hR⟩
    · rintro ((h | h) | h) <;> exact h.1

/-- Reversing the cut path exchanges the two endpoint flowers. -/
private def reverseCutPath (n : ℕ) : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' {i j} := by
    change (SimpleGraph.pathGraph n).Adj i.rev j.rev ↔ (SimpleGraph.pathGraph n).Adj i j
    rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj, Fin.val_rev, Fin.val_rev]
    have := i.isLt
    have := j.isLt
    omega

theorem ordered_chain_of_endpoint_cover {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) {l : ℕ}
    (e : SimpleGraph.pathGraph (l + 1) ≃g G.induce (actualCuts D))
    (hcover : EndpointFlowerCover D (e 0) (e (Fin.last l)))
    (hflowers : ∀ v : actualCuts D, ∃ f : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
      f ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) :
    ∃ p q, 1 ≤ p ∧ p ≤ q ∧ Nonempty (G ≃g chain p l q) := by
  have glue (s : SimpleGraph.pathGraph (l + 1) ≃g G.induce (actualCuts D))
      (hs : EndpointFlowerCover D (s 0) (s (Fin.last l)))
      (hle : flowerMass D (s 0).val ≤ flowerMass D (s (Fin.last l)).val) :
      ∃ p q, 1 ≤ p ∧ p ≤ q ∧ Nonempty (G ≃g chain p l q) := by
    obtain ⟨f, hf⟩ := hflowers (s 0)
    obtain ⟨g, hg⟩ := hflowers (s (Fin.last l))
    obtain ⟨i⟩ := chain_iso_of_endpoint_cover D s hs f.symm g.symm
      (congrArg Subtype.val ((f.symm_apply_eq).mpr hf.symm))
      (congrArg Subtype.val ((g.symm_apply_eq).mpr hg.symm))
    exact ⟨_, _, hs.left_mass, hle, ⟨i.symm⟩⟩
  by_cases h : flowerMass D (e 0).val ≤ flowerMass D (e (Fin.last l)).val
  · exact glue e hcover h
  · let s := (reverseCutPath (l + 1)).trans e
    have h0 : s 0 = e (Fin.last l) := rfl
    have hlast : s (Fin.last l) = e 0 := by
      change e (Fin.last l).rev = e 0
      rw [Fin.rev_last]
    apply glue s
    · rw [h0, hlast]
      refine ⟨hcover.right_mass, hcover.left_mass, hcover.right_seam, hcover.left_seam,
        hcover.disjoint.symm, ?_, ?_⟩
      · intro v
        exact (hcover.vertices v).imp_right Or.symm
      · intro v w hvw
        exact (hcover.edges hvw).imp_right Or.symm
    · rw [h0, hlast]
      exact Nat.le_of_lt (Nat.lt_of_not_ge h)

/-- A minimizer with at least three cuts and no bad core node is an ordered
chain of the same order and cut count. -/
theorem minimizer_chain_of_no_bad {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H)
    (hgood : ∀ x, ¬ badCoreNode D x) :
    ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + cutCount G = Nat.card V ∧
      cutCount (chain p (cutCount G - 1) q) = cutCount G ∧
      Nonempty (G ≃g chain p (cutCount G - 1) q) := by
  obtain ⟨_, _, _, _, hflowers, hcore⟩ := minimizer_rooted_core_dichotomy D hG hc hmin
  obtain ⟨_, e, hcover⟩ | ⟨b, hb, _⟩ := hcore
  · have glue (n : ℕ) (hn : 2 ≤ n)
        (s : SimpleGraph.pathGraph n ≃g G.induce (actualCuts D))
        (hs : EndpointFlowerCover D (s ⟨0, by omega⟩) (s ⟨n - 1, by omega⟩)) :
        ∃ p q, 1 ≤ p ∧ p ≤ q ∧ Nonempty (G ≃g chain p (n - 1) q) := by
      cases n with
      | zero => omega
      | succ l =>
        simpa only [Nat.succ_sub_one] using ordered_chain_of_endpoint_cover D s hs hflowers
    obtain ⟨p, q, hp, hpq, ⟨i⟩⟩ := glue (cutCount G) (by omega) e hcover
    have horder := (chain_parameters hp (hp.trans hpq) (cutCount G - 1)).2.1
    have hcard := Nat.card_congr i.toEquiv
    exact ⟨p, q, hp, hpq, by omega, (Score.cutCount_iso i).symm, ⟨i⟩⟩
  · exact (hgood b hb).elim

end Implementation

/-- Scores of the paper's ordered chains, with gadget orders `p + 1` and `q + 1`. -/
def orderedChainScores (n c : ℕ) : Set ℕ :=
  {m | ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + c = n ∧
    connectedSetCount (chain p (c - 1) q) = m}

namespace Implementation

/-- For a minimizer with an obstruction-free core, the global minimum is the
least score among the ordered chains of the prescribed order and cut count. -/
private theorem chain_minimum_of_no_bad {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H)
    (hgood : ∀ x, ¬ badCoreNode D x) :
    IsLeast (orderedChainScores (Nat.card V) (cutCount G)) (connectedSetCount G) := by
  obtain ⟨p, q, hp, hpq, hn, _, ⟨e⟩⟩ := minimizer_chain_of_no_bad D hG hc hmin hgood
  refine ⟨⟨p, q, hp, hpq, hn, (connectedSetCount_iso e).symm⟩, ?_⟩
  rintro _ ⟨a, b, ha, hab, hord, rfl⟩
  let l := cutCount G - 1
  let e := SimpleGraph.Iso.comap (Equiv.ulift : ULift.{u} (ChainVertex a l b) ≃ _)
    (chain a l b)
  obtain ⟨hconn, hcard, hcuts, _⟩ := chain_parameters ha (ha.trans hab) l
  rw [← connectedSetCount_iso e]
  apply hmin _ _ (e.connected_iff.mpr hconn)
  · rw [Nat.card_congr e.toEquiv, hcard]
    dsimp [l]
    omega
  · rw [Score.cutCount_iso e, hcuts]
    dsimp [l]
    omega

/-- Once a global minimum has a core free of bad nodes, the ordered chains
achieving the least chain score are exactly the globally minimizing chains. -/
private theorem chain_minimizer_iff_of_no_bad {V W : Type u} [Finite V] [Finite W]
    {G : SimpleGraph V} (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (X : Type u) [Finite X] (K : SimpleGraph X), K.Connected →
      Nat.card X = Nat.card V → cutCount K = cutCount G →
      connectedSetCount G ≤ connectedSetCount K)
    (hgood : ∀ x, ¬ badCoreNode D x)
    {H : SimpleGraph W} {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (horder : p + q + cutCount G = Nat.card V) (e : H ≃g chain p (cutCount G - 1) q) :
    (∀ (X : Type u) [Finite X] (K : SimpleGraph X), K.Connected →
      Nat.card X = Nat.card V → cutCount K = cutCount G →
      connectedSetCount H ≤ connectedSetCount K) ↔
    IsLeast (orderedChainScores (Nat.card V) (cutCount G)) (connectedSetCount H) := by
  have hleast := chain_minimum_of_no_bad D hG hc hmin hgood
  obtain ⟨hconn, hcard, hcuts, _⟩ := chain_parameters hp (hp.trans hpq) (cutCount G - 1)
  have hn := (Nat.card_congr e.toEquiv).trans hcard
  have hcut := (Score.cutCount_iso e).trans hcuts
  constructor
  · intro hminH
    have heq := le_antisymm (hminH V G hG rfl rfl)
      (hmin W H (e.connected_iff.mpr hconn) (by omega) (by omega))
    exact heq.symm ▸ hleast
  · intro hleastH X _ K hK hk hkc
    rw [hleastH.unique hleast]
    exact hmin X K hK hk hkc

end Implementation

end D5.S3.Combinatorics.Graph.CutVertexChains
