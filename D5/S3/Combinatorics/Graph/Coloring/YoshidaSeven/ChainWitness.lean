/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven/ChainWitness
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-seven-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven/Catalog.ero_forces; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven/Catalog.catalogWitness_checked
   digest: Check and transport packed chain witnesses for six-edge targets. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEdgeColoring
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Normalization

/-! A certificate checker for six-edge target Ramsey chains. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.ChainWitness

open SimpleGraph Set YoshidaCycleProbe YoshidaEdgeColoring YoshidaTargetRamsey

/-- A labeling of the six edges by pairs of vertices, with
looplessness and injectivity supplied as hypotheses when used. -/
abbrev Edges (t : Nat) := Fin 6 → Fin t × Fin t

def edge {t : Nat} (E : Edges t) (i : Fin 6) : Sym2 (Fin t) :=
  s((E i).1, (E i).2)

private def slice {t : Nat} (E : Edges t) (hne : ∀ i, (E i).1 ≠ (E i).2)
    (S : Finset (Fin 6)) : SimpleGraph (Fin t) where
  Adj a b := ∃ i ∈ S, edge E i = s(a, b)
  symm.symm a b h := by rwa [Sym2.eq_swap (a := b)]
  loopless.irrefl a := by
    rintro ⟨i, _, hi⟩
    rcases Sym2.eq_iff.mp hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
    all_goals exact hne i (ha.trans hb.symm)

def graph {t : Nat} (E : Edges t) (hne : ∀ i, (E i).1 ≠ (E i).2) :=
  slice E hne Finset.univ

private theorem slice_card {t : Nat} (E : Edges t) (hne : ∀ i, (E i).1 ≠ (E i).2)
    (hi : Function.Injective (edge E)) (S : Finset (Fin 6)) :
    (slice E hne S).edgeSet.ncard = S.card := by
  have h : (slice E hne S).edgeSet = ↑(S.image (edge E)) := by
    ext e
    induction e using Sym2.inductionOn with
    | hf a b =>
      change (∃ i ∈ S, edge E i = s(a, b)) ↔ _
      simp only [Finset.mem_coe, Finset.mem_image]
  rw [h, Set.ncard_coe_finset, Finset.card_image_of_injective _ hi]

structure ChainRow (t n : Nat) where
  masks : Fin 6 → Finset (Fin 6)
  place : Fin 6 → Fin t → Fin n
  color : Fin 6 → Bool

/-- Each link stores a six-bit subset, a fixed-width image of every target
vertex, and one color bit. -/
def decodeChain {t n : Nat} [NeZero n] (width word : Nat) : ChainRow t n where
  masks j := Finset.univ.filter fun i => word.testBit ((7 + width * t) * j.val + i.val)
  place j v :=
    Fin.ofNat n ((word >>> ((7 + width * t) * j.val + 6 + width * v.val)) % 2 ^ width)
  color j := word.testBit ((7 + width * t) * j.val + 6 + width * t)

def placed {t n : Nat} (E : Edges t) (f : Fin t → Fin n) (i : Fin 6) :
    Sym2 (Fin n) := s(f (E i).1, f (E i).2)

def active {t n : Nat} (r : ChainRow t n) (j : Fin 6) : List (Fin 6) :=
  (List.finRange 6).filter fun i => i ∈ r.masks j

theorem mem_active {t n : Nat} (r : ChainRow t n) (j i : Fin 6) :
    i ∈ active r j ↔ i ∈ r.masks j := by
  simp [active]

def used {t n : Nat} (E : Edges t) (r : ChainRow t n) (j : Fin 6) : List Nat :=
  (active r j).map fun i => edgeIndex (placed E (r.place j) i)

private def checkShape {t n : Nat} (E : Edges t) (r : ChainRow t n) : Bool :=
  decide ((∀ j, (r.masks j).card = j.val + 1) ∧
    (∀ j : Fin 5, r.masks j.castSucc ⊆ r.masks j.succ) ∧
    (∀ j, Function.Injective (r.place j))) &&
  decide (((List.finRange 6).flatMap (used E r)).Nodup)

def checkWitness {t n : Nat} (E : Edges t) (mask : Nat) (r : ChainRow t n) : Bool :=
  checkShape E r && (List.finRange 6).all fun j =>
    (used E r j).all fun i => mask.testBit i == r.color j

/-- The terminal link of an accepted row uses each target edge label at a distinct host edge. -/
theorem edge_injective_of_checkWitness {t n mask : Nat} {E : Edges t} {r : ChainRow t n}
    (h : checkWitness E mask r = true) : Function.Injective (edge E) := by
  obtain ⟨shape, nodup⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  obtain ⟨card, _, _⟩ := of_decide_eq_true shape
  have full : r.masks 5 = Finset.univ := Finset.eq_univ_of_card _ (by simpa using card 5)
  have usedNodup : ((List.finRange 6).flatMap (used E r)).Nodup := of_decide_eq_true nodup
  have terminalNodup : (used E r 5).Nodup :=
    (List.pairwise_flatMap.mp usedNodup).1 5 (List.mem_finRange 5)
  intro i j eq
  have activeMem (k : Fin 6) : k ∈ active r 5 := (mem_active r 5 k).mpr (by simp [full])
  have placedEq : placed E (r.place 5) i = placed E (r.place 5) j :=
    congrArg (Sym2.map (r.place 5)) eq
  exact List.inj_on_of_nodup_map terminalNodup (activeMem i) (activeMem j)
    (congrArg edgeIndex placedEq)

private theorem checked_disjoint {t n : Nat} {E : Edges t} {r : ChainRow t n}
    (h : ((List.finRange 6).flatMap (used E r)).Nodup)
    {j k : Fin 6} (hjk : j ≠ k) {i l : Fin 6}
    (hi : i ∈ r.masks j) (hl : l ∈ r.masks k) :
    placed E (r.place j) i ≠ placed E (r.place k) l := by
  have hpair := List.pairwise_iff_getElem.mp (List.pairwise_flatMap.mp h).2
  have before (j k : Fin 6) (hj : j < k) :
      ∀ x ∈ used E r j, ∀ y ∈ used E r k, x ≠ y := by
    simpa using hpair j.val k.val (by simp) (by simp) hj
  have h₁ : _ ∈ used E r j := List.mem_map.mpr ⟨i, (mem_active r j i).mpr hi, rfl⟩
  have h₂ : _ ∈ used E r k := List.mem_map.mpr ⟨l, (mem_active r k l).mpr hl, rfl⟩
  intro e
  have he := congrArg (edgeIndex (n := n)) e
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact before j k hlt _ h₁ _ h₂ he
  · exact before k j hgt _ h₂ _ h₁ he.symm

private def placeCopy {t n : Nat} (G : SimpleGraph (Fin t)) (f : Fin t ↪ Fin n) :
    G.Copy (⊤ : SimpleGraph (Fin n)) :=
  ⟨⟨f, fun h => (show f _ ≠ f _ from f.injective.ne h.ne)⟩, f.injective⟩

private theorem image_edges {t n : Nat} (E : Edges t) (hne : ∀ i, (E i).1 ≠ (E i).2)
    (S : Finset (Fin 6)) (f : Fin t ↪ Fin n) (e : Sym2 (Fin n)) :
    e ∈ (placeCopy (slice E hne S) f).toSubgraph.edgeSet ↔
      ∃ i ∈ S, placed E f i = e := by
  rw [placeCopy, SimpleGraph.Copy.toSubgraph, SimpleGraph.Subgraph.edgeSet_map,
    SimpleGraph.Subgraph.edgeSet_top]
  change (∃ x ∈ (slice E hne S).edgeSet, Sym2.map f x = e) ↔ _
  have mem_edge (x : Sym2 (Fin t)) :
      x ∈ (slice E hne S).edgeSet ↔ ∃ i ∈ S, edge E i = x := by
    induction x using Sym2.inductionOn with
    | hf a b => rfl
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (mem_edge x).mp hx
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨edge E i, (mem_edge _).mpr ⟨i, hi, rfl⟩, rfl⟩

/-- An accepted row gives a Ramsey chain in every coloring it represents. -/
theorem checkWitness_sound {t n : Nat} (E : Edges t) (hne : ∀ i, (E i).1 ≠ (E i).2)
    (he : Function.Injective (edge E)) (R : SimpleGraph (Fin n)) [DecidableRel R.Adj]
    {mask : Nat} {r : ChainRow t n}
    (hc : checkWitness E mask r = true)
    (hr : Relabels (edgeColoring R) (packedColoring n mask)) :
    HasRamseyChain R (graph E hne) := by
  obtain ⟨hs, hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hs, hn⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨hcard, hsub, hinj⟩ := of_decide_eq_true hs
  obtain ⟨p, swap, hp⟩ := hr
  let f : Fin 6 → Fin t ↪ Fin n := fun j => ⟨p.symm ∘ r.place j, p.symm.injective.comp (hinj j)⟩
  let G := fun j => slice E hne (r.masks j)
  let g := fun j => placeCopy (G j) (f j)
  have full : r.masks 5 = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard 5)
  refine ⟨5, fun j => (g j).toSubgraph, (slice_card E hne he Finset.univ).symm,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (copy_edgeCount (g j)).trans ((slice_card E hne he _).trans (hcard j))
  · intro j
    refine ⟨r.color j ^^ swap, fun a b hab => (colorGraph_edge_iff R hab.ne).mpr ?_⟩
    have eab : s(a, b) ∈ (g j).toSubgraph.edgeSet := by
      rw [← SimpleGraph.Subgraph.edgeSet_spanningCoe]
      exact hab
    obtain ⟨i, hi, hplaced⟩ := (image_edges E hne _ _ _).mp eab
    rw [← hplaced]
    have hcolor := List.all_eq_true.mp (List.all_eq_true.mp hm j (List.mem_finRange j))
      (edgeIndex (placed E (r.place j) i))
      (List.mem_map.mpr ⟨i, (mem_active r j i).mpr hi, rfl⟩)
    have heq : packedColoring n mask (placed E (r.place j) i) = r.color j :=
      beq_iff_eq.mp hcolor
    have hcolorEq := hp (f j (E i).1) (f j (E i).2) ((f j).injective.ne (hne i))
    have hfit : packedColoring n mask s(r.place j (E i).1, r.place j (E i).2) = r.color j := heq
    simpa [placed, f, hfit] using hcolorEq
  · intro j k hjk
    refine Set.disjoint_left.mpr fun e hj hk => ?_
    obtain ⟨i, hi, hji⟩ := (image_edges E hne _ _ e).mp hj
    obtain ⟨l, hl, hkl⟩ := (image_edges E hne _ _ e).mp hk
    have h := congrArg (Sym2.map p) (hji.trans hkl.symm)
    apply checked_disjoint (of_decide_eq_true hn) hjk hi hl
    simpa [placed, f] using h
  · intro i j hij
    let k : Fin 5 := ⟨i.val, by omega⟩
    have hi : k.castSucc = i := Fin.ext rfl
    have hj : k.succ = j := Fin.ext hij
    have hle : G i ≤ G j := by
      rw [← hi, ← hj]
      rintro a b ⟨idx, hm, hh⟩
      exact ⟨idx, hsub k hm, hh⟩
    exact ⟨(g j).isoToSubgraph.toCopy.comp
      ((Copy.ofLE _ _ hle).comp (g i).isoToSubgraph.symm.toCopy)⟩
  · change Nonempty ((g 5).toSubgraph.coe ≃g graph E hne)
    have hG : G 5 = graph E hne := by simp [G, graph, full]
    exact ⟨(g 5).isoToSubgraph.symm.trans (hG ▸ SimpleGraph.Iso.refl)⟩

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 196

end D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.ChainWitness
