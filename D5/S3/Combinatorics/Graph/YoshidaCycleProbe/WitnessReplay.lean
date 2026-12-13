/- GID: D5/S3/Combinatorics/Graph/YoshidaCycleProbe/WitnessReplay
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-six-cycle-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/YoshidaCycleProbe/FinalWitnesses/Part00.witnessPart00; instance=D5/S3/Combinatorics/Graph/YoshidaCycleProbe/FinalWitnesses/Part00.witnessPart00
   digest: Check packed chain witnesses and transport them along catalog relabelings. -/

import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Replay

/-! Kernel checks for the literal witnesses attached to the eight-vertex catalog. -/

namespace YoshidaCycleProbe

private def activeEdges (r : Row) (j : Fin 6) : List (Fin 6) :=
  (List.finRange 6).filter fun i => i ∈ r.masks j

private theorem mem_activeEdges (r : Row) (j i : Fin 6) (h : i ∈ r.masks j) :
    i ∈ activeEdges r j :=
  List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h⟩

private def usedEdges (r : Row) (j : Fin 6) : List Nat :=
  (activeEdges r j).map fun i => edgeIndex (placedEdge (r.place j) i)

private theorem mem_usedEdges (r : Row) (j i : Fin 6) (h : i ∈ r.masks j) :
    edgeIndex (placedEdge (r.place j) i) ∈ usedEdges r j :=
  List.mem_map.mpr ⟨i, mem_activeEdges r j i h, rfl⟩

private def checkShape (r : Row) : Bool :=
  decide ((∀ j, (r.masks j).card = j.val + 1) ∧
    (∀ j : Fin 5, r.masks j.castSucc ⊆ r.masks j.succ) ∧
    (∀ j, Function.Injective (r.place j))) &&
  decide (((List.finRange 6).flatMap (usedEdges r)).Nodup)

private theorem checkShape_sound {r : Row} (h : checkShape r = true) : Valid r := by
  obtain ⟨hs, hn⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc, hsub, hinj⟩ := of_decide_eq_true hs
  have hnodup : ((List.finRange 6).flatMap (usedEdges r)).Nodup := of_decide_eq_true hn
  have hpair := List.pairwise_iff_getElem.mp (List.pairwise_flatMap.mp hnodup).2
  have before (j k : Fin 6) (hj : j < k) :
      ∀ x ∈ usedEdges r j, ∀ y ∈ usedEdges r k, x ≠ y := by
    simpa using hpair j.val k.val (by simp) (by simp) hj
  refine ⟨hc, hsub, hinj, fun j k hjk i hi x hx he => ?_⟩
  have he' := congrArg (edgeIndex (n := 8)) he
  have h₁ := mem_usedEdges r j i hi
  have h₂ := mem_usedEdges r k x hx
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact before j k hlt _ h₁ _ h₂ he'
  · exact before k j hgt _ h₂ _ h₁ he'.symm

/-- The row word contains a mask, a placement and a color bit for each link. -/
def decodeWitness (w : Nat) : Row :=
  decode (w % 2 ^ 36) (w / 2 ^ 36 % 2 ^ 108) (w / 2 ^ 144)

private def rowCube (r : Row) : List (Nat × Bool) :=
  (List.finRange 6).flatMap fun j =>
    ((List.finRange 6).filter fun i => i ∈ r.masks j).map fun i =>
      (edgeIndex (placedEdge (r.place j) i), r.color j)

private theorem fits_of_cube {r : Row} {v : Nat → Bool}
    (h : ∀ entry ∈ rowCube r, v entry.1 = entry.2) :
    Fits (v ∘ edgeIndex) r := by
  intro j i hi
  apply h (edgeIndex (placedEdge (r.place j) i), r.color j)
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_map.mpr
    ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hi⟩, rfl⟩⟩

def checkWitness (mask word : Nat) : Bool :=
  let r := decodeWitness word
  checkShape r && (rowCube r).all (fun (i, b) => mask.testBit i == b)

private theorem cycle_step_ne : ∀ i : Fin 6, i ≠ i + 1 := by decide

private theorem readout_relabels {c d : Coloring 8} {r : Row}
    (h : Relabels c d) (hv : Valid r) (hf : Fits d r) : HasChain c := by
  obtain ⟨p, swap, hp⟩ := h
  let s : Row := ⟨r.masks, fun j => p.symm ∘ r.place j, fun j => r.color j ^^ swap⟩
  apply row_sound (r := s)
  · refine ⟨hv.1, hv.2.1, fun j => p.symm.injective.comp (hv.2.2.1 j), ?_⟩
    intro j k hjk i hi x hx he
    have he' := congrArg (Sym2.map p) he
    apply hv.2.2.2 j k hjk i hi x hx
    simpa [placedEdge, s] using he'
  · intro j i hi
    have hn := (p.symm.injective.comp (hv.2.2.1 j)).ne (cycle_step_ne i)
    have h := hp (s.place j i) (s.place j (i + 1)) hn
    have hfit : d s(r.place j i, r.place j (i + 1)) = r.color j := hf j i hi
    simpa [s, hfit, placedEdge] using h

/-- A verified witness can be transported to every coloring related to its catalog entry. -/
theorem checkWitness_sound {c : Coloring 8} {mask word : Nat}
    (h : checkWitness mask word = true) (hr : Relabels c (packedColoring 8 mask)) :
    HasChain c := by
  obtain ⟨hs, hc⟩ := Bool.and_eq_true_iff.mp h
  apply readout_relabels hr (checkShape_sound hs)
  apply fits_of_cube (v := mask.testBit)
  intro e he
  simpa using List.all_eq_true.mp hc e he

end YoshidaCycleProbe
