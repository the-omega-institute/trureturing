/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/LayerIsomorphism
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/LayerIsomorphism
   mirror-E: none(waiver:symbolic-preorder-polytope-proof)
   anchors: []
   utility: none
   digest: Characterize order isomorphism by independent relabeling of the layers. -/

import D5.S3.Combinatorics.Poset.PreorderPolytope.RankSpecification

/-! Characterize order isomorphism by independent relabeling of the layers. -/

namespace ClarkeDavisHigashitani

namespace Vertex

private theorem xor_cancel (a b : Bool) : ((a ^^ b) ^^ b) = a := by
  cases a <;> cases b <;> rfl

def flipLabels (flip : Fin (n + 1) → Bool) : Vertex n → Vertex n
  | none => none
  | some (i, b) => some (i, b ^^ flip i)

theorem flipLabels_twice (flip : Fin (n + 1) → Bool) (v : Vertex n) :
    flipLabels flip (flipLabels flip v) = v := by
  cases v with
  | none => rfl
  | some p =>
    obtain ⟨i, b⟩ := p
    exact congrArg (fun b => some (i, b)) (xor_cancel b (flip i))

theorem edge_flip_iff {d e : CoverDiagram n} (flip : Fin (n + 1) → Bool)
    (h : ∀ i : Fin n, e.atRank i = (d.atRank i).relabel (flip i.castSucc) (flip i.succ))
    (v w : Vertex n) :
    Edge e (flipLabels flip v) (flipLabels flip w) ↔ Edge d v w := by
  cases v with
  | none =>
    cases w with
    | none => rfl
    | some p => obtain ⟨i, b⟩ := p; rfl
  | some p =>
    obtain ⟨i, a⟩ := p
    cases w with
    | none => rfl
    | some p =>
      obtain ⟨j, b⟩ := p
      constructor
      · rintro ⟨k, rfl, rfl, hm⟩
        exact (edge_between_iff d k a b).2
          ((Cover.mem_relabel_iff _ _ _ _ _).1 (h k ▸ hm))
      · rintro ⟨k, rfl, rfl, hm⟩
        exact (edge_between_iff e k (a ^^ flip k.castSucc) (b ^^ flip k.succ)).2
          ((h k).symm ▸ (Cover.mem_relabel_iff _ _ _ _ _).2 hm)

end Vertex

namespace DiagramOrder

noncomputable def isoOfFlips {d e : CoverDiagram n} (flip : Fin (n + 1) → Bool)
    (h : ∀ i : Fin n, e.atRank i = (d.atRank i).relabel (flip i.castSucc) (flip i.succ)) :
    DiagramOrder d ≃o DiagramOrder e :=
  orderIsoOfCovers
    { toFun := fun x => ⟨Vertex.flipLabels flip x.vertex⟩
      invFun := fun y => ⟨Vertex.flipLabels flip y.vertex⟩
      left_inv := fun x => by
        cases x with
        | mk v => exact congrArg DiagramOrder.mk (Vertex.flipLabels_twice flip v)
      right_inv := fun y => by
        cases y with
        | mk v => exact congrArg DiagramOrder.mk (Vertex.flipLabels_twice flip v) }
    (fun x y => covBy_iff_edge.trans
      ((Vertex.edge_flip_iff flip h x.vertex y.vertex).trans covBy_iff_edge.symm))

@[simp] theorem isoOfFlips_vertex {d e : CoverDiagram n} (flip : Fin (n + 1) → Bool)
    (h : ∀ i : Fin n, e.atRank i = (d.atRank i).relabel (flip i.castSucc) (flip i.succ))
    (v : Vertex n) :
    (isoOfFlips flip h (⟨v⟩ : DiagramOrder d)).vertex = Vertex.flipLabels flip v := rfl

theorem flips_of_iso {d e : CoverDiagram n} (f : DiagramOrder d ≃o DiagramOrder e) :
    ∃ flip : Fin (n + 1) → Bool,
      (∀ v : Vertex n, (f (⟨v⟩ : DiagramOrder d)).vertex = Vertex.flipLabels flip v) ∧
      ∀ i : Fin n, e.atRank i = (d.atRank i).relabel (flip i.castSucc) (flip i.succ) := by
  let φ (v : Vertex n) := (f (⟨v⟩ : DiagramOrder d)).vertex
  have hφ : Function.Injective φ := by
    intro v w h
    exact congrArg DiagramOrder.vertex (f.injective (congrArg DiagramOrder.mk h))
  have hr (v : Vertex n) : (φ v).rank = v.rank :=
    (remarkRanks d).rank_iso (remarkRanks e) f ⟨v⟩
  have hroot : φ none = none := by
    rcases hp : φ none with _ | ⟨i, b⟩
    · rfl
    · have h := hr none
      rw [hp] at h
      change i.val + 1 = 0 at h
      omega
  have hlayer (i : Fin (n + 1)) (b : Bool) : ∃ a : Bool, φ (some (i, b)) = some (i, a) := by
    have h := hr (some (i, b))
    rcases hp : φ (some (i, b)) with _ | ⟨j, a⟩
    · rw [hp] at h
      change 0 = i.val + 1 at h
      omega
    · rw [hp] at h
      change j.val + 1 = i.val + 1 at h
      obtain rfl : j = i := Fin.ext (by omega)
      exact ⟨a, rfl⟩
  let flip (i : Fin (n + 1)) := (hlayer i false).choose
  have hfalse (i : Fin (n + 1)) : φ (some (i, false)) = some (i, flip i) :=
    (hlayer i false).choose_spec
  have htrue (i : Fin (n + 1)) : φ (some (i, true)) = some (i, true ^^ flip i) := by
    obtain ⟨a, ha⟩ := hlayer i true
    have hne : a ≠ flip i := by
      intro heq
      rw [heq, ← hfalse] at ha
      cases hφ ha
    have hb : a = (true ^^ flip i) := by
      cases hflip : flip i <;> cases a <;> simp_all
    rw [ha, hb]
  have hact (v : Vertex n) : φ v = Vertex.flipLabels flip v := by
    rcases v with _ | ⟨i, b⟩
    · exact hroot
    · cases b
      · simpa [Vertex.flipLabels] using hfalse i
      · exact htrue i
  refine ⟨flip, hact, ?_⟩
  intro i
  apply Cover.eq_of_column_mem_iff
  intro a b
  have hc :
      Vertex.Edge e (Vertex.flipLabels flip (some (i.castSucc, a ^^ flip i.castSucc)))
        (Vertex.flipLabels flip (some (i.succ, b ^^ flip i.succ))) ↔
      Vertex.Edge d (some (i.castSucc, a ^^ flip i.castSucc))
        (some (i.succ, b ^^ flip i.succ)) := by
    rw [← hact, ← hact, ← covBy_iff_edge (d := e), ← covBy_iff_edge (d := d)]
    exact orderIso_covBy_iff f
  rw [show Vertex.flipLabels flip (some (i.castSucc, a ^^ flip i.castSucc)) =
        some (i.castSucc, a) from Vertex.flipLabels_twice flip (some (i.castSucc, a)),
      show Vertex.flipLabels flip (some (i.succ, b ^^ flip i.succ)) =
        some (i.succ, b) from Vertex.flipLabels_twice flip (some (i.succ, b)),
      Vertex.edge_between_iff, Vertex.edge_between_iff] at hc
  have hm := Cover.mem_relabel_iff (d.atRank i) (flip i.castSucc) (flip i.succ)
      (a ^^ flip i.castSucc) (b ^^ flip i.succ)
  simp only [Vertex.xor_cancel] at hm
  exact hc.trans hm.symm

theorem equivalent_iff_iso (d e : CoverDiagram n) :
    CoverDiagram.Equivalent .S d e ↔ Nonempty (DiagramOrder d ≃o DiagramOrder e) := by
  constructor
  · rintro ⟨lower, upper, _, h⟩
    obtain ⟨flip, _, _, h⟩ := CoverDiagram.relabels_iff.1 h
    exact ⟨isoOfFlips flip h⟩
  · rintro ⟨f⟩
    obtain ⟨flip, _, h⟩ := flips_of_iso f
    exact ⟨flip 0, flip (Fin.last n), Or.inr rfl, CoverDiagram.relabels_iff.2 ⟨flip, rfl, rfl, h⟩⟩

/-- S detects an actual order automorphism of the whole truncation
interchanging its two highest-rank vertices. -/
theorem stateS_iff_top_automorphism (d : CoverDiagram n) :
    CoverDiagram.finalState .S d = .S ↔
      ∃ f : DiagramOrder d ≃o DiagramOrder d, ∀ b : Bool,
        (f (⟨some (Fin.last n, b)⟩ : DiagramOrder d)).vertex = some (Fin.last n, !b) := by
  have hState : CoverDiagram.TopSwap .S d true ↔ CoverDiagram.finalState .S d = .S := by
    rw [CoverDiagram.topSwap_iff]
    simp [Allowed]
  rw [← hState]
  constructor
  · rintro ⟨lower, _, h⟩
    obtain ⟨flip, _, htop, he⟩ := CoverDiagram.relabels_iff.1 h
    refine ⟨isoOfFlips flip he, fun b => ?_⟩
    simp only [isoOfFlips_vertex, Vertex.flipLabels, htop]
    cases b <;> rfl
  · rintro ⟨f, hf⟩
    obtain ⟨flip, hact, he⟩ := flips_of_iso f
    have htop : flip (Fin.last n) = true := by
      have h := (hact (some (Fin.last n, false))).symm.trans (hf false)
      simpa [Vertex.flipLabels] using h
    exact ⟨flip 0, Or.inr rfl, CoverDiagram.relabels_iff.2 ⟨flip, rfl, htop, he⟩⟩

/-- In A, every order automorphism fixes each of the two top vertices. -/
theorem stateA_iff_top_fixed (d : CoverDiagram n) :
    CoverDiagram.finalState .S d = .A ↔
      ∀ (f : DiagramOrder d ≃o DiagramOrder d) (b : Bool),
        (f (⟨some (Fin.last n, b)⟩ : DiagramOrder d)).vertex = some (Fin.last n, b) := by
  constructor
  · intro ha f b
    obtain ⟨flip, hact, he⟩ := flips_of_iso f
    have hb : flip (Fin.last n) = false := by
      have hs : CoverDiagram.TopSwap .S d (flip (Fin.last n)) :=
        ⟨flip 0, Or.inr rfl, CoverDiagram.relabels_iff.2 ⟨flip, rfl, rfl, he⟩⟩
      simpa [ha, Allowed] using (CoverDiagram.topSwap_iff ..).1 hs
    simpa [Vertex.flipLabels, hb] using hact (some (Fin.last n, b))
  · intro hf
    cases h : CoverDiagram.finalState .S d with
    | A => rfl
    | S =>
      obtain ⟨f, hs⟩ := (stateS_iff_top_automorphism d).1 h
      have he := (hf f false).symm.trans (hs false)
      cases he

end DiagramOrder

end ClarkeDavisHigashitani
