/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/RemarkPosets
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/RemarkPosets
   mirror-E: none(waiver:symbolic-preorder-polytope-proof)
   anchors: []
   utility: none
   digest: Identify graded posets up to isomorphism with cover tables up to relabeling. -/

import D5.S3.Combinatorics.Poset.PreorderPolytope.LayerIsomorphism
import Mathlib.Data.Quot

namespace ClarkeDavisHigashitani

namespace Column

noncomputable def ofPredicate (p : Bool → Prop) : Column := by
  classical
  exact if p false then if p true then .full else .zero else .one

theorem mem_ofPredicate {p : Bool → Prop} (hp : ∃ b, p b) (b : Bool) :
    b ∈ (ofPredicate p).vertices ↔ p b := by
  classical
  by_cases h0 : p false
  · by_cases h1 : p true <;> cases b <;> simp [ofPredicate, h0, h1, vertices]
  · have h1 : p true := by
      obtain ⟨a, ha⟩ := hp
      cases a
      · contradiction
      · exact ha
    cases b <;> simp [ofPredicate, h0, h1, vertices]

end Column

namespace CoverDiagram

def ofRankFunction : {n : Nat} → (Fin n → Cover) → CoverDiagram n
  | 0, _ => .nil
  | _ + 1, f => .cons (f 0) (ofRankFunction (f ∘ Fin.succ))

@[simp] theorem atRank_ofRankFunction (f : Fin n → Cover) (i : Fin n) :
    (ofRankFunction f).atRank i = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [ofRankFunction, atRank, ih, Function.comp_def]

end CoverDiagram

namespace RemarkRanks

variable {α : Type*} [PartialOrder α] [Finite α] {n : Nat} (R : RemarkRanks n α)

noncomputable def fiberLabel (i : Fin (n + 1)) :
    {x : α // R.rank x = i.val + 1} ≃ Bool :=
  Classical.choice (R.two_at_rank i)

noncomputable def labelToVertex : Vertex n → α
  | none => R.minimum
  | some (i, b) => ((R.fiberLabel i).symm b).val

omit [Finite α] in
@[simp] theorem rank_labelToVertex (v : Vertex n) : R.rank (R.labelToVertex v) = v.rank := by
  rcases v with _ | ⟨i, b⟩
  · exact R.rank_minimum
  · exact ((R.fiberLabel i).symm b).property

omit [Finite α] in
private theorem labelToVertex_injective : Function.Injective R.labelToVertex := by
  intro v w h
  have hr : v.rank = w.rank :=
    (R.rank_labelToVertex v).symm.trans ((congrArg R.rank h).trans (R.rank_labelToVertex w))
  cases v with
  | none =>
    cases w with
    | none => rfl
    | some p =>
      change 0 = p.1.val + 1 at hr
      omega
  | some p =>
    cases w with
    | none =>
      change p.1.val + 1 = 0 at hr
      omega
    | some q =>
      obtain ⟨i, a⟩ := p
      obtain ⟨j, b⟩ := q
      change i.val + 1 = j.val + 1 at hr
      obtain rfl : i = j := Fin.ext (by omega)
      have hm : (R.fiberLabel i).symm a = (R.fiberLabel i).symm b := Subtype.ext h
      rw [(R.fiberLabel i).symm.injective hm]

noncomputable def vertexToLabel (x : α) : Vertex n :=
  if hx : R.rank x = 0 then none
  else
    let i : Fin (n + 1) := ⟨R.rank x - 1, by have := R.rank_le x; omega⟩
    have hi : R.rank x = i.val + 1 := by
      change R.rank x = (R.rank x - 1) + 1
      omega
    some (i, R.fiberLabel i ⟨x, hi⟩)

private theorem labelToVertex_vertexToLabel (x : α) :
    R.labelToVertex (R.vertexToLabel x) = x := by
  unfold vertexToLabel
  split
  · rename_i hx
    exact (R.rank_zero_iff.mp hx).symm
  · simp [labelToVertex]

noncomputable def labelEquiv : Vertex n ≃ α where
  toFun := R.labelToVertex
  invFun := R.vertexToLabel
  left_inv v := R.labelToVertex_injective (R.labelToVertex_vertexToLabel (R.labelToVertex v))
  right_inv := R.labelToVertex_vertexToLabel

@[simp] theorem labelEquiv_apply (v : Vertex n) : R.labelEquiv v = R.labelToVertex v := rfl

theorem exists_covBy_below {x : α} (hx : x ≠ R.minimum) : ∃ y, y ⋖ x := by
  classical
  let _ : LocallyFiniteOrder α := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  rcases (le_iff_reflTransGen_covBy.mp (R.minimum_le x)).cases_tail with h | ⟨y, _, hc⟩
  · contradiction
  · exact ⟨y, hc⟩

private theorem predecessor_on_previous_rank (i : Fin n) (b : Bool) :
    ∃ a : Bool, R.labelToVertex (some (i.castSucc, a)) ⋖ R.labelToVertex (some (i.succ, b)) := by
  let x := R.labelToVertex (some (i.succ, b))
  have hxr : R.rank x = i.val + 2 := R.rank_labelToVertex _
  have hx : x ≠ R.minimum := by
    intro he
    rw [he, R.rank_minimum] at hxr
    omega
  obtain ⟨y, hy⟩ := R.exists_covBy_below hx
  have hyl := R.rank_covBy hy
  have hyr : R.rank y = i.castSucc.val + 1 := by
    change R.rank y = i.val + 1
    omega
  refine ⟨R.fiberLabel i.castSucc ⟨y, hyr⟩, ?_⟩
  change ((R.fiberLabel i.castSucc).symm (R.fiberLabel i.castSucc ⟨y, hyr⟩)).val ⋖ x
  rw [Equiv.symm_apply_apply]
  exact hy

noncomputable def extractCover (i : Fin n) : Cover :=
  let column (b : Bool) := Column.ofPredicate
    (fun a => R.labelToVertex (some (i.castSucc, a)) ⋖ R.labelToVertex (some (i.succ, b)))
  (column false, column true)

/-- Read each of the consecutive-rank cover matrices in arbitrarily
chosen Bool coordinates for its layers. -/
noncomputable def toDiagram : CoverDiagram n :=
  CoverDiagram.ofRankFunction R.extractCover

theorem mem_extractCover_iff (i : Fin n) (a b : Bool) :
    a ∈ ((R.extractCover i).column b).vertices ↔
      R.labelToVertex (some (i.castSucc, a)) ⋖ R.labelToVertex (some (i.succ, b)) := by
  cases b
  · exact Column.mem_ofPredicate (R.predecessor_on_previous_rank i false) a
  · exact Column.mem_ofPredicate (R.predecessor_on_previous_rank i true) a

theorem edge_toDiagram_iff (v w : Vertex n) :
    Vertex.Edge R.toDiagram v w ↔ R.labelToVertex v ⋖ R.labelToVertex w := by
  cases w with
  | none =>
    cases v <;> exact iff_of_false (by intro h; contradiction) (fun h => h.1.not_ge (R.minimum_le _))
  | some w =>
    obtain ⟨j, b⟩ := w
    cases v with
    | none =>
      change j = 0 ↔ R.minimum ⋖ R.labelToVertex (some (j, b))
      have hr : R.rank (R.labelToVertex (some (j, b))) = j.val + 1 := R.rank_labelToVertex _
      constructor
      · rintro rfl
        exact R.covBy_of_lt_of_rank
          (lt_of_le_of_ne (R.minimum_le _) (by
            intro e
            rw [← e, R.rank_minimum] at hr
            omega))
          (by rw [hr, R.rank_minimum]; rfl)
      · intro h
        have hstep := R.rank_covBy h
        rw [hr, R.rank_minimum] at hstep
        exact Fin.ext (by simpa using Nat.succ.inj hstep)
    | some v =>
      obtain ⟨i, a⟩ := v
      constructor
      · rintro ⟨k, rfl, rfl, hm⟩
        exact (R.mem_extractCover_iff k a b).1
          (by simpa only [toDiagram, CoverDiagram.atRank_ofRankFunction] using hm)
      · intro h
        have hstep := R.rank_covBy h
        rw [R.rank_labelToVertex, R.rank_labelToVertex] at hstep
        change j.val + 1 = (i.val + 1) + 1 at hstep
        let k : Fin n := ⟨i.val, by have := j.isLt; omega⟩
        have hi : k.castSucc = i := Fin.ext rfl
        have hj : k.succ = j := Fin.ext (by change i.val + 1 = j.val; omega)
        refine ⟨k, hi, hj, ?_⟩
        rw [toDiagram, CoverDiagram.atRank_ofRankFunction, R.mem_extractCover_iff, hi, hj]
        exact h

/-- Recover the entire order from the consecutive-rank covers. -/
noncomputable def diagramIso : DiagramOrder R.toDiagram ≃o α :=
  orderIsoOfCovers ((DiagramOrder.labeled R.toDiagram).symm.trans R.labelEquiv)
    (fun v w => (R.edge_toDiagram_iff v.vertex w.vertex).symm.trans DiagramOrder.covBy_iff_edge.symm)

end RemarkRanks

/-- Finite posets with the ranks specified in the paper. The quotient
relation will identify them by their underlying order alone. -/
structure RemarkPoset (n : Nat) where
  Carrier : Type
  [order : PartialOrder Carrier]
  [finite : Finite Carrier]
  grading : RemarkRanks n Carrier

attribute [instance] RemarkPoset.order RemarkPoset.finite

namespace RemarkPoset

def orderIsoSetoid (n : Nat) : Setoid (RemarkPoset n) where
  r p q := Nonempty (p.Carrier ≃o q.Carrier)
  iseqv := {
    refl p := ⟨OrderIso.refl p.Carrier⟩
    symm := by rintro p q ⟨f⟩; exact ⟨f.symm⟩
    trans := by rintro p q r ⟨f⟩ ⟨g⟩; exact ⟨f.trans g⟩ }

def fromDiagram (d : CoverDiagram n) : RemarkPoset n where
  Carrier := DiagramOrder d
  grading := DiagramOrder.remarkRanks d

noncomputable def coverClassesEquiv (n : Nat) :
    Quotient (CoverDiagram.layerSetoid .S n) ≃ Quotient (orderIsoSetoid n) where
  toFun := Quotient.map fromDiagram (fun {d e} h => (DiagramOrder.equivalent_iff_iso d e).1 h)
  invFun := Quotient.map (fun p => p.grading.toDiagram) (by
    intro p q h
    obtain ⟨f⟩ : Nonempty (p.Carrier ≃o q.Carrier) := h
    exact (DiagramOrder.equivalent_iff_iso _ _).2
      ⟨(p.grading.diagramIso.trans f).trans q.grading.diagramIso.symm⟩)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro d
    exact Quotient.sound ((DiagramOrder.equivalent_iff_iso _ _).2
      ⟨(fromDiagram d).grading.diagramIso⟩)
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro p
    exact Quotient.sound (show Nonempty (DiagramOrder p.grading.toDiagram ≃o p.Carrier) from
      ⟨p.grading.diagramIso⟩)

end RemarkPoset

/-- The full poset endpoint of the registered word exchange. -/
noncomputable def wordsRemarkPosetsEquiv (n : Nat) :
    TerminalWords n ≃ Quotient (RemarkPoset.orderIsoSetoid n) :=
  (wordsCoverClassesEquiv n).trans (RemarkPoset.coverClassesEquiv n)

theorem word_roundtrip (n : Nat) (w : TerminalWords n) :
    (wordsRemarkPosetsEquiv n).symm (wordsRemarkPosetsEquiv n w) = w :=
  (wordsRemarkPosetsEquiv n).left_inv w

theorem poset_roundtrip (n : Nat) (p : Quotient (RemarkPoset.orderIsoSetoid n)) :
    wordsRemarkPosetsEquiv n ((wordsRemarkPosetsEquiv n).symm p) = p :=
  (wordsRemarkPosetsEquiv n).right_inv p

end ClarkeDavisHigashitani
