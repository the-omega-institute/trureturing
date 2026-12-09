/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Match two-row preorder polytope vertices with isomorphism classes of graded posets. -/

import D5.S3.Combinatorics.Poset.PreorderPolytope.VertexWords
import D5.S3.Combinatorics.Poset.PreorderPolytope.RemarkPosets

namespace ClarkeDavisHigashitani

private def letterEquiv : Symbol ≃ Letter where
  toFun
    | .B => .B
    | .U => .U
    | .L => .L
    | .X => .X
    | .D => .D
  invFun
    | .B => .B
    | .U => .U
    | .L => .L
    | .X => .X
    | .D => .D
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

private def columnState : Bool → State
  | false => .S
  | true => .A

private theorem accept_iff_wordAccepted (state : Bool) (w : List Symbol) :
    Accept state w ↔ wordAccepted (columnState state) (w.map letterEquiv) := by
  induction w generalizing state with
  | nil => cases state <;> simp [Accept, wordAccepted, columnState]
  | cons a w ih =>
    cases a <;> cases state <;>
      simp [Accept, wordAccepted, columnState, letterEquiv, ih false, ih true]

private def columnWordEquiv (n : ℕ) : Words n ≃ TerminalWords n where
  toFun w := ⟨w.val.map letterEquiv, by simpa using w.property.1,
    (accept_iff_wordAccepted false w.val).mp w.property.2⟩
  invFun w := ⟨w.val.map letterEquiv.symm, by simpa using w.property.1, by
    apply (accept_iff_wordAccepted false _).mpr
    simpa [List.map_map, Function.comp_def] using w.property.2⟩
  left_inv w := by
    apply Subtype.ext
    simp [List.map_map, Function.comp_def]
  right_inv w := by
    apply Subtype.ext
    simp [List.map_map, Function.comp_def]

/-- The direct bijection in Clarke–Davis–Higashitani, Remark 4.4. -/
noncomputable def vertexPosetEquiv (n : ℕ) :
    ↥(Set.extremePoints ℝ (Q : Set ((Fin n × Fin 2) → ℝ))) ≃
      Quotient (RemarkPoset.orderIsoSetoid n) :=
  (vertexWordEquiv n).trans ((columnWordEquiv n).trans (wordsRemarkPosetsEquiv n))

end ClarkeDavisHigashitani
