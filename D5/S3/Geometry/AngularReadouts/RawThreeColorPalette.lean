/- GID: D5/S3/Geometry/AngularReadouts/RawThreeColorPalette
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RawThreeColorPalette
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With the hub color fixed, proper colorings of the five-clique join split into an ordered five-color palette and one original three-coloring. -/
import D5.S3.Geometry.AngularReadouts.FixedSlotThreeColor
import Mathlib.Data.Fintype.CardEmbedding

namespace D5.S3.Geometry.AngularReadouts.RawThreeColorPalette
open FixedSlotThreeColor
set_option autoImplicit false
variable {n : ℕ}

abbrev Inner (n : ℕ) := Fin n ⊕ Fin 5
abbrev Shade := {x : Fin 9 // x ≠ 1}
abbrev Palette := Fin 5 ↪ Shade
def innerEdges (es : List (Fin n × Fin n)) := augmentWith 5 (List.finRange n) es
abbrev Valid {V C : Type} (es : List (V × V)) (c : V → C) := ∀ e ∈ es, c e.1 ≠ c e.2
abbrev Three (es : List (Fin n × Fin n)) := {c : Fin n → Fin 3 // Valid es c}
abbrev Lift (es : List (Fin n × Fin n)) := {c : Inner n → Shade // Valid (innerEdges es) c}

theorem palette_count : Fintype.card Palette=6720 := by
  rw [Fintype.card_embedding_eq,show Fintype.card Shade=8 by decide,Fintype.card_fin]
  decide

private def used (p : Palette) := Finset.univ.image p
private noncomputable def number (p : Palette) : ↥((used p)ᶜ : Finset Shade) ≃ Fin 3 :=
  Finset.equivFinOfCardEq (by
    rw [Finset.card_compl,show (used p).card=5 by simp [used,Finset.card_image_of_injective _ p.injective]]
    decide)

private theorem free {p : Palette} {x : Shade} : x∈(used p)ᶜ ↔ ∀ i, x ≠ p i := by
  simp [used,eq_comm]

private theorem valid (es : List (Fin n × Fin n)) (c : Inner n → Shade) :
    Valid (innerEdges es) c ↔ Valid es (c ∘ Sum.inl) ∧
      (∀ v i, c (.inl v) ≠ c (.inr i)) ∧ Function.Injective (fun i => c (.inr i)) := by
  simpa [Valid,innerEdges] using restrictions (k:=5) (List.finRange n) es c

private noncomputable def paint (es : List (Fin n × Fin n)) (p : Palette) (a : Three es) : Lift es := by
  let f : Inner n → Shade := Sum.elim (fun v => ((number p).symm (a.val v)).val) p
  refine ⟨f,(valid es f).mpr ⟨?_,?_,p.injective⟩⟩
  · exact fun e he eq => a.property e he ((number p).symm.injective (Subtype.ext eq))
  · exact fun v => free.mp ((number p).symm (a.val v)).property

noncomputable def palettes (es : List (Fin n × Fin n)) : Palette × Three es ≃ Lift es :=
  Equiv.ofBijective (fun a => paint es a.1 a.2) (by
    constructor
    · rintro ⟨p,a⟩ ⟨q,b⟩ eq
      have same := congrArg Subtype.val eq
      have pq : p=q := DFunLike.ext _ _ (fun i => congrFun same (.inr i))
      subst q
      have ab : a=b := by
        apply Subtype.ext
        funext v
        exact (number p).symm.injective (Subtype.ext (congrFun same (.inl v)))
      rw [ab]
    · intro c
      obtain ⟨old,cross,inj⟩ := (valid es c.val).mp c.property
      let p : Palette := ⟨fun i => c.val (.inr i),inj⟩
      let residue (v : Fin n) : ↥((used p)ᶜ : Finset Shade) := ⟨c.val (.inl v),free.mpr (cross v)⟩
      let a : Three es := ⟨fun v => number p (residue v),fun e he eq =>
        old e he (congrArg Subtype.val ((number p).injective eq))⟩
      refine ⟨(p,a),Subtype.ext (funext ?_)⟩
      intro j
      cases j with
      | inl v => exact congrArg Subtype.val ((number p).symm_apply_apply (residue v))
      | inr => rfl)

open scoped Classical in
theorem count (es : List (Fin n × Fin n)) :
    Nat.card (Lift es)=6720*Nat.card (Three es) := by
  rw [← Nat.card_congr (palettes es),Nat.card_prod,Nat.card_eq_fintype_card (α:=Palette),palette_count]

end D5.S3.Geometry.AngularReadouts.RawThreeColorPalette
