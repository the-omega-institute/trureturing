/- GID: D5/S3/Algebra/KObstruction
   generality: G
   mirror-B: D5/B/S3/Algebra/KObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Card]
   utility: none
   digest: A total K-law collapses an associative or finite application carrier to one element. -/

import Mathlib.Data.Fintype.Card

namespace D5.S3.Algebra.KObstruction
universe u

/-- An associative total operation admits a K-combinator exactly when its
carrier has one element. -/
theorem associative_k_iff {α : Type u} (app : α → α → α)
    (assoc : ∀ x y z, app (app x y) z = app x (app y z)) :
    (∃ k, ∀ x y, app (app k x) y = x) ↔ Nonempty α ∧ Subsingleton α := by
  constructor
  · rintro ⟨k, hk⟩
    have leftZero (x y : α) : app x y = x :=
      calc
        app x y = app (app (app k x) k) y := congrArg (fun z => app z y) (hk x k).symm
        _ = app (app k x) (app k y) := assoc (app k x) k y
        _ = x := hk x (app k y)
    have eqK (x : α) : x = k :=
      calc
        x = app (app k x) k := (hk x k).symm
        _ = app k k := congrArg (fun z => app z k) (leftZero k x)
        _ = k := leftZero k k
    exact ⟨⟨k⟩, ⟨fun x y => (eqK x).trans (eqK y).symm⟩⟩
  · rintro ⟨⟨k⟩, hs⟩
    exact ⟨k, fun _ _ => hs.elim _ _⟩

/-- Finite total application admits a K-combinator exactly when its carrier
has one element. Associativity is unnecessary. -/
theorem finite_k_iff {α : Type u} [Finite α] (app : α → α → α) :
    (∃ k, ∀ x y, app (app k x) y = x) ↔ Nonempty α ∧ Subsingleton α := by
  constructor
  · rintro ⟨k, hk⟩
    have inj : Function.Injective (app k) := by
      intro x y h
      exact (hk x k).symm.trans ((congrArg (fun z => app z k) h).trans (hk y k))
    obtain ⟨q, hq⟩ := Finite.surjective_of_injective inj k
    have constant (x : α) : app k x = q :=
      (congrArg (fun z => app z x) hq).symm.trans (hk q x)
    exact ⟨⟨k⟩, ⟨fun x y => inj ((constant x).trans (constant y).symm)⟩⟩
  · rintro ⟨⟨k⟩, hs⟩
    exact ⟨k, fun _ _ => hs.elim _ _⟩

end D5.S3.Algebra.KObstruction
