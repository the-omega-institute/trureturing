/- GID: D5/S3/ConceptDynamics/Prediction/ParityToggleAgreement
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Prediction/ParityToggleAgreement
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: An unused bit that reverses parity pairs the matching and mismatching assignments. -/

import Mathlib.Data.Fintype.Card

namespace D5.S3.ConceptDynamics.Prediction.ParityToggleAgreement

set_option autoImplicit false

/-- A toggle that preserves the prediction and reverses the target pairs every correct
assignment with an incorrect assignment. For full parity, a flip of any unused bit does this. -/
theorem twice_agreement_card {Assignment : Type} [Fintype Assignment]
    (toggle : Assignment → Assignment) (involutive : Function.Involutive toggle)
    (predict target : Assignment → Bool)
    (preserves : ∀ x, predict (toggle x) = predict x)
    (reverses : ∀ x, target (toggle x) ≠ target x) :
    2 * (Finset.univ.filter (fun x => predict x = target x)).card = Fintype.card Assignment := by
  let agrees (x : Assignment) : Prop := predict x = target x
  have switched (x : Assignment) : agrees (toggle x) ↔ ¬ agrees x := by
    have flipped : target (toggle x) = !(target x) := by
      have h := reverses x
      cases hOld : target x <;> cases hNew : target (toggle x) <;> simp_all
    unfold agrees
    rw [preserves, flipped]
    cases predict x <;> cases target x <;> decide
  let _ : DecidablePred agrees := fun x => inferInstanceAs (Decidable (predict x = target x))
  have paired : (Finset.univ.filter agrees).card = (Finset.univ.filter (fun x => ¬ agrees x)).card := by
    refine Finset.card_bij' (fun x _ => toggle x) (fun x _ => toggle x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => (switched x).mp h hx
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (switched x).mpr hx
    · intro x _
      exact involutive x
    · intro x _
      exact involutive x
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Assignment)) agrees
  rw [← paired] at total
  change 2 * (Finset.univ.filter agrees).card = _
  rw [Finset.card_univ] at total
  omega

end D5.S3.ConceptDynamics.Prediction.ParityToggleAgreement
