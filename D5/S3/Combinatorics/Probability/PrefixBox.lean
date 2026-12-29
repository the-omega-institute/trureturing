/- GID: D5/S3/Combinatorics/Probability/PrefixBox
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/PrefixBox
   mirror-E: none(waiver:exact-categorical-multichannel-incidence)
   anchors: []
   utility: none
   digest: Distinct integral prefix vectors in a finite coordinate box bound the number of prefixes. -/
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.PrefixBox

/-- If projected integral prefix vectors are pairwise distinct and lie in the
same coordinate box, the number of prefixes is bounded solely by rank and width. -/
theorem prefix_box_bound {n r B : ℕ} (p : Fin n → Fin r → ℤ)
    (h : Function.Injective p)
    (hb : ∀ i j, -(B : ℤ) ≤ p i j ∧ p i j ≤ B) :
    n ≤ (2*B+1)^r := by
  let f : Fin n → Fin r → Fin (2*B+1) := fun i j =>
    ⟨(p i j + B).toNat, by
      have H := hb i j
      omega⟩
  have hf : Function.Injective f := by
    intro i k h0
    apply h
    funext j
    have H := congrFun h0 j
    have he := congrArg Fin.val H
    change (p i j + B).toNat = (p k j + B).toNat at he
    have hi := (hb i j).1
    have hk := (hb k j).1
    omega
  have hh := Fintype.card_le_of_injective f hf
  simpa using hh

end D5.S3.Combinatorics.Probability.PrefixBox
