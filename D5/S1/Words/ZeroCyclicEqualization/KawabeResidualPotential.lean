/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeResidualPotential
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeResidualPotential
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Position-labelled binary word alignments and their integral residual potentials. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import D5.S1.Words.ZeroCyclicEqualization.IntegralResidualPotential
import D5.S1.Words.ZeroCyclicEqualization.KawabeCyclicGapOrder
import Mathlib.Logic.Equiv.Fin.Rotate

set_option autoImplicit false

open Finset IntegralResidual
open D5.S1.Words.AssociatedMersenne.CircularWords (cycAdd)

namespace Kawabe.CyclicGapOrder

variable {n : ℕ}

/-- Each original position supplies one label, with the tail read in the shifted
gap coordinates of the second word. For paper offset `r`, the shift is `-r` modulo `w`. -/
def positionGraph (w : ℕ) [NeZero w] (u v : Fin n → Bool) (shift : ℕ) :
    Graph (Fin w) (Fin n) where
  tail t := cycAdd (gapIndex w v t) shift
  head t := gapIndex w u t

private theorem label_selection {m w : ℕ} [NeZero w]
    {u v : Fin n → Bool} (labels : Fin m → Fin n)
    (hu : Function.Injective (gapIndex w u ∘ labels))
    (hv : Function.Injective (gapIndex w v ∘ labels)) :
    ∃ T : Finset (Fin n), T.card = m ∧ Set.InjOn (gapIndex w u) T ∧
      Set.InjOn (gapIndex w v) T := by
  have hl : Function.Injective labels := fun _ _ h => hu (congrArg (gapIndex w u) h)
  refine ⟨univ.image labels, by simp [card_image_of_injective _ hl], ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact congrArg labels (hu hab)
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact congrArg labels (hv hab)

/-- A full-range potential bounds common-one height differences by one.
A closing edge would force any two such heights to agree. -/
theorem commonOne_heights_of_extremal_potential {k : ℕ}
    {u v : Fin n → Bool} (shift : ℕ)
    (hu : weight u = k + 1) (hv : weight v = k + 1)
    {φ : Fin (k + 1) → ℤ} (hG : (positionGraph (k + 1) u v shift).StronglyConnected)
    (hφ : (positionGraph (k + 1) u v shift).UnitPotential φ)
    {s b : Fin (k + 1)} (hrange : φ b - φ s = (k : ℤ))
    {a z : Fin n} (hau : u a = true) (hav : v a = true)
    (hzu : u z = true) (hzv : v z = true) :
    |height u v z - height u v a| ≤ 1 ∧
      (∀ close : Fin n, (positionGraph (k + 1) u v shift).tail close = b →
        (positionGraph (k + 1) u v shift).head close = s →
        height u v z = height u v a) := by
  let G := positionGraph (k + 1) u v shift
  obtain ⟨order, labels, hstart, hend, hedges, _⟩ :=
    G.extremal_hamiltonian_order hG hφ (by simp) hrange
  have htail (i : Fin k) : G.tail (labels i) = order i.castSucc := (hedges i).1
  have hhead (i : Fin k) : G.head (labels i) = order i.succ := (hedges i).2
  have shift_injective_on_labels {m : ℕ} {label : Fin m → Fin n}
      (h : Function.Injective (G.tail ∘ label)) :
      Function.Injective (gapIndex (k + 1) v ∘ label) :=
    fun _ _ he => h (congrArg (fun x => cycAdd x shift) he)
  have huPath : Function.Injective (G.head ∘ labels) := by
    intro i j h
    exact Fin.succ_inj.mp (order.injective ((hhead i).symm.trans (h.trans (hhead j))))
  have hvPath : Function.Injective (G.tail ∘ labels) := by
    intro i j h
    exact Fin.castSucc_injective _ (order.injective ((htail i).symm.trans (h.trans (htail j))))
  obtain ⟨T, hT, hTU, hTV⟩ := label_selection (u := u) (v := v) labels
    huPath (shift_injective_on_labels hvPath)
  constructor
  · simpa [hT] using commonOne_height_bound hu hv hTU hTV hau hav hzu hzv
  · intro close hcloseTail hcloseHead
    change G.tail close = b at hcloseTail
    change G.head close = s at hcloseHead
    let cycleLabels : Fin (k + 1) → Fin n := Fin.lastCases close labels
    have hcycleTail (i : Fin (k + 1)) : G.tail (cycleLabels i) = order i := by
      induction i using Fin.lastCases with
      | last => simpa [cycleLabels, hend] using hcloseTail
      | cast i => simpa [cycleLabels] using htail i
    have hcycleHead (i : Fin (k + 1)) :
        G.head (cycleLabels i) = order (finRotate (k + 1) i) := by
      induction i using Fin.lastCases with
      | last => simpa [cycleLabels, finRotate_last, hstart] using hcloseHead
      | cast i =>
        have hstep : finRotate (k + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
        simpa [cycleLabels, hstep] using hhead i
    have huCycle : Function.Injective (G.head ∘ cycleLabels) := by
      intro i j h
      exact (finRotate (k + 1)).injective
        (order.injective ((hcycleHead i).symm.trans (h.trans (hcycleHead j))))
    have hvCycle : Function.Injective (G.tail ∘ cycleLabels) := by
      intro i j h
      exact order.injective ((hcycleTail i).symm.trans (h.trans (hcycleTail j)))
    obtain ⟨S, hS, hSU, hSV⟩ := label_selection (u := u) (v := v) cycleLabels
      huCycle (shift_injective_on_labels hvCycle)
    have h := commonOne_height_bound hu hv hSU hSV hau hav hzu hzv
    rw [hS, Nat.sub_self, Nat.cast_zero, abs_nonpos_iff] at h
    exact sub_eq_zero.mp h

end Kawabe.CyclicGapOrder
