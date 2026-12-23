/- GID: D5/S1/Words/PrefixWindowFibers
   generality: G
   mirror-B: D5/B/S1/Words/PrefixWindowFibers
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Every complete prefix of a finite word has a fiber freely indexed by its unread suffix. -/

import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Equiv.Fin.Basic

namespace D5.S1.Words.PrefixWindowFibers

def windowSplit {A : Type*} (k r : Nat) :
    (Fin (k + r) → A) ≃ (Fin k → A) × (Fin r → A) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def readPrefix {A : Type*} {k r : Nat} (s : Fin (k + r) → A) : Fin k → A :=
  fun i => s (Fin.castAdd r i)

theorem fiber_card (q k r : Nat) (c : Fin k → Fin q) :
    Nat.card {s : Fin (k + r) → Fin q // readPrefix s = c} = q ^ r := by
  let e := windowSplit (A := Fin q) k r
  let f : {s : Fin (k + r) → Fin q // readPrefix s = c} ≃ (Fin r → Fin q) :=
    { toFun := fun s => (e s.1).2
      invFun := fun g => ⟨e.symm (c,g), by
        change (e (e.symm (c,g))).1 = c
        simp⟩
      left_inv := fun s => by
        apply Subtype.ext
        apply e.injective
        rw [e.apply_symm_apply]
        refine Prod.ext ?_ ?_
        · exact s.property.symm
        · rfl
      right_inv := fun g => by
        change (e (e.symm (c,g))).2 = g
        simp }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card]
  simp

end D5.S1.Words.PrefixWindowFibers
