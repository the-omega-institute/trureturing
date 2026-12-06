/- GID: D5/S3/Geometry/Hyperideal/CFMPFiniteCapMenu
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/CFMPFiniteCapMenu
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Forced owner promotions exhaust monotone finite cap menus. -/

import Init
namespace CFMPFiniteCapMenu

abbrev Assignment (O : Type) := O → Nat

def below {O : Type} (a b : Assignment O) : Prop := ∀ i, a i ≤ b i

def passes {O : Type} (score : O → Assignment O → Nat) (limit : Nat)
    (a : Assignment O) : Prop := ∀ i, limit < score i a

/-- Monotonicity is only required with the target owner's index fixed. In
particular this includes occurrences where another local edge belongs to it. -/
def transverseAnti {O : Type} (score : O → Assignment O → Nat) : Prop :=
  ∀ i a b, below a b → a i = b i → score i b ≤ score i a

theorem sameCapFailureForcesPromotion {O : Type}
    {score : O → Assignment O → Nat} {limit : Nat}
    (hanti : transverseAnti score) (a b : Assignment O) (i : O)
    (hle : below a b) (hfail : score i a ≤ limit)
    (hpass : passes score limit b) : a i < b i := by
  have hneq : a i ≠ b i := by
    intro heq
    exact (Nat.not_lt_of_ge (Nat.le_trans (hanti i a b hle heq) hfail)) (hpass i)
  exact Nat.lt_of_le_of_ne (hle i) hneq

def raise {O : Type} [DecidableEq O] (a : Assignment O) (i : O) :
    Assignment O := fun j => if j = i then a j + 1 else a j

theorem raiseBelowEveryPassing {O : Type} [DecidableEq O]
    {score : O → Assignment O → Nat} {limit : Nat}
    (hanti : transverseAnti score) (a b : Assignment O) (i : O)
    (hle : below a b) (hfail : score i a ≤ limit)
    (hpass : passes score limit b) : below (raise a i) b := by
  have hlt := sameCapFailureForcesPromotion hanti a b i hle hfail hpass
  intro j
  by_cases h : j = i
  · subst j
    simpa [raise] using Nat.succ_le_of_lt hlt
  · simpa [raise, h] using hle j

inductive Forced {O : Type} [DecidableEq O]
    (score : O → Assignment O → Nat) (limit : Nat) (lo : Assignment O) :
    Assignment O → Prop where
  | start : Forced score limit lo lo
  | step {a} (prev : Forced score limit lo a) (i : O) (fail : score i a ≤ limit) :
      Forced score limit lo (raise a i)

theorem forcedBelowEveryPassing {O : Type} [DecidableEq O]
    {score : O → Assignment O → Nat} {limit : Nat}
    (hanti : transverseAnti score) {lo a b : Assignment O}
    (path : Forced score limit lo a) (hlo : below lo b)
    (hpass : passes score limit b) : below a b := by
  induction path with
  | start => exact hlo
  | step _ i fail ih => exact raiseBelowEveryPassing hanti _ _ i ih fail hpass

theorem forcedCapCeilingRulesOutEveryPassing {O : Type} [DecidableEq O]
    {score : O → Assignment O → Nat} {limit : Nat}
    (hanti : transverseAnti score) {lo hi a : Assignment O}
    (path : Forced score limit lo a) (i : O) (hhi : hi i ≤ a i)
    (hfail : score i a ≤ limit) :
    ¬ ∃ b, below lo b ∧ below b hi ∧ passes score limit b := by
  intro ⟨b, hlo, habove, hpass⟩
  have hlt := sameCapFailureForcesPromotion hanti a b i
    (forcedBelowEveryPassing hanti path hlo hpass) hfail hpass
  exact (Nat.not_lt_of_ge (Nat.le_trans (habove i) hhi)) hlt

theorem forcedPassingIsLeast {O : Type} [DecidableEq O]
    {score : O → Assignment O → Nat} {limit : Nat}
    (hanti : transverseAnti score) {lo hi a : Assignment O}
    (path : Forced score limit lo a) (hlo : below lo a) (hhi : below a hi)
    (hpass : passes score limit a) :
    (below lo a ∧ below a hi ∧ passes score limit a) ∧
    ∀ b, (below lo b ∧ below b hi ∧ passes score limit b) → below a b :=
  ⟨⟨hlo, hhi, hpass⟩, fun _ h => forcedBelowEveryPassing hanti path h.1 h.2.2⟩

#print axioms sameCapFailureForcesPromotion
#print axioms forcedCapCeilingRulesOutEveryPassing
#print axioms forcedPassingIsLeast
end CFMPFiniteCapMenu
