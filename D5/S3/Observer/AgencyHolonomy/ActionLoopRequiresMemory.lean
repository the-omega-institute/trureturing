/- GID: D5/S3/Observer/AgencyHolonomy/ActionLoopRequiresMemory
   generality: G
   mirror-B: D5/B/S3/Observer/AgencyHolonomy/ActionLoopRequiresMemory
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: A policy-visible loop effect requires nontrivial memory transport. -/

import Mathlib.Logic.Function.Basic

/-!
# Action loops and memory

Fix a question and a policy that uses the memory state to select an action.
If traversing a loop changes the selected action, it changes the memory state.
If the policy at that question is injective in memory, every change of memory
changes the selected action.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.AgencyHolonomy.ActionLoopRequiresMemory

universe u v w

/-- If traversing a loop changes the action selected by a policy, then the
loop changes the memory state. -/
theorem policy_change_implies_memory_change
    {Question : Type u} {Memory : Type v} {Action : Type w}
    (policy : Question -> Memory -> Action)
    (question : Question) (holonomy : Memory -> Memory) (memory : Memory)
    (policyChanges :
      policy question (holonomy memory) ≠ policy question memory) :
    holonomy memory ≠ memory := by
  intro memoryFixed
  apply policyChanges
  rw [memoryFixed]

/-- An injective policy coordinate detects every nontrivial memory transport. -/
theorem injective_policy_detects_memory_change
    {Question : Type u} {Memory : Type v} {Action : Type w}
    (policy : Question -> Memory -> Action)
    (question : Question) (holonomy : Memory -> Memory) (memory : Memory)
    (policyInjective : Function.Injective (policy question))
    (memoryChanges : holonomy memory ≠ memory) :
    policy question (holonomy memory) ≠ policy question memory := by
  intro sameAction
  exact memoryChanges (policyInjective sameAction)

#print axioms policy_change_implies_memory_change
#print axioms injective_policy_detects_memory_change

end D5.S3.Observer.AgencyHolonomy.ActionLoopRequiresMemory
