/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/UnaryAgreementRefutation
   generality: I
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/UnaryAgreementRefutation
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/ObserverMemory/Algorithms/ArchiveClock/UnaryAgreementRefutation.UnaryAgreementBoundsError; result=D5/S3/ObserverMemory/Algorithms/ArchiveClock/UnaryAgreementRefutation.unary_agreement_does_not_bound_error; claim=D5/S3/ObserverMemory/Algorithms/ArchiveClock/UnaryAgreementRefutation.UnaryAgreementBoundsError
   digest: Equal costs on repeated single actions leave the error of mixed archives unbounded. -/

module
prelude
public import OmegaMath.Computability.ArchiveClockMixedActions

/-! Repeated single actions do not control the archive clock of mixed actions.

The refutation applies `Omega.Computability.archive_unary_agreement_allows_unbounded_mixed_gap` of
OmegaMath.
-/

@[expose] public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.UnaryAgreementRefutation

open Omega
open Omega.Computability

/-- The refuted claim, for clocks with two states, two actions and two readings and with both
states allowed as starts. Suppose that the reading comparison decides equality, that every step
costs `1` or `2`, that each action repeated twice returns to either state with cost `3` and both
readings `false`, and that the two actions in turn return each of the two different states to itself
with costs that differ by `2`. Then some integer estimate from the archive alone has a uniform
finite error. The last hypothesis is part of the claim so that its refutation also records the gap
of the mixed return. The refutation therefore implies that the claim without this hypothesis is
false as well. -/
def UnaryAgreementBoundsError : Prop :=
  ∀ (step : Bool → Bool → Option (PProd Bool Bool)) (cost : Bool → Bool → Int)
    (sameReading : Bool → Bool → Bool),
    (∀ a b, Omega.Iff (Omega.Eq (sameReading a b) Bool.true) (Omega.Eq a b)) →
    (∀ state action, Omega.Or (Omega.Eq (cost state action) Int.one)
      (Omega.Eq (cost state action) Int.two)) →
    (∀ action state, archiveEnds step cost
      (List.cons ⟨action, Bool.false⟩ (List.cons ⟨action, Bool.false⟩ List.nil))
      state state (Int.two.add Int.one)) →
    archiveWeightedWalk step cost
      (List.cons ⟨Bool.false, Bool.false⟩ (List.cons ⟨Bool.true, Bool.false⟩ List.nil))
      ⟨Bool.false, Bool.true⟩ ⟨Bool.false, Bool.true⟩ Int.two →
    Omega.Exists (fun radius : Nat => HasUniformArchiveDecoder step cost sameReading
      (List.cons Bool.false (List.cons Bool.true List.nil)) radius)

/-- The claim is false. In the witness both actions exchange the two states and return the same
reading, and a step costs `2` when the action equals the state and `1` otherwise. Each round of the
two actions in turn adds `2` to the difference of the two costs, so no radius is uniform. -/
theorem unary_agreement_does_not_bound_error : Omega.Not UnaryAgreementBoundsError :=
  fun bounds =>
    archive_unary_agreement_allows_unbounded_mixed_gap.elim fun step rest =>
      rest.elim fun cost rest =>
        rest.elim fun sameReading facts =>
          (bounds step cost sameReading facts.left facts.right.left facts.right.right.left
            facts.right.right.right.left).elim facts.right.right.right.right

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.UnaryAgreementRefutation
