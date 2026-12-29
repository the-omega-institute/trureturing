/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/ObservedPhaseDistance
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/ObservedPhaseDistance
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The largest difference of two periodic integer sequences at a tick, from bounds observed in the first p + q - gcd p q ticks. -/

module
prelude
public import OmegaMath.Computability.ArchivePeriod.ObservedPhases

/-! Two periodic integer sequences observed over a finite window.

The phases of a sequence of period `p` are the remainders modulo `p`, and likewise for `q`; the
phases of the two sequences are different vertices of a graph. An edge joins the phases that the two
sequences have at the same tick of the window `0, ..., p + q - gcd p q - 1`. `Walk` counts the edges
of a walk in this graph. The theorem applies a proof from `Omega.Computability.ArchivePeriod` of
OmegaMath.
-/

public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.ObservedPhaseDistance

open Omega.Computability.ArchivePeriod (Walk ObservedEdge leftAt rightAt)

/-- At every tick there is a shortest walk from the left to the right phase of the tick. Let `n` be
its number of edges. If two integer sequences have the periods `p` and `q` and differ by at most
`cap` at every tick of the window, then they differ by at most `n * cap` at the given tick. Some
pair of such sequences differs by exactly `n * cap` there. The periods are positive, and they need
not be the least ones. -/
theorem greatest_difference_at_tick (p q : Omega.Nat) (hp : Omega.Nat.lt Omega.Nat.zero p)
    (hq : Omega.Nat.lt Omega.Nat.zero q) (tick cap : Omega.Nat) :
    Omega.Exists (fun n =>
      Omega.And (Walk (ObservedEdge p q hp hq) (leftAt p q hp tick) n (rightAt p q hq tick))
      (Omega.And (∀ m,
        Walk (ObservedEdge p q hp hq) (leftAt p q hp tick) m (rightAt p q hq tick) →
          Omega.Nat.le n m)
      (Omega.And (∀ f g : Omega.Nat → Omega.Int,
          (∀ k, Omega.Eq (f (k.add p)) (f k)) → (∀ k, Omega.Eq (g (k.add q)) (g k)) →
          (∀ k, Omega.Nat.lt k ((p.add q).sub (Omega.Nat.gcd p q)) →
            Omega.Nat.le ((f k).sub (g k)).natAbs cap) →
          Omega.Nat.le ((f tick).sub (g tick)).natAbs (n.mul cap))
        (Omega.Exists (fun f : Omega.Nat → Omega.Int =>
          Omega.Exists (fun g : Omega.Nat → Omega.Int =>
            Omega.And (∀ k, Omega.Eq (f (k.add p)) (f k))
            (Omega.And (∀ k, Omega.Eq (g (k.add q)) (g k))
            (Omega.And (∀ k, Omega.Nat.lt k ((p.add q).sub (Omega.Nat.gcd p q)) →
                Omega.Nat.le ((f k).sub (g k)).natAbs cap)
              (Omega.Eq ((f tick).sub (g tick)).natAbs (n.mul cap)))))))))) :=
  Omega.Computability.ArchivePeriod.observedPhase_exact_periodic_gap p q hp hq tick cap

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.ObservedPhaseDistance
