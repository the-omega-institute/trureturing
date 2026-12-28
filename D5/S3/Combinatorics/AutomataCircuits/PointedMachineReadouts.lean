/- GID: D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Every sequence is the readout of a machine with explicit states, and two machines have equal readouts exactly when some relation between their states contains the two start states, holds only between states with equal items, and is kept by both steps. -/

module
prelude
public import OmegaMath.Computability.Machine.Comparison
public import OmegaMath.Computability.Machine.Division

/-! Machines with a start state and a step that emits one item.

A machine `M : Machine O S` has a start state in `S` and a step that sends a state to an item in `O`
together with the next state, or with `none` if the machine stops after that item. `M.readout k` is
the item with number `k`, or `none` if the machine has stopped before. `M.Reads f` says that the
machine never stops and that its items are `f 0, f 1, …`. `M.Productive` says that it never stops.
Nothing is required of states that are not reached from the start.

Sequences are compared at every index. Equality of functions is not used, and no quotient of states
is formed.

The theorems apply proofs from `Omega.Machine` of OmegaMath.
-/

noncomputable section

@[expose] public section

universe u v w x y

namespace D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts

open Omega
open Omega.Machine
open Omega.Arithmetic (limbCount limbDigit)

/-- Every sequence is the readout of a machine: the state is the index, and the step at `k` emits
`f k` and hands over `k + 1`. A machine never stops exactly when it reads out some sequence, and it
reads out at most one sequence, compared index by index. -/
theorem sequences_are_readouts {O : Type u} :
    Omega.And (∀ f : Omega.Nat → O, (ofStream f).Reads f)
      (∀ {S : Type v} (M : Machine O S),
        Omega.And (Omega.Iff M.Productive (Omega.Exists (fun f => M.Reads f)))
          (∀ f g : Omega.Nat → O, M.Reads f → M.Reads g → ∀ k, Omega.Eq (f k) (g k))) :=
  Omega.And.intro reads_ofStream (fun M => Omega.And.intro (productive_iff_reads M)
    (fun _ _ hf hg => reads_unique hf hg))

/-- The readouts of machines that may stop. A sequence of possibly missing items is the readout of a
machine on the natural numbers exactly when its first item is present and no item follows a missing
one. Every machine has the readout of such a machine, whatever its states are. -/
theorem readout_iff_no_item_after_missing {O : Type u} :
    Omega.And
      (∀ r : Omega.Nat → Omega.Option O,
        Omega.Iff (Omega.Exists (fun M : Machine O Omega.Nat => ∀ k, Omega.Eq (M.readout k) (r k)))
          (Omega.And (Omega.Not (Omega.Eq (r Omega.Nat.zero) Omega.Option.none))
            (∀ k, Omega.Eq (r k) Omega.Option.none → Omega.Eq (r k.succ) Omega.Option.none)))
      (∀ {S : Type v} (M : Machine O S),
        Omega.Exists (fun N : Machine O Omega.Nat => ∀ k, Omega.Eq (N.readout k) (M.readout k))) :=
  Omega.And.intro exists_readout_iff exists_natural_machine

/-- Two machines agree for a relation `E` when at every index they have both stopped or emit items
related by `E`. This holds exactly when some relation between their states contains the two start
states, holds only between states whose items are related by `E`, and is kept by both steps. For the
relation of equality it means equal readouts. -/
theorem agreement_iff_simulation {O : Type u} {P : Type v} {S : Type w} {T : Type x} :
    Omega.And
      (∀ (E : O → P → Prop) (M : Machine O S) (N : Machine P T),
        Omega.Iff (Agree E M N) (Omega.Exists (fun R => Simulation E M N R)))
      (∀ (M : Machine O S) (N : Machine O T),
        Omega.Iff (Agree (fun a b => Omega.Eq a b) M N)
          (∀ k, Omega.Eq (M.readout k) (N.readout k))) :=
  Omega.And.intro (fun _ _ _ => agree_iff_simulation) (fun _ _ => agree_eq_iff)

/-- The readout is the only way to unfold a machine. A map from states to sequences of possibly
missing items respects the step exactly when it sends every state to the readout of the machine
started there. Two maps to infinite sequences that respect the step agree at every index for every
state from which the machine never stops. -/
theorem readout_is_only_unfolding {O : Type u} {S : Type v} (M : Machine O S) :
    Omega.And
      (∀ p : S → Omega.Nat → Omega.Option O,
        Omega.Iff (M.Unfolds p) (∀ s k, Omega.Eq (p s k) ((M.startAt s).readout k)))
      (∀ p q : S → Omega.Nat → O, M.UnfoldsForever p → M.UnfoldsForever q →
        ∀ s, (M.startAt s).Productive → ∀ k, Omega.Eq (p s k) (q s k)) :=
  Omega.And.intro (unfolds_iff M) (fun _ _ hp hq _ never k => unfoldsForever_unique hp hq never k)

/-- The pair machine has pairs of states and emits an operation `op` of the two items. Its item at
`k` is `op` of the two items at `k`, or none if one of the machines has stopped. It never stops
exactly when neither machine stops. -/
theorem pair_machine_readout {O : Type u} {P : Type v} {Q : Type w} {S : Type x} {T : Type y}
    (op : O → P → Q) (M : Machine O S) (N : Machine P T) :
    Omega.And
      (∀ k, Omega.Eq ((pair op M N).readout k) (both op (M.readout k) (N.readout k)))
      (Omega.Iff (pair op M N).Productive (Omega.And M.Productive N.Productive)) :=
  Omega.And.intro (readout_pair op M N) (productive_pair_iff op M N)

/-- A later start and chosen indices. If the machine still has an item at `m`, the machine started
`m` steps later has at `k` the item with number `k + m`. For indices `f 0 ≤ f 1 ≤ …` with an item at
`f 0`, the machine read at these indices has at `k` the item with number `f k`. Missing items stay
missing in both cases. -/
theorem later_start_and_chosen_indices {O : Type u} {S : Type v} (M : Machine O S) :
    Omega.And
      (∀ m, Omega.Not (Omega.Eq (M.readout m) Omega.Option.none) →
        ∀ k, Omega.Eq ((skip m M).readout k) (M.readout (k.add m)))
      (∀ f : Omega.Nat → Omega.Nat, Arithmetic.Monotone f →
        Omega.Not (Omega.Eq (M.readout (f Omega.Nat.zero)) Omega.Option.none) →
          ∀ k, Omega.Eq ((resample f M).readout k) (M.readout (f k))) :=
  Omega.And.intro (fun _ present => readout_skip M present)
    (fun _ monotone present => readout_resample monotone M present)

/-- Repeated division by `B` as a machine. In the state `q` it emits the remainder of `q` and hands
over the quotient, or stops if the quotient is zero. For `B ≥ 2` it emits the digits of the start
`N`, lowest first, one digit for `N = 0`, and nothing afterwards. It stops from every start exactly
when `B` is not one. Division by zero has the quotient zero here. -/
theorem repeated_division_readout (B : Omega.Nat) :
    Omega.And
      (Omega.Nat.le 2 B → ∀ N k,
        Omega.And
          (Omega.Nat.lt k (Omega.Nat.max 1 (limbCount B N)) →
            Omega.Eq ((division B N).readout k) (Omega.Option.some (limbDigit B N k)))
          (Omega.Nat.le (Omega.Nat.max 1 (limbCount B N)) k →
            Omega.Eq ((division B N).readout k) Omega.Option.none))
      (Omega.Iff
        (∀ N, Omega.Exists (fun k => Omega.Eq ((division B N).readout k) Omega.Option.none))
        (Omega.Not (Omega.Eq B 1))) :=
  Omega.And.intro (fun hB N k => readout_division hB N k) (division_stops_iff B)

end D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts
