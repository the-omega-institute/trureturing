/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockApproximation
import all OmegaMath.Computability.ArchiveClockApproximation
public import OmegaMath.Computability.ArchiveClockSearch
public import OmegaMath.Computability.ArchiveClockFiniteWalk

/-! Omega original.

The least uniform integer error for a finite set of archive starts.
-/

namespace Omega.Computability
@[expose] public section
open Omega
variable {S : Type u} {A : Type v} {B : Type w}
variable (step : S → A → Option (PProd S B)) (cost : S → A → Int) (eqB : B → B → Bool)

private theorem twice (x y r : Int) :
    Iff ((x.sub y).le (r.add r)) (x.le ((y.add r).add r)) :=
  have e := (Int.add_assoc y r r).trans (Int.add_comm y (r.add r))
  Iff.intro
    (fun h => Eq.subst (motive := x.le) e.symm
      (Eq.subst (motive := fun a : Int => a.le ((r.add r).add y)) (Int.sub_add_cancel x y)
        (Int.add_le_add_right h y)))
    (fun h => Eq.subst (motive := (x.sub y).le) (Int.add_sub_cancel (r.add r) y)
      (Int.add_le_add_right (Eq.subst (motive := x.le) e h) y.neg))

def ForArchiveStartPairs (s : List S) (P : S → S → Prop) : Prop :=
  ∀ i j x y, Eq (archiveStartAt s i) (.some x) → Eq (archiveStartAt s j) (.some y) → P x y
def ArchivePairGapWithin (x y : S) (t : Int) (w : List (PProd A B)) : Prop :=
  ∀ a b, Eq (replayArchiveClock step cost eqB w x) (.some a) →
    Eq (replayArchiveClock step cost eqB w y) (.some b) →
    And ((a.sub b).le t) ((b.sub a).le t)
/-- A decoder achieves the requested radius for every compatible replay. -/
def HasUniformArchiveDecoder (s : List S) (r : Nat) : Prop :=
  Exists (fun d : List (PProd A B) → Int => ∀ w, archiveEstimateFits step cost eqB s w (d w) r)

private theorem decoder_iff_all_pair_gaps (s : List S) (r : Nat) :
    Iff (HasUniformArchiveDecoder step cost eqB s r)
      (ForArchiveStartPairs s (fun x y => ∀ w, ArchivePairGapWithin step cost eqB x y (Int.ofNat (r.add r)) w)) :=
  let t := Int.ofNat r
  Iff.intro (fun dec => dec.elim fun _ fits i j x y hx hy w a b ha hb =>
      let fa := fits w a (Exists.intro i (Exists.intro x (And.intro hx ha)))
      let fb := fits w b (Exists.intro j (Exists.intro y (And.intro hy hb)))
      And.intro ((twice a b t).mpr (Int.le_trans fa.left (Int.add_le_add_right fb.right t)))
        ((twice b a t).mpr (Int.le_trans fb.left (Int.add_le_add_right fa.right t))))
    (fun pairs =>
      let ext := archiveReplayExtrema step cost eqB s
      let center := fun (o : Option (PProd Int Int)) => (o.getD (PProd.mk Int.zero Int.zero)).fst.add t
      Exists.intro (fun w => center (ext w)) (fun w => (Option.casesOn (motive := fun o => Eq (ext w) o →
        archiveEstimateFits step cost eqB s w (center o) r) (ext w)
        (fun h c hc => False.elim (archiveReplayExtrema_none step cost eqB s w h c hc))
        (fun b h c hc =>
          let ex := archiveReplayExtrema_correct step cost eqB s w b h
          let below := (ex.right.right c hc).left
          hc.elim fun i aa => aa.elim fun x hx =>
          ex.left.elim fun j bb => bb.elim fun y hy =>
          let gap := (pairs i j x y hx.left hy.left w c b.fst hx.right hy.right).left
          And.intro ((twice c b.fst t).mp gap) (Int.add_le_add_right below t))) rfl))

/-- Every reachable closed return has zero weight, and short gaps are bounded. -/
def ArchiveRadiusCertificate (s states : List S) (D : Nat) : Prop :=
  ForArchiveStartPairs s (fun x y => And
    (∀ {p l z a b}, archiveWeightedWalk step cost p (PProd.mk x y) z a →
      archiveWeightedWalk step cost l z z b → Eq b Int.zero)
    (∀ w, Nat.le (List.length w) (states.length.mul states.length.pred) →
      ArchivePairGapWithin step cost eqB x y (Int.ofNat D) w))

/-- A uniform radius is certified by zero returns and twice-radius short bounds. -/
theorem archive_uniform_radius_iff (s states : List S) (r : Nat)
    (good : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (cmp : ∀ x y : S, Or (Eq x y) (Not (Eq x y)))
    (allS : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (.some x))) :
    Iff (HasUniformArchiveDecoder step cost eqB s r)
      (ArchiveRadiusCertificate step cost eqB s states (r.add r)) :=
  let horizon := fun x y => archive_replay_gap_bound_iff_state_horizon step cost eqB good
    (PProd.mk x y) (Int.ofNat (r.add r)) cmp states allS
  let bridge := decoder_iff_all_pair_gaps step cost eqB s r
  Iff.intro (fun d i j x y hx hy => (horizon x y).mp (bridge.mp d i j x y hx hy))
    (fun f => bridge.mpr fun i j x y hx hy => (horizon x y).mpr (f i j x y hx hy))

/-- A short replay attaining the certified gap proves optimality at the rounded half. -/
theorem archive_least_uniform_radius_iff (s states : List S) (D r : Nat)
    (good : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (cmp : ∀ x y : S, Or (Eq x y) (Not (Eq x y)))
    (allS : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (.some x)))
    (cert : ArchiveRadiusCertificate step cost eqB s states D) (i j : Nat) (x y : S)
    (hx : Eq (archiveStartAt s i) (.some x)) (hy : Eq (archiveStartAt s j) (.some y))
    (w : List (PProd A B)) (short : Nat.le w.length (states.length.mul states.length.pred))
    (a b : Int) (ha : Eq (replayArchiveClock step cost eqB w x) (.some a))
    (hb : Eq (replayArchiveClock step cost eqB w y) (.some b)) (gap : Eq (a.sub b) (Int.ofNat D)) :
    Iff (HasUniformArchiveDecoder step cost eqB s r)
      (Nat.le (archiveRoundedHalf D) r) :=
  let criterion := archive_uniform_radius_iff step cost eqB s states r good cmp allS
  let half := archiveRoundedHalf_le_iff D r
  Iff.intro (fun dec =>
    let pair := (criterion.mp dec i j x y hx hy).right w short a b ha hb
    half.mpr (naturalCostsOrdered.mp (Eq.subst (motive := fun z : Int => z.le (Int.ofNat (r.add r))) gap pair.left)))
    (fun enough => criterion.mpr fun i j x y hx hy =>
      let row := cert i j x y hx hy
      let bound := naturalCostsOrdered.mpr (half.mp enough)
      And.intro row.left (fun w n a b ha hb =>
        let v := row.right w n a b ha hb
        And.intro (Int.le_trans v.left bound) (Int.le_trans v.right bound)))
end
end Omega.Computability
