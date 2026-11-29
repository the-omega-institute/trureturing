module
prelude
public import OmegaMath.Computability.ArchiveClockWitness

/-! Omega original.

Signed replay discrepancies for two executions of a common archive.
-/

@[expose] public section

namespace Omega.Computability
open Omega
universe u v w
variable {S : Type u} {A : Type v} {R : Type w}
variable (step : S → A → Option (PProd S R)) (cost : S → A → Int)

/-- Two executions of the same archive and their signed difference in cost. -/
public def archiveWeightedWalk (p : List (PProd A R)) (x y : PProd S S) (d : Int) : Prop :=
  Exists (fun l : Int => Exists (fun r : Int =>
    And (archiveEnds step cost p x.fst y.fst l)
      (And (archiveEnds step cost p x.snd y.snd r) (Eq (l.sub r) d))))

private theorem archiveEnds_deterministic (record : List (PProd A R))
    (origin finish1 finish2 : S) (total1 total2 : Int)
    (first : archiveEnds step cost record origin finish1 total1)
    (second : archiveEnds step cost record origin finish2 total2) :
    And (Eq finish1 finish2) (Eq total1 total2) :=
  List.rec (motive := fun word => ∀ start charge1 charge2,
      archiveEnds step cost word start finish1 charge1 → archiveEnds step cost word start finish2 charge2 →
      And (Eq finish1 finish2) (Eq charge1 charge2))
    (fun _ _ _ left right => And.intro (left.left.symm.trans right.left) (left.right.trans right.right.symm))
    (fun entry tail ih start _ _ run1 run2 =>
      run1.elim fun next1 one => run2.elim fun next2 two =>
      one.right.right.elim fun rest1 left => two.right.right.elim fun rest2 right =>
      have same : Eq next2.fst next1.fst :=
        congrArg (fun o : Option (PProd S R) => (o.getD next1).fst) (two.left.symm.trans one.left)
      have sameRun := Eq.subst (motive := fun x => archiveEnds step cost tail x finish2 rest2) same right.left
      let outcome := ih next1.fst rest1 rest2 left.left sameRun
      And.intro outcome.left
        (left.right.trans ((congrArg (cost start entry.fst).add outcome.right).trans right.right.symm)))
    record origin total1 total2 first second

/-- Once both replays occupy the same state, every common suffix keeps them
    together and contributes zero signed cost. -/
theorem archive_weighted_walk_from_same_state {record : List (PProd A R)}
    {start finish : PProd S S} {gap : Int} (same : Eq start.fst start.snd)
    (walk : archiveWeightedWalk step cost record start finish gap) :
    And (Eq finish.fst finish.snd) (Eq gap Int.zero) :=
  walk.elim fun left rest => rest.elim fun right replays =>
    have fromLeft := Eq.subst (motive := fun origin => archiveEnds step cost record origin finish.snd right)
      same.symm replays.right.left
    let agree := archiveEnds_deterministic step cost record start.fst finish.fst finish.snd
      left right replays.left fromLeft
    And.intro agree.left (replays.right.right.symm.trans
      ((congrArg (fun value : Int => value.sub right) agree.right).trans (Int.sub_self right)))

private theorem replay_has_endpoint (record : List (PProd A R)) (start : S) (total : Int)
    (replay : archiveHasClock step cost record start total) :
    Exists (fun finish => archiveEnds step cost record start finish total) :=
  List.rec (motive := fun word => ∀ origin charge, archiveHasClock step cost word origin charge →
      Exists (fun finish => archiveEnds step cost word origin finish charge))
    (fun origin _ charges => Exists.intro origin (And.intro rfl charges))
    (fun _ _ ih _ _ run => run.elim fun next observed =>
      observed.right.right.elim fun tail charge => (ih next.fst tail charge.left).elim fun finish ends =>
        Exists.intro finish (Exists.intro next (And.intro observed.left
          (And.intro observed.right.left (Exists.intro tail (And.intro ends charge.right))))))
    record start total replay

/-- A pair of successful replays determines a synchronized weighted walk. -/
public theorem matching_replays_form_weighted_walk (sameReading : R → R → Bool)
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (record : List (PProd A R)) (x y : S) (left right : Int)
    (runsLeft : Eq (replayArchiveClock step cost sameReading record x) (Option.some left))
    (runsRight : Eq (replayArchiveClock step cost sameReading record y) (Option.some right)) :
    Exists (fun endPair => archiveWeightedWalk step cost record (PProd.mk x y) endPair (left.sub right)) :=
  let leftRun := (replayArchiveClock_correct_iff step cost sameReading correct record x left).mp runsLeft
  let rightRun := (replayArchiveClock_correct_iff step cost sameReading correct record y right).mp runsRight
  (replay_has_endpoint step cost record x left leftRun).elim fun endLeft hl =>
    (replay_has_endpoint step cost record y right rightRun).elim fun endRight hr =>
    Exists.intro (PProd.mk endLeft endRight) (Exists.intro left (Exists.intro right
      (And.intro hl (And.intro hr rfl))))

/-- Recover the two replay totals from a weighted walk. -/
public theorem weighted_walk_has_matching_replays (sameReading : R → R → Bool)
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    {record : List (PProd A R)} {start finish : PProd S S} {weight : Int}
    (walk : archiveWeightedWalk step cost record start finish weight) :
    Exists (fun left : Int => Exists (fun right : Int =>
      And (Eq (replayArchiveClock step cost sameReading record start.fst) (Option.some left))
        (And (Eq (replayArchiveClock step cost sameReading record start.snd) (Option.some right))
          (Eq (left.sub right) weight)))) :=
  walk.elim fun left rest => rest.elim fun right inputs =>
    let run := fun origin target total evidence =>
      (replayArchiveClock_correct_iff step cost sameReading correct record origin total).mpr
        (archiveEnds_to_archiveHasClock step cost record origin target total evidence)
    Exists.intro left (Exists.intro right (And.intro (run start.fst finish.fst left inputs.left)
      (And.intro (run start.snd finish.snd right inputs.right.left) inputs.right.right)))

theorem append_weighted_archive_walk {p q : List (PProd A R)} {x y z : PProd S S} {d e : Int}
    (hp : archiveWeightedWalk step cost p x y d) (hq : archiveWeightedWalk step cost q y z e) :
    archiveWeightedWalk step cost (p.append q) x z (d.add e) :=
  Exists.elim hp fun a rest => Exists.elim rest fun b front =>
  Exists.elim hq fun c rest => Exists.elim rest fun f back =>
    have sum : Eq ((a.add c).sub (b.add f)) ((a.sub b).add (c.sub f)) :=
      (congrArg (a.add c).add (Int.neg_add (a := b) (b := f))).trans
        (Int.add_add_add_comm a c b.neg f.neg)
    have first := archiveEnds_append step cost p q _ _ _ _ _ front.left back.left
    have second := archiveEnds_append step cost p q _ _ _ _ _ front.right.left back.right.left
    have weight := sum.trans (Eq.map₂ Int.add front.right.right back.right.right)
    Exists.intro (a.add c) (Exists.intro (b.add f) (And.intro first (And.intro second weight)))

public theorem delete_zero_weight_archive_loop {p loop q : List (PProd A R)}
    {x y z : PProd S S} {d e : Int}
    (hp : archiveWeightedWalk step cost p x y d) (hl : archiveWeightedWalk step cost loop y y Int.zero)
    (hq : archiveWeightedWalk step cost q y z e) :
    And (archiveWeightedWalk step cost ((p.append loop).append q) x z (d.add e))
      (archiveWeightedWalk step cost (p.append q) x z (d.add e)) :=
  have withLoop := append_weighted_archive_walk step cost hp hl
  have joined := Eq.subst (motive := archiveWeightedWalk step cost (p.append loop) x y)
    (Int.add_zero d) withLoop
  And.intro (append_weighted_archive_walk step cost joined hq) (append_weighted_archive_walk step cost hp hq)

private theorem split_replay (front back : List (PProd A R)) (start finish : S) (total : Int)
    (run : archiveEnds step cost (front.append back) start finish total) :
    Exists (fun middle : S => Exists (fun left : Int => Exists (fun right : Int =>
      And (archiveEnds step cost front start middle left)
        (And (archiveEnds step cost back middle finish right) (Eq total (left.add right)))))) :=
  List.rec (motive := fun initial => ∀ start total,
    archiveEnds step cost (initial.append back) start finish total →
    Exists (fun middle : S => Exists (fun left : Int => Exists (fun right : Int =>
      And (archiveEnds step cost initial start middle left)
        (And (archiveEnds step cost back middle finish right) (Eq total (left.add right)))))))
    (fun start total replay =>
      Exists.intro start (Exists.intro Int.zero (Exists.intro total
        (And.intro (And.intro rfl rfl) (And.intro replay (Int.zero_add total).symm)))))
    (fun entry initial ih start _ replay =>
      replay.elim fun next nextReplay => nextReplay.right.right.elim fun tailCost tailReplay =>
        (ih next.fst tailCost tailReplay.left).elim fun middle costs =>
          costs.elim fun left remaining => remaining.elim fun right split =>
        let charge := cost start entry.fst
        have combined := (tailReplay.right.trans (congrArg charge.add split.right.right)).trans
          (Int.add_assoc charge left right).symm
        have prefixRun : archiveEnds step cost (List.cons entry initial) start middle (charge.add left) :=
          Exists.intro next (And.intro nextReplay.left
          (And.intro nextReplay.right.left (Exists.intro left (And.intro split.left rfl))))
        Exists.intro middle (Exists.intro (charge.add left) (Exists.intro right
          (And.intro prefixRun (And.intro split.right.left combined)))))
    front start total run

public theorem split_weighted_archive_walk {front back : List (PProd A R)} {start finish : PProd S S} {total : Int}
    (walk : archiveWeightedWalk step cost (front.append back) start finish total) :
    Exists (fun middle : PProd S S => Exists (fun left : Int => Exists (fun right : Int =>
      And (archiveWeightedWalk step cost front start middle left)
        (And (archiveWeightedWalk step cost back middle finish right) (Eq total (left.add right)))))) :=
  walk.elim fun first rest => rest.elim fun second replay =>
    (split_replay step cost front back _ _ first replay.left).elim fun midFirst costs =>
      costs.elim fun firstFront tails => tails.elim fun firstBack firstSplit =>
    (split_replay step cost front back _ _ second replay.right.left).elim fun midSecond costs =>
      costs.elim fun secondFront tails => tails.elim fun secondBack secondSplit =>
    have subtract : Eq ((firstFront.add firstBack).sub (secondFront.add secondBack))
        ((firstFront.sub secondFront).add (firstBack.sub secondBack)) :=
      (congrArg (firstFront.add firstBack).add (Int.neg_add (a := secondFront) (b := secondBack))).trans
        (Int.add_add_add_comm firstFront firstBack secondFront.neg secondBack.neg)
    have totalSplit := replay.right.right.symm.trans
      ((Eq.map₂ Int.sub firstSplit.right.right secondSplit.right.right).trans subtract)
    let mid := PProd.mk midFirst midSecond
    have initial : archiveWeightedWalk step cost front start mid (firstFront.sub secondFront) :=
      Exists.intro firstFront (Exists.intro secondFront
        (And.intro firstSplit.left (And.intro secondSplit.left rfl)))
    have remaining : archiveWeightedWalk step cost back mid finish (firstBack.sub secondBack) :=
      Exists.intro firstBack (Exists.intro secondBack
        (And.intro firstSplit.right.left (And.intro secondSplit.right.left rfl)))
    Exists.intro mid (Exists.intro (firstFront.sub secondFront) (Exists.intro (firstBack.sub secondBack)
      (And.intro initial (And.intro remaining totalSplit))))

/-- Concatenate a fixed recorded segment a given number of times. -/
public noncomputable def repeatArchiveSegment (segment : List (PProd A R)) (count : Nat) : List (PProd A R) :=
  Nat.rec List.nil (fun _ rest => segment.append rest) count

private theorem repeat_closed_walk {segment : List (PProd A R)} {atPair : PProd S S} {weight : Int}
    (closed : archiveWeightedWalk step cost segment atPair atPair weight) (count : Nat) :
    archiveWeightedWalk step cost (repeatArchiveSegment segment count) atPair atPair ((Int.ofNat count).mul weight) :=
  Nat.rec (motive := fun n => archiveWeightedWalk step cost (repeatArchiveSegment segment n) atPair atPair ((Int.ofNat n).mul weight))
    (Eq.subst (motive := archiveWeightedWalk step cost List.nil atPair atPair) (Int.zero_mul weight).symm
      (Exists.intro Int.zero (Exists.intro Int.zero
        (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl) (Int.sub_self Int.zero))))))
    (fun n previous =>
      let head := Int.ofNat n
      have advance : Eq (Int.one.add head) (Int.ofNat n.succ) :=
        (Int.ofNat_add_ofNat _ _).trans (congrArg Int.ofNat
          ((Nat.add_comm _ _).trans (Nat.add_one n)))
      have next : Eq (weight.add (head.mul weight)) ((Int.ofNat n.succ).mul weight) :=
        (congrArg (fun w : Int => w.add (head.mul weight)) (Int.one_mul weight).symm).trans
          ((Int.add_mul Int.one head weight).symm.trans (congrArg (fun i : Int => i.mul weight) advance))
      Eq.subst (motive := archiveWeightedWalk step cost (repeatArchiveSegment segment n.succ) atPair atPair)
        next (append_weighted_archive_walk step cost closed previous)) count

/-- After reaching a closed synchronized segment, each repetition adds its
    signed replay discrepancy once. -/
public theorem repeat_closed_archive_walk {initial segment : List (PProd A R)} {start atPair : PProd S S}
    {offset weight : Int} (reaches : archiveWeightedWalk step cost initial start atPair offset)
    (closed : archiveWeightedWalk step cost segment atPair atPair weight) (count : Nat) :
    archiveWeightedWalk step cost (initial.append (repeatArchiveSegment segment count)) start atPair
      (offset.add ((Int.ofNat count).mul weight)) :=
  append_weighted_archive_walk step cost reaches (repeat_closed_walk step cost closed count)

private noncomputable def reversePair (pair : PProd S S) : PProd S S := PProd.mk pair.snd pair.fst

private theorem reverse_walk {record : List (PProd A R)} {start finish : PProd S S} {gap : Int}
    (walk : archiveWeightedWalk step cost record start finish gap) :
    archiveWeightedWalk step cost record (reversePair start) (reversePair finish) gap.neg :=
  walk.elim fun left rest => rest.elim fun right legs =>
    Exists.intro right (Exists.intro left (And.intro legs.right.left (And.intro legs.left
      ((Int.neg_sub left right).symm.trans (congrArg Int.neg legs.right.right)))))

private theorem positive_loop_exceeds {initial segment : List (PProd A R)} {start atPair : PProd S S}
    {offset : Int} (magnitude : Nat) (reaches : archiveWeightedWalk step cost initial start atPair offset)
    (closed : archiveWeightedWalk step cost segment atPair atPair (Int.ofNat magnitude.succ))
    (limit : Int) (upper : ∀ record finish gap, archiveWeightedWalk step cost record start finish gap → gap.le limit) : False :=
  (Int.le.dest (upper initial atPair offset reaches)).elim fun slack offsetSlack =>
    let n := slack.succ
    let pumped := repeat_closed_archive_walk step cost reaches closed n
    let total := offset.add ((Int.ofNat n).mul (Int.ofNat magnitude.succ))
    have extra : (Int.ofNat n).le ((Int.ofNat n).mul (Int.ofNat magnitude.succ)) :=
      Int.le.intro (n.mul magnitude) ((Int.ofNat_add_ofNat n (n.mul magnitude)).trans
        (congrArg Int.ofNat ((Nat.add_comm n (n.mul magnitude)).trans (Nat.mul_succ n magnitude).symm) |>.trans
          (Int.ofNat_mul_ofNat n magnitude.succ).symm))
    have exceedOnce : Eq (offset.add (Int.ofNat n)) (limit.add Int.one) :=
      (congrArg offset.add ((Int.ofNat_add_ofNat slack Nat.one).trans
        (congrArg Int.ofNat (Nat.add_one slack))).symm).trans
        ((Int.add_assoc offset (Int.ofNat slack) Int.one).symm.trans (congrArg (fun i : Int => i.add Int.one) offsetSlack))
    have larger : limit.lt total := Int.lt_of_lt_of_le (Int.lt_succ limit)
      (Eq.subst (motive := fun i : Int => i.le total) exceedOnce (Int.add_le_add_left extra offset))
    Int.lt_irrefl limit (Int.lt_of_lt_of_le larger (upper _ atPair total pumped))

/-- A uniform upper bound on signed weights for both start orientations forces
    a reachable closed synchronized segment to have zero weight. -/
public theorem bounded_archive_walks_force_closed_zero {initial segment : List (PProd A R)} {start atPair : PProd S S}
    {offset weight : Int} (reaches : archiveWeightedWalk step cost initial start atPair offset)
    (closed : archiveWeightedWalk step cost segment atPair atPair weight) (limit : Int)
    (forward : ∀ record finish gap, archiveWeightedWalk step cost record start finish gap → gap.le limit)
    (backward : ∀ record finish gap, archiveWeightedWalk step cost record (PProd.mk start.snd start.fst) finish gap → gap.le limit) :
    Eq weight Int.zero :=
  Int.rec (motive := fun w => archiveWeightedWalk step cost segment atPair atPair w → Eq w Int.zero)
    (fun n => Nat.rec (motive := fun n => archiveWeightedWalk step cost segment atPair atPair (Int.ofNat n) →
        Eq (Int.ofNat n) Int.zero) (fun _ => rfl)
      (fun n _ loop => False.elim (positive_loop_exceeds step cost n reaches loop limit forward)) n)
    (fun n loop =>
      let backLoop := Eq.subst (motive := archiveWeightedWalk step cost segment (reversePair atPair) (reversePair atPair))
        (Int.neg_negSucc n) (reverse_walk step cost loop)
      False.elim (positive_loop_exceeds step cost n (reverse_walk step cost reaches) backLoop limit backward))
    weight closed

private def ReplayGapBound (sameReading : R → R → Bool) (start : PProd S S) (limit : Int) : Prop :=
  ∀ record left right,
    Eq (replayArchiveClock step cost sameReading record start.fst) (Option.some left) →
    Eq (replayArchiveClock step cost sameReading record start.snd) (Option.some right) →
    (left.sub right).le limit

/-- Bounds on compatible replay costs preclude a reachable closed segment
    whose two executions accumulate different costs. -/
public theorem bounded_replays_force_closed_archive_zero (sameReading : R → R → Bool)
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    {initial segment : List (PProd A R)} {start atPair : PProd S S} {offset weight : Int}
    (reaches : archiveWeightedWalk step cost initial start atPair offset)
    (closed : archiveWeightedWalk step cost segment atPair atPair weight) (limit : Int)
    (bounds : ∀ record left right,
      Eq (replayArchiveClock step cost sameReading record start.fst) (Option.some left) →
      Eq (replayArchiveClock step cost sameReading record start.snd) (Option.some right) →
      And ((left.sub right).le limit) ((right.sub left).le limit)) : Eq weight Int.zero :=
  let upper {origin : PProd S S} (bound : ReplayGapBound step cost sameReading origin limit)
      (record : List (PProd A R)) (finish : PProd S S) (gap : Int)
      (walk : archiveWeightedWalk step cost record origin finish gap) : gap.le limit :=
    (weighted_walk_has_matching_replays step cost sameReading correct walk).elim fun left rest =>
      rest.elim fun right replays =>
        Eq.subst (motive := fun value : Int => value.le limit) replays.right.right
          (bound record left right replays.left replays.right.left)
  bounded_archive_walks_force_closed_zero step cost reaches closed limit
    (upper (fun record left right a b => (bounds record left right a b).left))
    (upper (fun record left right a b => (bounds record right left b a).right))

end Omega.Computability
