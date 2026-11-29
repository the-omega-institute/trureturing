module
prelude
public import OmegaMath.Computability.ArchiveClock

/-! Omega original.

Finite archive replay with an explicit endpoint and a bounded criterion
for a first unequal-cost synchronized transition.
-/

@[expose] public section

namespace Omega.Computability
open Omega
universe u v w

/-- Replay records the terminal state as well as the accumulated cost. -/
def archiveEnds {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (archive : List (PProd Action Reading)) (initial final : State) (total : Int) : Prop :=
  List.rec (motive := fun _ => State → Int → Prop)
    (fun state value => And (Eq state final) (Eq value Int.zero))
    (fun entry _ rest state value =>
      Exists (fun next : PProd State Reading =>
        And (Eq (step state entry.fst) (Option.some next))
          (And (Eq next.snd entry.snd) (Exists (fun suffix =>
            And (rest next.fst suffix) (Eq value ((cost state entry.fst).add suffix)))))))
    archive initial total

theorem archiveEnds_to_archiveHasClock {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (archive : List (PProd Action Reading)) (initial final : State) (total : Int)
    (h : archiveEnds step cost archive initial final total) :
    archiveHasClock step cost archive initial total :=
  List.rec (motive := fun p => ∀ i t, archiveEnds step cost p i final t →
      archiveHasClock step cost p i t)
    (fun _ _ e => e.right)
    (fun _ _ ih _ _ e => e.elim (fun next s =>
      Exists.intro next (And.intro s.left (And.intro s.right.left
        (s.right.right.elim (fun suffix q =>
          Exists.intro suffix (And.intro (ih next.fst suffix q.left) q.right)))))))
    archive initial total h

theorem archiveEnds_append {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (front suffix : List (PProd Action Reading)) (start mid final : State) (a b : Int)
    (first : archiveEnds step cost front start mid a)
    (last : archiveEnds step cost suffix mid final b) :
    archiveEnds step cost (front.append suffix) start final (a.add b) :=
  List.rec (motive := fun p => ∀ start a, archiveEnds step cost p start mid a →
      archiveEnds step cost (p.append suffix) start final (a.add b))
    (fun start a evidence =>
      have h0 : Eq (a.add b) b :=
        (congrArg (fun x : Int => x.add b) evidence.right).trans (Int.zero_add b)
      Eq.subst (motive := fun t => archiveEnds step cost suffix start final t) h0.symm
        (Eq.subst (motive := fun i => archiveEnds step cost suffix i final b)
          evidence.left.symm last))
    (fun entry _ ih start a first => first.elim (fun next h =>
      h.right.right.elim (fun remaining e =>
        have hc : Eq (a.add b)
          ((cost start entry.fst).add (remaining.add b)) :=
          (congrArg (fun x : Int => x.add b) e.right).trans (Int.add_assoc _ _ _)
        Exists.intro next (And.intro h.left (And.intro h.right.left
          (Exists.intro (remaining.add b)
            (And.intro (ih next.fst remaining e.left) hc)))))))
    front start a first

theorem archiveEnds_single {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (x y : State) (a : Action) (r : Reading) (h : Eq (step x a) (Option.some ⟨y, r⟩)) :
    archiveEnds step cost (List.cons ⟨a, r⟩ List.nil) x y (cost x a) :=
  Exists.intro ⟨y, r⟩ (And.intro h (And.intro rfl
    (Exists.intro Int.zero (And.intro (And.intro rfl rfl) (Int.add_zero _).symm))))

theorem first_unequal_edge_replays {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool)
    (sound : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (front : List (PProd Action Reading)) (x y u v x' y' : State)
    (total : Int) (a : Action) (r : Reading)
    (left : archiveEnds step cost front x u total)
    (right : archiveEnds step cost front y v total)
    (leftStep : Eq (step u a) (Option.some ⟨x', r⟩))
    (rightStep : Eq (step v a) (Option.some ⟨y', r⟩))
    (different : Not (Eq (cost u a) (cost v a))) :
    let witness := front.append (List.cons ⟨a, r⟩ List.nil)
    And (Eq (replayArchiveClock step cost sameReading witness x) (Option.some (total.add (cost u a))))
      (And (Eq (replayArchiveClock step cost sameReading witness y) (Option.some (total.add (cost v a))))
        (Not (Eq (total.add (cost u a)) (total.add (cost v a))))) :=
  let edge : List (PProd Action Reading) := List.cons ⟨a, r⟩ List.nil
  let witness := front.append edge
  have leftEnds := archiveEnds_append step cost front edge x u x' total (cost u a)
    left (archiveEnds_single step cost u x' a r leftStep)
  have rightEnds := archiveEnds_append step cost front edge y v y' total (cost v a)
    right (archiveEnds_single step cost v y' a r rightStep)
  have leftClock := archiveEnds_to_archiveHasClock step cost witness x x' _ leftEnds
  have rightClock := archiveEnds_to_archiveHasClock step cost witness y y' _ rightEnds
  And.intro ((replayArchiveClock_correct_iff step cost sameReading sound witness x _).mpr leftClock)
    (And.intro ((replayArchiveClock_correct_iff step cost sameReading sound witness y _).mpr rightClock)
      (fun h => different (Int.add_left_cancel h)))

/-- An equal-cost archive reaches a pair in either orientation from the given starts. -/
def archiveReachesUnorderedPair {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (front : List (PProd Action Reading)) (x y p q : State) (total : Int) : Prop :=
  Or (And (archiveEnds step cost front x p total) (archiveEnds step cost front y q total))
    (And (archiveEnds step cost front x q total) (archiveEnds step cost front y p total))

theorem unorderedPair_unequal_edge_replays {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool)
    (sound : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (front : List (PProd Action Reading)) (x y p q p' q' : State) (total : Int)
    (a : Action) (r : Reading) (reached : archiveReachesUnorderedPair step cost front x y p q total)
    (leftStep : Eq (step p a) (Option.some ⟨p', r⟩))
    (rightStep : Eq (step q a) (Option.some ⟨q', r⟩))
    (different : Not (Eq (cost p a) (cost q a))) :
    let witness := front.append (List.cons ⟨a, r⟩ List.nil)
    Exists (fun leftTotal => Exists (fun rightTotal =>
      And (Eq (replayArchiveClock step cost sameReading witness x) (Option.some leftTotal))
        (And (Eq (replayArchiveClock step cost sameReading witness y) (Option.some rightTotal))
          (Not (Eq leftTotal rightTotal))))) :=
  reached.elim
    (fun h => Exists.intro (total.add (cost p a)) (Exists.intro (total.add (cost q a))
      (first_unequal_edge_replays step cost sameReading sound front x y p q p' q' total a r
        h.left h.right leftStep rightStep different)))
    (fun h => Exists.intro (total.add (cost q a)) (Exists.intro (total.add (cost p a))
      (first_unequal_edge_replays step cost sameReading sound front x y q p q' p' total a r
        h.left h.right rightStep leftStep (fun e => different e.symm))))

theorem unorderedPair_equal_edge_preserves_reachability {State : Type u} {Action : Type v}
    {Reading : Type w} (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (front : List (PProd Action Reading))
    (x y p q p' q' : State) (total : Int) (a : Action) (r : Reading)
    (reached : archiveReachesUnorderedPair step cost front x y p q total)
    (leftStep : Eq (step p a) (Option.some ⟨p', r⟩))
    (rightStep : Eq (step q a) (Option.some ⟨q', r⟩))
    (same : Eq (cost p a) (cost q a)) :
    archiveReachesUnorderedPair step cost (front.append (List.cons ⟨a, r⟩ List.nil))
      x y p' q' (total.add (cost p a)) :=
  let edge : List (PProd Action Reading) := List.cons ⟨a, r⟩ List.nil
  let witness := front.append edge
  have leftExtend : ∀ start, archiveEnds step cost front start p total →
      archiveEnds step cost witness start p' (total.add (cost p a)) :=
    fun start h => archiveEnds_append step cost front edge start p p' total (cost p a)
      h (archiveEnds_single step cost p p' a r leftStep)
  have rightExtend : ∀ start, archiveEnds step cost front start q total →
      archiveEnds step cost witness start q' (total.add (cost p a)) :=
    fun start h =>
      Eq.subst (motive := fun c => archiveEnds step cost witness start q' (total.add c)) same.symm
        (archiveEnds_append step cost front edge start q q' total (cost q a)
          h (archiveEnds_single step cost q q' a r rightStep))
  Or.elim reached
    (fun h => Or.inl (And.intro (leftExtend x h.left) (rightExtend y h.right)))
    (fun h => Or.inr (And.intro (rightExtend x h.left) (leftExtend y h.right)))

def synchronousRecordedStep {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (p q : State)
    (entry : PProd Action Reading) : Prop :=
  Exists (fun nextP : PProd State Reading => Exists (fun nextQ : PProd State Reading =>
    And (Eq (step p entry.fst) (Option.some nextP))
      (And (Eq (step q entry.fst) (Option.some nextQ))
        (And (Eq nextP.snd entry.snd) (Eq nextQ.snd entry.snd)))))

def HasFirstUnequalEdge {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (archive : List (PProd Action Reading)) (x y : State) : Prop :=
  Exists (fun front : List (PProd Action Reading) =>
    Exists (fun rest : List (PProd Action Reading) =>
      Exists (fun edge : PProd Action Reading =>
        Exists (fun p : State => Exists (fun q : State =>
          Exists (fun total : Int =>
            And (Eq archive (front.append (List.cons edge rest)))
              (And (archiveEnds step cost front x p total)
                (And (archiveEnds step cost front y q total)
                  (And (synchronousRecordedStep step p q edge)
                    (Not (Eq (cost p edge.fst) (cost q edge.fst))))))))))))

private theorem makeFirstUnequalEdge {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (archive front rest : List (PProd Action Reading)) (x y p q : State)
    (edge : PProd Action Reading) (total : Int)
    (split : Eq archive (front.append (List.cons edge rest)))
    (left : archiveEnds step cost front x p total)
    (right : archiveEnds step cost front y q total)
    (legal : synchronousRecordedStep step p q edge)
    (gap : Not (Eq (cost p edge.fst) (cost q edge.fst))) :
    HasFirstUnequalEdge step cost archive x y :=
  Exists.intro front (Exists.intro rest (Exists.intro edge (Exists.intro p
    (Exists.intro q (Exists.intro total
      (And.intro split (And.intro left (And.intro right (And.intro legal gap)))))))))

theorem unequal_runs_have_first_unequal_edge {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (cmp : Int → Int → Bool)
    (cmpSound : ∀ a b, Iff (Eq (cmp a b) Bool.true) (Eq a b))
    (archive : List (PProd Action Reading)) (x y p q : State) (u v : Int)
    (left : archiveEnds step cost archive x p u) (right : archiveEnds step cost archive y q v)
    (different : Not (Eq u v)) :
    HasFirstUnequalEdge step cost archive x y :=
  List.rec (motive := fun a => ∀ x y u v,
      archiveEnds step cost a x p u → archiveEnds step cost a y q v →
      Not (Eq u v) → HasFirstUnequalEdge step cost a x y)
    (fun _ _ _ _ l h diff => False.elim (diff (l.right.trans h.right.symm)))
    (fun edge tail ih x y _ _ l h diff =>
      l.elim (fun lx le =>
      h.elim (fun ry re =>
      le.right.right.elim (fun ul lut =>
      re.right.right.elim (fun vr vrt =>
        let chargeX := cost x edge.fst
        let chargeY := cost y edge.fst
        have split : Or (Eq chargeX chargeY) (Not (Eq chargeX chargeY)) :=
          (Bool.rec (motive := fun b => Eq (cmp chargeX chargeY) b →
            Or (Eq chargeX chargeY) (Not (Eq chargeX chargeY)))
            (fun bad => Or.inr (fun eq =>
              Eq.subst (motive := fun b => Bool.rec (motive := fun _ => Prop) False True b)
                (((cmpSound _ _).mpr eq).symm.trans bad) True.intro))
            (fun good => Or.inl ((cmpSound _ _).mp good))
            (cmp chargeX chargeY)) rfl
        split.elim
          (fun same =>
            have tailDiff : Not (Eq ul vr) := fun e =>
              diff (lut.right.trans ((Eq.map₂ Int.add same e).trans vrt.right.symm))
            (ih lx.fst ry.fst ul vr lut.left vrt.left tailDiff).elim (fun front fr =>
              fr.elim (fun rest rr =>
              rr.elim (fun first fe =>
              fe.elim (fun i ij =>
              ij.elim (fun j jt =>
              jt.elim (fun t evidence =>
                have leftFront : archiveEnds step cost (List.cons edge front) x i (chargeX.add t) :=
                  Exists.intro lx (And.intro le.left (And.intro le.right.left
                    (Exists.intro t (And.intro evidence.right.left rfl))))
                have rightFront : archiveEnds step cost (List.cons edge front) y j (chargeX.add t) :=
                  Exists.intro ry (And.intro re.left (And.intro re.right.left
                    (Exists.intro t (And.intro evidence.right.right.left
                      (congrArg (fun a : Int => a.add t) same)))))
                makeFirstUnequalEdge step cost (List.cons edge tail) (List.cons edge front) rest
                  x y i j first (chargeX.add t) (congrArg (List.cons edge) evidence.left)
                  leftFront rightFront evidence.right.right.right.left
                  evidence.right.right.right.right)))))))
          (fun mismatch =>
            makeFirstUnequalEdge step cost (List.cons edge tail) List.nil tail
              x y x y edge Int.zero rfl (And.intro rfl rfl) (And.intro rfl rfl)
              (Exists.intro lx (Exists.intro ry
                (And.intro le.left (And.intro re.left (And.intro le.right.left re.right.left)))))
              mismatch))))))
    archive x y u v left right different

private theorem singleton_extension_length {A : Type u} (front rest : List A) (entry : A) :
    Nat.le (List.length (front.append (List.cons entry List.nil)))
      (List.length (front.append (List.cons entry rest))) :=
  List.rec (motive := fun xs =>
    Nat.le (List.length (xs.append (List.cons entry List.nil)))
      (List.length (xs.append (List.cons entry rest))))
    (Nat.succ_le_succ (Nat.zero_le (List.length rest)))
    (fun _ _ ih => Nat.succ_le_succ ih) front

private theorem step_with_recorded_reading {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (s : State)
    (entry : PProd Action Reading) (next : PProd State Reading)
    (legal : Eq (step s entry.fst) (Option.some next))
    (read : Eq next.snd entry.snd) :
    Eq (step s entry.fst) (Option.some ⟨next.fst, entry.snd⟩) :=
  Eq.subst (motive := fun reading =>
    Eq (step s entry.fst) (Option.some ⟨next.fst, reading⟩)) read legal

theorem first_mismatch_has_no_longer_witness {State : Type u} {Action : Type v}
    {Reading : Type w} (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (sameReading : Reading → Reading → Bool)
    (sound : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (archive : List (PProd Action Reading)) (x y : State)
    (h : HasFirstUnequalEdge step cost archive x y) :
    Exists (fun short : List (PProd Action Reading) => Exists (fun l : Int => Exists (fun r : Int =>
      And (Nat.le (List.length short) (List.length archive))
        (And (Eq (replayArchiveClock step cost sameReading short x) (Option.some l))
          (And (Eq (replayArchiveClock step cost sameReading short y) (Option.some r))
            (Not (Eq l r))))))) :=
  h.elim (fun front hf => hf.elim (fun rest hr => hr.elim (fun edge he =>
    he.elim (fun p hp => hp.elim (fun q hq => hq.elim (fun total packet =>
      let left := packet.right.left
      let right := packet.right.right.left
      let shorter := front.append (List.cons edge List.nil)
      have lengthBound : Nat.le (List.length shorter) (List.length archive) :=
        Eq.subst (motive := fun entries => Nat.le (List.length shorter) (List.length entries))
          packet.left.symm (singleton_extension_length front rest edge)
      packet.right.right.right.left.elim (fun nextP hl => hl.elim (fun nextQ legal =>
        have lp := step_with_recorded_reading step p edge nextP legal.left legal.right.right.left
        have rp := step_with_recorded_reading step q edge nextQ legal.right.left legal.right.right.right
        have pair := first_unequal_edge_replays step cost sameReading sound front x y p q
          nextP.fst nextQ.fst total edge.fst edge.snd left right lp rp packet.right.right.right.right
        Exists.intro shorter (Exists.intro (total.add (cost p edge.fst))
          (Exists.intro (total.add (cost q edge.fst)) (And.intro lengthBound pair)))))))))))

private theorem archiveHasClock_has_endpoint {State : Type u} {Action : Type v}
    {Reading : Type w} (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int)
    (archive : List (PProd Action Reading)) (initial : State) (total : Int)
    (h : archiveHasClock step cost archive initial total) :
    Exists (fun final => archiveEnds step cost archive initial final total) :=
  List.rec (motive := fun a => ∀ x t, archiveHasClock step cost a x t →
      Exists (fun final => archiveEnds step cost a x final t))
    (fun x _ e => Exists.intro x (And.intro rfl e))
    (fun _ _ ih _ _ h =>
      h.elim (fun next start => start.right.right.elim (fun tail suffix =>
        (ih next.fst tail suffix.left).elim (fun final toFinal =>
          Exists.intro final (Exists.intro next
            (And.intro start.left (And.intro start.right.left
              (Exists.intro tail (And.intro toFinal suffix.right)))))))))
    archive initial total h

private theorem singleton_extension_length_eq {A : Type u} (front : List A) (entry : A) :
    Eq (List.length (front.append (List.cons entry List.nil))) (List.length front).succ :=
  List.rec (motive := fun xs =>
    Eq (List.length (xs.append (List.cons entry List.nil))) (List.length xs).succ)
    rfl (fun _ _ ih => congrArg Nat.succ ih) front

/-- Two successful, unequal replays of an archive within the action budget. -/
def replayAmbiguityWithin {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (sameReading : Reading → Reading → Bool)
    (x y : State) (budget : Nat) : Prop :=
  Exists (fun archive : List (PProd Action Reading) => Exists (fun l : Int =>
    Exists (fun r : Int => And (Nat.le (List.length archive) budget)
      (And (Eq (replayArchiveClock step cost sameReading archive x) (Option.some l))
        (And (Eq (replayArchiveClock step cost sameReading archive y) (Option.some r))
          (Not (Eq l r)))))))

/-- An equal-cost synchronized prefix reaches an unequal-cost legal edge. -/
def reachableMismatchWithin {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (x y : State) (depth : Nat) : Prop :=
  Exists (fun front : List (PProd Action Reading) => Exists (fun edge : PProd Action Reading =>
    Exists (fun p : State => Exists (fun q : State => Exists (fun total : Int =>
      And (Nat.le (List.length front) depth)
        (And (archiveEnds step cost front x p total)
          (And (archiveEnds step cost front y q total)
            (And (synchronousRecordedStep step p q edge)
              (Not (Eq (cost p edge.fst) (cost q edge.fst)))))))))))

private theorem zero_budget_no_ambiguity {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (sameReading : Reading → Reading → Bool)
    (x y : State) : Not (replayAmbiguityWithin step cost sameReading x y Nat.zero) :=
  fun found => found.elim (fun archive h => h.elim (fun l hl => hl.elim (fun r =>
    List.rec (motive := fun a => And (Nat.le (List.length a) Nat.zero)
        (And (Eq (replayArchiveClock step cost sameReading a x) (Option.some l))
          (And (Eq (replayArchiveClock step cost sameReading a y) (Option.some r)) (Not (Eq l r)))) → False)
      (fun h0 =>
        let get := fun (z : Option Int) => z.getD Int.zero
        h0.right.right.right ((congrArg get h0.right.left.symm).trans
          (congrArg get h0.right.right.left)))
      (fun _ rest _ hCons => Nat.not_succ_le_zero (List.length rest) hCons.left) archive)))

/-- Ambiguity within an action budget is equivalent to an equal-cost prefix that
    reaches a legal unequal-cost edge within that budget. -/
theorem replay_ambiguity_within_succ_iff {State : Type u} {Action : Type v}
    {Reading : Type w} (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ p q, Iff (Eq (sameReading p q) Bool.true) (Eq p q))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ p q, Iff (Eq (sameCost p q) Bool.true) (Eq p q))
    (x y : State) (depth : Nat) :
    Iff (replayAmbiguityWithin step cost sameReading x y depth.succ)
      (reachableMismatchWithin step cost x y depth) :=
  Iff.intro
    (fun existsReplay => existsReplay.elim (fun archive hr => hr.elim (fun l hl => hl.elim (fun r h =>
      let left := (replayArchiveClock_correct_iff step cost sameReading readingSound archive x l).mp h.right.left
      let right := (replayArchiveClock_correct_iff step cost sameReading readingSound archive y r).mp h.right.right.left
      (archiveHasClock_has_endpoint step cost archive x l left).elim (fun leftEnd leftRun =>
        (archiveHasClock_has_endpoint step cost archive y r right).elim (fun rightEnd rightRun =>
          (unequal_runs_have_first_unequal_edge step cost sameCost costSound archive x y leftEnd rightEnd
            l r leftRun rightRun h.right.right.right).elim (fun front hf =>
            hf.elim (fun rest ht => ht.elim (fun edge he =>
              he.elim (fun p hp => hp.elim (fun q hq => hq.elim (fun total once =>
                have hTrunc : Nat.le (List.length (front.append (List.cons edge List.nil))) (List.length archive) :=
                  Eq.subst (motive := fun path => Nat.le (List.length (front.append (List.cons edge List.nil)))
                    (List.length path)) once.left.symm (singleton_extension_length front rest edge)
                have hDepth : Nat.le (List.length front) depth :=
                  Nat.le_of_succ_le_succ
                    (Eq.subst (motive := fun n => Nat.le n depth.succ)
                      (singleton_extension_length_eq front edge) (Nat.le_trans hTrunc h.left))
                Exists.intro front (Exists.intro edge (Exists.intro p (Exists.intro q
                  (Exists.intro total (And.intro hDepth once.right)))))))))))))))))
    (fun existsEdge => existsEdge.elim (fun front hf => hf.elim (fun edge he =>
      he.elim (fun p hp => hp.elim (fun q hq => hq.elim (fun total once =>
        let archive := front.append (List.cons edge List.nil)
        have decomp : HasFirstUnequalEdge step cost archive x y :=
          makeFirstUnequalEdge step cost archive front List.nil x y p q edge total
            rfl once.right.left once.right.right.left
            once.right.right.right.left once.right.right.right.right
        (first_mismatch_has_no_longer_witness step cost sameReading readingSound archive x y decomp).elim
          (fun short hs => hs.elim (fun l hl => hl.elim (fun r h =>
            have hDepth : Nat.le (List.length archive) depth.succ :=
              Eq.subst (motive := fun n => Nat.le n depth.succ)
                (singleton_extension_length_eq front edge).symm (Nat.succ_le_succ once.left)
            Exists.intro short (Exists.intro l (Exists.intro r
              (And.intro (Nat.le_trans h.left hDepth) h.right))))))))))))

/-- An ambiguity witness starts from two allowed states. -/
def allowedReplayAmbiguityWithin {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (sameReading : Reading → Reading → Bool)
    (allowed : State → Prop) (budget : Nat) : Prop :=
  Exists (fun x : State => Exists (fun y : State => And (allowed x)
    (And (allowed y) (replayAmbiguityWithin step cost sameReading x y budget))))

private theorem archiveClocks_agree_of_depthCoverage {State : Type u} {Action : Type v}
    {Reading : Type w} (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (covered : Nat → State → State → Prop) (limit : Nat)
    (checked : ∀ depth x y a (l r : PProd State Reading), Nat.lt depth limit → covered depth x y →
      Eq (step x a) (Option.some l) → Eq (step y a) (Option.some r) →
      Eq l.snd r.snd → And (Eq (cost x a) (cost y a)) (covered depth.succ l.fst r.fst))
    (archive : List (PProd Action Reading)) (depth : Nat) (x y : State) (left right : Int)
    (fits : Nat.le (depth.add archive.length) limit) (initial : covered depth x y)
    (leftClock : archiveHasClock step cost archive x left)
    (rightClock : archiveHasClock step cost archive y right) : Eq left right :=
  List.rec (motive := fun entries => ∀ (d : Nat) x y l r, Nat.le (d.add entries.length) limit → covered d x y →
      archiveHasClock step cost entries x l → archiveHasClock step cost entries y r → Eq l r)
    (fun _ _ _ _ _ _ _ atLeft atRight => atLeft.trans atRight.symm)
    (fun entry suffix ih d p q _ _ bound reached atLeft atRight =>
      have nextBound : Nat.le (d.succ.add suffix.length) limit :=
        Eq.subst (motive := fun n => Nat.le n limit)
          ((Nat.add_succ d suffix.length).trans (Nat.succ_add d suffix.length).symm) bound
      have within : Nat.lt d limit := Nat.le_trans (Nat.le_add_right d.succ suffix.length) nextBound
      atLeft.elim (fun nextP pl => atRight.elim (fun nextQ qr =>
        have next := checked d p q entry.fst nextP nextQ within reached pl.left qr.left
          (pl.right.left.trans qr.right.left.symm)
        pl.right.right.elim (fun leftSuffix hl => qr.right.right.elim (fun rightSuffix hr =>
          have remaining := ih d.succ nextP.fst nextQ.fst leftSuffix rightSuffix nextBound
            next.right hl.left hr.left
          hl.right.trans ((congrArg (fun c : Int => c.add leftSuffix) next.left).trans
            ((congrArg (Int.add (cost q entry.fst)) remaining).trans hr.right.symm)))))))
    archive depth x y left right fits initial leftClock rightClock

/-- If every covered pair below the depth limit has a fully checked row and
    each synchronized successor is covered at the next depth, every archive
    within the limit has agreeing replays from the allowed starts. -/
theorem noReplayAmbiguityWithin_of_depthCoverage {State : Type u} {Action : Type v}
    {Reading : Type w} (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (allowed : State → Prop) (limit : Nat) (covered : Nat → State → State → Prop)
    (initial : ∀ x y, allowed x → allowed y → covered Nat.zero x y)
    (checked : ∀ depth x y a (l r : PProd State Reading), Nat.lt depth limit → covered depth x y →
      Eq (step x a) (Option.some l) → Eq (step y a) (Option.some r) →
      Eq l.snd r.snd → And (Eq (cost x a) (cost y a)) (covered depth.succ l.fst r.fst)) :
    Not (allowedReplayAmbiguityWithin step cost sameReading allowed limit) :=
  fun ambiguous => ambiguous.elim (fun x first => first.elim (fun y pair =>
    pair.right.right.elim (fun archive had => had.elim (fun l lhs => lhs.elim (fun r data =>
      have fits : Nat.le (Nat.zero.add archive.length) limit :=
        Eq.subst (motive := fun n => Nat.le n limit) (Nat.zero_add archive.length).symm data.left
      have common := archiveClocks_agree_of_depthCoverage step cost covered limit checked archive Nat.zero x y l r
        fits (initial x y pair.left pair.right.left)
        ((replayArchiveClock_correct_iff step cost sameReading readingSound archive x l).mp data.right.left)
        ((replayArchiveClock_correct_iff step cost sameReading readingSound archive y r).mp data.right.right.left)
      data.right.right.right common)))))

/-- A relation closed under synchronized steps of equal cost certifies agreement
    on entire archives from every related pair of states. -/
theorem archiveClocks_agree_of_synchronizedClosure {State : Type u} {Action : Type v}
    {Reading : Type w} (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (related : State → State → Prop)
    (closed : ∀ x y a (nextX nextY : PProd State Reading), related x y →
      Eq (step x a) (Option.some nextX) → Eq (step y a) (Option.some nextY) →
      Eq nextX.snd nextY.snd → And (Eq (cost x a) (cost y a)) (related nextX.fst nextY.fst))
    (archive : List (PProd Action Reading)) (x y : State) (left right : Int)
    (fromRelated : related x y) (leftClock : archiveHasClock step cost archive x left)
    (rightClock : archiveHasClock step cost archive y right) : Eq left right :=
  let limit := Nat.zero.add archive.length
  archiveClocks_agree_of_depthCoverage step cost (fun _ => related) limit (fun _ p q a l r _ =>
    closed p q a l r) archive Nat.zero x y left right (Nat.le_refl limit)
      fromRelated leftClock rightClock

/-- A closed relation covering all indexed initial pairs certifies the finite
    decoder on every successful replay. -/
theorem recoverFiniteArchive_of_synchronizedClosure {State : Type u} {Action : Type v}
    {Reading : Type w} (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (related : State → State → Prop)
    (closed : ∀ x y a (nextX nextY : PProd State Reading), related x y →
      Eq (step x a) (Option.some nextX) → Eq (step y a) (Option.some nextY) →
      Eq nextX.snd nextY.snd → And (Eq (cost x a) (cost y a)) (related nextX.fst nextY.fst))
    (initial : Nat → State) (starts : Nat)
    (initialPairs : ∀ i j, Nat.lt i starts → Nat.lt j starts → related (initial i) (initial j))
    (archive : List (PProd Action Reading)) (i : Nat) (total : Int) (inside : Nat.lt i starts)
    (replays : Eq (replayArchiveClock step cost sameReading archive (initial i)) (Option.some total)) :
    Eq (recoverFiniteArchive (fun path index => replayArchiveClock step cost sameReading path (initial index))
      starts archive) (Option.some total) :=
  let replay := fun path index => replayArchiveClock step cost sameReading path (initial index)
  (recoverFiniteArchive_correct_iff replay starts).mpr
    (fun path j k left right hj hk rj rk =>
      archiveClocks_agree_of_synchronizedClosure step cost related closed path (initial j) (initial k) left right
        (initialPairs j k hj hk)
        ((replayArchiveClock_correct_iff step cost sameReading readingSound path (initial j) left).mp rj)
        ((replayArchiveClock_correct_iff step cost sameReading readingSound path (initial k) right).mp rk))
    archive i total inside replays

/-- A mismatch found at a depth is globally shortest when earlier depths have
    no reachable mismatches from any allowed start pair. -/
theorem first_reachable_mismatch_is_shortest {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ p q, Iff (Eq (sameReading p q) Bool.true) (Eq p q))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ p q, Iff (Eq (sameCost p q) Bool.true) (Eq p q))
    (allowed : State → Prop) (depth : Nat)
    (hit : Exists (fun x : State => Exists (fun y : State => And (allowed x)
      (And (allowed y) (reachableMismatchWithin step cost x y depth)))))
    (earlier : ∀ x y, allowed x → allowed y → ∀ d, Nat.lt d depth →
      Not (reachableMismatchWithin step cost x y d)) :
    And (allowedReplayAmbiguityWithin step cost sameReading allowed depth.succ)
      (Not (allowedReplayAmbiguityWithin step cost sameReading allowed depth)) :=
  let equivalence := replay_ambiguity_within_succ_iff step cost sameReading readingSound sameCost costSound
  let NoEarlierMismatch := fun bound => ∀ x y, allowed x → allowed y → ∀ d, Nat.lt d bound →
    Not (reachableMismatchWithin step cost x y d)
  have witness : allowedReplayAmbiguityWithin step cost sameReading allowed depth.succ :=
    hit.elim (fun x hx => hx.elim (fun y fromAllowed =>
      Exists.intro x (Exists.intro y (And.intro fromAllowed.left
        (And.intro fromAllowed.right.left ((equivalence x y depth).mpr fromAllowed.right.right))))))
  have noShorter : Not (allowedReplayAmbiguityWithin step cost sameReading allowed depth) :=
    Nat.rec (motive := fun bound => NoEarlierMismatch bound →
        Not (allowedReplayAmbiguityWithin step cost sameReading allowed bound))
      (fun _ found => found.elim (fun x hx => hx.elim (fun y fromAllowed =>
        zero_budget_no_ambiguity step cost sameReading x y fromAllowed.right.right)))
      (fun prior _ scanned found => found.elim (fun x hx => hx.elim (fun y fromAllowed =>
        scanned x y fromAllowed.left fromAllowed.right.left prior (Nat.le_refl prior.succ)
          ((equivalence x y prior).mp fromAllowed.right.right))))
      depth earlier
  And.intro witness noShorter

end Omega.Computability
