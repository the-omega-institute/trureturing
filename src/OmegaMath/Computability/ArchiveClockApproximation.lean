module
prelude
public import OmegaMath.Computability.ArchiveClock

/-! Omega original.

Minimax estimates of archive clocks from their compatible replay costs.
-/

namespace Omega.Computability
open Omega

noncomputable section
@[expose] public section

/-- An estimate is within the integer radius of every value between the two
    possible extreme replays. -/
def archiveCenterWithin (lower upper estimate : Int) (radius : Nat) : Prop :=
  ∀ value, Int.le lower value → Int.le value upper →
    And (Int.le value (estimate.add (Int.ofNat radius)))
      (Int.le estimate (value.add (Int.ofNat radius)))

theorem archiveCenterWithin_endpoints (lower upper estimate : Int) (radius : Nat)
    (ordered : Int.le lower upper) :
    Iff (archiveCenterWithin lower upper estimate radius)
      (And (Int.le (upper.sub (Int.ofNat radius)) estimate)
        (Int.le estimate (lower.add (Int.ofNat radius)))) :=
  let width := Int.ofNat radius
  Iff.intro
    (fun covers =>
      let right := (covers upper ordered (Int.le_refl upper)).left
      let left := (covers lower (Int.le_refl lower) ordered).right
      have translated := Int.add_le_add_right right width.neg
      have back : Int.le (upper.sub width) ((estimate.add width).sub width) :=
        Eq.subst (motive := Int.le (upper.sub width)) Int.sub_eq_add_neg.symm
          (Eq.subst (motive := fun x => Int.le x ((estimate.add width).add width.neg))
            Int.sub_eq_add_neg.symm translated)
      And.intro (Eq.subst (motive := Int.le (upper.sub width))
        (Int.add_sub_cancel estimate width) back) left)
    (fun endpoints _ left right =>
      have reachesUpper : Int.le upper (estimate.add width) :=
        Eq.subst (motive := fun x => Int.le x (estimate.add width))
          (Int.sub_add_cancel upper width) (Int.add_le_add_right endpoints.left width)
      And.intro (Int.le_trans right reachesUpper)
        (Int.le_trans endpoints.right (Int.add_le_add_right left width)))

/-- Rounded-up half of a natural number, computed with Euclidean division. -/
def archiveRoundedHalf (spread : Nat) : Nat :=
  (Omega.Arithmetic.divMod spread.succ Nat.zero.succ.succ).quotient

private theorem quotientBelow (number divisor bound : Nat) (positive : Nat.lt Nat.zero divisor) :
    Iff (Nat.lt (Omega.Arithmetic.divMod number divisor).quotient bound) (Nat.lt number (divisor.mul bound)) :=
  let division := Omega.Arithmetic.divMod number divisor
  let q := division.quotient
  let r := division.remainder
  have verified := Omega.Arithmetic.divMod_spec number divisor positive
  have beforeNext : Nat.lt number (divisor.mul q.succ) :=
    let residueBound := Omega.Arithmetic.add_lt_add_left verified.right (divisor.mul q)
    Eq.subst (motive := fun a => Nat.lt a (divisor.mul q.succ)) verified.left.symm
      (Eq.subst (motive := Nat.lt ((divisor.mul q).add r)) (Nat.mul_succ divisor q).symm residueBound)
  have afterQuotient : Nat.le (divisor.mul q) number :=
    Eq.subst (motive := Nat.le (divisor.mul q)) verified.left.symm (Nat.le_add_right (divisor.mul q) r)
  Iff.intro
    (fun earlier => Omega.Arithmetic.lt_of_lt_of_le beforeNext
      (Omega.Arithmetic.mul_le_mul_left earlier divisor))
    (fun within => (Omega.Arithmetic.le_or_lt bound q).elim
      (fun tooHigh => False.elim (Omega.Arithmetic.lt_irrefl number
        (Omega.Arithmetic.lt_of_lt_of_le within
          (Nat.le_trans (Omega.Arithmetic.mul_le_mul_left tooHigh divisor) afterQuotient))))
      (fun good => good))

theorem archiveRoundedHalf_le_iff (spread radius : Nat) :
    Iff (Nat.le (archiveRoundedHalf spread) radius) (Nat.le spread (radius.add radius)) :=
  let two := Nat.zero.succ.succ
  have twoPositive : Nat.lt Nat.zero two := Nat.le.step (Nat.le_refl Nat.zero.succ)
  have twiceSucc :
      Eq (two.mul radius.succ) (radius.add radius).succ.succ :=
    (Nat.two_mul radius.succ).trans
      ((Nat.add_succ radius.succ radius).trans (congrArg Nat.succ (Nat.succ_add radius radius)))
  let divCmp := quotientBelow spread.succ two radius.succ twoPositive
  let oneInside := Nat.lt_succ_iff (m := archiveRoundedHalf spread) (n := radius)
  Iff.intro
    (fun fits =>
      let h := Eq.subst (motive := Nat.lt spread.succ) twiceSucc (divCmp.mp (oneInside.mpr fits))
      Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))
    (fun fits =>
      have four : Nat.lt spread.succ (radius.add radius).succ.succ :=
        Nat.succ_le_succ (Nat.succ_le_succ fits)
      oneInside.mp (divCmp.mpr (Eq.subst (motive := Nat.lt spread.succ) twiceSucc.symm four)))

private theorem spreadAsTranslation (lower upper : Int) (ordered : Int.le lower upper) :
    Eq (lower.add (Int.ofNat (upper.sub lower).natAbs)) upper :=
  (Int.le.dest ordered).elim (fun spread translates =>
    have diff := (congrArg (fun x : Int => x.sub lower) translates.symm).trans
      ((congrArg (fun x : Int => x.sub lower) (Int.add_comm lower (Int.ofNat spread))).trans
        (Int.add_sub_cancel (Int.ofNat spread) lower))
    have magnitude := (congrArg Int.natAbs diff).trans (Int.natAbs_natCast spread)
    (congrArg (fun magnitude => lower.add (Int.ofNat magnitude)) magnitude).trans translates)

/-- The least possible integer radius over a fibre is half the difference
    between its extrema, rounded up. -/
def minimumArchiveRadius (lower upper : Int) : Nat :=
  archiveRoundedHalf (upper.sub lower).natAbs

private theorem naturalCostsOrdered {a b : Nat} :
    Iff (Int.le (Int.ofNat a) (Int.ofNat b)) (Nat.le a b) :=
  Iff.intro
    (fun ordered => (Int.le.dest ordered).elim (fun amount step =>
      Eq.subst (motive := Nat.le a) (Int.ofNat_inj.mp step) (Nat.le_add_right a amount)))
    (fun ordered => Nat.le.rec (motive := fun k _ => Int.le (Int.ofNat a) (Int.ofNat k))
      (Int.le_refl (Int.ofNat a))
      (fun {k} _ before => Int.le_trans before (Int.le.intro Nat.zero.succ
        (congrArg Int.ofNat ((Nat.add_succ k Nat.zero).trans (congrArg Nat.succ (Nat.add_zero k))))))
      ordered)

private theorem centerAtLowerPlusRadius (lower upper : Int) (radius : Nat)
    (ordered : Int.le lower upper) (fits : Nat.le (minimumArchiveRadius lower upper) radius) :
    archiveCenterWithin lower upper (lower.add (Int.ofNat radius)) radius :=
  let r := Int.ofNat radius
  let spread := (upper.sub lower).natAbs
  have translate := spreadAsTranslation lower upper ordered
  have twoR : Eq ((lower.add r).add r) (lower.add (Int.ofNat (radius.add radius))) :=
    (Int.add_assoc lower r r).trans (congrArg lower.add (Eq.refl (Int.ofNat (radius.add radius))))
  have bounded := (archiveRoundedHalf_le_iff spread radius).mp fits
  have translated := Int.add_le_add_left (naturalCostsOrdered.mpr bounded) lower
  have atRight : Int.le upper ((lower.add r).add r) :=
    Eq.subst (motive := fun x => Int.le x ((lower.add r).add r)) translate
      (Eq.subst (motive := Int.le (lower.add (Int.ofNat spread))) twoR.symm translated)
  fun _ left right => And.intro (Int.le_trans right atRight) (Int.add_le_add_right left r)

theorem archiveCenter_exists_iff_radius (lower upper : Int) (radius : Nat) (ordered : Int.le lower upper) :
    Iff (Exists (fun estimate => archiveCenterWithin lower upper estimate radius))
      (Nat.le (minimumArchiveRadius lower upper) radius) :=
  let r := Int.ofNat radius
  let spread := (upper.sub lower).natAbs
  have translate := spreadAsTranslation lower upper ordered
  have twoR : Eq ((lower.add r).add r) (lower.add (Int.ofNat (radius.add radius))) :=
    (Int.add_assoc lower r r).trans (congrArg lower.add (Eq.refl (Int.ofNat (radius.add radius))))
  let enough := archiveRoundedHalf_le_iff spread radius
  Iff.intro
    (fun existsCenter => existsCenter.elim (fun _ possible =>
      have upperBound : Int.le upper ((lower.add r).add r) := Int.le_trans
        (possible upper ordered (Int.le_refl upper)).left
        (Int.add_le_add_right (possible lower (Int.le_refl lower) ordered).right r)
      have relative := Eq.subst (motive := fun x => Int.le x (lower.add (Int.ofNat (radius.add radius))))
        translate.symm (Eq.subst (motive := Int.le upper) twoR upperBound)
      enough.mpr (naturalCostsOrdered.mp (Int.le_of_add_le_add_left relative))))
    (fun enoughRadius => Exists.intro (lower.add r)
      (centerAtLowerPlusRadius lower upper radius ordered enoughRadius))

/-- The possible cost obtained by replaying an archive from an indexed start. -/
def archivePossibleCost {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State)
    (archive : List (PProd Action Reading)) (total : Int) : Prop :=
  Exists (fun i => Exists (fun x : State =>
    And (Eq (archiveStartAt starts i) (Option.some x))
      (Eq (replayArchiveClock step cost sameReading archive x) (Option.some total))))

/-- When both extreme costs are attained, checking just those costs determines
    the admissible estimates for all possible replays. -/
theorem archiveReplayEstimate_iff_extremes {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State) (archive : List (PProd Action Reading))
    (lower upper estimate : Int) (radius : Nat)
    (attainsLower : archivePossibleCost step cost sameReading starts archive lower)
    (attainsUpper : archivePossibleCost step cost sameReading starts archive upper)
    (extremes : ∀ total, archivePossibleCost step cost sameReading starts archive total →
      And (Int.le lower total) (Int.le total upper)) :
    Iff (∀ total, archivePossibleCost step cost sameReading starts archive total →
        And (Int.le total (estimate.add (Int.ofNat radius)))
          (Int.le estimate (total.add (Int.ofNat radius))))
      (archiveCenterWithin lower upper estimate radius) :=
  let r := Int.ofNat radius
  Iff.intro
    (fun fits _ aboveBelow belowAbove =>
      And.intro (Int.le_trans belowAbove (fits upper attainsUpper).left)
        (Int.le_trans (fits lower attainsLower).right (Int.add_le_add_right aboveBelow r)))
    (fun bracket total possible =>
      let bounds := extremes total possible
      bracket total bounds.left bounds.right)

theorem archiveReplayEstimate_exists_iff_minimum {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State) (archive : List (PProd Action Reading))
    (lower upper : Int) (radius : Nat)
    (attainsLower : archivePossibleCost step cost sameReading starts archive lower)
    (attainsUpper : archivePossibleCost step cost sameReading starts archive upper)
    (extremes : ∀ total, archivePossibleCost step cost sameReading starts archive total →
      And (Int.le lower total) (Int.le total upper)) :
    Iff (Exists (fun estimate => ∀ total, archivePossibleCost step cost sameReading starts archive total →
        And (Int.le total (estimate.add (Int.ofNat radius)))
          (Int.le estimate (total.add (Int.ofNat radius)))))
      (Nat.le (minimumArchiveRadius lower upper) radius) :=
  let interval := archiveCenter_exists_iff_radius lower upper radius (extremes upper attainsUpper).left
  let criterion := fun estimate => archiveReplayEstimate_iff_extremes step cost sameReading starts archive lower
    upper estimate radius attainsLower attainsUpper extremes
  Iff.intro
    (fun existsEstimate => interval.mp (existsEstimate.elim (fun estimate fits =>
      Exists.intro estimate ((criterion estimate).mp fits))))
    (fun capacity => (interval.mpr capacity).elim (fun estimate covers =>
      Exists.intro estimate ((criterion estimate).mpr covers)))

private def integerNonnegative (x : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun _ => Bool.true) (fun _ => Bool.false) x

private theorem integerNonnegative_correct (x : Int) :
    Iff (Eq (integerNonnegative x) Bool.true) (Int.NonNeg x) :=
  Int.rec (motive := fun value => Iff (Eq (integerNonnegative value) Bool.true) (Int.NonNeg value))
    (fun n => Iff.intro (fun _ => Int.NonNeg.mk n) (fun _ => rfl))
    (fun n => Iff.intro
      (fun impossible => Eq.subst (motive := fun b => Bool.rec (motive := fun _ => Prop)
        (Int.NonNeg (Int.negSucc n)) True b) impossible.symm True.intro)
      (fun proof => False.elim (Int.not_nonneg_negSucc n proof))) x

private def costLe (left right : Int) : Bool :=
  integerNonnegative (right.sub left)

private theorem costLe_correct (left right : Int) : Iff (Eq (costLe left right) Bool.true) (Int.le left right) :=
  let sign := integerNonnegative_correct (right.sub left)
  Iff.intro (fun yes => Int.le_def.mpr (sign.mp yes)) (fun yes => sign.mpr (Int.le_def.mp yes))

private def addCostBounds (cost : Int) (bounds : PProd Int Int) : PProd Int Int :=
  ⟨Bool.rec (motive := fun _ => Int) bounds.fst cost (costLe cost bounds.fst),
    Bool.rec (motive := fun _ => Int) cost bounds.snd (costLe cost bounds.snd)⟩

private theorem costOrderBranches (left right : Int) (P : Bool → Prop)
    (whenLE : Int.le left right → P Bool.true)
    (whenGT : Int.le right left → P Bool.false) : P (costLe left right) :=
  (Bool.rec (motive := fun b => Eq (costLe left right) b → P b)
    (fun no => whenGT ((Int.le_total left right).elim
      (fun original => False.elim
        (Eq.subst (motive := fun b => Bool.rec (motive := fun _ => Prop) True False b)
          (no.symm.trans ((costLe_correct left right).mpr original)) True.intro))
      (fun flipped => flipped)))
    (fun yes => whenLE ((costLe_correct left right).mp yes)) (costLe left right)) rfl

private theorem addCostLower (cost : Int) (bounds : PProd Int Int) :
    let lower := (addCostBounds cost bounds).fst
    And (Int.le lower cost) (And (Int.le lower bounds.fst) (Or (Eq lower cost) (Eq lower bounds.fst))) :=
  let result := fun bit => Bool.rec (motive := fun _ => Int) bounds.fst cost bit
  costOrderBranches cost bounds.fst (fun b => And (Int.le (result b) cost)
    (And (Int.le (result b) bounds.fst) (Or (Eq (result b) cost) (Eq (result b) bounds.fst))))
    (fun lower => And.intro (Int.le_refl cost) (And.intro lower (Or.inl rfl)))
    (fun lower => And.intro lower (And.intro (Int.le_refl bounds.fst) (Or.inr rfl)))

private theorem addCostUpper (cost : Int) (bounds : PProd Int Int) :
    let upper := (addCostBounds cost bounds).snd
    And (Int.le cost upper) (And (Int.le bounds.snd upper) (Or (Eq upper cost) (Eq upper bounds.snd))) :=
  let result := fun bit => Bool.rec (motive := fun _ => Int) cost bounds.snd bit
  costOrderBranches cost bounds.snd (fun b => And (Int.le cost (result b))
    (And (Int.le bounds.snd (result b)) (Or (Eq (result b) cost) (Eq (result b) bounds.snd))))
    (fun upper => And.intro upper (And.intro (Int.le_refl bounds.snd) (Or.inr rfl)))
    (fun upper => And.intro (Int.le_refl cost) (And.intro upper (Or.inl rfl)))

private def addOptionalCosts (cost : Int) (bounds : Option (PProd Int Int)) : Option (PProd Int Int) :=
  Option.casesOn (motive := fun _ => Option (PProd Int Int)) bounds (Option.some ⟨cost, cost⟩)
    (fun earlier => Option.some (addCostBounds cost earlier))

/-- The minimum and maximum of the successful replays, if any. -/
@[no_expose] def archiveReplayExtrema {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State)
    (archive : List (PProd Action Reading)) : Option (PProd Int Int) :=
  List.rec (motive := fun _ => Option (PProd Int Int)) Option.none (fun head _ bounds =>
    Option.casesOn (motive := fun _ => Option (PProd Int Int))
      (replayArchiveClock step cost sameReading archive head) bounds (fun result => addOptionalCosts result bounds)) starts

private theorem noReplayAtMissingStart {A : Type u} (x : A)
    (impossible : Eq (Option.none : Option A) (Option.some x)) : False :=
  Eq.subst (motive := fun result => Option.casesOn (motive := fun _ => Prop) result True (fun _ => False))
    impossible True.intro

private theorem archivePossibleCost_cons {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (archive : List (PProd Action Reading))
    (head : State) (tail : List State) (total : Int) :
    Iff (archivePossibleCost step cost sameReading (List.cons head tail) archive total)
      (Or (Eq (replayArchiveClock step cost sameReading archive head) (Option.some total))
        (archivePossibleCost step cost sameReading tail archive total)) :=
  let replay := replayArchiveClock step cost sameReading archive
  let Target := Or (Eq (replay head) (Option.some total)) (archivePossibleCost step cost sameReading tail archive total)
  Iff.intro
    (fun evidence => evidence.elim (fun index proof => proof.elim (fun x hx =>
      (Nat.rec (motive := fun i => Eq (archiveStartAt (List.cons head tail) i) (Option.some x) → Target)
        (fun atHead =>
          have same := congrArg (fun (o : Option State) => o.getD head) atHead
          Or.inl (Eq.subst (motive := fun y => Eq (replay y) (Option.some total)) same.symm hx.right))
        (fun j _ atTail => Or.inr (Exists.intro j (Exists.intro x (And.intro atTail hx.right)))) index) hx.left)))
    (fun evidence => evidence.elim
      (fun atHead => Exists.intro Nat.zero (Exists.intro head (And.intro rfl atHead)))
      (fun atTail => atTail.elim (fun i orAt => orAt.elim (fun x hx =>
        Exists.intro i.succ (Exists.intro x (And.intro hx.left hx.right))))))

private def boundsDescribe (possible : Int → Prop) (result : Option (PProd Int Int)) : Prop :=
  Option.casesOn (motive := fun _ => Prop) result (∀ c, possible c → False)
    (fun bounds => And (possible bounds.fst) (And (possible bounds.snd)
      (∀ c, possible c → And (Int.le bounds.fst c) (Int.le c bounds.snd))))

private theorem addingPossibleCost (observed : Int) (possible : Int → Prop) (old : Option (PProd Int Int))
    (previous : boundsDescribe possible old) :
    boundsDescribe (fun c => Or (Eq c observed) (possible c)) (addOptionalCosts observed old) :=
  let update := fun bounds => boundsDescribe (fun c => Or (Eq c observed) (possible c))
    (addOptionalCosts observed bounds)
  (Option.casesOn (motive := fun prior => boundsDescribe possible prior → update prior) old
    (fun noEarlier => And.intro (Or.inl rfl) (And.intro (Or.inl rfl) (fun c yes =>
      yes.elim
        (fun same => And.intro (Int.le_of_eq same.symm) (Int.le_of_eq same))
        (fun impossible => False.elim (noEarlier c impossible)))))
    (fun range yes =>
      let minimum := addCostLower observed range
      let maximum := addCostUpper observed range
      have persists : ∀ value, possible value → Or (Eq value observed) (possible value) :=
        fun _ wasPossible => Or.inr wasPossible
      And.intro
        (minimum.right.right.elim Or.inl
          (fun same => persists _ (Eq.subst (motive := possible) same.symm yes.left)))
        (And.intro
          (maximum.right.right.elim Or.inl
            (fun same => persists _ (Eq.subst (motive := possible) same.symm yes.right.left)))
          (fun c sought => sought.elim
            (fun equal => Eq.subst (motive := fun value => And
              (Int.le (addCostBounds observed range).fst value) (Int.le value (addCostBounds observed range).snd))
              equal.symm (And.intro minimum.left maximum.left))
            (fun existing =>
              let bounded := yes.right.right c existing
              And.intro (Int.le_trans minimum.right.left bounded.left)
                (Int.le_trans bounded.right maximum.right.left)))))) previous

private theorem describesCosts_iff {P Q : Int → Prop} (result : Option (PProd Int Int))
    (agrees : ∀ c, Iff (P c) (Q c)) (known : boundsDescribe P result) : boundsDescribe Q result :=
  (Option.casesOn (motive := fun option => boundsDescribe P option → boundsDescribe Q option) result
    (fun empty c found => empty c ((agrees c).mpr found))
    (fun bounds previous =>
      And.intro ((agrees bounds.fst).mp previous.left)
        (And.intro ((agrees bounds.snd).mp previous.right.left)
          (fun c found => previous.right.right c ((agrees c).mpr found))))) known

private theorem computedReplayExtrema {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (archive : List (PProd Action Reading)) (starts : List State) :
    boundsDescribe (archivePossibleCost step cost sameReading starts archive)
      (archiveReplayExtrema step cost sameReading starts archive) :=
  let possible := fun starts value => archivePossibleCost step cost sameReading starts archive value
  let extrema := fun starts => archiveReplayExtrema step cost sameReading starts archive
  let replay := replayArchiveClock step cost sameReading archive
  List.rec (motive := fun starts => boundsDescribe (possible starts) (extrema starts))
    (fun _ known => known.elim (fun _ existsState => existsState.elim (fun x hx =>
      noReplayAtMissingStart x hx.left)))
    (fun head tail ih =>
      let old := extrema tail
      let append := fun (fresh : Option Int) => Option.casesOn (motive := fun _ => Option (PProd Int Int))
        fresh old (fun seen => addOptionalCosts seen old)
      let joined := fun total => (archivePossibleCost_cons step cost sameReading archive head tail total).symm
      have choice := Option.casesOn (motive := fun current : Option Int => boundsDescribe
          (fun c => Or (Eq current (Option.some c)) (possible tail c)) (append current))
        (replay head)
        (describesCosts_iff old (fun c => Iff.intro Or.inr
          (fun observed => observed.elim (fun impossible => False.elim (noReplayAtMissingStart c impossible))
            (fun yes => yes))) ih)
        (fun new =>
          describesCosts_iff (addOptionalCosts new old)
            (fun _ => Iff.intro
              (fun oldOrNew => oldOrNew.elim (fun equal => Or.inl (congrArg Option.some equal.symm)) Or.inr)
              (fun replayOrOld => replayOrOld.elim
                (fun equal => Or.inl (congrArg (fun (o : Option Int) => o.getD new) equal.symm)) Or.inr))
            (addingPossibleCost new (possible tail) old ih))
      describesCosts_iff (append (replay head)) joined choice)
    starts

/-- If replaying from the supplied starts gives a nonempty set of costs,
    the extrema are attained and bound every successful replay. -/
theorem archiveReplayExtrema_correct {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State) (archive : List (PProd Action Reading))
    (bounds : PProd Int Int) (got : Eq (archiveReplayExtrema step cost sameReading starts archive) (Option.some bounds)) :
    And (archivePossibleCost step cost sameReading starts archive bounds.fst)
      (And (archivePossibleCost step cost sameReading starts archive bounds.snd)
        (∀ c, archivePossibleCost step cost sameReading starts archive c →
          And (Int.le bounds.fst c) (Int.le c bounds.snd))) :=
  Eq.subst (motive := boundsDescribe (archivePossibleCost step cost sameReading starts archive)) got
    (computedReplayExtrema step cost sameReading archive starts)

theorem archiveReplayExtrema_none {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State) (archive : List (PProd Action Reading))
    (none : Eq (archiveReplayExtrema step cost sameReading starts archive) Option.none) :
    ∀ c, Not (archivePossibleCost step cost sameReading starts archive c) :=
  Eq.subst (motive := boundsDescribe (archivePossibleCost step cost sameReading starts archive)) none
    (computedReplayExtrema step cost sameReading archive starts)

/-- Estimate an archive clock by the upper integer midpoint of its compatible
    replay totals and return the optimum worst-case integer error. -/
def approximateArchiveClock {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State)
    (archive : List (PProd Action Reading)) : Option (PProd Int Nat) :=
  Option.map (fun bounds =>
    let r := minimumArchiveRadius bounds.fst bounds.snd
    PProd.mk (bounds.fst.add (Int.ofNat r)) r)
    (archiveReplayExtrema step cost sameReading starts archive)

/-- An estimate covers all compatible replays at the given radius. -/
def archiveEstimateFits {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State)
    (archive : List (PProd Action Reading)) (estimate : Int) (radius : Nat) : Prop :=
  ∀ total, archivePossibleCost step cost sameReading starts archive total →
    And (Int.le total (estimate.add (Int.ofNat radius))) (Int.le estimate (total.add (Int.ofNat radius)))

private def estimateIsOptimal (possible : Int → Prop) (result : Option (PProd Int Nat)) : Prop :=
  let errorBound := fun (estimate : Int) (radius : Nat) =>
    ∀ total, possible total → And (Int.le total (estimate.add (Int.ofNat radius)))
      (Int.le estimate (total.add (Int.ofNat radius)))
  Option.casesOn (motive := fun _ => Prop) result (∀ c, possible c → False)
    (fun ans => And (errorBound ans.fst ans.snd) (∀ c r, errorBound c r → Nat.le ans.snd r))

private theorem approximationIsOptimal {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State) (archive : List (PProd Action Reading)) :
    estimateIsOptimal (archivePossibleCost step cost sameReading starts archive)
      (approximateArchiveClock step cost sameReading starts archive) :=
  let possible := archivePossibleCost step cost sameReading starts archive
  let make (bounds : PProd Int Int) :=
    let r := minimumArchiveRadius bounds.fst bounds.snd
    PProd.mk (bounds.fst.add (Int.ofNat r)) r
  let optimal := fun range => estimateIsOptimal possible (Option.map make range)
  (Option.casesOn (motive := fun range => boundsDescribe possible range → optimal range)
    (archiveReplayExtrema step cost sameReading starts archive) (fun empty => empty)
    (fun range evidence =>
      let r := minimumArchiveRadius range.fst range.snd
      have ordered := (evidence.right.right range.snd evidence.right.left).left
      have within := centerAtLowerPlusRadius range.fst range.snd r ordered (Nat.le_refl r)
      have works := (archiveReplayEstimate_iff_extremes step cost sameReading starts archive range.fst range.snd
        (make range).fst r evidence.left evidence.right.left evidence.right.right).mpr within
      And.intro works (fun center radius fits =>
        (archiveReplayEstimate_exists_iff_minimum step cost sameReading starts archive range.fst range.snd radius
          evidence.left evidence.right.left evidence.right.right).mp (Exists.intro center fits))))
    (computedReplayExtrema step cost sameReading archive starts)

/-- The returned integer estimate attains its stated error, and every
    estimate for the archive has at least that much worst-case error. -/
theorem approximateArchiveClock_optimal {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State) (archive : List (PProd Action Reading))
    (answer : PProd Int Nat) (out : Eq (approximateArchiveClock step cost sameReading starts archive) (Option.some answer)) :
    And (archiveEstimateFits step cost sameReading starts archive answer.fst answer.snd)
      (∀ candidate radius, archiveEstimateFits step cost sameReading starts archive candidate radius →
        Nat.le answer.snd radius) :=
  Eq.subst (motive := estimateIsOptimal (archivePossibleCost step cost sameReading starts archive)) out
    (approximationIsOptimal step cost sameReading starts archive)

theorem approximateArchiveClock_none {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State) (archive : List (PProd Action Reading))
    (none : Eq (approximateArchiveClock step cost sameReading starts archive) Option.none) :
    ∀ c, Not (archivePossibleCost step cost sameReading starts archive c) :=
  Eq.subst (motive := estimateIsOptimal (archivePossibleCost step cost sameReading starts archive)) none
    (approximationIsOptimal step cost sameReading starts archive)

end
end
end Omega.Computability
