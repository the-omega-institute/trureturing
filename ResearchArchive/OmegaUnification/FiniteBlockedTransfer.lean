/- GID: D5/S3/Quantum/AURICOmega/FiniteBlockedTransfer
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteBlockedTransfer
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite symmetric integer transfer squares give nonnegative exact reflection pairings. -/

module
prelude
public import OmegaMath.Matrix.LagrangeSchur.Sequence
public import OmegaMath.Matrix.LagrangeSchur.Order
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.FiniteBlockedTransfer

open Omega Omega.LagrangeSchur

def sumInt {α : Type} (xs : Sequence α) (f : α → Int) : Int :=
  xs.sum Int.zero Int.add f

private theorem sum_equal {α : Type} (xs : Sequence α) (f g : α → Int)
    (h : ∀ x, Eq (f x) (g x)) : Eq (sumInt xs f) (sumInt xs g) :=
  Sequence.sum_congr intRing intRingLaws f g xs (Sequence.all_of_forall _ h xs)

private theorem sum_zero {α : Type} (xs : Sequence α) :
    Eq (sumInt xs (fun _ => Int.zero)) Int.zero :=
  Sequence.rec (motive := fun xs => Eq (sumInt xs (fun _ => Int.zero)) Int.zero)
    rfl (fun _ _ ih => (congrArg Int.zero.add ih).trans (Int.add_zero Int.zero)) xs

private theorem sum_mul_left {α : Type} (xs : Sequence α) (f : α → Int) (a : Int) :
    Eq (a.mul (sumInt xs f)) (sumInt xs (fun x => a.mul (f x))) :=
  (Int.mul_comm a (sumInt xs f)).trans
    ((Sequence.sum_mul_right intRing intRingLaws f a xs).symm.trans
      (sum_equal xs _ _ (fun x => Int.mul_comm (f x) a)))

private theorem sum_swap {α β : Type} (xs : Sequence α) (ys : Sequence β)
    (f : α → β → Int) :
    Eq (sumInt xs (fun x => sumInt ys (f x))) (sumInt ys (fun y => sumInt xs (fun x => f x y))) :=
  Sequence.rec (motive := fun xs =>
    Eq (sumInt xs (fun x => sumInt ys (f x))) (sumInt ys (fun y => sumInt xs (fun x => f x y))))
    (sum_zero ys).symm
    (fun x tail ih =>
      (congrArg (sumInt ys (f (x Bool.false))).add ih).trans
        (Sequence.sum_add intRing intRingLaws (f (x Bool.false))
          (fun y => sumInt tail (fun a => f a y)) ys).symm) xs

/-- Integer transfer with one finite summation over the prescribed carrier. -/
def transfer {α : Type} (xs : Sequence α) (k : α → α → Int) (f : α → Int) (x : α) : Int :=
  sumInt xs (fun y => (k x y).mul (f y))

/-- Unnormalized exact real bilinear pairing on the finite carrier. -/
def pairing {α : Type} (xs : Sequence α) (f g : α → Int) : Int :=
  sumInt xs (fun x => (f x).mul (g x))

/-- Symmetry of the kernel is enough for the finite adjoint identity. -/
theorem transfer_adjoint {α : Type} (xs : Sequence α) (k : α → α → Int)
    (hk : ∀ x y, Eq (k x y) (k y x)) (f g : α → Int) :
    Eq (pairing xs f (transfer xs k g)) (pairing xs (transfer xs k f) g) :=
  have expand : Eq (pairing xs f (transfer xs k g))
      (sumInt xs (fun x => sumInt xs (fun y => (f x).mul ((k x y).mul (g y))))) :=
    sum_equal xs _ _ (fun x => sum_mul_left xs (fun y => (k x y).mul (g y)) (f x))
  have swap := sum_swap xs xs (fun x y => (f x).mul ((k x y).mul (g y)))
  have collapse : Eq (sumInt xs (fun y => sumInt xs (fun x => (f x).mul ((k x y).mul (g y)))))
      (pairing xs (transfer xs k f) g) :=
    sum_equal xs _ _ (fun y =>
      (sum_equal xs _ (fun x => ((k y x).mul (f x)).mul (g y)) (fun x =>
        ((Int.mul_assoc (f x) (k x y) (g y)).symm.trans
          (congrArg (fun a => a.mul (g y)) ((Int.mul_comm (f x) (k x y)).trans
            (congrArg (fun a => a.mul (f x)) (hk x y))))))).trans
        (Sequence.sum_mul_right intRing intRingLaws (fun x => (k y x).mul (f x)) (g y) xs))
  expand.trans (swap.trans collapse)

/-- The two-step reflection pairing equals a sum of exact squares. -/
theorem blocked_transfer_squares {α : Type} (xs : Sequence α) (k : α → α → Int)
    (hk : ∀ x y, Eq (k x y) (k y x)) (f : α → Int) :
    Eq (pairing xs f (transfer xs k (transfer xs k f)))
      (sumInt xs (fun x => Int.square (transfer xs k f x))) :=
  transfer_adjoint xs k hk f (transfer xs k f)

/-- Every symmetric finite integer kernel has nonnegative two-step pairing. -/
theorem blocked_transfer_nonneg {α : Type} (xs : Sequence α) (k : α → α → Int)
    (hk : ∀ x y, Eq (k x y) (k y x)) (f : α → Int) :
    Int.NonNeg (pairing xs f (transfer xs k (transfer xs k f))) :=
  have nonnegative := Sequence.sum_closed intRing Int.NonNeg (Int.NonNeg.mk Nat.zero)
    (fun _ _ => Int.nonneg_add) (fun x => Int.square (transfer xs k f x)) xs
    (Sequence.all_of_forall _ (fun x => Int.square_nonneg (transfer xs k f x)) xs)
  Eq.subst (motive := Int.NonNeg) (blocked_transfer_squares xs k hk f).symm nonnegative

inductive Color where
  | zero | one | two

def colors : Sequence Color := .cons .zero (.cons .one (.cons .two .nil))

def triangle (a b : Color) : Int :=
  Color.rec (Color.rec Int.zero Int.one Int.one b)
    (Color.rec Int.one Int.zero Int.one b)
    (Color.rec Int.one Int.one Int.zero b) a

def contrast : Color → Int := Color.rec Int.two Int.one.neg Int.one.neg

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The unnormalized three-class transfer has an exact negative contrast. -/
theorem triangle_contrast (c : Color) :
    Eq (transfer colors triangle contrast c) (contrast c).neg := Color.rec rfl rfl rfl c

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The negative one-step and positive two-step contrasts both have exact size six. -/
theorem triangle_pairings :
    let six := Int.two.mul (Int.one.add Int.two)
    And (Eq (pairing colors contrast (transfer colors triangle contrast)) six.neg)
      (Eq (pairing colors contrast (transfer colors triangle (transfer colors triangle contrast))) six) :=
  And.intro rfl rfl

/-- The two-step block after filtering the sum of its two edge durations. -/
def clockFilteredBlock {α : Type} (xs : Sequence α) (a : α → α → Int)
    (tau : α → α → Nat) (f : Nat → Int) (x y : α) : Int :=
  sumInt xs (fun z => ((a x z).mul (a z y)).mul (f ((tau x z).add (tau z y))))

private theorem five_factor_reorder (x a b f y : Int) :
    Eq (x.mul (((a.mul b).mul f).mul y)) ((a.mul x).mul (f.mul (b.mul y))) :=
  have inner : Eq (((a.mul b).mul f).mul y) (a.mul (f.mul (b.mul y))) :=
    (Int.mul_assoc (a.mul b) f y).trans
      ((Int.mul_assoc a b (f.mul y)).trans
        (congrArg a.mul (Int.mul_left_comm b f y)))
  (congrArg x.mul inner).trans
    ((Int.mul_assoc x a (f.mul (b.mul y))).symm.trans
      (congrArg (fun q => q.mul (f.mul (b.mul y))) (Int.mul_comm x a)))

/-- The filtered block pairing is exactly a sum of local Hankel pairings, one
for each intermediate state. Both the symmetric edge and clock are used. -/
theorem clock_filtered_block_factorization {α : Type} (xs : Sequence α)
    (a : α → α → Int) (tau : α → α → Nat) (f : Nat → Int)
    (ha : ∀ x y, Eq (a x y) (a y x)) (ht : ∀ x y, Eq (tau x y) (tau y x))
    (v : α → Int) :
    Eq (pairing xs v (transfer xs (clockFilteredBlock xs a tau f) v))
      (sumInt xs (fun z =>
        let g := fun x => (a x z).mul (v x)
        pairing xs g (transfer xs (fun x y => f ((tau x z).add (tau y z))) g))) :=
  let w := fun x y z => ((a x z).mul (a z y)).mul (f ((tau x z).add (tau z y)))
  let term := fun x y z => (v x).mul ((w x y z).mul (v y))
  have expand : Eq (pairing xs v (transfer xs (clockFilteredBlock xs a tau f) v))
      (sumInt xs (fun x => sumInt xs (fun y => sumInt xs (fun z => term x y z)))) :=
    sum_equal xs _ _ (fun x =>
      (sum_mul_left xs (fun y => (sumInt xs (w x y)).mul (v y)) (v x)).trans
        (sum_equal xs _ _ (fun y =>
          (congrArg (v x).mul (Sequence.sum_mul_right intRing intRingLaws (w x y) (v y) xs).symm).trans
            (sum_mul_left xs (fun z => (w x y z).mul (v y)) (v x)))))
  have swapInner : Eq (sumInt xs (fun x => sumInt xs (fun y => sumInt xs (fun z => term x y z))))
      (sumInt xs (fun x => sumInt xs (fun z => sumInt xs (fun y => term x y z)))) :=
    sum_equal xs _ _ (fun x => sum_swap xs xs (term x))
  have swapOuter := sum_swap xs xs (fun x z => sumInt xs (fun y => term x y z))
  have collapse : Eq (sumInt xs (fun z => sumInt xs (fun x => sumInt xs (fun y => term x y z))))
      (sumInt xs (fun z =>
        let g := fun x => (a x z).mul (v x)
        pairing xs g (transfer xs (fun x y => f ((tau x z).add (tau y z))) g))) :=
    sum_equal xs _ _ (fun z =>
      let g := fun x => (a x z).mul (v x)
      sum_equal xs _ _ (fun x =>
        (sum_equal xs _ (fun y => (g x).mul ((f ((tau x z).add (tau y z))).mul (g y)))
          (fun y =>
            have replace : Eq (w x y z) (((a x z).mul (a y z)).mul (f ((tau x z).add (tau y z)))) :=
              Eq.map₂ Int.mul (congrArg (a x z).mul (ha z y))
                (congrArg (fun q => f ((tau x z).add q)) (ht z y))
            (congrArg (fun p => (v x).mul (p.mul (v y))) replace).trans
              (five_factor_reorder (v x) (a x z) (a y z) (f ((tau x z).add (tau y z))) (v y)))).trans
          (sum_mul_left xs (fun y => (f ((tau x z).add (tau y z))).mul (g y)) (g x)).symm))
  expand.trans (swapInner.trans (swapOuter.trans collapse))

/-- If every finite duration Hankel pairing is nonnegative, then the filtered
native block pairing is nonnegative for every symmetric edge and clock. -/
theorem clock_filtered_block_nonneg {α : Type} (xs : Sequence α)
    (a : α → α → Int) (tau : α → α → Nat) (f : Nat → Int)
    (ha : ∀ x y, Eq (a x y) (a y x)) (ht : ∀ x y, Eq (tau x y) (tau y x))
    (hH : ∀ (s : α → Nat) (g : α → Int),
      Int.NonNeg (pairing xs g (transfer xs (fun x y => f ((s x).add (s y))) g)))
    (v : α → Int) :
    Int.NonNeg (pairing xs v (transfer xs (clockFilteredBlock xs a tau f) v)) :=
  let localPairing := fun z =>
    let g := fun x => (a x z).mul (v x)
    pairing xs g (transfer xs (fun x y => f ((tau x z).add (tau y z))) g)
  have nonnegative := Sequence.sum_closed intRing Int.NonNeg (Int.NonNeg.mk Nat.zero)
    (fun _ _ => Int.nonneg_add) localPairing xs
    (Sequence.all_of_forall _ (fun z => hH (fun x => tau x z) (fun x => (a x z).mul (v x))) xs)
  Eq.subst (motive := Int.NonNeg) (clock_filtered_block_factorization xs a tau f ha ht v).symm nonnegative

/-- A finite star realizes any list of duration labels at its leaves. -/
inductive ClockStar (α : Type) where
  | center
  | leaf (x : α)

def starStates {α : Type} (xs : Sequence α) : Sequence (ClockStar α) :=
  .cons .center (xs.map ClockStar.leaf)

def starEdge {α : Type} (x y : ClockStar α) : Int :=
  ClockStar.rec (ClockStar.rec Int.zero (fun _ => Int.one) y)
    (fun _ => ClockStar.rec Int.one (fun _ => Int.zero) y) x

def starClock {α : Type} (s : α → Nat) (x y : ClockStar α) : Nat :=
  ClockStar.rec (ClockStar.rec Nat.one s y)
    (fun a => ClockStar.rec (s a) (fun _ => Nat.one) y) x

def starVector {α : Type} (v : α → Int) (x : ClockStar α) : Int :=
  ClockStar.rec Int.zero v x

private theorem star_sum {α : Type} (xs : Sequence α) (f : ClockStar α → Int) :
    Eq (sumInt (starStates xs) f)
      ((f .center).add (sumInt xs (fun x => f (.leaf x)))) :=
  congrArg (f .center).add (Sequence.sum_map intRing intRingLaws ClockStar.leaf f xs)

private theorem star_block_leaves {α : Type} (xs : Sequence α) (s : α → Nat)
    (f : Nat → Int) (x y : α) :
    Eq (clockFilteredBlock (starStates xs) starEdge (starClock s) f (.leaf x) (.leaf y))
      (f ((s x).add (s y))) :=
  let term := fun z => ((starEdge (.leaf x) z).mul (starEdge z (.leaf y))).mul
    (f ((starClock s (.leaf x) z).add (starClock s z (.leaf y))))
  have hcenter : Eq (term .center) (f ((s x).add (s y))) :=
    (congrArg (fun a => a.mul (f ((s x).add (s y)))) (Int.one_mul Int.one)).trans
      (Int.one_mul (f ((s x).add (s y))))
  have hleaves : Eq (sumInt xs (fun z => term (.leaf z))) Int.zero :=
    (sum_equal xs _ (fun _ => Int.zero) (fun z =>
      (congrArg (fun a => a.mul (f (Nat.one.add Nat.one))) (Int.zero_mul Int.zero)).trans
        (Int.zero_mul (f (Nat.one.add Nat.one))))).trans (sum_zero xs)
  (star_sum xs term).trans ((Eq.map₂ Int.add hcenter hleaves).trans (Int.add_zero _))

private theorem star_transfer_leaf {α : Type} (xs : Sequence α) (s : α → Nat)
    (f : Nat → Int) (v : α → Int) (x : α) :
    Eq (transfer (starStates xs) (clockFilteredBlock (starStates xs) starEdge (starClock s) f)
        (starVector v) (.leaf x))
      (transfer xs (fun a b => f ((s a).add (s b))) v x) :=
  let K := clockFilteredBlock (starStates xs) starEdge (starClock s) f
  let term := fun y => (K (.leaf x) y).mul (starVector v y)
  (star_sum xs term).trans
    ((Eq.map₂ Int.add (Int.mul_zero (K (.leaf x) .center))
      (sum_equal xs _ (fun y => (f ((s x).add (s y))).mul (v y)) (fun y =>
        congrArg (fun a => a.mul (v y)) (star_block_leaves xs s f x y)))).trans (Int.zero_add _))

/-- The star's filtered block pairing equals the entire prescribed duration
Hankel pairing. This is an exact witness for necessity of the universal test. -/
theorem clock_star_hankel_pairing {α : Type} (xs : Sequence α) (s : α → Nat)
    (f : Nat → Int) (v : α → Int) :
    Eq (pairing (starStates xs) (starVector v)
      (transfer (starStates xs) (clockFilteredBlock (starStates xs) starEdge (starClock s) f)
        (starVector v)))
      (pairing xs v (transfer xs (fun x y => f ((s x).add (s y))) v)) :=
  let K := clockFilteredBlock (starStates xs) starEdge (starClock s) f
  let T := transfer (starStates xs) K (starVector v)
  (star_sum xs (fun x => (starVector v x).mul (T x))).trans
    ((Eq.map₂ Int.add (Int.zero_mul (T .center))
      (sum_equal xs _ (fun x => (v x).mul (transfer xs (fun a b => f ((s a).add (s b))) v x))
        (fun x => congrArg (v x).mul (star_transfer_leaf xs s f v x)))).trans (Int.zero_add _))

/-- Universal positivity of the filtered finite block is equivalent to
positivity of all finite Hankel tests, since symmetric unit stars suffice. -/
theorem universal_clock_filtered_iff (f : Nat → Int) :
    Iff
      (∀ (α : Type) (xs : Sequence α) (a : α → α → Int) (tau : α → α → Nat),
        (∀ x y, Eq (a x y) (a y x)) → (∀ x y, Eq (tau x y) (tau y x)) →
        ∀ v, Int.NonNeg (pairing xs v (transfer xs (clockFilteredBlock xs a tau f) v)))
      (∀ (α : Type) (xs : Sequence α) (s : α → Nat) (v : α → Int),
        Int.NonNeg (pairing xs v (transfer xs (fun x y => f ((s x).add (s y))) v))) :=
  Iff.intro
    (fun h α xs s v =>
      have ha : ∀ x y : ClockStar α, Eq (starEdge x y) (starEdge y x) :=
        fun x => ClockStar.rec (fun y => ClockStar.rec rfl (fun _ => rfl) y)
          (fun a y => ClockStar.rec rfl (fun _ => rfl) y) x
      have ht : ∀ x y : ClockStar α, Eq (starClock s x y) (starClock s y x) :=
        fun x => ClockStar.rec (fun y => ClockStar.rec rfl (fun _ => rfl) y)
          (fun a y => ClockStar.rec rfl (fun _ => rfl) y) x
      Eq.subst (motive := Int.NonNeg) (clock_star_hankel_pairing xs s f v)
        (h (ClockStar α) (starStates xs) starEdge (starClock s) ha ht (starVector v)))
    (fun h α xs a tau ha ht v => clock_filtered_block_nonneg xs a tau f ha ht (h α xs) v)

/-- Finite rational summation uses the pinned equivalence-respecting ring. -/
def sumRatio {α : Type} (xs : Sequence α) (f : α → FiniteRatio) : FiniteRatio :=
  xs.sum FiniteRatio.zero FiniteRatio.add f

private theorem sum_ratio_congr {α : Type} (xs : Sequence α)
    (f g : α → FiniteRatio) (h : ∀ x, (f x).Equivalent (g x)) :
    (sumRatio xs f).Equivalent (sumRatio xs g) :=
  Sequence.sum_congr rationalRing rationalRingLaws f g xs (Sequence.all_of_forall _ h xs)

private theorem sum_ratio_zero {α : Type} (xs : Sequence α) :
    (sumRatio xs (fun _ => FiniteRatio.zero)).Equivalent FiniteRatio.zero :=
  Sequence.rec (motive := fun xs => (sumRatio xs (fun _ => FiniteRatio.zero)).Equivalent FiniteRatio.zero)
    (rationalRingLaws.refl _) (fun _ _ ih => rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl _) ih)
      (rationalRingLaws.add_zero _)) xs

private theorem sum_ratio_mul_left {α : Type} (xs : Sequence α)
    (f : α → FiniteRatio) (a : FiniteRatio) :
    (a.mul (sumRatio xs f)).Equivalent (sumRatio xs (fun x => a.mul (f x))) :=
  let l := rationalRingLaws
  l.trans (l.mul_comm a (sumRatio xs f))
    (l.trans (l.symm (Sequence.sum_mul_right rationalRing l f a xs))
      (sum_ratio_congr xs _ _ (fun x => l.mul_comm (f x) a)))

private theorem sum_ratio_swap {α β : Type} (xs : Sequence α) (ys : Sequence β)
    (f : α → β → FiniteRatio) :
    (sumRatio xs (fun x => sumRatio ys (f x))).Equivalent
      (sumRatio ys (fun y => sumRatio xs (fun x => f x y))) :=
  let l := rationalRingLaws
  Sequence.rec (motive := fun xs =>
    (sumRatio xs (fun x => sumRatio ys (f x))).Equivalent
      (sumRatio ys (fun y => sumRatio xs (fun x => f x y))))
    (l.symm (sum_ratio_zero ys))
    (fun x tail ih => l.trans (l.add_congr (l.refl _) ih)
      (l.symm (Sequence.sum_add rationalRing l (f (x Bool.false))
        (fun y => sumRatio tail (fun a => f a y)) ys))) xs

/-- A rational pairing with a specified stationary weight. -/
def weightedPairingRatio {α : Type} (xs : Sequence α) (mu : α → FiniteRatio)
    (f g : α → FiniteRatio) : FiniteRatio :=
  sumRatio xs (fun x => ((mu x).mul (f x)).mul (g x))

def transferRatio {α : Type} (xs : Sequence α) (p : α → α → FiniteRatio)
    (v : α → FiniteRatio) (x : α) : FiniteRatio :=
  sumRatio xs (fun y => (p x y).mul (v y))

def clockFilteredBlockRatio {α : Type} (xs : Sequence α) (p : α → α → FiniteRatio)
    (tau : α → α → Nat) (f : Nat → FiniteRatio) (x y : α) : FiniteRatio :=
  sumRatio xs (fun z => ((p x z).mul (p z y)).mul (f ((tau x z).add (tau z y))))

def hankelPairingRatio {α : Type} (xs : Sequence α) (s : α → Nat)
    (f : Nat → FiniteRatio) (v : α → FiniteRatio) : FiniteRatio :=
  sumRatio xs (fun x => (v x).mul (transferRatio xs (fun a b => f ((s a).add (s b))) v x))

private theorem ratio_reorder_five (x a b f y : FiniteRatio) :
    (x.mul (((a.mul b).mul f).mul y)).Equivalent ((a.mul x).mul (f.mul (b.mul y))) :=
  let l := rationalRingLaws
  have inner := l.trans (l.mul_assoc (a.mul b) f y)
    (l.trans (l.mul_assoc a b (f.mul y))
      (l.mul_congr (l.refl a) (l.trans (l.symm (l.mul_assoc b f y))
        (l.trans (l.mul_congr (l.mul_comm b f) (l.refl y)) (l.mul_assoc f b y)))))
  l.trans (l.mul_congr (l.refl x) inner)
    (l.trans (l.symm (l.mul_assoc x a (f.mul (b.mul y))))
      (l.mul_congr (l.mul_comm x a) (l.refl _)))

/-- The rational clock-filtered block factorizes with the actual reversible
stationary weight, without imposing symmetry of the transition entries. -/
theorem reversible_clock_filtered_factorization {α : Type} (xs : Sequence α)
    (mu : α → FiniteRatio) (p : α → α → FiniteRatio) (tau : α → α → Nat)
    (f : Nat → FiniteRatio)
    (balance : ∀ x z, ((mu x).mul (p x z)).Equivalent ((mu z).mul (p z x)))
    (clockSymm : ∀ x z, Eq (tau x z) (tau z x)) (v : α → FiniteRatio) :
    (weightedPairingRatio xs mu v (transferRatio xs (clockFilteredBlockRatio xs p tau f) v)).Equivalent
      (sumRatio xs (fun z => (mu z).mul
        (hankelPairingRatio xs (fun x => tau x z) f (fun x => (p z x).mul (v x))))) :=
  let l := rationalRingLaws
  let w := fun x y z => ((p x z).mul (p z y)).mul (f ((tau x z).add (tau z y)))
  let term := fun x y z => ((mu x).mul (v x)).mul ((w x y z).mul (v y))
  have expand : (weightedPairingRatio xs mu v (transferRatio xs (clockFilteredBlockRatio xs p tau f) v)).Equivalent
      (sumRatio xs (fun x => sumRatio xs (fun y => sumRatio xs (fun z => term x y z)))) :=
    sum_ratio_congr xs _ _ (fun x =>
      l.trans (sum_ratio_mul_left xs (fun y => (sumRatio xs (w x y)).mul (v y)) ((mu x).mul (v x)))
        (sum_ratio_congr xs _ _ (fun y => l.trans
          (l.mul_congr (l.refl _) (l.symm (Sequence.sum_mul_right rationalRing l (w x y) (v y) xs)))
          (sum_ratio_mul_left xs (fun z => (w x y z).mul (v y)) ((mu x).mul (v x))))))
  have swapInner := sum_ratio_congr xs
    (fun x => sumRatio xs (fun y => sumRatio xs (fun z => term x y z)))
    (fun x => sumRatio xs (fun z => sumRatio xs (fun y => term x y z)))
    (fun x => sum_ratio_swap xs xs (term x))
  have swapOuter := sum_ratio_swap xs xs (fun x z => sumRatio xs (fun y => term x y z))
  have collapse : (sumRatio xs (fun z => sumRatio xs (fun x => sumRatio xs (fun y => term x y z)))).Equivalent
      (sumRatio xs (fun z => (mu z).mul
        (hankelPairingRatio xs (fun x => tau x z) f (fun x => (p z x).mul (v x))))) :=
    sum_ratio_congr xs _ _ (fun z =>
      let g := fun x => (p z x).mul (v x)
      let h := fun x y => (g x).mul ((f ((tau x z).add (tau y z))).mul (g y))
      have point : ∀ x y, (term x y z).Equivalent ((mu z).mul (h x y)) := fun x y =>
        let c := f ((tau x z).add (tau y z))
        have clock : Eq (f ((tau x z).add (tau z y))) c :=
          congrArg (fun n => f ((tau x z).add n)) (clockSymm z y)
        have clockEq : (f ((tau x z).add (tau z y))).Equivalent c :=
          Eq.subst (motive := fun q => (f ((tau x z).add (tau z y))).Equivalent q) clock (l.refl _)
        have moveMu : ((p x z).mul ((mu x).mul (v x))).Equivalent ((mu z).mul (g x)) :=
          l.trans (l.symm (l.mul_assoc (p x z) (mu x) (v x)))
            (l.trans (l.mul_congr (l.mul_comm (p x z) (mu x)) (l.refl _))
              (l.trans (l.mul_congr (balance x z) (l.refl _))
                (l.mul_assoc (mu z) (p z x) (v x))))
        l.trans (l.mul_congr (l.refl _) (l.mul_congr
          (l.mul_congr (l.refl _) clockEq) (l.refl _)))
          (l.trans (ratio_reorder_five ((mu x).mul (v x)) (p x z) (p z y) c (v y))
            (l.trans (l.mul_congr moveMu (l.refl _))
              (l.mul_assoc (mu z) (g x) (c.mul (g y)))))
      have reduce : (sumRatio xs (fun x => sumRatio xs (fun y => term x y z))).Equivalent
          (sumRatio xs (fun x => (mu z).mul ((g x).mul
            (transferRatio xs (fun a b => f ((tau a z).add (tau b z))) g x)))) :=
        sum_ratio_congr xs _ _ (fun x => l.trans
          (sum_ratio_congr xs _ _ (point x))
          (l.trans (l.symm (sum_ratio_mul_left xs (h x) (mu z)))
            (l.mul_congr (l.refl _) (l.symm (sum_ratio_mul_left xs
              (fun y => (f ((tau x z).add (tau y z))).mul (g y)) (g x))))))
      l.trans reduce (l.symm (sum_ratio_mul_left xs _ (mu z))))
  l.trans expand (l.trans swapInner (l.trans swapOuter collapse))

private theorem ratio_nonneg_transfer {a b : FiniteRatio} (h : a.Equivalent b)
    (ha : RatioNonneg a) : RatioNonneg b :=
  (Int.nonneg_mul_ofNat_succ b.num a.denPred).mp
    (Eq.subst (motive := Int.NonNeg) h ((Int.nonneg_mul_ofNat_succ a.num b.denPred).mpr ha))

/-- Nonnegative rational Hankel tests imply positivity under arbitrary
nonnegative reversible stationary weights and matching edge clocks. -/
theorem reversible_clock_filtered_nonneg {α : Type} (xs : Sequence α)
    (mu : α → FiniteRatio) (p : α → α → FiniteRatio) (tau : α → α → Nat)
    (f : Nat → FiniteRatio)
    (balance : ∀ x z, ((mu x).mul (p x z)).Equivalent ((mu z).mul (p z x)))
    (clockSymm : ∀ x z, Eq (tau x z) (tau z x))
    (muNonneg : ∀ x, RatioNonneg (mu x))
    (hH : ∀ (s : α → Nat) (g : α → FiniteRatio), RatioNonneg (hankelPairingRatio xs s f g))
    (v : α → FiniteRatio) :
    RatioNonneg (weightedPairingRatio xs mu v (transferRatio xs (clockFilteredBlockRatio xs p tau f) v)) :=
  let terms := fun z => (mu z).mul
    (hankelPairingRatio xs (fun x => tau x z) f (fun x => (p z x).mul (v x)))
  have hn := Sequence.sum_closed rationalRing RatioNonneg (Int.NonNeg.mk Nat.zero)
    ratio_nonneg_add terms xs (Sequence.all_of_forall _ (fun z =>
      ratio_nonneg_mul _ _ (muNonneg z) (hH (fun x => tau x z) (fun x => (p z x).mul (v x)))) xs)
  ratio_nonneg_transfer (rationalRingLaws.symm
    (reversible_clock_filtered_factorization xs mu p tau f balance clockSymm v)) hn

def starEdgeRatio {α : Type} (x y : ClockStar α) : FiniteRatio :=
  FiniteRatio.ofInt (starEdge x y)

def starVectorRatio {α : Type} (v : α → FiniteRatio) (x : ClockStar α) : FiniteRatio :=
  ClockStar.rec FiniteRatio.zero v x

private theorem star_sum_ratio {α : Type} (xs : Sequence α) (f : ClockStar α → FiniteRatio) :
    (sumRatio (starStates xs) f).Equivalent
      ((f .center).add (sumRatio xs (fun x => f (.leaf x)))) :=
  rationalRingLaws.add_congr (rationalRingLaws.refl _)
    (Sequence.sum_map rationalRing rationalRingLaws ClockStar.leaf f xs)

private theorem star_block_ratio_leaves {α : Type} (xs : Sequence α) (s : α → Nat)
    (f : Nat → FiniteRatio) (x y : α) :
    (clockFilteredBlockRatio (starStates xs) starEdgeRatio (starClock s) f (.leaf x) (.leaf y)).Equivalent
      (f ((s x).add (s y))) :=
  let l := rationalRingLaws
  let term := fun z => ((starEdgeRatio (.leaf x) z).mul (starEdgeRatio z (.leaf y))).mul
    (f ((starClock s (.leaf x) z).add (starClock s z (.leaf y))))
  have hc : (term .center).Equivalent (f ((s x).add (s y))) :=
    l.trans (l.mul_congr (l.one_mul FiniteRatio.one) (l.refl _)) (l.one_mul _)
  have hs : (sumRatio xs (fun z => term (.leaf z))).Equivalent FiniteRatio.zero :=
    l.trans (sum_ratio_congr xs _ (fun _ => FiniteRatio.zero) (fun z =>
      l.trans (l.mul_congr (l.zero_mul FiniteRatio.zero) (l.refl _)) (l.zero_mul _)))
      (sum_ratio_zero xs)
  l.trans (star_sum_ratio xs term) (l.trans (l.add_congr hc hs) (l.add_zero _))

private theorem star_transfer_ratio_leaf {α : Type} (xs : Sequence α) (s : α → Nat)
    (f : Nat → FiniteRatio) (v : α → FiniteRatio) (x : α) :
    (transferRatio (starStates xs) (clockFilteredBlockRatio (starStates xs) starEdgeRatio (starClock s) f)
      (starVectorRatio v) (.leaf x)).Equivalent
      (transferRatio xs (fun a b => f ((s a).add (s b))) v x) :=
  let l := rationalRingLaws
  let K := clockFilteredBlockRatio (starStates xs) starEdgeRatio (starClock s) f
  let term := fun y => (K (.leaf x) y).mul (starVectorRatio v y)
  l.trans (star_sum_ratio xs term)
    (l.trans (l.add_congr (l.mul_zero (K (.leaf x) .center))
      (sum_ratio_congr xs _ (fun y => (f ((s x).add (s y))).mul (v y)) (fun y =>
        l.mul_congr (star_block_ratio_leaves xs s f x y) (l.refl _)))) (l.zero_add _))

/-- The rational star realizes the prescribed Hankel pairing exactly in the
reversible weighted rational model with constant unit weight. -/
theorem clock_star_hankel_ratio {α : Type} (xs : Sequence α) (s : α → Nat)
    (f : Nat → FiniteRatio) (v : α → FiniteRatio) :
    (weightedPairingRatio (starStates xs) (fun _ => FiniteRatio.one) (starVectorRatio v)
      (transferRatio (starStates xs) (clockFilteredBlockRatio (starStates xs) starEdgeRatio (starClock s) f)
        (starVectorRatio v))).Equivalent (hankelPairingRatio xs s f v) :=
  let l := rationalRingLaws
  let K := clockFilteredBlockRatio (starStates xs) starEdgeRatio (starClock s) f
  let T := transferRatio (starStates xs) K (starVectorRatio v)
  let g := fun x => (starVectorRatio v x).mul (T x)
  have removeWeight := sum_ratio_congr (starStates xs)
    (fun x => (FiniteRatio.one.mul (starVectorRatio v x)).mul (T x)) g
    (fun x => l.mul_congr (l.one_mul _) (l.refl _))
  l.trans removeWeight (l.trans (star_sum_ratio xs g)
    (l.trans (l.add_congr (l.zero_mul (T .center))
      (sum_ratio_congr xs _ (fun x => (v x).mul (transferRatio xs (fun a b => f ((s a).add (s b))) v x))
        (fun x => l.mul_congr (l.refl _) (star_transfer_ratio_leaf xs s f v x)))) (l.zero_add _)))

/-- The full rational reversible filtered-transfer positivity criterion. -/
theorem universal_reversible_clock_filtered_iff (f : Nat → FiniteRatio) :
    Iff
      (∀ (α : Type) (xs : Sequence α) (mu : α → FiniteRatio) (p : α → α → FiniteRatio)
        (tau : α → α → Nat),
        (∀ x z, ((mu x).mul (p x z)).Equivalent ((mu z).mul (p z x))) →
        (∀ x z, Eq (tau x z) (tau z x)) → (∀ x, RatioNonneg (mu x)) →
        ∀ v, RatioNonneg (weightedPairingRatio xs mu v (transferRatio xs (clockFilteredBlockRatio xs p tau f) v)))
      (∀ (α : Type) (xs : Sequence α) (s : α → Nat) (v : α → FiniteRatio),
        RatioNonneg (hankelPairingRatio xs s f v)) :=
  let l := rationalRingLaws
  Iff.intro
    (fun h α xs s v =>
      have ha : ∀ x y : ClockStar α, Eq (starEdge x y) (starEdge y x) :=
        fun x => ClockStar.rec (fun y => ClockStar.rec rfl (fun _ => rfl) y)
          (fun a y => ClockStar.rec rfl (fun _ => rfl) y) x
      have ht : ∀ x y : ClockStar α, Eq (starClock s x y) (starClock s y x) :=
        fun x => ClockStar.rec (fun y => ClockStar.rec rfl (fun _ => rfl) y)
          (fun a y => ClockStar.rec rfl (fun _ => rfl) y) x
      have balance : ∀ x y : ClockStar α,
          (FiniteRatio.one.mul (starEdgeRatio x y)).Equivalent (FiniteRatio.one.mul (starEdgeRatio y x)) :=
        fun x y => Eq.subst (motive := fun a =>
          (FiniteRatio.one.mul (starEdgeRatio x y)).Equivalent (FiniteRatio.one.mul (FiniteRatio.ofInt a)))
          (ha x y) (l.refl _)
      have hn := h (ClockStar α) (starStates xs) (fun _ => FiniteRatio.one) starEdgeRatio
        (starClock s) balance ht (fun _ => Int.NonNeg.mk Nat.one) (starVectorRatio v)
      ratio_nonneg_transfer (clock_star_hankel_ratio xs s f v) hn)
    (fun h α xs mu p tau balance ht hm v =>
      reversible_clock_filtered_nonneg xs mu p tau f balance ht hm (h α xs) v)

/-- Universal positivity with strictly positive durations on all ordered
pairs is equivalent to the corresponding positive-duration Hankel tests. -/
theorem universal_positive_clock_filtered_iff (f : Nat → FiniteRatio) :
    Iff
      (∀ (α : Type) (xs : Sequence α) (mu : α → FiniteRatio) (p : α → α → FiniteRatio)
        (tau : α → α → Nat),
        (∀ x z, ((mu x).mul (p x z)).Equivalent ((mu z).mul (p z x))) →
        (∀ x z, Eq (tau x z) (tau z x)) → (∀ x z, Nat.lt Nat.zero (tau x z)) →
        (∀ x, RatioNonneg (mu x)) →
        ∀ v, RatioNonneg (weightedPairingRatio xs mu v (transferRatio xs (clockFilteredBlockRatio xs p tau f) v)))
      (∀ (α : Type) (xs : Sequence α) (s : α → Nat), (∀ x, Nat.lt Nat.zero (s x)) →
        ∀ v : α → FiniteRatio, RatioNonneg (hankelPairingRatio xs s f v)) :=
  let l := rationalRingLaws
  Iff.intro
    (fun h α xs s hs v =>
      have ha : ∀ x y : ClockStar α, Eq (starEdge x y) (starEdge y x) :=
        fun x => ClockStar.rec (fun y => ClockStar.rec rfl (fun _ => rfl) y)
          (fun a y => ClockStar.rec rfl (fun _ => rfl) y) x
      have ht : ∀ x y : ClockStar α, Eq (starClock s x y) (starClock s y x) :=
        fun x => ClockStar.rec (fun y => ClockStar.rec rfl (fun _ => rfl) y)
          (fun a y => ClockStar.rec rfl (fun _ => rfl) y) x
      have positive : ∀ x y : ClockStar α, Nat.lt Nat.zero (starClock s x y) :=
        fun x => ClockStar.rec (fun y => ClockStar.rec (Nat.lt_succ_self Nat.zero) hs y)
          (fun a y => ClockStar.rec (hs a) (fun _ => Nat.lt_succ_self Nat.zero) y) x
      have balance : ∀ x y : ClockStar α,
          (FiniteRatio.one.mul (starEdgeRatio x y)).Equivalent (FiniteRatio.one.mul (starEdgeRatio y x)) :=
        fun x y => Eq.subst (motive := fun a =>
          (FiniteRatio.one.mul (starEdgeRatio x y)).Equivalent (FiniteRatio.one.mul (FiniteRatio.ofInt a)))
          (ha x y) (l.refl _)
      have hn := h (ClockStar α) (starStates xs) (fun _ => FiniteRatio.one) starEdgeRatio
        (starClock s) balance ht positive (fun _ => Int.NonNeg.mk Nat.one) (starVectorRatio v)
      ratio_nonneg_transfer (clock_star_hankel_ratio xs s f v) hn)
    (fun h α xs mu p tau balance ht positive hm v =>
      let terms := fun z => (mu z).mul
        (hankelPairingRatio xs (fun x => tau x z) f (fun x => (p z x).mul (v x)))
      have hn := Sequence.sum_closed rationalRing RatioNonneg (Int.NonNeg.mk Nat.zero)
        ratio_nonneg_add terms xs (Sequence.all_of_forall _ (fun z =>
          ratio_nonneg_mul _ _ (hm z) (h α xs (fun x => tau x z) (fun x => positive x z)
            (fun x => (p z x).mul (v x)))) xs)
      ratio_nonneg_transfer (l.symm
        (reversible_clock_filtered_factorization xs mu p tau f balance ht v)) hn)

end D5.S3.Quantum.AURICOmega.FiniteBlockedTransfer
