/- GID: D5/S3/Analysis/IntervalStreams/LevelwiseOverlap
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/LevelwiseOverlap
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Levelwise overlap is transitive through exactly the middle streams that trap no gap. -/

module
prelude
public import OmegaMath.Algebra.QuadraticExt.Ring

/-! Omega original.

Streams of closed intervals over a total preorder, and over exact finite ratios.
-/

@[expose] public section

namespace D5.S3.Analysis.IntervalStreams.LevelwiseOverlap

open Omega

universe u

/-- A sequence of intervals, given by its lower and upper endpoints. -/
structure Stream (α : Type u) where
  lower : Nat → α
  upper : Nat → α

variable {α : Type u}

/-- At every level each lower endpoint is at most the other upper endpoint. -/
def Overlap (le : α → α → Prop) (I J : Stream α) : Prop :=
  ∀ k, And (le (I.lower k) (J.upper k)) (le (J.lower k) (I.upper k))

/-- Every interval has its endpoints in order. -/
def Ordered (le : α → α → Prop) (I : Stream α) : Prop :=
  ∀ k, le (I.lower k) (I.upper k)

/-- Later intervals lie inside earlier ones. -/
def Nested (le : α → α → Prop) (I : Stream α) : Prop :=
  ∀ k m, Nat.le k m → And (le (I.lower k) (I.lower m)) (le (I.upper m) (I.upper k))

/-- Each strict bound given by an endpoint holds again from some later level on: what lies
strictly below a lower endpoint stays below, and what lies strictly above an upper endpoint
stays above. -/
def Keeps (le : α → α → Prop) (I : Stream α) : Prop :=
  ∀ k x, And
    (Not (le (I.lower k) x) → Exists (fun N => ∀ m, Nat.le N m → Not (le (I.lower m) x)))
    (Not (le x (I.upper k)) → Exists (fun N => ∀ m, Nat.le N m → Not (le x (I.upper m))))

/-- From some level on, every interval reaches from `x` or below to `y` or above. -/
def Traps (le : α → α → Prop) (J : Stream α) (x y : α) : Prop :=
  Exists (fun k => ∀ m, Nat.le k m → And (le (J.lower m) x) (le y (J.upper m)))

private theorem Nested.keeps {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) {I : Stream α} (h : Nested le I) :
    Keeps le I :=
  fun k _ => And.intro
    (fun hx => Exists.intro k (fun m hm hle => hx (trans (h k m hm).left hle)))
    (fun hx => Exists.intro k (fun m hm hle => hx (trans hle (h k m hm).right)))

private theorem of_not_not {p : Prop} (dec : Or p (Not p)) (h : Not (Not p)) : p :=
  dec.elim (fun h => h) (fun n => False.elim (h n))

/-- One half of transitivity: a gap between the outer streams would be trapped. If some
element lies strictly inside the gap, the bounds kept by the outer streams trap a smaller
gap; otherwise these bounds are the endpoints of the gap themselves. -/
private theorem lower_le_upper {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Or (le x y) (le y x))
    (dec : ∀ x y, Or (le x y) (Not (le x y))) {I J K : Stream α}
    (hJ : ∀ x y, Traps le J x y → le y x) (hI : Keeps le I) (hK : Keeps le K)
    (hIJ : Overlap le I J) (hJK : Overlap le J K) (k : Nat) :
    le (I.lower k) (K.upper k) :=
  let a := I.lower k
  let b := K.upper k
  let Between := fun u v => Exists (fun z => And (Not (le z u)) (Not (le v z)))
  have rev : ∀ {x y}, Not (le x y) → le y x := fun {x y} h =>
    (total x y).elim (fun g => False.elim (h g)) (fun g => g)
  have close : ∀ (u v : α) (N M : Nat), (∀ m, Nat.le N m → le v (I.lower m)) →
      (∀ m, Nat.le M m → le (K.upper m) u) → le v u := fun u v N M hN hM =>
    hJ u v (Exists.intro (N.add M) (fun m hm => And.intro
      (trans (hJK m).left (hM m (Nat.le_trans (Nat.le_add_left M N) hm)))
      (trans (hN m (Nat.le_trans (Nat.le_add_right N M) hm)) (hIJ m).left)))
  of_not_not (dec a b) (fun c =>
    (fun none : Not (Between b a) =>
      ((hI k b).left c).elim (fun N hN => ((hK k a).right c).elim (fun M hM =>
        c (close b a N M
          (fun m hm => of_not_not (dec a (I.lower m)) (fun q =>
            none (Exists.intro (I.lower m) (And.intro (hN m hm) q))))
          (fun m hm => of_not_not (dec (K.upper m) b) (fun q =>
            none (Exists.intro (K.upper m) (And.intro q (hM m hm)))))))))
    (fun some => some.elim (fun z hz => ((hI k z).left hz.right).elim (fun N hN =>
      (fun none : Not (Between b z) => ((hK k z).right hz.left).elim (fun M hM =>
        hz.left (close b z N M (fun m hm => rev (hN m hm))
          (fun m hm => of_not_not (dec (K.upper m) b) (fun q =>
            none (Exists.intro (K.upper m) (And.intro q (hM m hm))))))))
      (fun some => some.elim (fun w hw => ((hK k w).right hw.left).elim (fun M hM =>
        hw.right (close w z N M (fun m hm => rev (hN m hm)) (fun m hm => rev (hM m hm))))))))))

private theorem Overlap.symm {le : α → α → Prop} {I J : Stream α}
    (h : Overlap le I J) : Overlap le J I :=
  fun k => And.intro (h k).right (h k).left

private theorem overlap_trans {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Or (le x y) (le y x))
    (dec : ∀ x y, Or (le x y) (Not (le x y))) {I J K : Stream α}
    (hJ : ∀ x y, Traps le J x y → le y x) (hI : Keeps le I) (hK : Keeps le K)
    (hIJ : Overlap le I J) (hJK : Overlap le J K) : Overlap le I K :=
  fun k => And.intro (lower_le_upper (le := le) trans total dec hJ hI hK hIJ hJK k)
    (lower_le_upper (le := le) trans total dec hJ hK hI hJK.symm hIJ.symm k)

/-- The sequence equal to `w` below level `k` and to `z` from level `k` on. -/
noncomputable def phase (k : Nat) (w z : α) (n : Nat) : α :=
  Bool.rec (motive := fun _ => α) w z (Nat.ble k n)

private theorem phase_cases (k : Nat) (w z : α) (n : Nat) :
    Or (And (Nat.lt n k) (Eq (phase k w z n) w)) (And (Nat.le k n) (Eq (phase k w z n) z)) :=
  let Q := fun b => Or (And (Nat.lt n k) (Eq (Bool.rec (motive := fun _ => α) w z b) w))
    (And (Nat.le k n) (Eq (Bool.rec (motive := fun _ => α) w z b) z))
  (Bool.rec (motive := fun b => Eq (Nat.ble k n) b → Q b)
    (fun h => Or.inl (And.intro (Nat.lt_of_not_ge (fun g =>
      Bool.ne_true_of_eq_false h (Nat.ble_eq_true_of_le g))) rfl))
    (fun h => Or.inr (And.intro (Nat.le_of_ble_eq_true h) rfl))
    (Nat.ble k n)) rfl

/-- A property of both constants, each on its own range, holds for the two-phase sequence. -/
private theorem phase_ind {P : Nat → α → Prop} {k : Nat} {w z : α}
    (early : ∀ n, Nat.lt n k → P n w) (late : ∀ n, Nat.le k n → P n z) (n : Nat) :
    P n (phase k w z n) :=
  (phase_cases k w z n).elim
    (fun h => Eq.subst (motive := P n) h.right.symm (early n h.left))
    (fun h => Eq.subst (motive := P n) h.right.symm (late n h.left))

private theorem phase_monotone {R : α → α → Prop} (refl : ∀ x, R x x) {k : Nat} {w z : α}
    (h : R w z) (m n : Nat) (hmn : Nat.le m n) : R (phase k w z m) (phase k w z n) :=
  phase_ind (P := fun m x => Nat.le m n → R x (phase k w z n))
    (fun _ _ _ => phase_ind (P := fun _ y => R w y) (fun _ _ => refl w) (fun _ _ => h) n)
    (fun _ hm hmn => phase_ind (P := fun i y => Nat.le k i → R z y)
      (fun _ hi hk => False.elim (Nat.not_lt_of_ge hk hi)) (fun _ _ _ => refl z) n
      (Nat.le_trans hm hmn)) m hmn

/-- Finitely many elements and one more have a common bound for a total preorder. -/
private theorem common_bound {R : α → α → Prop} (trans : ∀ {x y z}, R x y → R y z → R x z)
    (total : ∀ x y, Or (R x y) (R y x)) (f : Nat → α) (z : α) (k : Nat) :
    Exists (fun p => And (R p z) (∀ n, Nat.lt n k → R p (f n))) :=
  have refl := fun x => (total x x).elim (fun h => h) (fun h => h)
  Nat.rec (motive := fun k => Exists (fun p => And (R p z) (∀ n, Nat.lt n k → R p (f n))))
    (Exists.intro z (And.intro (refl z) (fun n h => False.elim (Nat.not_succ_le_zero n h))))
    (fun k ih => ih.elim (fun p hp =>
      have step : ∀ q, R q p → R q (f k) →
          And (R q z) (∀ n, Nat.lt n k.succ → R q (f n)) := fun q hq hk =>
        And.intro (trans hq hp.left) (fun n hn =>
          (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn)).elim
            (fun h => trans hq (hp.right n h))
            (fun h => Eq.subst (motive := fun i => R q (f i)) h.symm hk))
      (total p (f k)).elim (fun h => Exists.intro p (step p (refl p) h))
        (fun h => Exists.intro (f k) (step (f k) h (refl (f k)))))) k

/-- If `z` lies in all intervals of `J` from level `k` on, some nested stream with ordered
endpoints overlaps `J` at every level and has both endpoints equal to `z` at level `k`. -/
private theorem nested_stream_ending_at {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Or (le x y) (le y x))
    (J : Stream α) (z : α) (k : Nat)
    (hz : ∀ m, Nat.le k m → And (le (J.lower m) z) (le z (J.upper m))) :
    Exists (fun I => And (And (Nested le I) (Ordered le I))
      (And (Overlap le I J) (And (Eq (I.lower k) z) (Eq (I.upper k) z)))) :=
  have refl := fun x => (total x x).elim (fun h => h) (fun h => h)
  have at_k := fun w : α => (phase_cases k w z k).elim
    (fun h => False.elim (Nat.lt_irrefl k h.left)) (fun h => h.right)
  (common_bound (R := le) trans total J.upper z k).elim (fun p hp =>
    (common_bound (R := fun x y => le y x) (fun h g => trans g h) (fun x y => total y x)
      J.lower z k).elim (fun q hq =>
        Exists.intro (Stream.mk (phase k p z) (phase k q z))
          (And.intro
            (And.intro
              (fun m n h => And.intro (phase_monotone refl hp.left m n h)
                (phase_monotone (R := fun x y => le y x) refl hq.left m n h))
              (fun n => trans
                (phase_ind (P := fun _ x => le x z) (fun _ _ => hp.left) (fun _ _ => refl z) n)
                (phase_ind (P := fun _ x => le z x) (fun _ _ => hq.left) (fun _ _ => refl z) n)))
            (And.intro
              (fun n => And.intro
                (phase_ind (P := fun n x => le x (J.upper n)) hp.right
                  (fun m hm => (hz m hm).right) n)
                (phase_ind (P := fun n x => le (J.lower n) x) hq.right
                  (fun m hm => (hz m hm).left) n))
              (And.intro (at_k p) (at_k q))))))

/-- Over a decidable total preorder, overlap is transitive through `J` exactly when every pair
trapped by `J` is degenerate. The outer streams may range over all streams that keep
their bounds or only over nested streams with ordered endpoints; nothing is assumed about `J`. -/
theorem transitive_middle_iff {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Or (le x y) (le y x))
    (dec : ∀ x y, Or (le x y) (Not (le x y))) (J : Stream α) :
    And
      (Iff (∀ x y, Traps le J x y → le y x)
        (∀ I K, Keeps le I → Keeps le K →
          Overlap le I J → Overlap le J K → Overlap le I K))
      (Iff (∀ x y, Traps le J x y → le y x)
        (∀ I K, And (Nested le I) (Ordered le I) → And (Nested le K) (Ordered le K) →
          Overlap le I J → Overlap le J K → Overlap le I K)) :=
  have forward : (∀ x y, Traps le J x y → le y x) → ∀ I K, Keeps le I → Keeps le K →
      Overlap le I J → Overlap le J K → Overlap le I K :=
    fun hJ _ _ hI hK hIJ hJK => overlap_trans (le := le) trans total dec hJ hI hK hIJ hJK
  have backward : (∀ I K, And (Nested le I) (Ordered le I) → And (Nested le K) (Ordered le K) →
      Overlap le I J → Overlap le J K → Overlap le I K) → ∀ x y, Traps le J x y → le y x :=
    fun h x y trapped => (total x y).elim
      (fun hxy => trapped.elim (fun k hk =>
        (nested_stream_ending_at (le := le) trans total J x k (fun m hm =>
          And.intro (hk m hm).left (trans hxy (hk m hm).right))).elim (fun I hI =>
        (nested_stream_ending_at (le := le) trans total J y k (fun m hm =>
          And.intro (trans (hk m hm).left hxy) (hk m hm).right)).elim (fun K hK =>
            have gap := (h I K hI.left hK.left hI.right.left hK.right.left.symm k).right
            Eq.subst (motive := fun t => le t x) hK.right.right.left
              (Eq.subst (motive := fun t => le (K.lower k) t) hI.right.right.right gap)))))
      (fun h => h)
  And.intro (Iff.intro forward (fun h => backward (fun I K hI hK =>
      h I K (Nested.keeps (le := le) trans hI.left) (Nested.keeps (le := le) trans hK.left))))
    (Iff.intro (fun hJ I K hI hK => forward hJ I K (Nested.keeps (le := le) trans hI.left) (Nested.keeps (le := le) trans hK.left)) backward)

/-- The hypothesis on the outer streams cannot simply be omitted, even for one of them:
across any strict gap there is a failure of transitivity in which the other two streams are
nested and the middle one traps only degenerate pairs. -/
theorem outer_hypothesis_not_removable {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Or (le x y) (le y x))
    {x y : α} (hxy : Not (le y x)) :
    Exists (fun I => Exists (fun J => Exists (fun K =>
      And (Ordered le I)
        (And (And (Nested le J) (And (Ordered le J) (∀ s t, Traps le J s t → le t s)))
          (And (And (Nested le K) (Ordered le K))
            (And (Overlap le I J) (And (Overlap le J K) (Not (Overlap le I K))))))))) :=
  have refl := fun x => (total x x).elim (fun h => h) (fun h => h)
  have up : le x y := (total x y).elim (fun h => h) (fun h => False.elim (hxy h))
  let f := phase Nat.zero.succ x y
  let c := fun _ : Nat => y
  have below : ∀ n, le (f n) y :=
    phase_ind (P := fun _ t => le t y) (fun _ _ => up) (fun _ _ => refl y)
  Exists.intro (Stream.mk f f) (Exists.intro (Stream.mk f c) (Exists.intro (Stream.mk c c)
    (And.intro (fun n => refl (f n))
      (And.intro
        (And.intro (fun m n h => And.intro (phase_monotone refl up m n h) (refl y))
          (And.intro below (fun _ _ h => h.elim (fun k hk =>
            have late := hk k.succ (Nat.le_succ k)
            trans late.right late.left))))
        (And.intro (And.intro (fun _ _ _ => And.intro (refl y) (refl y)) (fun _ => refl y))
          (And.intro (fun n => And.intro (below n) (refl (f n)))
            (And.intro (fun n => And.intro (below n) (refl y))
              (fun h => hxy (h Nat.zero).right))))))))

open Omega.FiniteRatio (Le Lt Equivalent zero)

private theorem le_congr {x x' y y' : FiniteRatio} (hx : Equivalent x x') (hy : Equivalent y y')
    (h : Le x' y') : Le x y :=
  (IntRatio.le_congr (x := x.toRatio) (y := x'.toRatio) (z := y.toRatio) (w := y'.toRatio)
    hx hy).mpr h

private theorem le_refl (x : FiniteRatio) : Le x x := Int.le_refl _

private theorem le_total (x y : FiniteRatio) : Or (Le x y) (Le y x) := Int.le_total _ _

private theorem le_dec (x y : FiniteRatio) : Or (Le x y) (Not (Le x y)) :=
  have sign : ∀ z : Int, Or (Int.NonNeg z) (Not (Int.NonNeg z)) := fun z =>
    Int.rec (motive := fun z => Or (Int.NonNeg z) (Not (Int.NonNeg z)))
      (fun n => Or.inl (Int.NonNeg.mk n)) (fun n => Or.inr (Int.not_nonneg_negSucc n)) z
  sign _

private theorem int_le_of_eqs {a a' b b' : Int} (ha : Eq a a') (hb : Eq b b') (h : a'.le b') :
    a.le b :=
  Eq.subst (motive := fun t : Int => t.le b) ha.symm (Eq.subst (motive := Int.le a') hb.symm h)

private theorem le_scale {a b : Int} (h : a.le b) (d : Nat) :
    (a.mul (IntRatio.denominator d)).le (b.mul (IntRatio.denominator d)) :=
  (Int.le_mul_ofNat_succ a b d).mpr h

private theorem le_trans {x y z : FiniteRatio} (h : Le x y) (g : Le y z) : Le x z :=
  let X := IntRatio.denominator x.denPred
  let Y := IntRatio.denominator y.denPred
  let Z := IntRatio.denominator z.denPred
  (Int.le_mul_ofNat_succ (x.num.mul Z) (z.num.mul X) y.denPred).mp
    (int_le_of_eqs (Int.mul_right_comm x.num Z Y) (Int.mul_right_comm z.num X Y)
      (Int.le_trans
        (int_le_of_eqs rfl (Int.mul_right_comm y.num Z X) (le_scale h z.denPred))
        (le_scale g x.denPred)))

/-- Adding a common ratio preserves the order. -/
private theorem add_le_add_right {x y : FiniteRatio} (h : Le x y) (z : FiniteRatio) :
    Le (x.add z) (y.add z) :=
  let X := IntRatio.denominator x.denPred
  let Y := IntRatio.denominator y.denPred
  let Z := IntRatio.denominator z.denPred
  have expand : ∀ (p q P Q : Int), Eq (((p.mul Z).add (q.mul P)).mul (Q.mul Z))
      (((p.mul Q).mul (Z.mul Z)).add (q.mul (P.mul (Q.mul Z)))) := fun p q P Q =>
    (Int.add_mul (p.mul Z) (q.mul P) (Q.mul Z)).trans
      (Eq.map₂ Int.add (Int.mul_mul_mul_comm p Z Q Z) (Int.mul_assoc q P (Q.mul Z)))
  have swap : Eq (Y.mul (X.mul Z)) (X.mul (Y.mul Z)) :=
    (Int.mul_assoc Y X Z).symm.trans
      ((congrArg (fun t : Int => t.mul Z) (Int.mul_comm Y X)).trans (Int.mul_assoc X Y Z))
  int_le_of_eqs
    ((congrArg ((x.num.mul Z).add (z.num.mul X)).mul
      (IntRatio.denominator_mul y.denPred z.denPred)).trans (expand x.num z.num X Y))
    ((congrArg ((y.num.mul Z).add (z.num.mul Y)).mul
      (IntRatio.denominator_mul x.denPred z.denPred)).trans
        ((expand y.num z.num Y X).trans
          (congrArg (fun t => ((y.num.mul X).mul (Z.mul Z)).add (z.num.mul t)) swap)))
    (Int.add_le_add_right
      (int_le_of_eqs (Int.mul_assoc (x.num.mul Y) Z Z).symm (Int.mul_assoc (y.num.mul X) Z Z).symm
        (le_scale (le_scale h z.denPred) z.denPred))
      (z.num.mul (X.mul (Y.mul Z))))

private theorem add_le_add_left {x y : FiniteRatio} (h : Le x y) (z : FiniteRatio) :
    Le (z.add x) (z.add y) :=
  le_congr (rationalRingLaws.add_comm z x) (rationalRingLaws.add_comm z y) (add_le_add_right h z)

private theorem add_sub_cancel (x y : FiniteRatio) : Equivalent (x.add (y.sub x)) y :=
  let R := rationalRingLaws
  R.trans (R.add_comm x (y.sub x)) (R.trans (R.add_assoc y x.neg x)
    (R.trans (R.add_congr (R.refl y) (R.trans (R.add_comm x.neg x) (R.add_neg x))) (R.add_zero y)))

private theorem neg_add_cancel (x y : FiniteRatio) : Equivalent (x.neg.add (x.add y)) y :=
  let R := rationalRingLaws
  R.trans (R.symm (R.add_assoc x.neg x y))
    (R.trans (R.add_congr (R.trans (R.add_comm x.neg x) (R.add_neg x)) (R.refl y)) (R.zero_add y))

private theorem le_of_add_le_add_left {x y z : FiniteRatio} (h : Le (z.add x) (z.add y)) :
    Le x y :=
  le_congr (rationalRingLaws.symm (neg_add_cancel z x)) (rationalRingLaws.symm (neg_add_cancel z y))
    (add_le_add_left h z.neg)

private theorem le_sub_of_add_le {x y e : FiniteRatio} (h : Le (x.add e) y) : Le e (y.sub x) :=
  le_of_add_le_add_left (z := x) (le_congr (rationalRingLaws.refl _) (add_sub_cancel x y) h)

private theorem add_le_of_le_sub {x y e : FiniteRatio} (h : Le e (y.sub x)) : Le (x.add e) y :=
  le_congr (rationalRingLaws.refl _) (rationalRingLaws.symm (add_sub_cancel x y))
    (add_le_add_left h x)

/-- The difference of two ratios is strictly positive unless they are in the other order. -/
private theorem gap_positive {x y : FiniteRatio} (h : Not (Le y x)) : Lt zero (y.sub x) :=
  let R := rationalRingLaws
  And.intro
    (le_sub_of_add_le (le_congr (R.add_zero x) (R.refl y)
      ((le_total x y).elim (fun g => g) (fun g => False.elim (h g)))))
    (fun e => h (le_congr (R.symm (add_sub_cancel x y)) (R.refl x)
      (le_congr (R.add_congr (R.refl x) (R.symm e)) (R.symm (R.add_zero x)) (le_refl _))))

/-- A stream whose width is not bounded below by a positive ratio at deep levels traps no gap. -/
private theorem narrow_traps {J : Stream FiniteRatio}
    (narrow : ∀ e, Lt zero e → ∀ k,
      Not (∀ m, Nat.le k m → Le e ((J.upper m).sub (J.lower m))))
    (x y : FiniteRatio) (trapped : Traps Le J x y) : Le y x :=
  of_not_not (le_dec y x) (fun h => trapped.elim (fun k hk =>
    narrow (y.sub x) (gap_positive h) k (fun m hm => le_sub_of_add_le
      (le_trans (add_le_add_right (hk m hm).left (y.sub x))
        (le_congr (add_sub_cancel x y) (rationalRingLaws.refl _) (hk m hm).right)))))

/-- For streams of finite ratios, overlap is reflexive on streams with ordered endpoints,
symmetric, and transitive between streams that keep their bounds through any middle stream
whose widths have no positive lower bound at arbitrarily deep levels. The middle stream need
not be nested. -/
theorem rational_overlap_equivalence :
    And (∀ I : Stream FiniteRatio, Ordered Le I → Overlap Le I I)
      (And (∀ I J : Stream FiniteRatio, Overlap Le I J → Overlap Le J I)
        (∀ I J K : Stream FiniteRatio, Keeps Le I → Keeps Le K →
          (∀ e, Lt zero e → ∀ k,
            Not (∀ m, Nat.le k m → Le e ((J.upper m).sub (J.lower m)))) →
          Overlap Le I J → Overlap Le J K → Overlap Le I K)) :=
  And.intro (fun _ h k => And.intro (h k) (h k))
    (And.intro (fun _ _ h => h.symm)
      (fun _ _ _ hI hK narrow => overlap_trans (le := Le) le_trans le_total le_dec
        (narrow_traps narrow) hI hK))

/-- The multiple `n` of the unit fraction with denominator `D + 1`. -/
private def tick (D n : Nat) : FiniteRatio := FiniteRatio.mk (Int.ofNat n) D

private theorem tick_add (D m n : Nat) :
    Equivalent ((tick D m).add (tick D n)) (tick D (m.add n)) :=
  IntRatio.value_add_same (Int.ofNat m) (Int.ofNat n) D.succ

private theorem tick_le {D m n : Nat} (h : Le (tick D m) (tick D n)) : Nat.le m n :=
  Int.ofNat_le.mp ((Int.le_mul_ofNat_succ (Int.ofNat m) (Int.ofNat n) D).mp h)

/-- Below every positive ratio lie two equal positive unit fractions. -/
private theorem two_ticks_below {e : FiniteRatio} (he : Lt zero e) :
    Exists (fun D => Le (tick D Nat.zero.succ.succ) e) :=
  let X := IntRatio.denominator e.denPred
  let D := IntRatio.mulDenPred Nat.zero.succ e.denPred
  have nonneg : Int.zero.le e.num :=
    int_le_of_eqs (Int.zero_mul X).symm (Int.mul_one e.num).symm he.left
  have positive : Int.one.le e.num :=
    (Int.rec (motive := fun a => Int.zero.le a → Not (Eq a Int.zero) → Int.one.le a)
      (fun n => Nat.rec (motive := fun n => Int.zero.le (Int.ofNat n) →
          Not (Eq (Int.ofNat n) Int.zero) → Int.one.le (Int.ofNat n))
        (fun _ h => False.elim (h rfl))
        (fun n _ _ _ => Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le n))) n)
      (fun n h => False.elim ((Int.negSucc_not_nonneg n).mp h)) e.num) nonneg
      (fun h => he.right ((Int.zero_mul X).trans
        ((congrArg (fun t : Int => t.mul Int.one) h).trans (Int.mul_one Int.zero)).symm))
  Exists.intro D (int_le_of_eqs
    ((IntRatio.denominator_mul Nat.zero.succ e.denPred).symm.trans
      (Int.one_mul (IntRatio.denominator D)).symm) rfl (le_scale positive D))

/-- The multiples of a unit fraction exceed every ratio. -/
private theorem tick_unbounded (D : Nat) (q : FiniteRatio) :
    Exists (fun n => Not (Le (tick D n) q)) :=
  let c := q.num.natAbs.mul D.succ
  Exists.intro c.succ (fun h =>
    have upper : (q.num.mul (IntRatio.denominator D)).le (Int.ofNat c) :=
      le_scale Int.le_natAbs D
    have lower : Nat.le c.succ (c.succ.mul q.denPred.succ) :=
      Eq.subst (motive := fun t => Nat.le t (c.succ.mul q.denPred.succ)) (Nat.mul_one c.succ)
        (Nat.mul_le_mul_left c.succ (Nat.succ_le_succ (Nat.zero_le q.denPred)))
    Nat.lt_irrefl c
      (Nat.le_trans lower (Int.ofNat_le.mp (Int.le_trans h upper))))

/-- A nested stream with a positive lower bound on its widths traps a gap: otherwise its
lower endpoints would climb past every multiple of a unit fraction. -/
private theorem wide_traps {J : Stream FiniteRatio} (nested : Nested Le J) (ordered : Ordered Le J)
    (hJ : ∀ x y, Traps Le J x y → Le y x) (e : FiniteRatio) (he : Lt zero e)
    (wide : ∀ m, Le e ((J.upper m).sub (J.lower m))) : False :=
  let R := rationalRingLaws
  let a := J.lower Nat.zero
  let two := Nat.zero.succ.succ
  (two_ticks_below he).elim (fun D hD =>
    let at_tick := fun n => a.add (tick D n)
    have climb : ∀ n, Not (∀ m, Not (Le (at_tick n) (J.lower m))) := fun n =>
      Nat.rec (motive := fun n => Not (∀ m, Not (Le (at_tick n) (J.lower m))))
        (fun h => h Nat.zero (le_congr (R.refl _) (R.symm (R.add_zero a))
          (add_le_add_left (x := tick D Nat.zero) (y := zero)
            (Int.le_of_eq ((Int.zero_mul (IntRatio.denominator Nat.zero)).trans
              (Int.zero_mul (IntRatio.denominator D)).symm)) a)))
        (fun n ih h => ih (fun m hm =>
          have gap := hJ (at_tick n.succ) (at_tick (n.add two)) (Exists.intro m (fun p hp =>
            And.intro
              ((le_total (at_tick n.succ) (J.lower p)).elim (fun g => False.elim (h p g))
                (fun g => g))
              (le_trans
                (le_congr (R.trans (R.add_congr (R.refl a) (R.symm (tick_add D n two)))
                    (R.symm (R.add_assoc a (tick D n) (tick D two)))) (R.refl _)
                  (le_trans (add_le_add_right (le_trans hm (nested m p hp).left) (tick D two))
                    (add_le_add_left hD (J.lower p))))
                (add_le_of_le_sub (wide p)))))
          Nat.lt_irrefl n.succ (Eq.subst (motive := fun t => Nat.le t n.succ)
            ((Nat.add_succ n Nat.zero.succ).trans (congrArg Nat.succ (Nat.add_succ n Nat.zero)))
            (tick_le (le_of_add_le_add_left gap))))) n
    (tick_unbounded D ((J.upper Nat.zero).sub a)).elim (fun n hn =>
      climb n (fun m hm => hn (le_sub_of_add_le
        (le_trans hm (le_trans (ordered m) (nested Nat.zero m (Nat.zero_le m)).right))))))

/-- For a nested stream of finite ratios with ordered endpoints, the widths have no positive
lower bound exactly when overlap is transitive through the stream. -/
theorem rational_shrinking_iff_transitive {J : Stream FiniteRatio}
    (hJ : And (Nested Le J) (Ordered Le J)) :
    Iff (∀ e, Lt zero e → Not (∀ m, Le e ((J.upper m).sub (J.lower m))))
      (∀ I K, And (Nested Le I) (Ordered Le I) → And (Nested Le K) (Ordered Le K) →
        Overlap Le I J → Overlap Le J K → Overlap Le I K) :=
  have criterion := (transitive_middle_iff (le := Le) le_trans le_total le_dec J).right
  Iff.intro
    (fun shrinking => criterion.mp (narrow_traps (fun e he k deep =>
      shrinking e he (fun m =>
        have inside := deep (k.add m) (Nat.le_add_right k m)
        have outer := hJ.left m (k.add m) (Nat.le_add_left m k)
        le_sub_of_add_le (le_trans (add_le_add_right outer.left e)
          (le_trans (add_le_of_le_sub inside) outer.right))))))
    (fun h => wide_traps hJ.left hJ.right (criterion.mpr h))

end D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
