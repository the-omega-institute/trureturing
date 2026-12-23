/- GID: D5/S3/Analysis/IntervalStreams/LevelwiseOverlap
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/LevelwiseOverlap
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Levelwise overlap of interval streams is transitive through exactly those middle streams that trap no gap. -/

module
prelude
public import OmegaMath.Data.IntRatio

/-! Omega original.

Streams of closed intervals over a total preorder, and over exact ratios.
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

/-- Each published bound is respected from some later level on. -/
def Settles (le : α → α → Prop) (I : Stream α) : Prop :=
  ∀ k, Exists (fun N => ∀ m, Nat.le N m →
    And (le (I.lower k) (I.lower m)) (le (I.upper m) (I.upper k)))

/-- From some level on, every interval reaches from `x` or below to `y` or above. -/
def Traps (le : α → α → Prop) (J : Stream α) (x y : α) : Prop :=
  Exists (fun k => ∀ m, Nat.le k m → And (le (J.lower m) x) (le y (J.upper m)))

theorem Nested.settles {le : α → α → Prop} {I : Stream α} (h : Nested le I) : Settles le I :=
  fun k => Exists.intro k (fun m hm => h k m hm)

/-- One half of transitivity: a gap between the outer streams would be trapped. -/
private theorem lower_le_upper {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) {I J K : Stream α}
    (hJ : ∀ x y, Traps le J x y → le y x) (hI : Settles le I) (hK : Settles le K)
    (hIJ : Overlap le I J) (hJK : Overlap le J K) (k : Nat) :
    le (I.lower k) (K.upper k) :=
  (hI k).elim (fun N hN => (hK k).elim (fun M hM =>
    hJ (K.upper k) (I.lower k) (Exists.intro (N.add M) (fun m hm =>
      And.intro
        (trans (hJK m).left (hM m (Nat.le_trans (Nat.le_add_left M N) hm)).right)
        (trans (hN m (Nat.le_trans (Nat.le_add_right N M) hm)).left (hIJ m).left)))))

private theorem Overlap.symm {le : α → α → Prop} {I J : Stream α}
    (h : Overlap le I J) : Overlap le J I :=
  fun k => And.intro (h k).right (h k).left

private theorem overlap_trans {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) {I J K : Stream α}
    (hJ : ∀ x y, Traps le J x y → le y x) (hI : Settles le I) (hK : Settles le K)
    (hIJ : Overlap le I J) (hJK : Overlap le J K) : Overlap le I K :=
  fun k => And.intro (lower_le_upper (le := le) trans hJ hI hK hIJ hJK k)
    (lower_le_upper (le := le) trans hJ hK hI hJK.symm hIJ.symm k)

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

/-- Over a total preorder, overlap is transitive through `J` exactly when every pair
trapped by `J` is degenerate. The outer streams may range over all settling streams or only
over nested streams with ordered endpoints; nothing is assumed about `J`. -/
theorem transitive_middle_iff {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Or (le x y) (le y x))
    (J : Stream α) :
    And
      (Iff (∀ x y, Traps le J x y → le y x)
        (∀ I K, Settles le I → Settles le K →
          Overlap le I J → Overlap le J K → Overlap le I K))
      (Iff (∀ x y, Traps le J x y → le y x)
        (∀ I K, And (Nested le I) (Ordered le I) → And (Nested le K) (Ordered le K) →
          Overlap le I J → Overlap le J K → Overlap le I K)) :=
  have forward : (∀ x y, Traps le J x y → le y x) → ∀ I K, Settles le I → Settles le K →
      Overlap le I J → Overlap le J K → Overlap le I K :=
    fun hJ _ _ hI hK hIJ hJK => overlap_trans (le := le) trans hJ hI hK hIJ hJK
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
      h I K hI.left.settles hK.left.settles)))
    (Iff.intro (fun hJ I K hI hK => forward hJ I K hI.left.settles hK.left.settles) backward)

/-- The settling hypothesis on the outer streams cannot be dropped, even for one of them:
across any strict gap there is a failure of transitivity in which the other two streams are
nested and the middle one traps only degenerate pairs. -/
theorem settling_hypothesis_necessary {le : α → α → Prop}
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

open Omega.IntRatio (Le Lt fraction undefined denominator mulDenPred ofInt)

/-- Eliminate an inequality of ratios through its two finite fractions. -/
private theorem on_le {P : IntRatio → IntRatio → Prop}
    (finite : ∀ a b c d, Le (fraction a b) (fraction c d) → P (fraction a b) (fraction c d))
    {x y : IntRatio} (h : Le x y) : P x y :=
  (IntRatio.rec (motive := fun x => Le x y → P x y) (fun h => False.elim h)
    (fun a b => IntRatio.rec (motive := fun y => Le (fraction a b) y → P (fraction a b) y)
      (fun h => False.elim h) (fun c d => finite a b c d) y) x) h

private theorem le_of_eqs {a a' b b' : Int} (ha : Eq a a') (hb : Eq b b') (h : a'.le b') :
    a.le b :=
  Eq.subst (motive := fun t : Int => t.le b) ha.symm (Eq.subst (motive := Int.le a') hb.symm h)

private theorem le_scale {a b : Int} (h : a.le b) (d : Nat) :
    (a.mul (denominator d)).le (b.mul (denominator d)) := (Int.le_mul_ofNat_succ a b d).mpr h

private theorem ratio_le_trans {x y z : IntRatio} (h : Le x y) (g : Le y z) : Le x z :=
  on_le (P := fun x y => Le y z → Le x z)
    (fun a b c d h => IntRatio.rec (motive := fun z => Le (fraction c d) z → Le (fraction a b) z)
      (fun g => False.elim g)
      (fun e f g =>
        let B := denominator b
        let D := denominator d
        let F := denominator f
        have step := Int.le_trans (le_of_eqs rfl (Int.mul_right_comm c F B) (le_scale h f))
          (le_scale g b)
        (Int.le_mul_ofNat_succ (a.mul F) (e.mul B) d).mp
          (le_of_eqs (Int.mul_right_comm a F D) (Int.mul_right_comm e B D) step)) z) h g

private theorem ratio_add_le_add {x y z w : IntRatio} (h : Le x y) (g : Le z w) :
    Le (x.add z) (y.add w) :=
  on_le (P := fun x y => Le (x.add z) (y.add w)) (fun p q r s h =>
    on_le (P := fun z w => Le ((fraction p q).add z) ((fraction r s).add w)) (fun t u v w g =>
      let Q := denominator q
      let S := denominator s
      let U := denominator u
      let W := denominator w
      have scale2 : ∀ {a b : Int} (i j : Nat), a.le b →
          (a.mul ((denominator i).mul (denominator j))).le
            (b.mul ((denominator i).mul (denominator j))) := fun {a b} i j h =>
        le_of_eqs (Int.mul_assoc a (denominator i) (denominator j)).symm
          (Int.mul_assoc b (denominator i) (denominator j)).symm (le_scale (le_scale h i) j)
      have left := (Int.add_mul (p.mul U) (t.mul Q) (S.mul W)).trans
        (Eq.map₂ Int.add (Int.mul_mul_mul_comm p U S W)
          ((congrArg (t.mul Q).mul (Int.mul_comm S W)).trans (Int.mul_mul_mul_comm t Q W S)))
      have right := (Int.add_mul (r.mul W) (v.mul S) (Q.mul U)).trans
        (Eq.map₂ Int.add
          ((Int.mul_mul_mul_comm r W Q U).trans
            (congrArg (r.mul Q).mul (Int.mul_comm W U)))
          ((congrArg (v.mul S).mul (Int.mul_comm Q U)).trans
            ((Int.mul_mul_mul_comm v S U Q).trans
              (congrArg (v.mul U).mul (Int.mul_comm S Q)))))
      le_of_eqs
        ((congrArg ((p.mul U).add (t.mul Q)).mul (IntRatio.denominator_mul s w)).trans left)
        ((congrArg ((r.mul W).add (v.mul S)).mul (IntRatio.denominator_mul q u)).trans right)
        (Int.add_le_add (scale2 u w h) (scale2 q s g))) g) h

private theorem ratio_neg_le_neg {x y : IntRatio} (h : Le x y) : Le y.neg x.neg :=
  on_le (P := fun x y => Le y.neg x.neg) (fun a b c d h =>
    let A := a.mul (denominator d)
    let C := c.mul (denominator b)
    have shifted : (A.add (C.neg.add A.neg)).le (C.add (C.neg.add A.neg)) :=
      Int.add_le_add_right h (C.neg.add A.neg)
    have first : Eq (A.add (C.neg.add A.neg)) C.neg :=
      (congrArg A.add (Int.add_comm C.neg A.neg)).trans
        ((Int.add_assoc A A.neg C.neg).symm.trans
          ((congrArg (fun t : Int => t.add C.neg) (Int.add_right_neg A)).trans
            (Int.zero_add C.neg)))
    have second : Eq (C.add (C.neg.add A.neg)) A.neg :=
      (Int.add_assoc C C.neg A.neg).symm.trans
        ((congrArg (fun t : Int => t.add A.neg) (Int.add_right_neg C)).trans
          (Int.zero_add A.neg))
    le_of_eqs ((Int.neg_mul c (denominator b)).trans first.symm)
      ((Int.neg_mul a (denominator d)).trans second.symm) shifted) h

/-- The gap of a pair inside an interval is at most the width of that interval. -/
private theorem gap_le_width {a b x y : IntRatio} (hx : Le a x) (hy : Le y b) :
    Le (y.sub x) (b.sub a) := ratio_add_le_add hy (ratio_neg_le_neg hx)

private theorem not_lt_of_le {x y : IntRatio} (h : Le x y) : Not (Lt y x) :=
  on_le (P := fun x y => Not (Lt y x))
    (fun _ _ _ _ h g => g.right (Int.le_antisymm g.left h)) h

/-- Two ratios are in order, or their difference is strictly positive. -/
private theorem le_or_gap {a b x y : IntRatio} (hx : Le a x) (hy : Le y b) :
    Or (Le y x) (Lt (ofInt Int.zero) (y.sub x)) :=
  on_le (P := fun _ x => Or (Le y x) (Lt (ofInt Int.zero) (y.sub x))) (fun _ _ e f _ =>
    on_le (P := fun y _ => Or (Le y (fraction e f))
        (Lt (ofInt Int.zero) (y.sub (fraction e f)))) (fun c d _ _ _ =>
      let D := denominator d
      let F := denominator f
      let n := (c.mul F).add (e.neg.mul D)
      have hn : Eq n ((c.mul F).sub (e.mul D)) :=
        congrArg (c.mul F).add (Int.neg_mul e D)
      have at_zero : Eq (Int.zero.mul (denominator (mulDenPred d f))) Int.zero :=
        Int.zero_mul _
      have at_num : Eq (n.mul (denominator Nat.zero)) n := Int.mul_one n
      (Int.le_total (c.mul F) (e.mul D)).elim Or.inl (fun h =>
        (Int.eq_zero_or_ne_zero n).elim
          (fun h0 => Or.inl (Int.le_of_eq (Int.sub_eq_zero.mp (hn.symm.trans h0))))
          (fun h0 => Or.inr (And.intro
            (le_of_eqs at_zero (at_num.trans hn)
              (le_of_eqs (Int.sub_self (e.mul D)).symm rfl
                (Int.sub_le_sub_right h (e.mul D))))
            (fun eq => h0 (at_num.symm.trans (Eq.trans (Eq.symm eq) at_zero)))))))
      hy) hx

/-- For exact rational interval streams, overlap is reflexive on streams with ordered
endpoints, symmetric, and transitive between settling streams through any middle stream whose
width is arbitrarily small at arbitrarily deep levels. The middle stream need not be nested. -/
theorem rational_overlap_equivalence :
    And (∀ I : Stream IntRatio, Ordered Le I → Overlap Le I I)
      (And (∀ I J : Stream IntRatio, Overlap Le I J → Overlap Le J I)
        (∀ I J K : Stream IntRatio, Settles Le I → Settles Le K →
          (∀ ε, Lt (ofInt Int.zero) ε → ∀ k, Exists (fun m =>
            And (Nat.le k m) (Lt ((J.upper m).sub (J.lower m)) ε))) →
          Overlap Le I J → Overlap Le J K → Overlap Le I K)) :=
  And.intro (fun _ h k => And.intro (h k) (h k))
    (And.intro (fun _ _ h => h.symm)
      (fun _ _ _ hI hK small => overlap_trans (le := Le) ratio_le_trans
        (fun (x y : IntRatio) trapped => trapped.elim (fun k hk =>
          have here := hk k (Nat.le_refl k)
          (le_or_gap here.left here.right).elim (fun h => h) (fun gap =>
            (small (y.sub x) gap k).elim (fun m hm =>
              have deep := hk m hm.left
              False.elim (not_lt_of_le (gap_le_width deep.left deep.right) hm.right)))))
        hI hK))

end D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
