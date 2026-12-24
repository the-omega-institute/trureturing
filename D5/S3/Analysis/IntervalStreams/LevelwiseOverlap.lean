/- GID: D5/S3/Analysis/IntervalStreams/LevelwiseOverlap
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/LevelwiseOverlap
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Levelwise overlap is transitive through exactly the middle streams that trap no gap. -/

module
prelude
public import OmegaMath.Matrix.LagrangeSchur.Order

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
  ∀ k, Omega.And (le (I.lower k) (J.upper k)) (le (J.lower k) (I.upper k))

/-- Every interval has its endpoints in order. -/
def Ordered (le : α → α → Prop) (I : Stream α) : Prop :=
  ∀ k, le (I.lower k) (I.upper k)

/-- Later intervals lie inside earlier ones. -/
def Nested (le : α → α → Prop) (I : Stream α) : Prop :=
  ∀ k m, Omega.Nat.le k m → Omega.And (le (I.lower k) (I.lower m)) (le (I.upper m) (I.upper k))

/-- Each strict bound given by an endpoint holds again from some later level on: what lies
strictly below a lower endpoint stays below, and what lies strictly above an upper endpoint
stays above. -/
def Keeps (le : α → α → Prop) (I : Stream α) : Prop :=
  ∀ k x, Omega.And
    (Omega.Not (le (I.lower k) x) →
      Omega.Exists (fun N => ∀ m, Omega.Nat.le N m → Omega.Not (le (I.lower m) x)))
    (Omega.Not (le x (I.upper k)) →
      Omega.Exists (fun N => ∀ m, Omega.Nat.le N m → Omega.Not (le x (I.upper m))))

/-- From some level on, every interval reaches from `x` or below to `y` or above. -/
def Traps (le : α → α → Prop) (J : Stream α) (x y : α) : Prop :=
  Omega.Exists (fun k => ∀ m, Omega.Nat.le k m → Omega.And (le (J.lower m) x) (le y (J.upper m)))

/-- Nested streams keep their bounds. -/
private theorem Nested.keeps {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) {I : Stream α} (h : Nested le I) :
    Keeps le I :=
  fun k _ => Omega.And.intro
    (fun hx => Omega.Exists.intro k (fun m hm hle => hx (trans (h k m hm).left hle)))
    (fun hx => Omega.Exists.intro k (fun m hm hle => hx (trans hle (h k m hm).right)))

/-- One half of transitivity: a gap between the outer streams would be trapped. If some
element lies strictly inside the gap, the bounds kept by the outer streams trap a smaller
gap; otherwise these bounds are the endpoints of the gap themselves. -/
private theorem lower_le_upper {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Omega.Or (le x y) (le y x))
    (stable : ∀ x y, Omega.Not (Omega.Not (le x y)) → le x y) {I J K : Stream α}
    (hJ : ∀ x y, Traps le J x y → le y x) (hI : Keeps le I) (hK : Keeps le K)
    (hIJ : Overlap le I J) (hJK : Overlap le J K) (k : Nat) :
    le (I.lower k) (K.upper k) :=
  let a := I.lower k
  let b := K.upper k
  let Between := fun u v =>
    Omega.Exists (fun z => Omega.And (Omega.Not (le z u)) (Omega.Not (le v z)))
  have rev : ∀ {x y}, Omega.Not (le x y) → le y x := fun {x y} h =>
    (total x y).elim (fun g => Omega.False.elim (h g)) (fun g => g)
  have close : ∀ (u v : α) (N M : Nat), (∀ m, Omega.Nat.le N m → le v (I.lower m)) →
      (∀ m, Omega.Nat.le M m → le (K.upper m) u) → le v u := fun u v N M hN hM =>
    hJ u v (Omega.Exists.intro (N.add M) (fun m hm => Omega.And.intro
      (trans (hJK m).left (hM m (Omega.Nat.le_trans (Omega.Nat.le_add_left M N) hm)))
      (trans (hN m (Omega.Nat.le_trans (Omega.Nat.le_add_right N M) hm)) (hIJ m).left)))
  stable a b (fun c =>
    (fun none : Omega.Not (Between b a) =>
      ((hI k b).left c).elim (fun N hN => ((hK k a).right c).elim (fun M hM =>
        c (close b a N M
          (fun m hm => stable a (I.lower m) (fun q =>
            none (Omega.Exists.intro (I.lower m) (Omega.And.intro (hN m hm) q))))
          (fun m hm => stable (K.upper m) b (fun q =>
            none (Omega.Exists.intro (K.upper m) (Omega.And.intro q (hM m hm)))))))))
    (fun some => some.elim (fun z hz => ((hI k z).left hz.right).elim (fun N hN =>
      (fun none : Omega.Not (Between b z) => ((hK k z).right hz.left).elim (fun M hM =>
        hz.left (close b z N M (fun m hm => rev (hN m hm))
          (fun m hm => stable (K.upper m) b (fun q =>
            none (Omega.Exists.intro (K.upper m) (Omega.And.intro q (hM m hm))))))))
      (fun some => some.elim (fun w hw => ((hK k w).right hw.left).elim (fun M hM =>
        hw.right (close w z N M (fun m hm => rev (hN m hm)) (fun m hm => rev (hM m hm))))))))))

private theorem Overlap.symm {le : α → α → Prop} {I J : Stream α}
    (h : Overlap le I J) : Overlap le J I :=
  fun k => Omega.And.intro (h k).right (h k).left

private theorem overlap_trans {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Omega.Or (le x y) (le y x))
    (stable : ∀ x y, Omega.Not (Omega.Not (le x y)) → le x y) {I J K : Stream α}
    (hJ : ∀ x y, Traps le J x y → le y x) (hI : Keeps le I) (hK : Keeps le K)
    (hIJ : Overlap le I J) (hJK : Overlap le J K) : Overlap le I K :=
  fun k => Omega.And.intro (lower_le_upper (le := le) trans total stable hJ hI hK hIJ hJK k)
    (lower_le_upper (le := le) trans total stable hJ hK hI hJK.symm hIJ.symm k)

/-- The sequence equal to `w` below level `k` and to `z` from level `k` on. -/
private noncomputable def phase (k : Nat) (w z : α) (n : Nat) : α :=
  Bool.rec (motive := fun _ => α) w z (Nat.ble k n)

private theorem phase_cases (k : Nat) (w z : α) (n : Nat) :
    Omega.Or (Omega.And (Omega.Nat.lt n k) (Omega.Eq (phase k w z n) w))
      (Omega.And (Omega.Nat.le k n) (Omega.Eq (phase k w z n) z)) :=
  let Q := fun b => Omega.Or
    (Omega.And (Omega.Nat.lt n k) (Omega.Eq (Bool.rec (motive := fun _ => α) w z b) w))
    (Omega.And (Omega.Nat.le k n) (Omega.Eq (Bool.rec (motive := fun _ => α) w z b) z))
  (Bool.rec (motive := fun b => Omega.Eq (Nat.ble k n) b → Q b)
    (fun h => Omega.Or.inl (Omega.And.intro (Omega.Nat.lt_of_not_ge (fun g =>
      Bool.ne_true_of_eq_false h (Omega.Nat.ble_eq_true_of_le g))) Omega.rfl))
    (fun h => Omega.Or.inr (Omega.And.intro (Omega.Nat.le_of_ble_eq_true h) Omega.rfl))
    (Nat.ble k n)) Omega.rfl

/-- A property of both constants, each on its own range, holds for the two-phase sequence. -/
private theorem phase_ind {P : Nat → α → Prop} {k : Nat} {w z : α}
    (early : ∀ n, Omega.Nat.lt n k → P n w) (late : ∀ n, Omega.Nat.le k n → P n z) (n : Nat) :
    P n (phase k w z n) :=
  (phase_cases k w z n).elim
    (fun h => Omega.Eq.subst (motive := P n) h.right.symm (early n h.left))
    (fun h => Omega.Eq.subst (motive := P n) h.right.symm (late n h.left))

private theorem phase_monotone {R : α → α → Prop} (refl : ∀ x, R x x) {k : Nat} {w z : α}
    (h : R w z) (m n : Nat) (hmn : Omega.Nat.le m n) : R (phase k w z m) (phase k w z n) :=
  phase_ind (P := fun m x => Omega.Nat.le m n → R x (phase k w z n))
    (fun _ _ _ => phase_ind (P := fun _ y => R w y) (fun _ _ => refl w) (fun _ _ => h) n)
    (fun _ hm hmn => phase_ind (P := fun i y => Omega.Nat.le k i → R z y)
      (fun _ hi hk => Omega.False.elim (Omega.Nat.not_lt_of_ge hk hi)) (fun _ _ _ => refl z) n
      (Omega.Nat.le_trans hm hmn)) m hmn

/-- Finitely many elements and one more have a common bound for a total preorder. -/
private theorem common_bound {R : α → α → Prop} (trans : ∀ {x y z}, R x y → R y z → R x z)
    (total : ∀ x y, Omega.Or (R x y) (R y x)) (f : Nat → α) (z : α) (k : Nat) :
    Omega.Exists (fun p => Omega.And (R p z) (∀ n, Omega.Nat.lt n k → R p (f n))) :=
  have refl := fun x => (total x x).elim (fun h => h) (fun h => h)
  Nat.rec (motive := fun k =>
      Omega.Exists (fun p => Omega.And (R p z) (∀ n, Omega.Nat.lt n k → R p (f n))))
    (Omega.Exists.intro z (Omega.And.intro (refl z)
      (fun n h => Omega.False.elim (Omega.Nat.not_succ_le_zero n h))))
    (fun k ih => ih.elim (fun p hp =>
      have step : ∀ q, R q p → R q (f k) →
          Omega.And (R q z) (∀ n, Omega.Nat.lt n k.succ → R q (f n)) := fun q hq hk =>
        Omega.And.intro (trans hq hp.left) (fun n hn =>
          (Omega.Nat.lt_or_eq_of_le (Omega.Nat.le_of_lt_succ hn)).elim
            (fun h => trans hq (hp.right n h))
            (fun h => Omega.Eq.subst (motive := fun i => R q (f i)) h.symm hk))
      (total p (f k)).elim (fun h => Omega.Exists.intro p (step p (refl p) h))
        (fun h => Omega.Exists.intro (f k) (step (f k) h (refl (f k)))))) k

/-- If `z` lies in all intervals of `J` from level `k` on, some nested stream with ordered
endpoints overlaps `J` at every level and has both endpoints equal to `z` at level `k`. -/
private theorem nested_stream_ending_at {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Omega.Or (le x y) (le y x))
    (J : Stream α) (z : α) (k : Nat)
    (hz : ∀ m, Omega.Nat.le k m → Omega.And (le (J.lower m) z) (le z (J.upper m))) :
    Omega.Exists (fun I => Omega.And (Omega.And (Nested le I) (Ordered le I))
      (Omega.And (Overlap le I J) (Omega.And (Omega.Eq (I.lower k) z) (Omega.Eq (I.upper k) z)))) :=
  have refl := fun x => (total x x).elim (fun h => h) (fun h => h)
  have at_k := fun w : α => (phase_cases k w z k).elim
    (fun h => Omega.False.elim (Omega.Nat.lt_irrefl k h.left)) (fun h => h.right)
  (common_bound (R := le) trans total J.upper z k).elim (fun p hp =>
    (common_bound (R := fun x y => le y x) (fun h g => trans g h) (fun x y => total y x)
      J.lower z k).elim (fun q hq =>
        Omega.Exists.intro (Stream.mk (phase k p z) (phase k q z))
          (Omega.And.intro
            (Omega.And.intro
              (fun m n h => Omega.And.intro (phase_monotone refl hp.left m n h)
                (phase_monotone (R := fun x y => le y x) refl hq.left m n h))
              (fun n => trans
                (phase_ind (P := fun _ x => le x z) (fun _ _ => hp.left) (fun _ _ => refl z) n)
                (phase_ind (P := fun _ x => le z x) (fun _ _ => hq.left) (fun _ _ => refl z) n)))
            (Omega.And.intro
              (fun n => Omega.And.intro
                (phase_ind (P := fun n x => le x (J.upper n)) hp.right
                  (fun m hm => (hz m hm).right) n)
                (phase_ind (P := fun n x => le (J.lower n) x) hq.right
                  (fun m hm => (hz m hm).left) n))
              (Omega.And.intro (at_k p) (at_k q))))))

/-- Stability is exactly what the wider class of outer streams needs. -/
private theorem stable_of_keeps {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Omega.Or (le x y) (le y x))
    (H : ∀ J, (∀ x y, Traps le J x y → le y x) → ∀ I K, Keeps le I → Keeps le K →
      Overlap le I J → Overlap le J K → Overlap le I K)
    (a b : α) (h : Omega.Not (Omega.Not (le a b))) : le a b :=
  (total a b).elim (fun g => g) (fun ba =>
    have refl := fun x => (total x x).elim (fun h => h) (fun h => h)
    let f := phase Nat.zero.succ a b
    let c := fun _ : Nat => b
    let d := fun _ : Nat => a
    have lo : ∀ n, le b (f n) :=
      phase_ind (P := fun _ t => le b t) (fun _ _ => ba) (fun _ _ => refl b)
    have hi : ∀ n, le (f n) a :=
      phase_ind (P := fun _ t => le t a) (fun _ _ => refl a) (fun _ _ => ba)
    have near : ∀ {s t x}, le s a → le b t → Omega.Not (le s x) → Omega.Not (le t x) :=
        fun hs ht n g =>
      h (fun ab => n (trans hs (trans ab (trans ht g))))
    (H (Stream.mk c f)
      (fun _ _ t => t.elim (fun k hk =>
        have late := hk k.succ (Omega.Nat.le_succ k)
        trans late.right late.left))
      (Stream.mk f d) (Stream.mk c c)
      (fun k _ => Omega.And.intro
        (fun n => Omega.Exists.intro Nat.zero (fun m _ => near (hi k) (lo m) n))
        (fun n => Omega.Exists.intro Nat.zero (fun _ _ => n)))
      (fun _ _ => Omega.And.intro
        (fun n => Omega.Exists.intro Nat.zero (fun _ _ => n))
        (fun n => Omega.Exists.intro Nat.zero (fun _ _ => n)))
      (fun n => Omega.And.intro (refl (f n)) ba)
      (fun n => Omega.And.intro (refl b) (lo n)) Nat.zero).left)

/-- Over a total preorder, overlap is transitive through a stream `J` between nested streams
with ordered endpoints exactly when every pair trapped by `J` is degenerate. The same criterion
holds for all streams `J` between outer streams that merely keep their bounds exactly when the
order is stable under double negation. Nothing is assumed about `J`. -/
theorem transitive_middle_iff {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Omega.Or (le x y) (le y x)) :
    Omega.And
      (∀ J : Stream α, Omega.Iff (∀ x y, Traps le J x y → le y x)
        (∀ I K, Omega.And (Nested le I) (Ordered le I) → Omega.And (Nested le K) (Ordered le K) →
          Overlap le I J → Overlap le J K → Overlap le I K))
      (Omega.Iff (∀ x y, Omega.Not (Omega.Not (le x y)) → le x y)
        (∀ J : Stream α, Omega.Iff (∀ x y, Traps le J x y → le y x)
          (∀ I K, Keeps le I → Keeps le K →
            Overlap le I J → Overlap le J K → Overlap le I K))) :=
  have forward : ∀ J, (∀ x y, Traps le J x y → le y x) →
      ∀ I K, Omega.And (Nested le I) (Ordered le I) →
      Omega.And (Nested le K) (Ordered le K) → Overlap le I J → Overlap le J K → Overlap le I K :=
    fun _ hJ I K hI hK hIJ hJK k => Omega.And.intro
      (hJ (K.upper k) (I.lower k) (Omega.Exists.intro k (fun m hm => Omega.And.intro
        (trans (hJK m).left (hK.left k m hm).right) (trans (hI.left k m hm).left (hIJ m).left))))
      (hJ (I.upper k) (K.lower k) (Omega.Exists.intro k (fun m hm => Omega.And.intro
        (trans (hIJ m).right (hI.left k m hm).right) (trans (hK.left k m hm).left (hJK m).right))))
  have backward : ∀ J, (∀ I K, Omega.And (Nested le I) (Ordered le I) →
      Omega.And (Nested le K) (Ordered le K) → Overlap le I J → Overlap le J K → Overlap le I K) →
      ∀ x y, Traps le J x y → le y x :=
    fun J h x y trapped => (total x y).elim
      (fun hxy => trapped.elim (fun k hk =>
        (nested_stream_ending_at (le := le) trans total J x k (fun m hm =>
          Omega.And.intro (hk m hm).left (trans hxy (hk m hm).right))).elim (fun I hI =>
        (nested_stream_ending_at (le := le) trans total J y k (fun m hm =>
          Omega.And.intro (trans (hk m hm).left hxy) (hk m hm).right)).elim (fun K hK =>
            have gap := (h I K hI.left hK.left hI.right.left hK.right.left.symm k).right
            Omega.Eq.subst (motive := fun t => le t x) hK.right.right.left
              (Omega.Eq.subst (motive := fun t => le (K.lower k) t) hI.right.right.right gap)))))
      (fun h => h)
  Omega.And.intro (fun J => Omega.Iff.intro (forward J) (backward J))
    (Omega.Iff.intro
      (fun stable J => Omega.Iff.intro
        (fun hJ _ _ hI hK hIJ hJK => overlap_trans (le := le) trans total stable hJ hI hK hIJ hJK)
        (fun h => backward J (fun I K hI hK =>
          h I K (Nested.keeps (le := le) trans hI.left) (Nested.keeps (le := le) trans hK.left))))
      (fun h => stable_of_keeps (le := le) trans total (fun J => (h J).mp)))

/-- The hypothesis on the outer streams cannot simply be omitted, even for one of them:
across any strict gap there is a failure of transitivity in which only the first stream does
not keep its bounds, the other two streams are nested, and the middle one traps only
degenerate pairs. -/
theorem outer_hypothesis_not_removable {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) (total : ∀ x y, Omega.Or (le x y) (le y x))
    {x y : α} (hxy : Omega.Not (le y x)) :
    Omega.Exists (fun I => Omega.Exists (fun J => Omega.Exists (fun K =>
      Omega.And (Omega.And (Ordered le I) (Omega.Not (Keeps le I)))
        (Omega.And (Omega.And (Nested le J)
            (Omega.And (Ordered le J) (∀ s t, Traps le J s t → le t s)))
          (Omega.And (Omega.And (Nested le K) (Ordered le K))
            (Omega.And (Overlap le I J)
              (Omega.And (Overlap le J K) (Omega.Not (Overlap le I K))))))))) :=
  have refl := fun x => (total x x).elim (fun h => h) (fun h => h)
  have up : le x y := (total x y).elim (fun h => h) (fun h => Omega.False.elim (hxy h))
  let f := phase Nat.zero.succ x y
  let c := fun _ : Nat => y
  have below : ∀ n, le (f n) y :=
    phase_ind (P := fun _ t => le t y) (fun _ _ => up) (fun _ _ => refl y)
  Omega.Exists.intro (Stream.mk f f) (Omega.Exists.intro (Stream.mk f c)
    (Omega.Exists.intro (Stream.mk c c)
    (Omega.And.intro (Omega.And.intro (fun n => refl (f n)) (fun h =>
        ((h Nat.zero y).right hxy).elim (fun N hN => hN N.succ (Omega.Nat.le_succ N) (refl y))))
      (Omega.And.intro
        (Omega.And.intro (fun m n h => Omega.And.intro (phase_monotone refl up m n h) (refl y))
          (Omega.And.intro below (fun _ _ h => h.elim (fun k hk =>
            have late := hk k.succ (Omega.Nat.le_succ k)
            trans late.right late.left))))
        (Omega.And.intro (Omega.And.intro (fun _ _ _ => Omega.And.intro (refl y) (refl y))
          (fun _ => refl y))
          (Omega.And.intro (fun n => Omega.And.intro (below n) (refl (f n)))
            (Omega.And.intro (fun n => Omega.And.intro (below n) (refl y))
              (fun h => hxy (h Nat.zero).right))))))))

open Omega.FiniteRatio (Le Lt Equivalent zero)
open Omega.LagrangeSchur (ratio_le_of_gap ratio_nonneg_add ratio_le_iff_nonneg_sub
  ratio_positive_nonneg ratio_positive_num_ne_zero)

private theorem le_congr {x x' y y' : FiniteRatio} (hx : Equivalent x x') (hy : Equivalent y y')
    (h : Le x' y') : Le x y :=
  (IntRatio.le_congr (x := x.toRatio) (y := x'.toRatio) (z := y.toRatio) (w := y'.toRatio)
    hx hy).mpr h

private theorem le_refl (x : FiniteRatio) : Le x x := Int.le_refl _

private theorem le_total (x y : FiniteRatio) : Omega.Or (Le x y) (Le y x) := Int.le_total _ _

private theorem le_stable (x y : FiniteRatio) (h : Omega.Not (Omega.Not (Le x y))) : Le x y :=
  have sign : ∀ z : Int, Omega.Not (Omega.Not (Int.NonNeg z)) → Int.NonNeg z := fun z =>
    Int.rec (motive := fun z => Omega.Not (Omega.Not (Int.NonNeg z)) → Int.NonNeg z)
      (fun n _ => Int.NonNeg.mk n) (fun n h => Omega.False.elim (h (Int.not_nonneg_negSucc n))) z
  sign _ h

private theorem le_of_not_le {x y : FiniteRatio} (h : Omega.Not (Le x y)) : Le y x :=
  (le_total x y).elim (fun g => Omega.False.elim (h g)) (fun g => g)

private theorem int_le_of_eqs {a a' b b' : Int} (ha : Omega.Eq a a') (hb : Omega.Eq b b')
    (h : a'.le b') :
    a.le b :=
  Omega.Eq.subst (motive := fun t : Int => t.le b) ha.symm
    (Omega.Eq.subst (motive := Int.le a') hb.symm h)

private theorem le_scale {a b : Int} (h : a.le b) (d : Nat) :
    (a.mul (IntRatio.denominator d)).le (b.mul (IntRatio.denominator d)) :=
  (Int.le_mul_ofNat_succ a b d).mpr h

private theorem le_trans {x y z : FiniteRatio} (h : Le x y) (g : Le y z) : Le x z :=
  let R := rationalRingLaws
  ratio_le_of_gap x z ((z.sub y).add (y.sub x))
    (R.symm (R.trans (R.add_assoc z y.neg (y.sub x))
      (R.add_congr (R.refl z) (R.trans (R.symm (R.add_assoc y.neg y x.neg))
        (R.trans (R.add_congr (R.trans (R.add_comm y.neg y) (R.add_neg y)) (R.refl x.neg))
          (R.zero_add x.neg))))))
    (ratio_nonneg_add _ _ ((ratio_le_iff_nonneg_sub y z).mp g) ((ratio_le_iff_nonneg_sub x y).mp h))

/-- Adding a common ratio preserves the order. -/
private theorem add_le_add_right {x y : FiniteRatio} (h : Le x y) (z : FiniteRatio) :
    Le (x.add z) (y.add z) :=
  let R := rationalRingLaws
  ratio_le_of_gap (x.add z) (y.add z) (y.sub x)
    (R.trans (R.add_congr (R.refl (y.add z)) (R.neg_add x z))
      (R.trans (R.add_add_add_comm y z x.neg z.neg)
        (R.trans (R.add_congr (R.refl (y.sub x)) (R.add_neg z)) (R.add_zero (y.sub x)))))
    ((ratio_le_iff_nonneg_sub x y).mp h)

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
private theorem gap_positive {x y : FiniteRatio} (h : Omega.Not (Le y x)) : Lt zero (y.sub x) :=
  let R := rationalRingLaws
  Omega.And.intro
    (le_sub_of_add_le (le_congr (R.add_zero x) (R.refl y)
      ((le_total x y).elim (fun g => g) (fun g => Omega.False.elim (h g)))))
    (fun e => h (le_congr (R.symm (add_sub_cancel x y)) (R.refl x)
      (le_congr (R.add_congr (R.refl x) (R.symm e)) (R.symm (R.add_zero x)) (le_refl _))))

/-- An interval that reaches from `x` to `y` is at least as wide as their difference. -/
private theorem gap_le_width {a b x y : FiniteRatio} (ha : Le a x) (hb : Le y b) :
    Le (y.sub x) (b.sub a) :=
  le_sub_of_add_le (le_trans (add_le_add_right ha (y.sub x))
    (le_congr (add_sub_cancel x y) (rationalRingLaws.refl b) hb))

/-- Laws of overlap for streams of finite ratios. A stream overlaps itself exactly when its
endpoints are ordered; overlap is symmetric; and it is transitive between streams that keep
their bounds through any middle stream whose widths have no positive lower bound at arbitrarily
deep levels. The middle stream need not be nested. -/
theorem rational_overlap_laws :
    Omega.And (∀ I : Stream FiniteRatio, Omega.Iff (Overlap Le I I) (Ordered Le I))
      (Omega.And (∀ I J : Stream FiniteRatio, Overlap Le I J → Overlap Le J I)
        (∀ I J K : Stream FiniteRatio, Keeps Le I → Keeps Le K →
          (∀ e, Lt zero e → ∀ k,
            Omega.Not (∀ m, Omega.Nat.le k m → Le e ((J.upper m).sub (J.lower m)))) →
          Overlap Le I J → Overlap Le J K → Overlap Le I K)) :=
  Omega.And.intro (fun _ => Omega.Iff.intro (fun h k => (h k).left)
      (fun h k => Omega.And.intro (h k) (h k)))
    (Omega.And.intro (fun _ _ h => h.symm)
      (fun _ _ _ hI hK narrow => overlap_trans (le := Le) le_trans le_total le_stable
        (fun x y trapped => le_stable y x (fun h => trapped.elim (fun k hk =>
          narrow (y.sub x) (gap_positive h) k (fun m hm =>
            gap_le_width (hk m hm).left (hk m hm).right)))) hI hK))

/-- The multiple `n` of the unit fraction with denominator `D + 1`. -/
private def tick (D n : Nat) : FiniteRatio := FiniteRatio.mk (Int.ofNat n) D

private theorem tick_add (D m n : Nat) :
    Equivalent ((tick D m).add (tick D n)) (tick D (m.add n)) :=
  IntRatio.value_add_same (Int.ofNat m) (Int.ofNat n) D.succ

private theorem tick_le {D m n : Nat} (h : Le (tick D m) (tick D n)) : Omega.Nat.le m n :=
  Int.ofNat_le.mp ((Int.le_mul_ofNat_succ (Int.ofNat m) (Int.ofNat n) D).mp h)

/-- Below every positive ratio lie two equal positive unit fractions. -/
private theorem two_ticks_below {e : FiniteRatio} (he : Lt zero e) :
    Omega.Exists (fun D => Le (tick D Nat.zero.succ.succ) e) :=
  let D := IntRatio.mulDenPred Nat.zero.succ e.denPred
  have positive : Int.one.le e.num :=
    (Int.rec (motive := fun a => Int.NonNeg a → Omega.Not (Omega.Eq a Int.zero) → Int.one.le a)
      (fun n => Nat.rec (motive := fun n => Int.NonNeg (Int.ofNat n) →
          Omega.Not (Omega.Eq (Int.ofNat n) Int.zero) → Int.one.le (Int.ofNat n))
        (fun _ h => Omega.False.elim (h Omega.rfl))
        (fun n _ _ _ => Int.ofNat_le.mpr (Omega.Nat.succ_le_succ (Omega.Nat.zero_le n))) n)
      (fun n h => Omega.False.elim (Int.not_nonneg_negSucc n h)) e.num) (ratio_positive_nonneg e he)
      (ratio_positive_num_ne_zero e he)
  Omega.Exists.intro D (int_le_of_eqs
    ((IntRatio.denominator_mul Nat.zero.succ e.denPred).symm.trans
      (Int.one_mul (IntRatio.denominator D)).symm) Omega.rfl (le_scale positive D))

/-- The multiples of a unit fraction exceed every ratio. -/
private theorem tick_unbounded (D : Nat) (q : FiniteRatio) :
    Omega.Exists (fun n => Omega.Not (Le (tick D n) q)) :=
  let c := q.num.natAbs.mul D.succ
  Omega.Exists.intro c.succ (fun h =>
    have upper : (q.num.mul (IntRatio.denominator D)).le (Int.ofNat c) :=
      le_scale Int.le_natAbs D
    have lower : Omega.Nat.le c.succ (c.succ.mul q.denPred.succ) :=
      Omega.Eq.subst (motive := fun t => Omega.Nat.le t (c.succ.mul q.denPred.succ))
        (Omega.Nat.mul_one c.succ)
        (Omega.Nat.mul_le_mul_left c.succ (Omega.Nat.succ_le_succ (Omega.Nat.zero_le q.denPred)))
    Omega.Nat.lt_irrefl c
      (Omega.Nat.le_trans lower (Int.ofNat_le.mp (Int.le_trans h upper))))

/-- A stream that keeps its bounds and whose widths have a positive lower bound traps a gap.
Otherwise its lower endpoints would climb past every multiple of a unit fraction, whereas they
stay below a bound just above the first upper endpoint. -/
private theorem wide_traps {J : Stream FiniteRatio} (hJ : Keeps Le J)
    (trapless : ∀ x y, Traps Le J x y → Le y x) (e : FiniteRatio) (he : Lt zero e)
    (wide : ∀ m, Le e ((J.upper m).sub (J.lower m))) : Omega.False :=
  let R := rationalRingLaws
  let one := Nat.zero.succ
  (two_ticks_below he).elim (fun D hD =>
    let t := tick D one
    let base := (J.lower Nat.zero).sub t
    let bound := (J.upper Nat.zero).add t
    let mark := fun n => base.add (tick D n)
    have above : ∀ {x : FiniteRatio} {n : Nat}, Le (x.add (tick D n)) (x.add (tick D Nat.zero)) →
        Omega.Nat.le n Nat.zero := fun h => tick_le (le_of_add_le_add_left h)
    have origin : Equivalent (tick D Nat.zero) zero :=
      (Int.zero_mul (IntRatio.denominator Nat.zero)).trans
        (Int.zero_mul (IntRatio.denominator D)).symm
    have shift : ∀ x : FiniteRatio, Equivalent (x.add (tick D Nat.zero)) x := fun x =>
      R.trans (R.add_congr (R.refl x) origin) (R.add_zero x)
    have ordered : ∀ m, Le (J.lower m) (J.upper m) := fun m =>
      le_trans (le_congr (R.symm (R.add_zero (J.lower m))) (R.refl _)
        (add_le_add_left he.left (J.lower m))) (add_le_of_le_sub (wide m))
    have bounded : ∀ m, Le (J.lower m) bound := fun m =>
      le_stable (J.lower m) bound (fun h =>
        ((hJ m bound).left h).elim (fun N hN =>
          ((hJ Nat.zero bound).right (fun g => Omega.Nat.not_succ_le_zero Nat.zero
            (above (le_congr (R.refl bound) (shift (J.upper Nat.zero)) g)))).elim (fun M hM =>
              hN (N.add M) (Omega.Nat.le_add_right N M) (le_trans (ordered (N.add M))
                (le_of_not_le (hM (N.add M) (Omega.Nat.le_add_left M N)))))))
    have climb : ∀ n, Omega.Not (∀ m, Le (J.lower m) (mark n)) := fun n =>
      Nat.rec (motive := fun n => Omega.Not (∀ m, Le (J.lower m) (mark n)))
        (fun h => Omega.Nat.not_succ_le_zero Nat.zero (above (x := base)
          (le_congr (R.trans (R.add_comm base t) (add_sub_cancel t (J.lower Nat.zero)))
            (R.refl (mark Nat.zero)) (h Nat.zero))))
        (fun n ih h => ih (fun m => le_stable (J.lower m) (mark n) (fun hm =>
          ((hJ m (mark n)).left hm).elim (fun N hN =>
            have gap := trapless (mark n.succ) (mark (n.add one.succ))
              (Omega.Exists.intro N (fun p hp =>
                Omega.And.intro (h p) (le_trans
                  (le_congr (R.trans (R.add_congr (R.refl base) (R.symm (tick_add D n one.succ)))
                      (R.symm (R.add_assoc base (tick D n) (tick D one.succ)))) (R.refl _)
                    (le_trans (add_le_add_right (le_of_not_le (hN p hp)) (tick D one.succ))
                      (add_le_add_left hD (J.lower p))))
                  (add_le_of_le_sub (wide p)))))
            Omega.Nat.lt_irrefl n.succ (Omega.Eq.subst (motive := fun t => Omega.Nat.le t n.succ)
              ((Omega.Nat.add_succ n one).trans
                (Omega.congrArg Nat.succ (Omega.Nat.add_succ n Nat.zero)))
              (tick_le (le_of_add_le_add_left gap))))))) n
    (tick_unbounded D (bound.sub base)).elim (fun n hn => climb n (fun m =>
      le_trans (bounded m) (le_congr (R.symm (add_sub_cancel base bound)) (R.refl (mark n))
        (add_le_add_left (le_of_not_le hn) base)))))

/-- For a stream of finite ratios that keeps its bounds, the widths have no positive lower
bound exactly when overlap is transitive through the stream. Neither nesting nor the order of
the endpoints is assumed. -/
theorem rational_shrinking_iff_transitive {J : Stream FiniteRatio} (hJ : Keeps Le J) :
    Omega.Iff (∀ e, Lt zero e → Omega.Not (∀ m, Le e ((J.upper m).sub (J.lower m))))
      (∀ I K, Omega.And (Nested Le I) (Ordered Le I) → Omega.And (Nested Le K) (Ordered Le K) →
        Overlap Le I J → Overlap Le J K → Overlap Le I K) :=
  have criterion := (transitive_middle_iff (le := Le) le_trans le_total).left J
  Omega.Iff.intro
    (fun shrinking => criterion.mp (fun x y trapped => le_stable y x (fun h =>
      trapped.elim (fun k hk => shrinking (y.sub x) (gap_positive h) (fun m => gap_le_width
        (le_stable (J.lower m) x (fun g => ((hJ m x).left g).elim (fun N hN =>
          hN (N.add k) (Omega.Nat.le_add_right N k)
            (hk (N.add k) (Omega.Nat.le_add_left k N)).left)))
        (le_stable y (J.upper m) (fun g => ((hJ m y).right g).elim (fun N hN =>
          hN (N.add k) (Omega.Nat.le_add_right N k)
            (hk (N.add k) (Omega.Nat.le_add_left k N)).right))))))))
    (fun h => wide_traps hJ (criterion.mpr h))

end D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
