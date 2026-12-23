/- GID: D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals
   generality: G
   mirror-B: D5/B/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Powers of a + b√D nest strictly around √D iff a > 0 and a² < D b²; sharp width bounds. -/

module
prelude
public import OmegaMath.Arithmetic.ContinuedFraction.Convergents
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Data.Ratio
import all OmegaInit.Data.Nat.Basic
import all OmegaInit.Prelude

/-!
# Nested rational intervals from powers of `a + b√D`

For natural `D, a, b` write `(a + b√D)^(k+1) = p_k + q_k √D` and `x_k = p_k / q_k`.
Any single stage of the interval stream decides whether the whole stream is strictly
nested around `√D`. Two geometric bounds control the product `q_k q_{k+1}`, hence the
widths. Everything is stated with natural numbers and cross multiplication.
-/

noncomputable section

namespace D5.S3.Arith.DiophantineApproximation.QuadraticPowerIntervals

open Omega Omega.Arithmetic Omega.Arithmetic.ContinuedFraction

/-- The numerator `p` and denominator `q` of `(a + b√D)^(k+1) = p + q√D`,
computed by repeated multiplication by `a + b√D`. -/
@[expose] public def approximant (D a b k : Nat) : Convergent :=
  Nat.rec (motive := fun _ => Convergent) ⟨a, b⟩
    (fun _ x => ⟨(a.mul x.numerator).add ((D.mul b).mul x.denominator),
      (b.mul x.numerator).add (a.mul x.denominator)⟩) k

/-- The strict order of two fractions, compared by cross multiplication. -/
@[expose] public def Below (x y : Convergent) : Prop :=
  Nat.lt (x.numerator.mul y.denominator) (y.numerator.mul x.denominator)

/-- Stage `n` of the interval stream: the denominators of `x_{2n}` and `x_{2n+1}` are
positive, `x_{2n} < x_{2n+2} < x_{2n+3} < x_{2n+1}`, and `x_{2n}² < D < x_{2n+1}²`. -/
@[expose] public def Stage (D a b n : Nat) : Prop :=
  let x := approximant D a b
  let e := Nat.zero.succ.succ.mul n
  And (And (Nat.lt Nat.zero (x e).denominator) (Nat.lt Nat.zero (x e.succ).denominator))
    (And (And (Below (x e) (x e.succ.succ))
        (And (Below (x e.succ.succ) (x e.succ.succ.succ))
          (Below (x e.succ.succ.succ) (x e.succ))))
      (And (Nat.lt ((x e).numerator.mul (x e).numerator)
          (D.mul ((x e).denominator.mul (x e).denominator)))
        (Nat.lt (D.mul ((x e.succ).denominator.mul (x e.succ).denominator))
          ((x e.succ).numerator.mul (x e.succ).numerator))))

section Linear

private theorem mul_linear (x s y c z : Nat) :
    Eq (x.mul ((s.mul y).add (c.mul z))) ((s.mul (x.mul y)).add (c.mul (x.mul z))) :=
  (Nat.mul_add x (s.mul y) (c.mul z)).trans
    (Eq.map₂ Nat.add (Nat.mul_left_comm x s y) (Nat.mul_left_comm x c z))

private theorem linear_mul (x s y c z : Nat) :
    Eq (((s.mul y).add (c.mul z)).mul x) ((s.mul (y.mul x)).add (c.mul (z.mul x))) :=
  (Nat.add_mul (s.mul y) (c.mul z) x).trans
    (Eq.map₂ Nat.add (Nat.mul_assoc s y x) (Nat.mul_assoc c z x))

private theorem lt_of_add_eq {x w y : Nat} (h : Eq (x.add w) y) (hw : Nat.lt Nat.zero w) :
    Nat.lt x y :=
  Eq.subst (motive := fun z => Nat.lt x z) h (Nat.add_le_add_left hw x)

/-- One step of `X'' = s X' + c X` multiplies a gap of cross products by `c`
and reverses its direction. -/
private theorem gap_step (s c m m' m'' w P : Nat)
    (hl : Eq m ((s.mul P).add (c.mul m'))) (hr : Eq m'' ((s.mul P).add (c.mul w))) (g : Nat)
    (h : Eq (m'.add g) w) : Eq (m.add (c.mul g)) m'' :=
  (congrArg (fun x : Nat => x.add (c.mul g)) hl).trans
    ((Nat.add_assoc (s.mul P) (c.mul m') (c.mul g)).trans
      ((congrArg (s.mul P).add ((Nat.mul_add c m' g).symm.trans (congrArg c.mul h))).trans hr.symm))

/-- Shifting two strictly ordered multiples by the same amount keeps the order. -/
private theorem mediant_lt {s x y : Nat} (r : Nat) (hs : Nat.lt Nat.zero s) (hxy : Nat.lt x y) :
    Nat.lt ((s.mul x).add r) ((s.mul y).add r) :=
  Eq.subst (motive := fun z => Nat.le z ((s.mul y).add r)) (Nat.succ_add (s.mul x) r)
    (Nat.add_le_add_right (Nat.mul_lt_mul_of_pos_left hxy hs) r)

private theorem lt_congr {x x' y y' : Nat} (hx : Eq x x') (hy : Eq y y') (l : Nat.lt x' y') :
    Nat.lt x y :=
  Eq.subst (motive := fun z => Nat.lt z y) hx.symm
    (Eq.subst (motive := Nat.lt x') hy.symm l)

private theorem power_pos {c : Nat} (hc : Nat.lt Nat.zero c) (k : Nat) :
    Nat.lt Nat.zero (c.pow k) :=
  Nat.rec (motive := fun k => Nat.lt Nat.zero (c.pow k)) Nat.zero_lt_one
    (fun _ ih => Omega.Arithmetic.mul_pos ih hc) k

end Linear

section Recurrence

variable (D a b c : Nat)

private def p (k : Nat) : Nat := (approximant D a b k).numerator
private def q (k : Nat) : Nat := (approximant D a b k).denominator

variable (h : Eq ((a.mul a).add c) (D.mul (b.mul b)))
include h

/-- `D b q' = a p' + c p`. -/
private theorem denominator_relation (k : Nat) :
    Eq ((D.mul b).mul (q D a b k.succ))
      ((a.mul (p D a b k.succ)).add (c.mul (p D a b k))) :=
  let P := p D a b k
  let Q := q D a b k
  let d := D.mul b
  have first : Eq (d.mul (b.mul P)) ((a.mul (a.mul P)).add (c.mul P)) :=
    (Nat.mul_assoc d b P).symm.trans
      ((congrArg (fun x : Nat => x.mul P) ((Nat.mul_assoc D b b).trans h.symm)).trans
        ((Nat.add_mul (a.mul a) c P).trans
          (congrArg (fun x : Nat => x.add (c.mul P)) (Nat.mul_assoc a a P))))
  (Nat.mul_add d (b.mul P) (a.mul Q)).trans
    ((Eq.map₂ Nat.add first (Nat.mul_left_comm d a Q)).trans
      ((Nat.add_right_comm (a.mul (a.mul P)) (c.mul P) (a.mul (d.mul Q))).trans
        (congrArg (fun x : Nat => x.add (c.mul P)) (Nat.mul_add a (a.mul P) (d.mul Q)).symm)))

/-- `b p' = a q' + c q`. -/
private theorem numerator_relation (k : Nat) :
    Eq (b.mul (p D a b k.succ))
      ((a.mul (q D a b k.succ)).add (c.mul (q D a b k))) :=
  let P := p D a b k
  let Q := q D a b k
  let d := D.mul b
  have second : Eq (b.mul (d.mul Q)) ((a.mul (a.mul Q)).add (c.mul Q)) :=
    (Nat.mul_assoc b d Q).symm.trans
      ((congrArg (fun x : Nat => x.mul Q)
        ((Nat.mul_comm b d).trans ((Nat.mul_assoc D b b).trans h.symm))).trans
        ((Nat.add_mul (a.mul a) c Q).trans
          (congrArg (fun x : Nat => x.add (c.mul Q)) (Nat.mul_assoc a a Q))))
  (Nat.mul_add b (a.mul P) (d.mul Q)).trans
    ((Eq.map₂ Nat.add (Nat.mul_left_comm b a P) second).trans
      ((Nat.add_assoc (a.mul (b.mul P)) (a.mul (a.mul Q)) (c.mul Q)).symm.trans
        (congrArg (fun x : Nat => x.add (c.mul Q)) (Nat.mul_add a (b.mul P) (a.mul Q)).symm)))

/-- `p'' = 2a p' + c p`. -/
private theorem numerator_recurrence (k : Nat) :
    Eq (p D a b k.succ.succ)
      (((a.add a).mul (p D a b k.succ)).add (c.mul (p D a b k))) :=
  let x := a.mul (p D a b k.succ)
  (congrArg x.add (denominator_relation D a b c h k)).trans
    ((Nat.add_assoc x x (c.mul (p D a b k))).symm.trans
      (congrArg (fun y : Nat => y.add (c.mul (p D a b k)))
        (Nat.add_mul a a (p D a b k.succ)).symm))

/-- `q'' = 2a q' + c q`. -/
private theorem denominator_recurrence (k : Nat) :
    Eq (q D a b k.succ.succ)
      (((a.add a).mul (q D a b k.succ)).add (c.mul (q D a b k))) :=
  let x := a.mul (q D a b k.succ)
  (congrArg (fun y : Nat => y.add x) (numerator_relation D a b c h k)).trans
    ((Nat.add_right_comm x (c.mul (q D a b k)) x).trans
      (congrArg (fun y : Nat => y.add (c.mul (q D a b k)))
        (Nat.add_mul a a (q D a b k.succ)).symm))

/-- `p q'' = 2a (p q') + c (p q)`, for any multiplier `x` in place of `p`. -/
private theorem mul_denominator (x k : Nat) :
    Eq (x.mul (q D a b k.succ.succ))
      (((a.add a).mul (x.mul (q D a b k.succ))).add (c.mul (x.mul (q D a b k)))) :=
  (congrArg x.mul (denominator_recurrence D a b c h k)).trans
    (mul_linear x (a.add a) (q D a b k.succ) c (q D a b k))

private theorem numerator_mul (x k : Nat) :
    Eq ((p D a b k.succ.succ).mul x)
      (((a.add a).mul ((p D a b k.succ).mul x)).add (c.mul ((p D a b k).mul x))) :=
  (congrArg (fun y : Nat => y.mul x) (numerator_recurrence D a b c h k)).trans
    (linear_mul x (a.add a) (p D a b k.succ) c (p D a b k))

private def Rising (k : Nat) : Prop :=
  Eq (((p D a b k).mul (q D a b k.succ)).add (b.mul (c.pow k.succ)))
    ((p D a b k.succ).mul (q D a b k))

private def Falling (k : Nat) : Prop :=
  Eq (((p D a b k.succ).mul (q D a b k)).add (b.mul (c.pow k.succ)))
    ((p D a b k).mul (q D a b k.succ))

omit h in
private theorem gap_power (k : Nat) :
    Eq (c.mul (b.mul (c.pow k.succ))) (b.mul (c.pow k.succ.succ)) :=
  (Nat.mul_left_comm c b (c.pow k.succ)).trans
    (congrArg b.mul (Nat.mul_comm c (c.pow k.succ)))

private theorem rising_zero : Rising D a b c Nat.zero :=
  let d := D.mul b
  have power : Eq (b.mul (c.pow Nat.zero.succ)) (c.mul b) :=
    (congrArg b.mul (Nat.pow_one c)).trans (Nat.mul_comm b c)
  have left : Eq (a.mul ((b.mul a).add (a.mul b)))
      ((a.mul (a.mul b)).add (a.mul (a.mul b))) :=
    (Nat.mul_add a (b.mul a) (a.mul b)).trans
      (congrArg (fun x : Nat => (a.mul x).add (a.mul (a.mul b))) (Nat.mul_comm b a))
  have right : Eq (((a.mul a).add (d.mul b)).mul b)
      ((a.mul (a.mul b)).add ((a.mul (a.mul b)).add (c.mul b))) :=
    (Nat.add_mul (a.mul a) (d.mul b) b).trans
      (Eq.map₂ Nat.add (Nat.mul_assoc a a b)
        ((congrArg (fun x : Nat => x.mul b) ((Nat.mul_assoc D b b).trans h.symm)).trans
          ((Nat.add_mul (a.mul a) c b).trans
            (congrArg (fun x : Nat => x.add (c.mul b)) (Nat.mul_assoc a a b)))))
  (Eq.map₂ Nat.add left power).trans
    ((Nat.add_assoc (a.mul (a.mul b)) (a.mul (a.mul b)) (c.mul b)).trans right.symm)

private theorem falling_of_rising (k : Nat) (e : Rising D a b c k) : Falling D a b c k.succ :=
  (congrArg ((p D a b k.succ.succ).mul (q D a b k.succ)).add (gap_power b c k).symm).trans
    (gap_step (a.add a) c _ _ _ _ _ (numerator_mul D a b c h (q D a b k.succ) k)
      (mul_denominator D a b c h (p D a b k.succ) k) _ e)

private theorem rising_of_falling (k : Nat) (e : Falling D a b c k) : Rising D a b c k.succ :=
  (congrArg ((p D a b k.succ).mul (q D a b k.succ.succ)).add (gap_power b c k).symm).trans
    (gap_step (a.add a) c _ _ _ _ _ (mul_denominator D a b c h (p D a b k.succ) k)
      (numerator_mul D a b c h (q D a b k.succ) k) _ e)

private theorem rising_even (n : Nat) : Rising D a b c (Nat.zero.succ.succ.mul n) :=
  Nat.rec (motive := fun n => Rising D a b c (Nat.zero.succ.succ.mul n))
    (rising_zero D a b c h)
    (fun _ ih => rising_of_falling D a b c h _ (falling_of_rising D a b c h _ ih)) n

/-- `p'² = (a p p' + a D q q') + c D q²` and `D q'² = (a p p' + a D q q') + c p²`. -/
private theorem squares_step (k : Nat) :
    let mixed := (a.mul ((p D a b k).mul (p D a b k.succ))).add
      (a.mul ((D.mul (q D a b k)).mul (q D a b k.succ)))
    And (Eq ((p D a b k.succ).mul (p D a b k.succ))
        (mixed.add (c.mul (D.mul ((q D a b k).mul (q D a b k))))))
      (Eq (D.mul ((q D a b k.succ).mul (q D a b k.succ)))
        (mixed.add (c.mul ((p D a b k).mul (p D a b k))))) :=
  let P := p D a b k
  let Q := q D a b k
  let P' := p D a b k.succ
  let Q' := q D a b k.succ
  let d := D.mul b
  let S := a.mul (P.mul P')
  let T := a.mul ((D.mul Q).mul Q')
  have square : Eq (P'.mul P') ((S.add T).add (c.mul (D.mul (Q.mul Q)))) :=
    have tail : Eq ((d.mul Q).mul P') (T.add (c.mul (D.mul (Q.mul Q)))) :=
      (congrArg (fun x : Nat => x.mul P') (Nat.mul_right_comm D b Q)).trans
        ((Nat.mul_assoc (D.mul Q) b P').trans
          ((congrArg (D.mul Q).mul (numerator_relation D a b c h k)).trans
            ((mul_linear (D.mul Q) a Q' c Q).trans
              (congrArg (fun x : Nat => T.add (c.mul x)) (Nat.mul_assoc D Q Q)))))
    (Nat.add_mul (a.mul P) (d.mul Q) P').trans
      ((Eq.map₂ Nat.add (Nat.mul_assoc a P P') tail).trans
        (Nat.add_assoc S T (c.mul (D.mul (Q.mul Q)))).symm)
  have scaled : Eq (D.mul (Q'.mul Q')) ((S.add T).add (c.mul (P.mul P))) :=
    have head : Eq (D.mul ((b.mul P).mul Q')) (S.add (c.mul (P.mul P))) :=
      (Nat.mul_assoc D (b.mul P) Q').symm.trans
        ((congrArg (fun x : Nat => x.mul Q')
          ((Nat.mul_assoc D b P).symm.trans (Nat.mul_comm d P))).trans
          ((Nat.mul_assoc P d Q').trans
            ((congrArg P.mul (denominator_relation D a b c h k)).trans
              (mul_linear P a P' c P))))
    have tail : Eq (D.mul ((a.mul Q).mul Q')) T :=
      (Nat.mul_assoc D (a.mul Q) Q').symm.trans
        ((congrArg (fun x : Nat => x.mul Q') (Nat.mul_left_comm D a Q)).trans
          (Nat.mul_assoc a (D.mul Q) Q'))
    (congrArg D.mul (Nat.add_mul (b.mul P) (a.mul Q) Q')).trans
      ((Nat.mul_add D ((b.mul P).mul Q') ((a.mul Q).mul Q')).trans
        ((Eq.map₂ Nat.add head tail).trans (Nat.add_right_comm S (c.mul (P.mul P)) T)))
  And.intro square scaled

private def NormBelow (k : Nat) : Prop :=
  Eq (((p D a b k).mul (p D a b k)).add (c.pow k.succ))
    (D.mul ((q D a b k).mul (q D a b k)))

private def NormAbove (k : Nat) : Prop :=
  Eq ((D.mul ((q D a b k).mul (q D a b k))).add (c.pow k.succ))
    ((p D a b k).mul (p D a b k))

omit h in
private theorem norm_shift (c s u v w g : Nat) (r : Eq (u.add g) v)
    (x : Eq w (s.add (c.mul v))) :
    Eq ((s.add (c.mul u)).add (g.mul c)) w :=
  (Nat.add_assoc s (c.mul u) (g.mul c)).trans
    ((congrArg s.add ((congrArg (c.mul u).add (Nat.mul_comm g c)).trans
      ((Nat.mul_add c u g).symm.trans (congrArg c.mul r)))).trans x.symm)

private theorem above_of_below (k : Nat) (e : NormBelow D a b c k) : NormAbove D a b c k.succ :=
  (congrArg (fun x : Nat => x.add (c.pow k.succ.succ)) (squares_step D a b c h k).right).trans
    (norm_shift c _ _ _ _ _ e (squares_step D a b c h k).left)

private theorem below_of_above (k : Nat) (e : NormAbove D a b c k) : NormBelow D a b c k.succ :=
  (congrArg (fun x : Nat => x.add (c.pow k.succ.succ)) (squares_step D a b c h k).left).trans
    (norm_shift c _ _ _ _ _ e (squares_step D a b c h k).right)

private theorem below_even (n : Nat) : NormBelow D a b c (Nat.zero.succ.succ.mul n) :=
  Nat.rec (motive := fun n => NormBelow D a b c (Nat.zero.succ.succ.mul n))
    ((congrArg (a.mul a).add (Nat.pow_one c)).trans h)
    (fun _ ih => below_of_above D a b c h _ (above_of_below D a b c h _ ih)) n

omit h in
private theorem width_pos {b c : Nat} (hb : Nat.lt Nat.zero b) (hc : Nat.lt Nat.zero c) (k : Nat) :
    Nat.lt Nat.zero (b.mul (c.pow k)) := Omega.Arithmetic.mul_pos hb (power_pos hc k)

/-- The second coefficient is positive as soon as the residue `c` is. -/
private theorem second_pos (hc : Nat.lt Nat.zero c) : Nat.lt Nat.zero b :=
  Nat.pos_of_ne_zero (fun e =>
    have zero : Eq (D.mul (b.mul b)) Nat.zero :=
      congrArg (fun x : Nat => D.mul (x.mul x)) e
    Nat.lt_irrefl Nat.zero (Eq.subst (motive := Nat.lt Nat.zero) (h.trans zero)
      (Nat.le_trans hc (Nat.le_add_left c (a.mul a)))))

omit h in
private theorem denominator_pos (ha : Nat.lt Nat.zero a) (hb : Nat.lt Nat.zero b) (k : Nat) :
    Nat.lt Nat.zero (q D a b k) :=
  Nat.rec (motive := fun k => Nat.lt Nat.zero (q D a b k)) hb
    (fun k ih => Nat.le_trans (Omega.Arithmetic.mul_pos ha ih)
      (Nat.le_add_left (a.mul (q D a b k)) (b.mul (p D a b k)))) k

private theorem rising_two_steps (ha : Nat.lt Nat.zero a) (k : Nat)
    (hw : Nat.lt Nat.zero (b.mul (c.pow k.succ))) (e : Rising D a b c k) :
    Below (approximant D a b k) (approximant D a b k.succ.succ) :=
  lt_congr (mul_denominator D a b c h (p D a b k) k) (numerator_mul D a b c h (q D a b k) k)
    (mediant_lt (c.mul ((p D a b k).mul (q D a b k)))
      (Nat.le_trans ha (Nat.le_add_right a a)) (lt_of_add_eq e hw))

private theorem falling_two_steps (ha : Nat.lt Nat.zero a) (k : Nat)
    (hw : Nat.lt Nat.zero (b.mul (c.pow k.succ))) (e : Falling D a b c k) :
    Below (approximant D a b k.succ.succ) (approximant D a b k) :=
  lt_congr (numerator_mul D a b c h (q D a b k) k) (mul_denominator D a b c h (p D a b k) k)
    (mediant_lt (c.mul ((p D a b k).mul (q D a b k)))
      (Nat.le_trans ha (Nat.le_add_right a a)) (lt_of_add_eq e hw))

/-- Assume `a² + c = D b²`. The norm `p_k² - D q_k²` alternates in sign and has absolute
value `c^(k+1)`; the two parts are the cases `k = 2n` and `k = 2n + 1`. -/
public theorem norm_alternates (n : Nat) :
    let x := approximant D a b
    let e := Nat.zero.succ.succ.mul n
    And (Eq (((x e).numerator.mul (x e).numerator).add (c.pow e.succ))
        (D.mul ((x e).denominator.mul (x e).denominator)))
      (Eq ((D.mul ((x e.succ).denominator.mul (x e.succ).denominator)).add (c.pow e.succ.succ))
        ((x e.succ).numerator.mul (x e.succ).numerator)) :=
  And.intro (below_even D a b c h n) (above_of_below D a b c h _ (below_even D a b c h n))

/-- Assume `a² + c = D b²`. The cross products of `x_k` and `x_{k+1}` differ by exactly
`b c^(k+1)`, in alternating order; the two parts are the cases `k = 2n` and `k = 2n + 1`. -/
public theorem cross_determinant_alternates (n : Nat) :
    let x := approximant D a b
    let e := Nat.zero.succ.succ.mul n
    And (Eq (((x e).numerator.mul (x e.succ).denominator).add (b.mul (c.pow e.succ)))
        ((x e.succ).numerator.mul (x e).denominator))
      (Eq (((x e.succ.succ).numerator.mul (x e.succ).denominator).add
          (b.mul (c.pow e.succ.succ)))
        ((x e.succ).numerator.mul (x e.succ.succ).denominator)) :=
  And.intro (rising_even D a b c h n) (falling_of_rising D a b c h _ (rising_even D a b c h n))

private theorem stage_of_pos (ha : Nat.lt Nat.zero a) (hc : Nat.lt Nat.zero c) (n : Nat) :
    Stage D a b n :=
  have hb := second_pos D a b c h hc
  let e := Nat.zero.succ.succ.mul n
  have cross := cross_determinant_alternates D a b c h n
  have norm := norm_alternates D a b c h n
  And.intro
    (And.intro (denominator_pos D a b ha hb e) (denominator_pos D a b ha hb e.succ))
    (And.intro
      (And.intro (rising_two_steps D a b c h ha e (width_pos hb hc _) cross.left)
        (And.intro
          (lt_of_add_eq (cross_determinant_alternates D a b c h n.succ).left (width_pos hb hc _))
          (falling_two_steps D a b c h ha e.succ (width_pos hb hc _) cross.right)))
      (And.intro (lt_of_add_eq norm.left (power_pos hc _))
        (lt_of_add_eq norm.right (power_pos hc _))))

omit h in
/-- The cross products of `x_k` and `x_{k+2}` share a term; the rest compares `p²` with `D q²`. -/
private theorem two_step_cross (k : Nat) :
    let P := p D a b k
    let Q := q D a b k
    let m := (b.mul ((D.mul b).mul (P.mul Q))).add (a.mul (a.mul (P.mul Q)))
    let u := a.mul (b.mul (P.mul P))
    let v := a.mul (b.mul (D.mul (Q.mul Q)))
    And (Eq (P.mul (q D a b k.succ.succ)) (m.add (u.add u)))
      (Eq ((p D a b k.succ.succ).mul Q) (m.add (v.add v))) :=
  let P := p D a b k
  let Q := q D a b k
  let d := D.mul b
  let B := b.mul (d.mul (P.mul Q))
  let C := a.mul (a.mul (P.mul Q))
  let u := a.mul (b.mul (P.mul P))
  let v := a.mul (b.mul (D.mul (Q.mul Q)))
  have left : Eq (P.mul (q D a b k.succ.succ)) ((u.add B).add (u.add C)) :=
    (mul_linear P b (p D a b k.succ) a (q D a b k.succ)).trans
      (Eq.map₂ Nat.add
        ((congrArg b.mul (mul_linear P a P d Q)).trans
          ((Nat.mul_add b (a.mul (P.mul P)) (d.mul (P.mul Q))).trans
            (congrArg (fun x : Nat => x.add B) (Nat.mul_left_comm b a (P.mul P)))))
        ((congrArg a.mul (mul_linear P b P a Q)).trans
          (Nat.mul_add a (b.mul (P.mul P)) (a.mul (P.mul Q)))))
  have inner : Eq (d.mul (Q.mul Q)) (b.mul (D.mul (Q.mul Q))) :=
    (congrArg (fun x : Nat => x.mul (Q.mul Q)) (Nat.mul_comm D b)).trans
      (Nat.mul_assoc b D (Q.mul Q))
  have right : Eq ((p D a b k.succ.succ).mul Q) ((v.add B).add (v.add C)) :=
    (linear_mul Q a (p D a b k.succ) d (q D a b k.succ)).trans
      ((Eq.map₂ Nat.add
        ((congrArg a.mul (linear_mul Q a P d Q)).trans
          ((Nat.mul_add a (a.mul (P.mul Q)) (d.mul (Q.mul Q))).trans
            ((congrArg C.add (congrArg a.mul inner)).trans (Nat.add_comm C v))))
        ((congrArg d.mul (linear_mul Q b P a Q)).trans
          ((Nat.mul_add d (b.mul (P.mul Q)) (a.mul (Q.mul Q))).trans
            ((Eq.map₂ Nat.add (Nat.mul_left_comm d b (P.mul Q))
              ((Nat.mul_left_comm d a (Q.mul Q)).trans (congrArg a.mul inner))).trans
              (Nat.add_comm B v))))).trans (Nat.add_comm (v.add C) (v.add B)))
  have sort (x : Nat) : Eq ((x.add B).add (x.add C)) ((B.add C).add (x.add x)) :=
    (Nat.add_add_add_comm x B x C).trans (Nat.add_comm (x.add x) (B.add C))
  And.intro (left.trans (sort u)) (right.trans (sort v))

omit h in
/-- If `D b² ≤ a²`, then no approximant lies below `√D`. -/
private theorem square_le (le : Nat.le (D.mul (b.mul b)) (a.mul a)) (k : Nat) :
    Nat.le (D.mul ((q D a b k).mul (q D a b k))) ((p D a b k).mul (p D a b k)) :=
  Nat.rec (motive := fun k => Nat.le (D.mul ((q D a b k).mul (q D a b k)))
      ((p D a b k).mul (p D a b k))) le
    (fun k ih =>
      let P := p D a b k
      let Q := q D a b k
      let d := D.mul b
      let s := P.mul P
      let t := D.mul (Q.mul Q)
      let x := (a.mul P).mul (d.mul Q)
      have comm4 (w x y z : Nat) : Eq ((w.mul x).mul (y.mul z)) ((w.mul y).mul (x.mul z)) :=
        (Nat.mul_assoc w x (y.mul z)).trans
          ((congrArg w.mul (Nat.mul_left_comm x y z)).trans (Nat.mul_assoc w y (x.mul z)).symm)
      have cross : Eq (D.mul ((b.mul P).mul (a.mul Q))) x :=
        (Nat.mul_assoc D (b.mul P) (a.mul Q)).symm.trans
          ((congrArg (fun y : Nat => y.mul (a.mul Q)) (Nat.mul_assoc D b P).symm).trans
            ((comm4 d P a Q).trans ((congrArg (fun y : Nat => y.mul (P.mul Q))
              (Nat.mul_comm d a)).trans (comm4 a d P Q))))
      have dq : Eq ((d.mul Q).mul (d.mul Q)) ((D.mul (b.mul b)).mul t) :=
        (comm4 d Q d Q).trans
          ((congrArg (fun y : Nat => y.mul (Q.mul Q))
            ((Nat.mul_left_comm d D b).trans (congrArg D.mul (Nat.mul_assoc D b b)))).trans
            ((congrArg (fun y : Nat => y.mul (Q.mul Q)) (Nat.mul_comm D (D.mul (b.mul b)))).trans
              (Nat.mul_assoc (D.mul (b.mul b)) D (Q.mul Q))))
      have square (y z : Nat) : Eq ((y.add z).mul (y.add z))
          (((y.mul y).add (z.mul z)).add ((y.mul z).add (y.mul z))) :=
        (Nat.add_mul y z (y.add z)).trans
          ((Eq.map₂ Nat.add (Nat.mul_add y y z)
            ((Nat.mul_add z y z).trans ((Nat.add_comm (z.mul y) (z.mul z)).trans
              (congrArg (z.mul z).add (Nat.mul_comm z y))))).trans
            (Nat.add_add_add_comm (y.mul y) (y.mul z) (z.mul z) (y.mul z)))
      have top : Eq ((p D a b k.succ).mul (p D a b k.succ))
          ((((a.mul a).mul s).add ((D.mul (b.mul b)).mul t)).add (x.add x)) :=
        (square (a.mul P) (d.mul Q)).trans
          (congrArg (fun y : Nat => y.add (x.add x)) (Eq.map₂ Nat.add (comm4 a P a P) dq))
      have bottom : Eq (D.mul ((q D a b k.succ).mul (q D a b k.succ)))
          ((((D.mul (b.mul b)).mul s).add ((a.mul a).mul t)).add (x.add x)) :=
        (congrArg D.mul (square (b.mul P) (a.mul Q))).trans
          ((Nat.mul_add D _ _).trans (Eq.map₂ Nat.add
            ((Nat.mul_add D _ _).trans (Eq.map₂ Nat.add
              ((congrArg D.mul (comm4 b P b P)).trans (Nat.mul_assoc D (b.mul b) s).symm)
              ((congrArg D.mul (comm4 a Q a Q)).trans (Nat.mul_left_comm D (a.mul a) (Q.mul Q)))))
            ((Nat.mul_add D _ _).trans (Eq.map₂ Nat.add cross cross))))
      have swap : Nat.le (((D.mul (b.mul b)).mul s).add ((a.mul a).mul t))
          (((a.mul a).mul s).add ((D.mul (b.mul b)).mul t)) :=
        (Nat.le.dest le).elim (fun r hr =>
          let e := D.mul (b.mul b)
          have hl : Eq ((e.mul s).add ((a.mul a).mul t))
              (((e.mul s).add (e.mul t)).add (r.mul t)) :=
            (congrArg (fun y : Nat => (e.mul s).add (y.mul t)) hr.symm).trans
              ((congrArg (e.mul s).add (Nat.add_mul e r t)).trans
                (Nat.add_assoc (e.mul s) (e.mul t) (r.mul t)).symm)
          have hr' : Eq (((a.mul a).mul s).add (e.mul t))
              (((e.mul s).add (e.mul t)).add (r.mul s)) :=
            (congrArg (fun y : Nat => (y.mul s).add (e.mul t)) hr.symm).trans
              ((congrArg (fun y : Nat => y.add (e.mul t)) (Nat.add_mul e r s)).trans
                (Nat.add_right_comm (e.mul s) (r.mul s) (e.mul t)))
          Eq.subst (motive := fun y => Nat.le y (((a.mul a).mul s).add (e.mul t))) hl.symm
            (Eq.subst (motive := Nat.le _) hr'.symm
              (Nat.add_le_add_left (Nat.mul_le_mul_left r ih) _)))
      Eq.subst (motive := fun y => Nat.le y ((p D a b k.succ).mul (p D a b k.succ))) bottom.symm
        (Eq.subst (motive := Nat.le _) top.symm (Nat.add_le_add_right swap (x.add x)))) k

omit h in
/-- At every index `k`, `x_k < x_{k+2}` already forces `a > 0` and `a² < D b²`. -/
private theorem pos_of_move (k : Nat)
    (l : Below (approximant D a b k) (approximant D a b k.succ.succ)) :
    And (Nat.lt Nat.zero a) (Nat.lt (a.mul a) (D.mul (b.mul b))) :=
  have e := two_step_cross D a b k
  let u := a.mul (b.mul ((p D a b k).mul (p D a b k)))
  let v := a.mul (b.mul (D.mul ((q D a b k).mul (q D a b k))))
  have moved : Nat.lt (u.add u) (v.add v) :=
    Nat.le_of_add_le_add_left (lt_congr e.left.symm e.right.symm l)
  And.intro
    (Nat.pos_of_ne_zero (fun z =>
      Nat.not_succ_le_zero _ (Eq.subst (motive := Nat.lt _)
        (congrArg (fun y : Nat => y.add y)
          ((congrArg (fun y : Nat => y.mul _) z).trans (Nat.zero_mul _))) moved)))
    (Nat.not_le.mp (fun le =>
      have m := Nat.mul_le_mul_left a (Nat.mul_le_mul_left b (square_le D a b le k))
      Nat.not_le_of_lt moved (Nat.le_trans (Nat.add_le_add_left m _) (Nat.add_le_add_right m _))))

omit h in
/-- For every `n`, the single inequality `x_{2n} < x_{2n+2}` and the whole stage `n` are
each equivalent to `a > 0` and `a² < D b²`. Hence one stage decides all of them: the
intervals are strictly nested, with endpoint squares strictly enclosing `D`, at every
stage or at none. -/
public theorem strict_nesting_iff (n : Nat) :
    let e := Nat.zero.succ.succ.mul n
    And
      (Iff (Below (approximant D a b e) (approximant D a b e.succ.succ))
        (And (Nat.lt Nat.zero a) (Nat.lt (a.mul a) (D.mul (b.mul b)))))
      (Iff (Stage D a b n)
        (And (Nat.lt Nat.zero a) (Nat.lt (a.mul a) (D.mul (b.mul b))))) :=
  have sufficient (pos : And (Nat.lt Nat.zero a) (Nat.lt (a.mul a) (D.mul (b.mul b)))) :
      Stage D a b n :=
    (Nat.le.dest pos.right).elim (fun r hr =>
      stage_of_pos D a b r.succ ((Nat.succ_add (a.mul a) r).symm.trans hr) pos.left
        (Nat.succ_le_succ (Nat.zero_le r)) n)
  And.intro
    (Iff.intro (pos_of_move D a b _) (fun pos => (sufficient pos).right.left.left))
    (Iff.intro (fun s => pos_of_move D a b _ s.right.left.left) sufficient)

/-- The factor `4a² + c` gained by the denominator over two steps. -/
private def rate : Nat := ((a.add a).mul (a.add a)).add c

omit h in
private theorem first_denominator : Eq (q D a b Nat.zero.succ) ((a.add a).mul b) :=
  (congrArg (fun x : Nat => x.add (a.mul b)) (Nat.mul_comm b a)).trans (Nat.add_mul a a b).symm

omit h in
private theorem rate_mul (x : Nat) :
    Eq ((rate a c).mul x) (((a.add a).mul ((a.add a).mul x)).add (c.mul x)) :=
  (Nat.add_mul ((a.add a).mul (a.add a)) c x).trans
    (congrArg (fun y : Nat => y.add (c.mul x)) (Nat.mul_assoc (a.add a) (a.add a) x))

private theorem denominator_growth (k : Nat) :
    Nat.le ((a.add a).mul (q D a b k)) (q D a b k.succ) :=
  Nat.rec (motive := fun k => Nat.le ((a.add a).mul (q D a b k)) (q D a b k.succ))
    (Eq.subst (motive := Nat.le ((a.add a).mul b)) (first_denominator D a b).symm (Nat.le_refl _))
    (fun k _ => Eq.subst (motive := Nat.le ((a.add a).mul (q D a b k.succ)))
      (denominator_recurrence D a b c h k).symm (Nat.le_add_right _ _)) k

private theorem two_step_growth (k : Nat) :
    Nat.le ((rate a c).mul (q D a b k)) (q D a b k.succ.succ) :=
  Eq.subst (motive := fun x => Nat.le x (q D a b k.succ.succ)) (rate_mul a c (q D a b k)).symm
    (Eq.subst (motive := Nat.le _) (denominator_recurrence D a b c h k).symm
      (Nat.add_le_add_right (Nat.mul_le_mul_left (a.add a) (denominator_growth D a b c h k)) _))

private def product (k : Nat) : Nat := (q D a b k).mul (q D a b k.succ)

omit h in
private theorem product_factor (k r : Nat) :
    Eq ((product D a b k).mul r) ((q D a b k.succ).mul (r.mul (q D a b k))) :=
  (congrArg (fun x : Nat => x.mul r) (Nat.mul_comm (q D a b k) (q D a b k.succ))).trans
    ((Nat.mul_assoc (q D a b k.succ) (q D a b k) r).trans
      (congrArg (q D a b k.succ).mul (Nat.mul_comm (q D a b k) r)))

private def bound (k : Nat) : Nat := ((a.add a).mul (b.mul b)).mul ((rate a c).pow k)

omit h in
private theorem bound_step (k : Nat) :
    Eq (bound a b c k.succ) ((bound a b c k).mul (rate a c)) :=
  (Nat.mul_assoc ((a.add a).mul (b.mul b)) ((rate a c).pow k) (rate a c)).symm

omit h in
private theorem bound_zero : Eq (bound a b c Nat.zero) (product D a b Nat.zero) :=
  (Nat.mul_one ((a.add a).mul (b.mul b))).trans
    ((Nat.mul_left_comm (a.add a) b b).trans
      (congrArg b.mul (first_denominator D a b).symm))

private theorem bound_le (k : Nat) : Nat.le (bound a b c k) (product D a b k) :=
  Nat.rec (motive := fun k => Nat.le (bound a b c k) (product D a b k))
    (Eq.subst (motive := Nat.le (bound a b c Nat.zero)) (bound_zero D a b c) (Nat.le_refl _))
    (fun k ih => Eq.subst (motive := fun x => Nat.le x (product D a b k.succ))
      (bound_step a b c k).symm
      (Nat.le_trans (Nat.mul_le_mul_right (rate a c) ih)
        (Eq.subst (motive := fun x => Nat.le x (product D a b k.succ))
          (product_factor D a b k (rate a c)).symm
          (Nat.mul_le_mul_left (q D a b k.succ) (two_step_growth D a b c h k))))) k

omit h in
/-- An exact two-step gain carries equality from one index to the next. -/
private theorem bound_eq_step (k : Nat) (e : Eq (q D a b k.succ.succ) ((rate a c).mul (q D a b k)))
    (ih : Eq (bound a b c k) (product D a b k)) :
    Eq (bound a b c k.succ) (product D a b k.succ) :=
  (bound_step a b c k).trans
    ((congrArg (fun x : Nat => x.mul (rate a c)) ih).trans
      ((product_factor D a b k (rate a c)).trans (congrArg (q D a b k.succ).mul e.symm)))

private theorem gain_of_ratio (k : Nat)
    (e : Eq (q D a b k.succ) ((a.add a).mul (q D a b k))) :
    Eq (q D a b k.succ.succ) ((rate a c).mul (q D a b k)) :=
  (denominator_recurrence D a b c h k).trans
    ((congrArg (fun x : Nat => ((a.add a).mul x).add (c.mul (q D a b k))) e).trans
      (rate_mul a c (q D a b k)).symm)

private theorem bound_lt (ha : Nat.lt Nat.zero a) (hc : Nat.lt Nat.zero c) (k : Nat) :
    Nat.lt (bound a b c k.succ.succ) (product D a b k.succ.succ) :=
  let s := a.add a
  have hb := second_pos D a b c h hc
  have hs : Nat.lt Nat.zero s := Nat.le_trans ha (Nat.le_add_right a a)
  have ratio : Nat.lt (s.mul (q D a b k.succ)) (q D a b k.succ.succ) :=
    lt_of_add_eq (denominator_recurrence D a b c h k).symm
      (Omega.Arithmetic.mul_pos hc (denominator_pos D a b ha hb k))
  have gain : Nat.lt ((rate a c).mul (q D a b k.succ)) (q D a b k.succ.succ.succ) :=
    lt_congr (rate_mul a c (q D a b k.succ)) (denominator_recurrence D a b c h k.succ)
      (mediant_lt (c.mul (q D a b k.succ)) hs ratio)
  Eq.subst (motive := fun x => Nat.lt x (product D a b k.succ.succ)) (bound_step a b c k.succ).symm
    (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_right (rate a c) (bound_le D a b c h k.succ)))
      (Eq.subst (motive := fun x => Nat.lt x (product D a b k.succ.succ))
        (product_factor D a b k.succ (rate a c)).symm
        (Nat.mul_lt_mul_of_pos_left gain (denominator_pos D a b ha hb k.succ.succ))))

private theorem bound_eq_of_degenerate (z : Or (Eq a Nat.zero) (Eq c Nat.zero)) (k : Nat) :
    Eq (bound a b c k) (product D a b k) :=
  have gain : ∀ k, Eq (q D a b k.succ.succ) ((rate a c).mul (q D a b k)) :=
    z.elim
      (fun e k =>
        have hs : Eq (a.add a) Nat.zero := congrArg (fun x : Nat => x.add x) e
        have vanish (x : Nat) : Eq ((a.add a).mul x) Nat.zero :=
          (congrArg (fun y : Nat => y.mul x) hs).trans (Nat.zero_mul x)
        (denominator_recurrence D a b c h k).trans
          ((congrArg (fun x : Nat => x.add (c.mul (q D a b k)))
            ((vanish (q D a b k.succ)).trans (vanish ((a.add a).mul (q D a b k))).symm)).trans
            (rate_mul a c (q D a b k)).symm))
      (fun e k => gain_of_ratio D a b c h k
        (Nat.rec (motive := fun k => Eq (q D a b k.succ) ((a.add a).mul (q D a b k)))
          (first_denominator D a b)
          (fun k _ => (denominator_recurrence D a b c h k).trans
            (congrArg ((a.add a).mul (q D a b k.succ)).add
              ((congrArg (fun x : Nat => x.mul (q D a b k)) e).trans (Nat.zero_mul _)))) k))
  Nat.rec (motive := fun k => Eq (bound a b c k) (product D a b k)) (bound_zero D a b c)
    (fun k ih => bound_eq_step D a b c k (gain k) ih) k

/-- Assume `a² + c = D b²`. The product of consecutive denominators grows at least by the
factor `4a² + c` at each step from its initial value `2ab²`; equality holds exactly at the
first two indices or in the degenerate cases `a = 0` and `c = 0`. For `a > 0`, no larger
base is valid with this initial constant. -/
public theorem sharp_denominator_modulus (k : Nat) :
    let x := approximant D a b
    let lower := ((a.add a).mul (b.mul b)).mul ((((a.add a).mul (a.add a)).add c).pow k)
    let widthDenominator := (x k).denominator.mul (x k.succ).denominator
    And (Nat.le lower widthDenominator)
      (Iff (Eq lower widthDenominator)
        (Or (Nat.le k Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero)))) :=
  And.intro (bound_le D a b c h k)
    (Nat.rec (motive := fun k => Iff (Eq (bound a b c k) (product D a b k))
        (Or (Nat.le k Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero))))
      (Iff.intro (fun _ => Or.inl (Nat.zero_le _)) (fun _ => bound_zero D a b c))
      (fun k _ => Nat.rec
        (motive := fun k => Iff (Eq (bound a b c k.succ) (product D a b k.succ))
          (Or (Nat.le k.succ Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero))))
        (Iff.intro (fun _ => Or.inl (Nat.le_refl _))
          (fun _ => bound_eq_step D a b c Nat.zero
            (gain_of_ratio D a b c h Nat.zero (first_denominator D a b)) (bound_zero D a b c)))
        (fun k _ => Iff.intro
          (fun e => Or.inr ((Nat.eq_zero_or_pos a).elim Or.inl (fun ha =>
            (Nat.eq_zero_or_pos c).elim Or.inr (fun hc =>
              (Nat.lt_irrefl _ (Eq.subst (motive := Nat.lt (bound a b c k.succ.succ)) e.symm
                (bound_lt D a b c h ha hc k))).elim))))
          (fun o => o.elim
            (fun l => (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ l)).elim)
            (fun z => bound_eq_of_degenerate D a b c h z k.succ.succ))) k) k)

/-- The larger factor `4a² + 2c`, which bounds the two-step growth from above. -/
private def upperRate : Nat := ((a.add a).mul (a.add a)).add (c.add c)

omit h in
private theorem upperRate_eq : Eq (upperRate a c) ((rate a c).add c) :=
  (Nat.add_assoc ((a.add a).mul (a.add a)) c c).symm

/-- `q₃ = (4a² + c) q₁ + c (2a q₀)`, at every index. -/
private theorem three_step (k : Nat) :
    Eq (q D a b k.succ.succ.succ)
      (((rate a c).mul (q D a b k.succ)).add (c.mul ((a.add a).mul (q D a b k)))) :=
  let s := a.add a
  let Q := q D a b k.succ
  (denominator_recurrence D a b c h k.succ).trans
    ((congrArg (fun x : Nat => x.add (c.mul Q)) (mul_denominator D a b c h s k)).trans
      ((Nat.add_right_comm (s.mul (s.mul Q)) (c.mul (s.mul (q D a b k))) (c.mul Q)).trans
        (congrArg (fun x : Nat => x.add (c.mul (s.mul (q D a b k)))) (rate_mul a c Q).symm)))

omit h in
private theorem upper_expand (x : Nat) :
    Eq (((rate a c).mul x).add (c.mul x)) ((upperRate a c).mul x) :=
  (Nat.add_mul (rate a c) c x).symm.trans
    (congrArg (fun y : Nat => y.mul x) (upperRate_eq a c).symm)

private def upperBound (k : Nat) : Nat :=
  (((a.add a).mul (b.mul b)).mul (rate a c)).mul ((upperRate a c).pow k)

omit h in
private theorem upper_step (k : Nat) :
    Eq (upperBound a b c k.succ) ((upperBound a b c k).mul (upperRate a c)) :=
  (Nat.mul_assoc _ ((upperRate a c).pow k) (upperRate a c)).symm

private theorem upper_zero : Eq (product D a b Nat.zero.succ) (upperBound a b c Nat.zero) :=
  (bound_eq_step D a b c Nat.zero (gain_of_ratio D a b c h Nat.zero (first_denominator D a b))
    (bound_zero D a b c)).symm.trans
    ((bound_step a b c Nat.zero).trans
      ((congrArg (fun x : Nat => x.mul (rate a c)) (Nat.mul_one ((a.add a).mul (b.mul b)))).trans
        (Nat.mul_one _).symm))

private theorem product_step_upper (k : Nat) :
    Nat.le (product D a b k.succ.succ) ((product D a b k.succ).mul (upperRate a c)) :=
  Eq.subst (motive := Nat.le _) (product_factor D a b k.succ (upperRate a c)).symm
    (Nat.mul_le_mul_left (q D a b k.succ.succ)
      (Eq.subst (motive := fun x => Nat.le x _) (three_step D a b c h k).symm
        (Eq.subst (motive := Nat.le _) (upper_expand a c (q D a b k.succ))
          (Nat.add_le_add_left (Nat.mul_le_mul_left c (denominator_growth D a b c h k)) _))))

private theorem product_le_upper (k : Nat) :
    Nat.le (product D a b k.succ) (upperBound a b c k) :=
  Nat.rec (motive := fun k => Nat.le (product D a b k.succ) (upperBound a b c k))
    (Eq.subst (motive := Nat.le _) (upper_zero D a b c h) (Nat.le_refl _))
    (fun k ih => Eq.subst (motive := Nat.le _) (upper_step a b c k).symm
      (Nat.le_trans (product_step_upper D a b c h k) (Nat.mul_le_mul_right (upperRate a c) ih))) k

private theorem upper_one :
    Eq (product D a b Nat.zero.succ.succ) (upperBound a b c Nat.zero.succ) :=
  have gain : Eq (q D a b Nat.zero.succ.succ.succ) ((upperRate a c).mul (q D a b Nat.zero.succ)) :=
    (three_step D a b c h Nat.zero).trans
      ((congrArg (fun x : Nat => ((rate a c).mul (q D a b Nat.zero.succ)).add (c.mul x))
        (first_denominator D a b).symm).trans (upper_expand a c _))
  (congrArg (q D a b Nat.zero.succ.succ).mul gain).trans
    ((product_factor D a b Nat.zero.succ (upperRate a c)).symm.trans
      ((congrArg (fun x : Nat => x.mul (upperRate a c)) (upper_zero D a b c h)).trans
        (upper_step a b c Nat.zero).symm))

private theorem product_lt_upper (ha : Nat.lt Nat.zero a) (hc : Nat.lt Nat.zero c) (k : Nat) :
    Nat.lt (product D a b k.succ.succ.succ) (upperBound a b c k.succ.succ) :=
  have hb := second_pos D a b c h hc
  have ratio : Nat.lt ((a.add a).mul (q D a b k.succ)) (q D a b k.succ.succ) :=
    lt_of_add_eq (denominator_recurrence D a b c h k).symm
      (Omega.Arithmetic.mul_pos hc (denominator_pos D a b ha hb k))
  have gain : Nat.lt (q D a b k.succ.succ.succ.succ) ((upperRate a c).mul (q D a b k.succ.succ)) :=
    lt_congr (three_step D a b c h k.succ) (upper_expand a c (q D a b k.succ.succ)).symm
      (Nat.add_le_add_left (Nat.mul_lt_mul_of_pos_left ratio hc) _)
  Eq.subst (motive := Nat.lt _) (upper_step a b c k.succ).symm
    (Nat.le_trans
      (Eq.subst (motive := Nat.lt _) (product_factor D a b k.succ.succ (upperRate a c)).symm
        (Nat.mul_lt_mul_of_pos_left gain (denominator_pos D a b ha hb k.succ.succ.succ)))
      (Nat.mul_le_mul_right (upperRate a c) (product_le_upper D a b c h k.succ)))

private theorem upper_eq_of_degenerate (z : Or (Eq a Nat.zero) (Eq c Nat.zero)) (k : Nat) :
    Eq (product D a b k.succ) (upperBound a b c k) :=
  Nat.rec (motive := fun k => Eq (product D a b k.succ) (upperBound a b c k)) (upper_zero D a b c h)
    (fun k ih =>
      have gain : Eq ((product D a b k.succ).mul (rate a c))
          ((product D a b k.succ).mul (upperRate a c)) :=
        z.elim
          (fun e =>
            have none : Eq (product D a b k.succ) Nat.zero :=
              (bound_eq_of_degenerate D a b c h (Or.inl e) k.succ).symm.trans
                ((congrArg (fun x : Nat =>
                    ((x.add x).mul (b.mul b)).mul ((rate a c).pow k.succ)) e).trans
                  ((congrArg (fun x : Nat => x.mul _) (Nat.zero_mul (b.mul b))).trans
                    (Nat.zero_mul _)))
            (congrArg (fun x : Nat => x.mul _) none).trans ((Nat.zero_mul _).trans
              ((congrArg (fun x : Nat => x.mul _) none).trans (Nat.zero_mul _)).symm))
          (fun e => congrArg (product D a b k.succ).mul
            ((congrArg (rate a c).add e).symm.trans (upperRate_eq a c).symm))
      (bound_eq_of_degenerate D a b c h z k.succ.succ).symm.trans
        ((bound_step a b c k.succ).trans
          ((congrArg (fun x : Nat => x.mul (rate a c))
              (bound_eq_of_degenerate D a b c h z k.succ)).trans
            (gain.trans ((congrArg (fun x : Nat => x.mul (upperRate a c)) ih).trans
              (upper_step a b c k).symm))))) k

/-- Assume `a² + c = D b²`. From index one on, the product of consecutive denominators
grows at most by the factor `4a² + 2c` at each step from its exact value `2ab²(4a² + c)`;
equality holds exactly for `k ≤ 1` or in the degenerate cases `a = 0` and `c = 0`. -/
public theorem denominator_product_upper_bound (k : Nat) :
    let x := approximant D a b
    let upper := (((a.add a).mul (b.mul b)).mul (((a.add a).mul (a.add a)).add c)).mul
      ((((a.add a).mul (a.add a)).add (c.add c)).pow k)
    let widthDenominator := (x k.succ).denominator.mul (x k.succ.succ).denominator
    And (Nat.le widthDenominator upper)
      (Iff (Eq widthDenominator upper)
        (Or (Nat.le k Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero)))) :=
  And.intro (product_le_upper D a b c h k)
    (Nat.rec (motive := fun k => Iff (Eq (product D a b k.succ) (upperBound a b c k))
        (Or (Nat.le k Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero))))
      (Iff.intro (fun _ => Or.inl (Nat.zero_le _)) (fun _ => upper_zero D a b c h))
      (fun k _ => Nat.rec
        (motive := fun k => Iff (Eq (product D a b k.succ.succ) (upperBound a b c k.succ))
          (Or (Nat.le k.succ Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero))))
        (Iff.intro (fun _ => Or.inl (Nat.le_refl _)) (fun _ => upper_one D a b c h))
        (fun k _ => Iff.intro
          (fun e => Or.inr ((Nat.eq_zero_or_pos a).elim Or.inl (fun ha =>
            (Nat.eq_zero_or_pos c).elim Or.inr (fun hc =>
              (Nat.lt_irrefl _ (Eq.subst (motive := Nat.lt (product D a b k.succ.succ.succ)) e.symm
                (product_lt_upper D a b c h ha hc k))).elim))))
          (fun o => o.elim
            (fun l => (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ l)).elim)
            (fun z => upper_eq_of_degenerate D a b c h z k.succ.succ))) k) k)

end Recurrence

end D5.S3.Arith.DiophantineApproximation.QuadraticPowerIntervals
