/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_link_cap; instance=D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.spoke_one
   digest: Exact local gain caps for binary octagon splitting at every height. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Plane
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.FinCases

compile_only_with_mathlib

/-! # Exact binary octagon gain profiles -/

namespace OctagonReconstruction

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

/-- The two children turn by a quarter circle and by minus an eighth circle. -/
def turn : Bool → Fin 8
  | false => 2
  | true => 7

private abbrev Quadratic := QuadraticAlgebra ℚ 2 0

private abbrev ExactPoint := Quadratic × Quadratic

private def coefficient (a b d : ℚ) : Quadratic := ⟨a / d, b / d⟩

private def halfSqrtTwo : Quadratic := ⟨0, 1 / 2⟩

private def decay : Quadratic := ⟨1, -1⟩

private def decayInverse : Quadratic := ⟨-1, -1⟩

private def exactLambda : Quadratic := ⟨1 / 2, 1 / 2⟩

private def evalQ : Quadratic →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 2, by
    simp [← pow_two]⟩

private theorem evalQ_apply (q : Quadratic) :
    evalQ q = (q.re : ℝ) + (q.im : ℝ) * Real.sqrt 2 := by
  change q.re • (1 : ℝ) + q.im • Real.sqrt 2 = _
  simp [Rat.smul_def]

/-- The sign of a quadratic number follows from the coefficient signs and one comparison of
rational squares. -/
private def nonnegQ (q : Quadratic) : Prop :=
  if 0 ≤ q.im then 0 ≤ q.re ∨ q.re ^ 2 ≤ 2 * q.im ^ 2
  else 0 ≤ q.re ∧ 2 * q.im ^ 2 ≤ q.re ^ 2

private instance (q : Quadratic) : Decidable (nonnegQ q) := by
  unfold nonnegQ
  infer_instance

private theorem evalQ_nonneg {q : Quadratic} (h : nonnegQ q) : 0 ≤ evalQ q := by
  rw [evalQ_apply]
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hpow : ((q.im : ℝ) * Real.sqrt 2) ^ 2 = 2 * (q.im : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  unfold nonnegQ at h
  split at h
  next him =>
    have hi : 0 ≤ (q.im : ℝ) := by exact_mod_cast him
    rcases h with hre | hsq
    · have hr : 0 ≤ (q.re : ℝ) := by exact_mod_cast hre
      exact add_nonneg hr (mul_nonneg hi hs)
    · have hsq' : (q.re : ℝ) ^ 2 ≤ 2 * (q.im : ℝ) ^ 2 := by exact_mod_cast hsq
      have hle : -(q.re : ℝ) ≤ (q.im : ℝ) * Real.sqrt 2 :=
        le_of_sq_le_sq (by rw [neg_sq, hpow]; exact hsq') (mul_nonneg hi hs)
      linarith
  next _ =>
    obtain ⟨hre, hsq⟩ := h
    have hr : 0 ≤ (q.re : ℝ) := by exact_mod_cast hre
    have hsq' : 2 * (q.im : ℝ) ^ 2 ≤ (q.re : ℝ) ^ 2 := by exact_mod_cast hsq
    have hle : -((q.im : ℝ) * Real.sqrt 2) ≤ (q.re : ℝ) :=
      le_of_sq_le_sq (by rw [neg_sq, hpow]; exact hsq') hr
    linarith

private def evalPoint (p : ExactPoint) : OctagonPlane :=
  OctagonPlane.mk (evalQ p.1) (evalQ p.2)

private def scalePoint (c : Quadratic) (p : ExactPoint) : ExactPoint :=
  (c * p.1, c * p.2)

private def exactDot (p q : ExactPoint) : Quadratic := p.1 * q.1 + p.2 * q.2

private def exactNormal (j : Fin 8) : ExactPoint :=
  match j.val with
  | 0 => (1, 0)
  | 1 => (halfSqrtTwo, halfSqrtTwo)
  | 2 => (0, 1)
  | 3 => (-halfSqrtTwo, halfSqrtTwo)
  | 4 => (-1, 0)
  | 5 => (-halfSqrtTwo, -halfSqrtTwo)
  | 6 => (0, -1)
  | _ => (halfSqrtTwo, -halfSqrtTwo)

private def exactRotate (j : Fin 8) (p : ExactPoint) : ExactPoint :=
  let n := exactNormal j
  (n.1 * p.1 - n.2 * p.2, n.2 * p.1 + n.1 * p.2)

@[simp] private theorem evalPoint_add (p q : ExactPoint) :
    evalPoint (p + q) = evalPoint p + evalPoint q := by
  apply OctagonPlane.ext <;> simp [evalPoint, map_add]

@[simp] private theorem evalPoint_sub (p q : ExactPoint) :
    evalPoint (p - q) = evalPoint p - evalPoint q := by
  apply OctagonPlane.ext <;> simp [evalPoint, map_sub]

@[simp] private theorem evalPoint_neg (p : ExactPoint) :
    evalPoint (-p) = -evalPoint p := by
  apply OctagonPlane.ext <;> simp [evalPoint, map_neg]

@[simp] private theorem evalPoint_scale (c : Quadratic) (p : ExactPoint) :
    evalPoint (scalePoint c p) = evalQ c • evalPoint p := by
  apply OctagonPlane.ext <;> simp [evalPoint, scalePoint, map_mul]

private theorem eval_exactDot (p q : ExactPoint) :
    evalQ (exactDot p q) = dot (evalPoint p) (evalPoint q) := by
  simp only [exactDot, map_add, map_mul, dot, evalPoint, OctagonPlane.x_mk,
    OctagonPlane.y_mk]

private theorem eval_exactNormal (j : Fin 8) : evalPoint (exactNormal j) = normal j := by
  fin_cases j <;> apply OctagonPlane.ext <;> norm_num [evalPoint, exactNormal, normal,
    evalQ_apply, q, halfSqrtTwo,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero] <;> ring

private theorem eval_exactRotate (j : Fin 8) (p : ExactPoint) :
    evalPoint (exactRotate j p) = rotate j (evalPoint p) := by
  have hx := congrArg OctagonPlane.x (eval_exactNormal j)
  have hy := congrArg OctagonPlane.y (eval_exactNormal j)
  simp only [evalPoint, OctagonPlane.x_mk, OctagonPlane.y_mk] at hx hy
  apply OctagonPlane.ext <;> simp [exactRotate, rotate, evalPoint, map_mul, map_add, map_sub, hx, hy]

/-- An affine plane-valued function with coefficients in the exact quadratic algebra. -/
private structure Profile where
  constant : ExactPoint
  linear : ExactPoint

private def Profile.eval (f : Profile) (z : ℝ) : OctagonPlane :=
  evalPoint f.constant + z • evalPoint f.linear

private def Profile.at (f : Profile) (z : Quadratic) : ExactPoint :=
  f.constant + scalePoint z f.linear

private def Profile.fixed (p : ExactPoint) : Profile := ⟨p, 0⟩

private def Profile.reparam (f : Profile) (c : Quadratic) : Profile :=
  ⟨f.constant, scalePoint c f.linear⟩

private instance : Add Profile where
  add f g := ⟨f.constant + g.constant, f.linear + g.linear⟩

private instance : Sub Profile where
  sub f g := ⟨f.constant - g.constant, f.linear - g.linear⟩

private def Profile.rotateBy (f : Profile) (j : Fin 8) : Profile :=
  ⟨exactRotate j f.constant, exactRotate j f.linear⟩

private theorem Profile.eval_at (f : Profile) (z : Quadratic) :
    f.eval (evalQ z) = evalPoint (f.at z) := by
  simp [Profile.eval, Profile.at]

@[simp] private theorem Profile.eval_add (f g : Profile) (z : ℝ) :
    (f + g).eval z = f.eval z + g.eval z := by
  simp only [Profile.eval]
  change evalPoint (f.constant + g.constant) + z • evalPoint (f.linear + g.linear) = _
  simp only [evalPoint_add, smul_add]
  abel

@[simp] private theorem Profile.eval_sub (f g : Profile) (z : ℝ) :
    (f - g).eval z = f.eval z - g.eval z := by
  simp only [Profile.eval]
  change evalPoint (f.constant - g.constant) + z • evalPoint (f.linear - g.linear) = _
  simp only [evalPoint_sub, smul_sub]
  abel

@[simp] private theorem Profile.eval_rotateBy (f : Profile) (j : Fin 8) (z : ℝ) :
    (f.rotateBy j).eval z = rotate j (f.eval z) := by
  simp only [Profile.rotateBy, Profile.eval, eval_exactRotate, rotate_add, rotate_smul]

@[simp] private theorem Profile.eval_reparam (f : Profile) (c : Quadratic) (z : ℝ) :
    (f.reparam c).eval z = f.eval (evalQ c * z) := by
  simp [Profile.reparam, Profile.eval, smul_smul, mul_comm]

private def point (x₁ x₂ x₃ y₁ y₂ y₃ : ℚ) : ExactPoint :=
  (coefficient x₁ x₂ x₃, coefficient y₁ y₂ y₃)

private def interpolate (u v : ExactPoint) : Profile :=
  let slope := scalePoint halfSqrtTwo (u - v)
  ⟨v + scalePoint (-decay) slope, slope⟩

private def oldOne : ExactPoint := point (-1) 1 1 (-1) 0 1

private def oldTwo : Bool → Bool → ExactPoint
  | false, false => point 1 0 1 (-21) 15 1
  | false, true => point 1 0 1 1 (-1) 1
  | true, false => point 1 0 1 (-7) 5 1
  | true, true => oldOne

private def oldUpper : Bool → Bool → ExactPoint
  | false, false => point 1 0 1 (-191) 135 1
  | false, true => point 1 0 1 1 (-1) 1
  | true, _ => oldOne

private def oldLower : Bool → Bool → ExactPoint
  | false, false => point 1 0 1 (-137) 97 1
  | false, true => point 1 0 1 1 (-1) 1
  | true, false => point (-93) 66 1 (-41) 29 1
  | true, true => oldOne

private def spokeOne : Bool → ExactPoint
  | false => point (-3) 2 2 (-1) (-1) 2
  | true => point 1 (-2) 2 3 (-1) 2

private def spokeTwo : Bool → Bool → ExactPoint
  | false, false => point 0 1 2 6 (-5) 2
  | false, true => point (-16) 11 2 2 (-3) 2
  | true, false => point 8 (-7) 2 18 (-13) 2
  | true, true => point 0 (-1) 2 6 (-3) 2

private def spokeUpper : Bool → Bool → ExactPoint
  | false, false => point (-3) 3 2 13 (-10) 2
  | false, true => point (-47) 33 2 9 (-8) 2
  | true, false => point 25 (-19) 2 425 (-300) 2
  | true, true => point (-3) 1 2 13 (-8) 2

private def spokeLower : Bool → Bool → ExactPoint
  | false, false => point (-5) 4 1 15 (-11) 1
  | false, true => point (-61) 43 1 13 (-10) 1
  | true, false => point 33 (-24) 1 55 (-39) 1
  | true, true => point (-5) 3 1 15 (-10) 1

private inductive HeightClass
  | one | two | three | higher
  deriving DecidableEq

private def heightClass : ℕ → HeightClass
  | 0 | 1 => .one
  | 2 => .two
  | 3 => .three
  | _ + 4 => .higher

private def heightParameter (d : ℕ) : ℝ := evalQ decay ^ (d - 3)

private def oldProfile (h : HeightClass) (a b : Bool) : Profile :=
  match h with
  | .one => .fixed oldOne
  | .two => .fixed (oldTwo a b)
  | .three | .higher => interpolate (oldUpper a b) (oldLower a b)

private def spokeProfile (h : HeightClass) (a b : Bool) : Profile :=
  match h with
  | .one => .fixed (spokeOne a)
  | .two => .fixed (spokeTwo a b)
  | .three | .higher => interpolate (spokeUpper a b) (spokeLower a b)

private def childOldProfile (h : HeightClass) (a b : Bool) : Profile :=
  match h with
  | .one | .two => oldProfile .one a b
  | .three => oldProfile .two a b
  | .higher => (oldProfile .three a b).reparam decayInverse

private def childSpokeProfile (h : HeightClass) (a b : Bool) : Profile :=
  match h with
  | .one | .two => spokeProfile .one a b
  | .three => spokeProfile .two a b
  | .higher => (spokeProfile .three a b).reparam decayInverse

private def harmonicVector (c : Quadratic) (s : Quadratic) : Profile :=
  let fixedPoint := halfSqrtTwo * decay
  let intercept := fixedPoint + (decay - fixedPoint) * c
  let slope := (decay - fixedPoint) * s
  ⟨(decay * intercept, -intercept), (decay * slope, -slope)⟩

private def linkProfile (h : HeightClass) (a : Bool) : Profile :=
  let j := turn a
  let parent :=
    match h with
    | .one => harmonicVector 1 0
    | .two => harmonicVector decay 0
    | .three | .higher => harmonicVector 0 (decay ^ 2)
  let child :=
    match h with
    | .one => Profile.fixed 0
    | .two => harmonicVector 1 0
    | .three | .higher => harmonicVector 0 decay
  let difference := parent - child.rotateBy (3 * j)
  let tangent := exactNormal (3 * j + 2)
  let perp := exactNormal (j + 2)
  let correction := fun p : ExactPoint => scalePoint (⟨-1 / 2, 0⟩ * exactDot tangent p) perp
  ⟨scalePoint exactLambda (exactNormal j) + correction difference.constant,
    correction difference.linear⟩

/-- Gain from one old leaf to another in their common ancestor's frame. The first bits are
respectively false and true. -/
def oldCross (d : ℕ) (left₂ right₂ : Bool) : OctagonPlane :=
  (oldProfile (heightClass d) left₂ right₂).eval (heightParameter d)

/-- Gain from an old leaf to an ancestor, indexed by the first two bits below the ancestor. -/
def spoke (d : ℕ) (first second : Bool) : OctagonPlane :=
  (spokeProfile (heightClass d) first second).eval (heightParameter d)

/-- Gain on the outward carrying edge in the parent's frame. -/
def link (d : ℕ) (first : Bool) : OctagonPlane :=
  (linkProfile (heightClass d) first).eval (heightParameter d)

private theorem decayIdentity : evalQ decayInverse * evalQ decay = 1 := by
  rw [← map_mul]
  have : decayInverse * decay = 1 := by
    ext <;> norm_num [decayInverse, decay]
  rw [this, map_one]

private theorem previous_parameter (n : ℕ) :
    evalQ decayInverse * heightParameter (n + 4) = heightParameter (n + 3) := by
  have h₁ : n + 4 - 3 = n + 1 := by omega
  have h₂ : n + 3 - 3 = n := by omega
  simp only [heightParameter, h₁, h₂, pow_succ']
  rw [← mul_assoc, decayIdentity, one_mul]

private theorem child_old_eval (d : ℕ) (hd : 2 ≤ d) (a b : Bool) :
    (childOldProfile (heightClass d) a b).eval (heightParameter d) = oldCross (d - 1) a b := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rcases n with _ | _ | n
  · rfl
  · rfl
  · change ((oldProfile .three a b).reparam decayInverse).eval (heightParameter (n + 4))
      = oldCross ((n + 4) - 1) a b
    rw [Profile.eval_reparam, previous_parameter]
    cases n <;> rfl

private theorem child_spoke_eval (d : ℕ) (hd : 2 ≤ d) (a b : Bool) :
    (childSpokeProfile (heightClass d) a b).eval (heightParameter d) = spoke (d - 1) a b := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rcases n with _ | _ | n
  · rfl
  · rfl
  · change ((spokeProfile .three a b).reparam decayInverse).eval (heightParameter (n + 4))
      = spoke ((n + 4) - 1) a b
    rw [Profile.eval_reparam, previous_parameter]
    cases n <;> rfl

/-- The seven local rows consist of the old edge, the spoke bound, and the triangle
types determined by the first three bits. -/
private inductive LocalRow
  | old | spoke | spokeCross | spokeSame | oldLeft | oldRight | link
  deriving DecidableEq

private def rowBound : LocalRow → ℕ
  | .spoke => 2
  | _ => 1

private def permittedAtOne : LocalRow → Prop
  | .old | .spoke | .spokeCross => True
  | _ => False

private def triangleRow (h : HeightClass) (row : LocalRow) (a b c : Bool) : Profile :=
  let old := oldProfile h
  let spoke := spokeProfile h
  let childOld := childOldProfile h
  let childSpoke := childSpokeProfile h
  match row with
  | .old => old a b
  | .spoke => spoke a b
  | .spokeCross => old a b + spoke true b - spoke false a
  | .spokeSame => (childOld b c).rotateBy (turn a) + spoke a true - spoke a false
  | .oldLeft => (childOld a b).rotateBy 2 + old true c - old false c
  | .oldRight => old a false + (childOld b c).rotateBy 7 - old a true
  | .link => spoke a b - (childSpoke b c).rotateBy (turn a) + linkProfile h a

private def endpointCheck (h : HeightClass) (z : Quadratic) (r : LocalRow) : Prop :=
  ∀ (a b c : Bool) (j : Fin 8),
    nonnegQ ((rowBound r : Quadratic) - exactDot (exactNormal j) ((triangleRow h r a b c).at z))

private instance (h : HeightClass) (z : Quadratic) (r : LocalRow) :
    Decidable (endpointCheck h z r) := by
  unfold endpointCheck
  infer_instance

private theorem one_checked (r : LocalRow) (hr : permittedAtOne r) :
    endpointCheck .one 1 r := by
  cases r <;> first | exact False.elim hr | decide +kernel

private theorem two_checked (r : LocalRow) : endpointCheck .two 1 r := by
  cases r <;> decide +kernel

private theorem three_checked (r : LocalRow) : endpointCheck .three 1 r := by
  cases r <;> decide +kernel

private theorem four_checked (r : LocalRow) : endpointCheck .higher decay r := by
  cases r <;> decide +kernel

private theorem five_checked (r : LocalRow) : endpointCheck .higher (decay ^ 2) r := by
  cases r <;> decide +kernel

private theorem checked_norm (h : HeightClass) (z : Quadratic) (r : LocalRow)
    (verified : endpointCheck h z r) (a b c : Bool) :
    ‖(triangleRow h r a b c).eval (evalQ z)‖ ≤ rowBound r := by
  rw [norm_le_iff_signed]
  intro j
  have hj := evalQ_nonneg (verified a b c j)
  rw [map_sub, map_natCast, eval_exactDot, eval_exactNormal, ← Profile.eval_at] at hj
  exact sub_nonneg.mp hj

private theorem affine_cap (f : Profile) {r l u z : ℝ}
    (hlu : l < u) (hzl : l ≤ z) (hzu : z ≤ u)
    (hl : ‖f.eval l‖ ≤ r) (hu : ‖f.eval u‖ ≤ r) : ‖f.eval z‖ ≤ r := by
  let w := (z - l) / (u - l)
  have hw₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hzl) (sub_nonneg.mpr hlu.le)
  have hw₁ : w ≤ 1 := (div_le_iff₀ (sub_pos.mpr hlu)).mpr (by linarith)
  have hsum : (1 - w) * l + w * u = z := by
    have hw : w * (u - l) = z - l := div_mul_cancel₀ _ (sub_ne_zero.mpr hlu.ne')
    linarith
  have heq : f.eval z = (1 - w) • f.eval l + w • f.eval u := by
    apply OctagonPlane.ext <;> simp [Profile.eval] <;> rw [← hsum] <;> ring
  have hw₂ : 0 ≤ 1 - w := sub_nonneg.mpr hw₁
  rw [heq]
  calc
    ‖(1 - w) • f.eval l + w • f.eval u‖
        ≤ ‖(1 - w) • f.eval l‖ + ‖w • f.eval u‖ := norm_add_le _ _
    _ = (1 - w) * ‖f.eval l‖ + w * ‖f.eval u‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hw₂, abs_of_nonneg hw₀]
    _ ≤ (1 - w) * r + w * r :=
      add_le_add (mul_le_mul_of_nonneg_left hl hw₂) (mul_le_mul_of_nonneg_left hu hw₀)
    _ = r := by ring

private theorem decay_neg : evalQ decay < 0 := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  norm_num [evalQ_apply, decay]
  nlinarith

private theorem decay_gt_neg_one : -1 < evalQ decay := by
  norm_num [evalQ_apply, decay]

private theorem decay_power_bounds (n : ℕ) :
    evalQ decay ≤ evalQ decay ^ (n + 1) ∧ evalQ decay ^ (n + 1) ≤ evalQ decay ^ 2 := by
  let x := evalQ decay
  have hx₀ : x < 0 := decay_neg
  have hx₁ : -1 < x := decay_gt_neg_one
  induction n with
  | zero =>
    change x ≤ x ^ (0 + 1) ∧ x ^ (0 + 1) ≤ x ^ 2
    rw [pow_one]
    exact ⟨le_rfl, hx₀.le.trans (sq_nonneg x)⟩
  | succ n ih =>
    change x ≤ x ^ (n + 1 + 1) ∧ x ^ (n + 1 + 1) ≤ x ^ 2
    change x ≤ x ^ (n + 1) ∧ x ^ (n + 1) ≤ x ^ 2 at ih
    have hle : x ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ x + 1) (by linarith : 0 ≤ 1 - x)]
    rw [pow_succ]
    constructor
    · exact (by simpa using mul_le_mul_of_nonpos_right hle hx₀.le :
        x ≤ x ^ 2 * x).trans (mul_le_mul_of_nonpos_right ih.2 hx₀.le)
    · simpa [pow_two] using mul_le_mul_of_nonpos_right ih.1 hx₀.le

private theorem local_cap (d : ℕ) (r : LocalRow)
    (h : 2 ≤ d ∨ permittedAtOne r) (a b c : Bool) :
    ‖(triangleRow (heightClass d) r a b c).eval (heightParameter d)‖ ≤ rowBound r := by
  rcases d with _ | _ | _ | _ | n
  · simpa [heightClass, heightParameter, map_one] using
      checked_norm .one 1 r (one_checked r (h.resolve_left (by omega))) a b c
  · simpa [heightClass, heightParameter, map_one] using
      checked_norm .one 1 r (one_checked r (h.resolve_left (by omega))) a b c
  · simpa [heightClass, heightParameter, map_one] using
      checked_norm .two 1 r (two_checked r) a b c
  · simpa [heightClass, heightParameter, map_one] using
      checked_norm .three 1 r (three_checked r) a b c
  · change ‖(triangleRow .higher r a b c).eval (heightParameter (n + 4))‖ ≤ rowBound r
    have hpower : heightParameter (n + 4) = evalQ decay ^ (n + 1) := by
      rfl
    rw [hpower]
    refine affine_cap _ (decay_neg.trans_le (sq_nonneg _)) (decay_power_bounds n).1
      (decay_power_bounds n).2 (checked_norm .higher decay r (four_checked r) a b c) ?_
    simpa only [map_pow] using checked_norm .higher (decay ^ 2) r (five_checked r) a b c

theorem oldCross_cap (d : ℕ) (_hd : 0 < d) (a b : Bool) :
    ‖oldCross d a b‖ ≤ 1 := by
  simpa [triangleRow, oldCross, rowBound] using
    local_cap d .old (Or.inr trivial) a b false

theorem spoke_cap (d : ℕ) (_hd : 0 < d) (a b : Bool) :
    ‖spoke d a b‖ ≤ 2 := by
  simpa [triangleRow, spoke, rowBound] using
    local_cap d .spoke (Or.inr trivial) a b false

theorem triangle_spoke_cross_cap (d : ℕ) (_hd : 0 < d) (b c : Bool) :
    ‖oldCross d b c + spoke d true c - spoke d false b‖ ≤ 1 := by
  simpa [triangleRow, oldCross, spoke, rowBound] using
    local_cap d .spokeCross (Or.inr trivial) b c false

theorem triangle_spoke_same_cap (d : ℕ) (hd : 2 ≤ d) (first a b : Bool) :
    ‖rotate (turn first) (oldCross (d - 1) a b) +
      spoke d first true - spoke d first false‖ ≤ 1 := by
  simpa [triangleRow, child_old_eval d hd, spoke, rowBound] using
    local_cap d .spokeSame (Or.inl hd) first a b

theorem triangle_old_left_cap (d : ℕ) (hd : 2 ≤ d) (a b c : Bool) :
    ‖rotate 2 (oldCross (d - 1) a b) + oldCross d true c - oldCross d false c‖ ≤ 1 := by
  simpa [triangleRow, child_old_eval d hd, oldCross, rowBound] using
    local_cap d .oldLeft (Or.inl hd) a b c

theorem triangle_old_right_cap (d : ℕ) (hd : 2 ≤ d) (a b c : Bool) :
    ‖oldCross d a false + rotate 7 (oldCross (d - 1) b c) - oldCross d a true‖ ≤ 1 := by
  simpa [triangleRow, child_old_eval d hd, oldCross, rowBound] using
    local_cap d .oldRight (Or.inl hd) a b c

theorem triangle_link_cap (d : ℕ) (hd : 2 ≤ d) (a b c : Bool) :
    ‖spoke d a b - rotate (turn a) (spoke (d - 1) b c) + link d a‖ ≤ 1 := by
  simpa [triangleRow, child_spoke_eval d hd, spoke, link, rowBound] using
    local_cap d .link (Or.inl hd) a b c

private theorem exact_link_contact (h : HeightClass) (a : Bool) :
    exactDot (exactNormal (turn a)) (linkProfile h a).constant = exactLambda ∧
    exactDot (exactNormal (turn a)) (linkProfile h a).linear = 0 := by
  cases h <;> cases a <;> decide +kernel

/-- The carrying gain saturates the signed facet for its outgoing heading. -/
theorem link_contact (d : ℕ) (a : Bool) :
    dot (normal (turn a)) (link d a) = lambda := by
  obtain ⟨hc, hs⟩ := exact_link_contact (heightClass d) a
  have hc' := congrArg (evalQ : Quadratic → ℝ) hc
  have hs' := congrArg (evalQ : Quadratic → ℝ) hs
  simp only [eval_exactDot, eval_exactNormal, map_zero] at hc' hs'
  rw [link, Profile.eval, dot_add, dot_smul, hc', hs', mul_zero, add_zero]
  norm_num [evalQ_apply, exactLambda, lambda]
  ring

/-- The quarter-turn branch and the weighted minus-eighth-turn branch conserve the heading. -/
theorem normal_split : normal 0 = normal 2 + Real.sqrt 2 • normal 7 := by
  apply OctagonPlane.ext <;> norm_num [normal, q] <;>
    nlinarith only [sqrt_two_sq]


private theorem exact_terminal_spoke (a : Bool) :
    spokeOne a = -(linkProfile .one a).at 1 := by
  cases a <;> decide +kernel

/-- At height one the outgoing carrying edge is the reversal of the old-to-fresh spoke. -/
theorem spoke_one (a b : Bool) : spoke 1 a b = -link 1 a := by
  have hs := congrArg evalPoint (exact_terminal_spoke a)
  simp only [evalPoint_neg, ← Profile.eval_at, map_one] at hs
  change (Profile.fixed (spokeOne a)).eval 1 = -(linkProfile .one a).eval 1
  rw [← hs]
  apply OctagonPlane.ext <;> simp [Profile.eval, Profile.fixed, evalPoint, map_zero]


end

end OctagonReconstruction
