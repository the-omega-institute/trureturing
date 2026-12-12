/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapSupercriticalDeterminant
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapAnchorRadial.fixed_cap_anchor_global_infimum; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapSupercriticalDeterminant.cleared_determinant_pos
   digest: Exact determinant positivity for the two supercritical depth regimes. -/

import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSupercriticalDeterminant

structure RootCoefficient where
  constant : ℤ
  linear : ℤ
  quadratic : ℤ
  deriving DecidableEq

namespace RootCoefficient

def value (coef : RootCoefficient) (root : ℝ) : ℝ :=
  coef.constant + coef.linear * root + coef.quadratic * root^2

def add (a b : RootCoefficient) : RootCoefficient :=
  ⟨a.constant + b.constant, a.linear + b.linear, a.quadratic + b.quadratic⟩

def neg (a : RootCoefficient) : RootCoefficient :=
  ⟨-a.constant, -a.linear, -a.quadratic⟩

def mul (a b : RootCoefficient) : RootCoefficient :=
  let cubic := a.linear*b.quadratic + a.quadratic*b.linear
  let quartic := a.quadratic*b.quadratic
  ⟨a.constant*b.constant + 23040*cubic + 1221120*quartic,
   a.constant*b.linear + a.linear*b.constant - 1824*cubic - 73632*quartic,
   a.constant*b.quadratic + a.linear*b.linear + a.quadratic*b.constant + 53*cubic + 985*quartic⟩

@[simp] private theorem value_add (a b : RootCoefficient) (root : ℝ) :
    (add a b).value root = a.value root + b.value root := by
  simp [add, value]
  ring

@[simp] private theorem value_neg (a : RootCoefficient) (root : ℝ) :
    (neg a).value root = -a.value root := by
  simp [neg, value]
  ring

private theorem value_mul (a b : RootCoefficient) {root : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040) :
    (mul a b).value root = a.value root * b.value root := by
  have hFourth : root^4 = 985*root^2 - 73632*root + 1221120 := by
    linear_combination hRoot * (root + 53)
  simp [mul, value]
  linear_combination
    -(a.linear*b.quadratic + a.quadratic*b.linear : ℝ)*hRoot
    -(a.quadratic*b.quadratic : ℝ)*hFourth

end RootCoefficient

structure Term where
  firstPower : ℕ
  secondPower : ℕ
  coefficient : RootCoefficient

def Term.value (term : Term) (root r s : ℝ) : ℝ :=
  term.coefficient.value root * r^term.firstPower * s^term.secondPower

def Term.mul (a b : Term) : Term :=
  ⟨a.firstPower + b.firstPower, a.secondPower + b.secondPower,
    a.coefficient.mul b.coefficient⟩

private theorem Term.value_mul (a b : Term) {root r s : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040) :
    (a.mul b).value root r s = a.value root r s * b.value root r s := by
  simp [Term.mul, value, RootCoefficient.value_mul _ _ hRoot, pow_add]
  ring

def value (table : List Term) (root r s : ℝ) : ℝ :=
  (table.map fun term => term.value root r s).sum

@[simp] private theorem value_nil (root r s : ℝ) : value [] root r s = 0 := rfl

@[simp] private theorem value_cons (term : Term) (terms : List Term) (root r s : ℝ) :
    value (term :: terms) root r s = term.value root r s + value terms root r s := rfl

def insert (term : Term) : List Term → List Term
  | [] => [term]
  | head :: tail =>
    if term.firstPower = head.firstPower ∧ term.secondPower = head.secondPower then
      {head with coefficient := term.coefficient.add head.coefficient} :: tail
    else if term.firstPower < head.firstPower ∨
      (term.firstPower = head.firstPower ∧ term.secondPower < head.secondPower) then
      term :: head :: tail
    else head :: insert term tail

private theorem value_insert (term : Term) (terms : List Term) (root r s : ℝ) :
    value (insert term terms) root r s = term.value root r s + value terms root r s := by
  induction terms with
  | nil => simp [insert]
  | cons head tail ih =>
    simp only [insert]
    split
    · rename_i powers
      simp [Term.value, powers.1, powers.2]
      ring
    · split
      · rfl
      · rw [value_cons, ih, value_cons]
        ring

def add (a b : List Term) : List Term := a.foldr insert b

private theorem value_add (a b : List Term) (root r s : ℝ) :
    value (add a b) root r s = value a root r s + value b root r s := by
  induction a with
  | nil => simp [add]
  | cons head tail ih =>
    simp only [add, List.foldr_cons] at ih ⊢
    simp only [value_insert, ih, value_cons, add_assoc]

private theorem value_scaleTerm (a : Term) (terms : List Term) {root r s : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040) :
    value (terms.map a.mul) root r s = a.value root r s * value terms root r s := by
  induction terms with
  | nil => simp
  | cons head tail ih =>
    simp only [List.map_cons, value_cons, Term.value_mul _ _ hRoot, ih, mul_add]

def mul (a b : List Term) : List Term :=
  a.foldr (fun term acc => add (b.map term.mul) acc) []

private theorem value_mul (a b : List Term) {root r s : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040) :
    value (mul a b) root r s = value a root r s * value b root r s := by
  induction a with
  | nil => simp [mul]
  | cons head tail ih =>
    simp only [mul, List.foldr_cons] at ih ⊢
    simp only [value_add, value_scaleTerm _ _ hRoot, ih, value_cons, add_mul]

structure SparsePolynomial where
  terms : List Term

namespace SparsePolynomial

def constant (n : ℤ) : SparsePolynomial := ⟨[⟨0, 0, ⟨n,0,0⟩⟩]⟩

def root : SparsePolynomial := ⟨[⟨0, 0, ⟨0,1,0⟩⟩]⟩
def first : SparsePolynomial := ⟨[⟨1, 0, ⟨1,0,0⟩⟩]⟩
def second : SparsePolynomial := ⟨[⟨0, 1, ⟨1,0,0⟩⟩]⟩

instance (n : ℕ) : OfNat SparsePolynomial n := ⟨constant n⟩
instance : Add SparsePolynomial := ⟨fun a b => ⟨add a.terms b.terms⟩⟩
instance : Mul SparsePolynomial := ⟨fun a b => ⟨mul a.terms b.terms⟩⟩
instance : Neg SparsePolynomial := ⟨fun a => ⟨a.terms.map fun x =>
  {x with coefficient := x.coefficient.neg}⟩⟩
instance : Sub SparsePolynomial := ⟨fun a b => a + -b⟩

def pow (a : SparsePolynomial) : ℕ → SparsePolynomial
  | 0 => 1
  | n+1 => pow a n * a

instance : Pow SparsePolynomial ℕ := ⟨pow⟩

def value (p : SparsePolynomial) (root r s : ℝ) : ℝ :=
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSupercriticalDeterminant.value p.terms root r s

@[simp] private theorem value_ofNat (n : ℕ) (root r s : ℝ) :
    (OfNat.ofNat n : SparsePolynomial).value root r s = n := by
  change D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSupercriticalDeterminant.value [⟨0,0,⟨(n : ℤ),0,0⟩⟩] root r s = _
  simp [Term.value, RootCoefficient.value]

@[simp] private theorem root_value (z r s : ℝ) : root.value z r s = z := by
  simp [root, value, Term.value, RootCoefficient.value]

@[simp] private theorem first_value (z r s : ℝ) : first.value z r s = r := by
  simp [first, value, Term.value, RootCoefficient.value]

@[simp] private theorem second_value (z r s : ℝ) : second.value z r s = s := by
  simp [second, value, Term.value, RootCoefficient.value]

@[simp] private theorem add_value (a b : SparsePolynomial) (z r s : ℝ) :
    (a + b).value z r s = a.value z r s + b.value z r s :=
  value_add a.terms b.terms z r s

@[simp] private theorem mul_value (a b : SparsePolynomial) {z r s : ℝ}
    (hz : z^3 = 53*z^2 - 1824*z + 23040) :
    (a * b).value z r s = a.value z r s * b.value z r s :=
  value_mul a.terms b.terms hz

@[simp] private theorem neg_value (a : SparsePolynomial) (z r s : ℝ) :
    (-a).value z r s = -a.value z r s := by
  rcases a with ⟨a⟩
  change D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSupercriticalDeterminant.value
    (a.map fun x => {x with coefficient := x.coefficient.neg}) z r s =
    -D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSupercriticalDeterminant.value a z r s
  induction a with
  | nil => simp
  | cons head tail ih =>
    simp [ih, Term.value, add_comm]

@[simp] private theorem sub_value (a b : SparsePolynomial) (z r s : ℝ) :
    (a - b).value z r s = a.value z r s - b.value z r s := by
  change (a + -b).value z r s = _
  rw [add_value, neg_value, sub_eq_add_neg]

@[simp] private theorem pow_value (a : SparsePolynomial) (n : ℕ) {z r s : ℝ}
    (hz : z^3 = 53*z^2 - 1824*z + 23040) :
    (a ^ n).value z r s = a.value z r s ^ n := by
  induction n with
  | zero =>
    change (1 : SparsePolynomial).value z r s = _
    rw [pow_zero]
    exact (value_ofNat 1 z r s).trans Nat.cast_one
  | succ n ih =>
    change ((a ^ n) * a).value z r s = _
    rw [mul_value _ _ hz, ih, pow_succ]

end SparsePolynomial

open SparsePolynomial in
def determinant (above : Bool) : SparsePolynomial :=
  let Y := 24 * (1 + first)
  let Z := 1 + second
  let V := 1 + 2 * second
  let X := if above then root + 24 * first else root
  let L := Y - X
  let K := (24 - root) * root^5
  let Q := (8 * 24^2 - 7 * 24 * root + 6 * root^2) * 24^4
  let s := second
  let mean := 6*X^4*(s^4*Z^2+6*s^2*Z^4+Z^6)
    + X^3*Y*(s^6-22*s^4*Z^2-99*s^2*Z^4-24*Z^6)
    + X^2*Y^2*(18*s^4*Z^2+108*s^2*Z^4+66*Z^6)
    + X*Y^3*(-s^4*Z^2-74*s^2*Z^4-69*Z^6)
    + 24*Y^4*(s^2*Z^4+Z^6)
  let mixed := 24*X^3*(s^3*Z^2+s*Z^4)
    + X^2*Y*(-s^5-42*s^3*Z^2-53*s*Z^4)
    + X*Y^2*(20*s^3*Z^2+76*s*Z^4)
    - Y^3*(8*s^3*Z^2+40*s*Z^4)
  let gap := 6*X^2*(s^4+6*s^2*Z^2+Z^4)
    - X*Y*(3*s^4+38*s^2*Z^2+7*Z^4)
    + Y^2*(40*s^2*Z^2+8*Z^4)
  let A := K*Y^4*Z^2*mean-Q*X^5*L^3*V^4
  let D := K*Y^4*Z^4*gap-Q*X^5*L*V^4
  let B := K*Y^4*Z^3*mixed
  A*D-B^2

private def lowerFactor (a : ℤ) (lo hi : ℚ) : ℚ :=
  a * if 0 ≤ a then lo else hi

private theorem lowerFactor_le {a : ℤ} {lo hi : ℚ} {x : ℝ}
    (hl : (lo : ℝ) ≤ x) (hh : x ≤ hi) : (lowerFactor a lo hi : ℝ) ≤ a * x := by
  unfold lowerFactor
  rw [Rat.cast_mul, Rat.cast_intCast]
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast ha)
  · exact mul_le_mul_of_nonpos_left hh (by exact_mod_cast le_of_not_ge ha)

private def lo : ℚ := 24 * (1379505617481 / 1677721600000)
private def hi : ℚ := 24 * (689752808741 / 838860800000)

def lower (coef : RootCoefficient) : ℚ :=
  coef.constant + lowerFactor coef.linear lo hi + lowerFactor coef.quadratic (lo^2) (hi^2)

private theorem lower_le (coef : RootCoefficient) {x : ℝ} (hl : (lo : ℝ) ≤ x)
    (hh : x ≤ hi) : (lower coef : ℝ) ≤ coef.value x := by
  have hlo : (0 : ℝ) ≤ lo := by norm_num [lo]
  have hslo : ((lo^2 : ℚ) : ℝ) ≤ x^2 := by
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ hlo hl _
  have hshi : x^2 ≤ ((hi^2 : ℚ) : ℝ) := by
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ (hlo.trans hl) hh _
  unfold lower RootCoefficient.value
  push_cast
  exact add_le_add (add_le_add le_rfl (lowerFactor_le hl hh)) (lowerFactor_le hslo hshi)

def check (above : Bool) : Bool :=
  let terms := (determinant above).terms
  terms.all (fun term => decide (0 ≤ lower term.coefficient)) &&
    terms.any (fun term => decide (term.firstPower = 0 ∧ 0 < lower term.coefficient))

private theorem value_pos_of_witness (terms : List Term) {x r s : ℝ}
    (hAll : ∀ term ∈ terms, 0 ≤ term.value x r s)
    (hOne : ∃ term ∈ terms, 0 < term.value x r s) : 0 < value terms x r s := by
  induction terms with
  | nil => simp at hOne
  | cons term terms ih =>
    have ht : 0 ≤ term.value x r s := hAll term (by simp)
    have hTail : ∀ t ∈ terms, 0 ≤ t.value x r s :=
      fun t ht => hAll t (List.mem_cons_of_mem _ ht)
    obtain ⟨w, hw, hwpos⟩ := hOne
    rw [value_cons]
    rcases List.mem_cons.mp hw with h | h
    · subst w
      exact add_pos_of_pos_of_nonneg hwpos (List.sum_nonneg fun a ha => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
        exact hTail t ht)
    · exact add_pos_of_nonneg_of_pos ht (ih hTail ⟨w, h, hwpos⟩)

private theorem checked_terms_pos (terms : List Term) {x r s : ℝ}
    (h : (terms.all (fun term => decide (0 ≤ lower term.coefficient)) &&
      terms.any (fun term => decide (term.firstPower = 0 ∧ 0 < lower term.coefficient))) = true)
    (hl : (lo : ℝ) ≤ x) (hh : x ≤ hi) (hr : 0 ≤ r) (hs : 0 < s) :
    0 < value terms x r s := by
  have both := Bool.and_eq_true_iff.mp h
  have ht := List.all_eq_true.mp both.1
  obtain ⟨w, hw, hWitness⟩ := List.any_eq_true.mp both.2
  apply value_pos_of_witness
  · intro t htMem
    have hc : (0 : ℝ) ≤ lower t.coefficient := by
      exact_mod_cast of_decide_eq_true (ht t htMem)
    have hVal := hc.trans (lower_le t.coefficient hl hh)
    exact mul_nonneg (mul_nonneg hVal (pow_nonneg hr _)) (pow_nonneg hs.le _)
  · refine ⟨w, hw, ?_⟩
    obtain ⟨hPow, hLower⟩ : w.firstPower = 0 ∧ 0 < lower w.coefficient :=
      of_decide_eq_true hWitness
    have hc : (0 : ℝ) < lower w.coefficient := by exact_mod_cast hLower
    unfold Term.value
    rw [hPow, pow_zero, mul_one]
    exact mul_pos (hc.trans_le (lower_le w.coefficient hl hh)) (pow_pos hs _)

private theorem determinant_eval_pos {above : Bool} {x r s : ℝ}
    (h : check above = true) (hl : (lo : ℝ) ≤ x) (hh : x ≤ hi)
    (hr : 0 ≤ r) (hs : 0 < s) : 0 < (determinant above).value x r s :=
  checked_terms_pos (determinant above).terms h hl hh hr hs

def clearedDeterminant (above : Bool) (root r s : ℝ) : ℝ :=
  let Y := 24 * (1 + r)
  let Z := 1 + s
  let V := 1 + 2 * s
  let X := if above then root + 24 * r else root
  let L := Y - X
  let K := (24 - root) * root^5
  let Q := (8 * 24^2 - 7 * 24 * root + 6 * root^2) * 24^4
  let mean := 6*X^4*(s^4*Z^2+6*s^2*Z^4+Z^6)
    + X^3*Y*(s^6-22*s^4*Z^2-99*s^2*Z^4-24*Z^6)
    + X^2*Y^2*(18*s^4*Z^2+108*s^2*Z^4+66*Z^6)
    + X*Y^3*(-s^4*Z^2-74*s^2*Z^4-69*Z^6)
    + 24*Y^4*(s^2*Z^4+Z^6)
  let mixed := 24*X^3*(s^3*Z^2+s*Z^4)
    + X^2*Y*(-s^5-42*s^3*Z^2-53*s*Z^4)
    + X*Y^2*(20*s^3*Z^2+76*s*Z^4)
    - Y^3*(8*s^3*Z^2+40*s*Z^4)
  let gap := 6*X^2*(s^4+6*s^2*Z^2+Z^4)
    - X*Y*(3*s^4+38*s^2*Z^2+7*Z^4)
    + Y^2*(40*s^2*Z^2+8*Z^4)
  let A := K*Y^4*Z^2*mean-Q*X^5*L^3*V^4
  let D := K*Y^4*Z^4*gap-Q*X^5*L*V^4
  let B := K*Y^4*Z^3*mixed
  A*D-B^2

set_option maxHeartbeats 800000 in
private theorem verify_determinant (above : Bool) {root r s : ℝ}
    (h : root^3 = 53*root^2 - 1824*root + 23040) :
    (determinant above).value root r s = clearedDeterminant above root r s := by
  cases above <;> simp [determinant, clearedDeterminant, h]
  all_goals norm_num only [SparsePolynomial.value_ofNat,
    SparsePolynomial.value_ofNat 1, SparsePolynomial.value_ofNat 2,
    SparsePolynomial.value_ofNat 3, SparsePolynomial.value_ofNat 6,
    SparsePolynomial.value_ofNat 7, SparsePolynomial.value_ofNat 8,
    SparsePolynomial.value_ofNat 18, SparsePolynomial.value_ofNat 20,
    SparsePolynomial.value_ofNat 22, SparsePolynomial.value_ofNat 24,
    SparsePolynomial.value_ofNat 38, SparsePolynomial.value_ofNat 40,
    SparsePolynomial.value_ofNat 42, SparsePolynomial.value_ofNat 53,
    SparsePolynomial.value_ofNat 66, SparsePolynomial.value_ofNat 69,
    SparsePolynomial.value_ofNat 74, SparsePolynomial.value_ofNat 76,
    SparsePolynomial.value_ofNat 99, SparsePolynomial.value_ofNat 108,
    Nat.cast_ofNat, Nat.cast_one]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem signs_below : check false = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem signs_above : check true = true := by
  decide +kernel

theorem cleared_determinant_pos (above : Bool) {root r s : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040)
    (hl : (lo : ℝ) ≤ root) (hh : root ≤ hi) (hr : 0 ≤ r) (hs : 0 < s) :
    0 < clearedDeterminant above root r s := by
  rw [← verify_determinant above hRoot]
  have hCheck : check above = true := by cases above; exact signs_below; exact signs_above
  exact determinant_eval_pos hCheck hl hh hr hs

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSupercriticalDeterminant
