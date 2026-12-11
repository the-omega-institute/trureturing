import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Integer certificates for strict polynomial positivity on a closed interval.
The coefficients are stored in ascending order. A fractional linear change
of variables clears the denominator before reducing positivity to signs. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorPositivity

open Polynomial

noncomputable def value (p : List ℤ) (x : ℝ) : ℝ :=
  (ofCoeffList p).eval₂ (Int.castRingHom ℝ) x

@[simp] theorem value_nil (x : ℝ) : value [] x = 0 := by simp [value]

@[simp] theorem value_cons (c : ℤ) (p : List ℤ) (x : ℝ) :
    value (c :: p) x = c + x * value p x := by
  simp only [value, ofCoeffList_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]; rfl

def add (p q : List ℤ) : List ℤ :=
  List.zipWithAll (fun a b => a.getD 0 + b.getD 0) p q

def sub (p q : List ℤ) : List ℤ :=
  List.zipWithAll (fun a b => a.getD 0 - b.getD 0) p q

def scale (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

@[simp] theorem value_add (p q : List ℤ) (x : ℝ) :
    value (add p q) x = value p x + value q x := by
  simp [value, add, ofCoeffList_zipWithAll_add]

@[simp] theorem value_sub (p q : List ℤ) (x : ℝ) :
    value (sub p q) x = value p x - value q x := by
  simp [value, sub, ofCoeffList_zipWithAll_sub]

@[simp] theorem value_scale (c : ℤ) (p : List ℤ) (x : ℝ) :
    value (scale c p) x = c * value p x := by
  simp only [value, scale, ofCoeffList_map_mul, eval₂_mul, eval₂_C]; rfl

private def mulLinearTail (a b previous : ℤ) : List ℤ → List ℤ
  | [] => [b * previous]
  | c :: p => (a * c + b * previous) :: mulLinearTail a b c p

private def mulLinear (a b : ℤ) (p : List ℤ) : List ℤ :=
  if b = 0 then scale a p
  else if a = 0 then 0 :: scale b p
  else match p with
    | [] => []
    | c :: rest => (a * c) :: mulLinearTail a b c rest

private theorem value_mulLinearTail (a b previous : ℤ) (p : List ℤ) (x : ℝ) :
    value (mulLinearTail a b previous p) x = b * previous + (a + b * x) * value p x := by
  induction p generalizing previous with
  | nil => simp [mulLinearTail]
  | cons c p ih =>
    simp only [mulLinearTail, value_cons, Int.cast_add, Int.cast_mul, ih]
    ring

@[simp] private theorem value_mulLinear (a b : ℤ) (p : List ℤ) (x : ℝ) :
    value (mulLinear a b p) x = (a + b * x) * value p x := by
  by_cases hb : b = 0
  · simp [mulLinear, hb]
  by_cases ha : a = 0
  · simp [mulLinear, hb, ha]
    ring
  cases p with
  | nil => simp [mulLinear, hb, ha]
  | cons c p =>
    simp only [mulLinear, hb, ha, ite_false, value_cons, Int.cast_mul, value_mulLinearTail]
    ring

/-- For a coefficient list of length `n+1`, return the coefficients after
substitution of `(a+bX)/(c+dX)` and multiplication by `(c+dX)^n` along
with the coefficients of the clearing factor. -/
private def transform (a b c d : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | [v] => ([v], [1])
  | v :: w :: rest =>
    let (tail, power) := transform a b c d (w :: rest)
    let nextPower := mulLinear c d power
    (add (scale v nextPower) (mulLinear a b tail), nextPower)

private theorem value_transform (a b c d : ℤ) (p : List ℤ) (x : ℝ)
    (h : (c : ℝ) + d * x ≠ 0) :
    value (transform a b c d p).1 x =
        ((c : ℝ) + d * x) ^ (p.length - 1) *
          value p ((a + b * x) / (c + d * x)) ∧
      value (transform a b c d p).2 x = ((c : ℝ) + d * x) ^ (p.length - 1) := by
  induction p with
  | nil => simp [transform]
  | cons v p ih =>
    cases p with
    | nil => simp [transform]
    | cons w rest =>
      simp only [transform, value_add, value_scale, value_mulLinear, ih.1, ih.2,
        List.length_cons, Nat.add_sub_cancel, pow_succ, value_cons]
      constructor
      · field_simp
      · ring

private def positiveCoeffs (p : List ℤ) : Bool :=
  (decide (0 < p.headD 0)) && p.all (fun c => decide (0 ≤ c))

private theorem value_nonneg (p : List ℤ) {x : ℝ} (hx : 0 ≤ x)
    (hp : ∀ c ∈ p, 0 ≤ c) : 0 ≤ value p x := by
  induction p with
  | nil => simp
  | cons c p ih =>
    have hc : 0 ≤ (c : ℝ) := by exact_mod_cast hp c (by simp)
    simpa only [value_cons] using
      add_nonneg hc (mul_nonneg hx (ih fun v hv => hp v (by simp [hv])))

private theorem positiveCoeffs_sound {p : List ℤ} (h : positiveCoeffs p = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 < value p x := by
  cases p with
  | nil => simp [positiveCoeffs] at h
  | cons c p =>
    simp only [positiveCoeffs, List.headD_cons, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    have hc : 0 < (c : ℝ) := by exact_mod_cast (of_decide_eq_true h.1)
    rw [value_cons]
    exact add_pos_of_pos_of_nonneg hc
      (mul_nonneg hx (value_nonneg p hx fun v hv => h.2 v (by simp [hv])))

/-- Try sign certification, bisecting the underlying interval at most
`fuel` times along any path. In the ray coordinate the two maps are
`x ↦ x/(2+x)` and `x ↦ 1+2x`. -/
private def checkRay : ℕ → List ℤ → Bool
  | 0, p => positiveCoeffs p
  | fuel + 1, p => positiveCoeffs p ||
      (checkRay fuel (transform 0 1 2 1 p).1 && checkRay fuel (transform 1 2 1 0 p).1)

private theorem checkRay_sound {fuel : ℕ} {p : List ℤ} (h : checkRay fuel p = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 < value p x := by
  induction fuel generalizing p x with
  | zero => exact positiveCoeffs_sound h hx
  | succ fuel ih =>
    simp only [checkRay, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact positiveCoeffs_sound h hx
    by_cases hx' : x < 1
    · let y := 2*x/(1-x)
      have hy : 0 ≤ y := div_nonneg (by positivity) (by linarith)
      have hd : 0 < 2 + y := by linarith
      have hh := ih hl hy
      rw [(value_transform 0 1 2 1 p y (by push_cast; linarith)).1] at hh
      simp only [Int.cast_ofNat, Int.cast_one, Int.cast_zero, one_mul, zero_add] at hh
      have he : y / (2 + y) = x := by
        dsimp [y]
        field_simp [ne_of_gt (sub_pos.mpr hx')]
        ring
      rw [he] at hh
      exact (mul_pos_iff_of_pos_left (pow_pos hd _)).mp hh
    · let y := (x-1)/2
      have hy : 0 ≤ y := by dsimp [y]; linarith
      have hh := ih hr hy
      rw [(value_transform 1 2 1 0 p y (by simp)).1] at hh
      simp only [Int.cast_ofNat, Int.cast_one, Int.cast_zero, zero_mul, add_zero,
        one_pow, one_mul, div_one] at hh
      rwa [show 1 + 2*y = x by dsimp [y]; ring] at hh

/-- Cover `[-1,1)` by the ray transform and check the remaining endpoint
by evaluating the original polynomial at one. -/
def check (fuel : ℕ) (p : List ℤ) : Bool :=
  decide (0 < p.sum) && checkRay fuel (transform (-1) 1 1 1 p).1

private theorem value_one (p : List ℤ) : value p 1 = (p.sum : ℝ) := by
  induction p with
  | nil => simp
  | cons c p ih => simp [ih]

/-- An accepted certificate proves strict positivity including both endpoints. -/
theorem check_sound {fuel : ℕ} {p : List ℤ} (h : check fuel p = true)
    {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : 0 < value p x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases hx.2.eq_or_lt with rfl | hx'
  · rw [value_one]
    exact_mod_cast h.1
  let y := (1+x)/(1-x)
  have hy : 0 ≤ y := div_nonneg (by linarith [hx.1]) (by linarith)
  have hd : 0 < 1 + y := by linarith
  have hh := checkRay_sound h.2 hy
  rw [(value_transform (-1) 1 1 1 p y (by push_cast; linarith)).1] at hh
  simp only [Int.cast_neg, Int.cast_one, one_mul] at hh
  have he : (-1 + y) / (1 + y) = x := by
    dsimp [y]
    field_simp [ne_of_gt (sub_pos.mpr hx')]
    ring
  rw [he] at hh
  exact (mul_pos_iff_of_pos_left (pow_pos hd _)).mp hh

private def mass (p : List ℤ) : ℤ := (p.map abs).sum

private theorem mass_nonneg (p : List ℤ) : 0 ≤ mass p := by
  induction p with
  | nil => simp [mass]
  | cons c p ih => exact add_nonneg (abs_nonneg c) ih

private theorem mass_mem (p : List ℤ) {v : ℤ} (hv : v ∈ p) : |v| ≤ mass p := by
  induction p with
  | nil => simp at hv
  | cons c p ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_add_of_nonneg_right (mass_nonneg p)
    · exact (ih hv).trans (le_add_of_nonneg_left (abs_nonneg c))

private theorem mass_add (p q : List ℤ) : mass (add p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [mass, add, List.nil_zipWithAll]
  | cons c p ih =>
    cases q with
    | nil => simp [mass, add, List.zipWithAll_nil]
    | cons d q =>
      simpa only [add, mass, List.zipWithAll_cons_cons, Option.getD_some, List.map_cons,
        List.sum_cons, add_add_add_comm] using add_le_add (abs_add_le c d) (ih q)

private theorem mass_scale (c : ℤ) (p : List ℤ) :
    mass (scale c p) = |c| * mass p := by
  induction p with
  | nil => simp [scale, mass]
  | cons v p ih =>
    change |c*v| + mass (scale c p) = |c| * (|v| + mass p)
    rw [ih, abs_mul, mul_add]

private theorem mass_mulLinearTail (a b previous : ℤ) (p : List ℤ) :
    mass (mulLinearTail a b previous p) ≤ |b| * |previous| + (|a| + |b|) * mass p := by
  induction p generalizing previous with
  | nil => simp [mass, mulLinearTail, abs_mul]
  | cons v p ih =>
    change |a*v+b*previous| + mass (mulLinearTail a b v p) ≤
      |b| * |previous| + (|a| + |b|) * (|v| + mass p)
    have h := add_le_add (abs_add_le (a*v) (b*previous)) (ih v)
    simp only [abs_mul] at h
    linarith only [h]

private theorem mass_mulLinear (a b : ℤ) (p : List ℤ) :
    mass (mulLinear a b p) ≤ (|a| + |b|) * mass p := by
  by_cases hb : b = 0
  · simp [mulLinear, hb, mass_scale]
  by_cases ha : a = 0
  · simp only [mulLinear, hb, ha, ite_false, ite_true]
    change |(0 : ℤ)| + mass (scale b p) ≤ (|0| + |b|) * mass p
    simp [mass_scale]
  cases p with
  | nil => simp [mulLinear, hb, ha, mass]
  | cons v p =>
    simp only [mulLinear, hb, ha, ite_false]
    change |a*v| + mass (mulLinearTail a b v p) ≤ (|a| + |b|) * (|v| + mass p)
    rw [abs_mul]
    linarith only [mass_mulLinearTail a b v p]

private theorem mass_transform (a b c d : ℤ) (p : List ℤ) {m : ℤ}
    (hm : 0 ≤ m) (hab : |a| + |b| ≤ m) (hcd : |c| + |d| ≤ m) :
    mass (transform a b c d p).1 ≤ mass p * m^(p.length - 1) ∧
      mass (transform a b c d p).2 ≤ m^(p.length - 1) := by
  induction p with
  | nil => simp [transform, mass]
  | cons v p ih =>
    cases p with
    | nil => simp [transform, mass]
    | cons w rest =>
      let R := transform a b c d (w :: rest)
      let P := mulLinear c d R.2
      have hP : mass P ≤ m * m ^ rest.length := calc
        _ ≤ (|c| + |d|) * mass R.2 := mass_mulLinear _ _ _
        _ ≤ m * mass R.2 := mul_le_mul_of_nonneg_right hcd (mass_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using ih.2) hm
      have hR : mass (mulLinear a b R.1) ≤ m * (mass (w :: rest) * m ^ rest.length) := calc
        _ ≤ (|a| + |b|) * mass R.1 := mass_mulLinear _ _ _
        _ ≤ m * mass R.1 := mul_le_mul_of_nonneg_right hab (mass_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using ih.1) hm
      constructor
      · change mass (add (scale v P) (mulLinear a b R.1)) ≤
          mass (v :: w :: rest) * m^(rest.length + 1)
        calc
          _ ≤ mass (scale v P) + mass (mulLinear a b R.1) := mass_add _ _
          _ ≤ |v| * (m * m ^ rest.length) + m * (mass (w :: rest) * m ^ rest.length) := by
            rw [mass_scale]
            exact add_le_add (mul_le_mul_of_nonneg_left hP (abs_nonneg _)) hR
          _ = _ := by
            change _ = (|v| + mass (w :: rest)) * m^(rest.length + 1)
            rw [pow_succ]
            ring
      · simpa only [transform, List.length_cons, Nat.add_sub_cancel, pow_succ, mul_comm]
          using hP

private def intValue (p : List ℤ) (x : ℤ) : ℤ :=
  p.foldr (fun c s => c + x*s) 0

private theorem cast_intValue (p : List ℤ) (x : ℤ) : (intValue p x : ℝ) = value p x := by
  induction p with
  | nil => simp [intValue]
  | cons c p ih =>
    change (↑(c + x * intValue p x) : ℝ) = value (c :: p) x
    simp [ih]

/-- Evaluate the homogeneous substitution at one integer directly. -/
private def transformAt (num den : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | [v] => (v, 1)
  | v :: w :: rest =>
    let (tail, power) := transformAt num den (w :: rest)
    let nextPower := den * power
    (v * nextPower + num * tail, nextPower)

private theorem transformAt_correct (a b c d : ℤ) (p : List ℤ) (x : ℤ) :
    (transformAt (a+b*x) (c+d*x) p).1 = intValue (transform a b c d p).1 x ∧
    (transformAt (a+b*x) (c+d*x) p).2 = intValue (transform a b c d p).2 x := by
  induction p with
  | nil => simp [transformAt, transform, intValue]
  | cons v p ih =>
    cases p with
    | nil => simp [transformAt, transform, intValue]
    | cons w p =>
      constructor <;> apply Int.cast_injective (α := ℝ)
      · simp only [transformAt, transform, ih.1, ih.2, Int.cast_add, Int.cast_mul,
          cast_intValue, value_add, value_scale, value_mulLinear]
      · simp only [transformAt, transform, ih.2, Int.cast_add, Int.cast_mul, cast_intValue,
          value_mulLinear]

private def checkDigits (base limit : ℤ) : ℕ → ℤ → Bool
  | 0, n => decide (n = 0)
  | fuel + 1, n => decide (n % base < limit) && checkDigits base limit fuel (n / base)

private theorem intValue_mod_div (c base : ℤ) (p : List ℤ) (hb : 0 < base)
    (hc : 0 ≤ c) (hlt : c < base) :
    intValue (c :: p) base % base = c ∧ intValue (c :: p) base / base = intValue p base := by
  change (c + base * intValue p base) % base = c ∧
    (c + base * intValue p base) / base = intValue p base
  rw [Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hb.ne',
    Int.emod_eq_of_lt hc hlt, Int.ediv_eq_zero_of_lt hc hlt, zero_add]
  exact ⟨rfl, rfl⟩

private theorem checkDigits_sound (base limit : ℤ) (fuel : ℕ) (p : List ℤ)
    (hb : 0 < limit) (he : base = 2 * limit)
    (hcoeff : ∀ c ∈ p, |c| < limit)
    (h : checkDigits base limit fuel (intValue p base) = true) :
    ∀ c ∈ p, 0 ≤ c := by
  induction fuel generalizing p with
  | zero =>
    -- A zero packed value cannot have a nonzero leading digit in the balanced range.
    simp only [checkDigits, decide_eq_true_eq] at h
    induction p with
    | nil => simp
    | cons c p ih =>
      have hc := abs_lt.mp (hcoeff c (by simp))
      have hb' : 0 < base := by omega
      have hcur : c + base * intValue p base = 0 := h
      have hmod := congrArg (· % base) hcur
      rw [Int.add_mul_emod_self_left, Int.zero_emod] at hmod
      have hzero : c = 0 := by
        by_cases hn : 0 ≤ c
        · rwa [Int.emod_eq_of_lt hn (by omega)] at hmod
        · have hn' : 0 ≤ c + base := by omega
          have hb'' : c + base < base := by omega
          have hh : (c + base) % base = c % base := by
            simpa using Int.add_mul_emod_self_left c base 1
          rw [Int.emod_eq_of_lt hn' hb'', hmod] at hh
          omega
      have hp : intValue p base = 0 := by
        rw [hzero, zero_add, mul_eq_zero] at hcur
        exact hcur.resolve_left hb'.ne'
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · exact ih (fun v hv => hcoeff v (List.mem_cons_of_mem _ hv)) hp v hv
  | succ fuel ih =>
    cases p with
    | nil => simp
    | cons c p =>
      simp only [checkDigits, Bool.and_eq_true, decide_eq_true_eq] at h
      have hc := abs_lt.mp (hcoeff c (by simp))
      have hb' : 0 < base := by omega
      have hzero : 0 ≤ c := by
        by_contra! hn
        have hmod : intValue (c :: p) base % base = c % base := by
          change (c + base * intValue p base) % base = _
          exact Int.add_mul_emod_self_left _ _ _
        have hh : (c + base) % base = c % base := by
          simpa using Int.add_mul_emod_self_left c base 1
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at hh
        omega
      have hdiv := (intValue_mod_div c base p hb' hzero (by omega)).2
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hzero
      · exact ih p (fun v hv => hcoeff v (List.mem_cons_of_mem _ hv)) (hdiv ▸ h.2) v hv

/-- Certificate for a rational cell: the transformed polynomial has nonnegative
coefficients and a strictly positive constant. The balanced radix bound
guarantees that inspecting the digits reconstructs their signs exactly. -/
private def checkCell (p : List ℤ) (s a b : ℤ) : Bool :=
  let m := max (|a| + |b|) (|s| + |s|)
  let limit := mass p * m^(p.length - 1) + 1
  let base := 2 * limit
  let encoded := (transformAt (a+b*base) (s+s*base) p).1
  decide (0 < encoded % base) && checkDigits base limit p.length encoded

private theorem checkCell_sound {p : List ℤ} {s a b : ℤ}
    (h : checkCell p s a b = true) (hs : 0 < s)
    {x : ℝ} (hl : (a : ℝ) ≤ s*x) (hr : (s : ℝ)*x < b) : 0 < value p x := by
  let q := (transform a b s s p).1
  let m := max (|a| + |b|) (|s| + |s|)
  let limit := mass p * m^(p.length - 1) + 1
  let base := 2 * limit
  have hm : 0 ≤ m := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_max_left _ _)
  have hlim : 0 < limit :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mass_nonneg _) (pow_nonneg hm _)) (by decide)
  have hmass := (mass_transform a b s s p hm (le_max_left _ _) (le_max_right _ _)).1
  have hcoeff (v : ℤ) (hv : v ∈ q) : |v| < limit := by
    have h := (mass_mem q hv).trans hmass
    dsimp [limit]
    omega
  change (decide (0 < (transformAt (a+b*base) (s+s*base) p).1 % base) &&
    checkDigits base limit p.length (transformAt (a+b*base) (s+s*base) p).1) = true at h
  rw [(transformAt_correct a b s s p base).1] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hnonneg := checkDigits_sound base limit p.length q hlim rfl hcoeff h.2
  have hq : positiveCoeffs q = true := by
    cases hq : q with
    | nil =>
      have hh := h.1
      change 0 < intValue q base % base at hh
      simp [hq, intValue] at hh
    | cons v q' =>
      have hn := hnonneg v (by simp [hq])
      have ha := abs_lt.mp (hcoeff v (by simp [hq]))
      have hmod := (intValue_mod_div v base q' (by dsimp [base]; omega) hn
        (by dsimp [base]; omega)).1
      have hh := h.1
      change 0 < intValue q base % base at hh
      rw [hq, hmod] at hh
      simp only [positiveCoeffs, List.headD_cons, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true]
      exact ⟨decide_eq_true hh, fun v hv => hnonneg v (by simpa [hq] using hv)⟩
  let y := ((s : ℝ)*x-a)/(b-(s : ℝ)*x)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)
  have hsy : 0 < (s : ℝ) + s*y :=
    add_pos_of_pos_of_nonneg (by exact_mod_cast hs) (mul_nonneg (by exact_mod_cast hs.le) hy)
  have hh := positiveCoeffs_sound hq hy
  change 0 < value (transform a b s s p).1 y at hh
  rw [(value_transform a b s s p y hsy.ne').1] at hh
  have he : ((a : ℝ) + b*y)/(s+s*y) = x := by
    apply (div_eq_iff hsy.ne').mpr
    dsimp [y]
    field_simp [ne_of_gt (sub_pos.mpr hr)]
    ring
  rw [he] at hh
  exact (mul_pos_iff_of_pos_left (pow_pos hsy _)).mp hh

private def checkIntervals (p : List ℤ) (s : ℤ) : ℤ → List ℤ → Bool
  | a, [] => decide (a = s)
  | a, b :: rest =>
    decide (a < b) && checkCell p s a b && checkIntervals p s b rest

private theorem checkIntervals_sound {p : List ℤ} {s a : ℤ} {bs : List ℤ}
    (h : checkIntervals p s a bs = true) (hs : 0 < s)
    {x : ℝ} (ha : (a : ℝ) ≤ s*x) (hx : x < 1) : 0 < value p x := by
  induction bs generalizing a with
  | nil =>
    simp only [checkIntervals, decide_eq_true_eq] at h
    rw [h] at ha
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    nlinarith only [mul_lt_mul_of_pos_left hx hs', ha]
  | cons b bs ih =>
    simp only [checkIntervals, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hb : (s : ℝ)*x < b
    · exact checkCell_sound h.1.2 hs ha hb
    · exact ih h.2 (le_of_not_gt hb)

/-- Verify a partition of `[-1,1]` given by successive right endpoints over a
common positive denominator. -/
def checkPartition (p : List ℤ) (s : ℤ) (bs : List ℤ) : Bool :=
  decide (0 < s) && decide (0 < p.sum) && checkIntervals p s (-s) bs

theorem checkPartition_sound {p : List ℤ} {s : ℤ} {bs : List ℤ}
    (h : checkPartition p s bs = true) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : 0 < value p x := by
  simp only [checkPartition, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases hx.2.eq_or_lt with rfl | hx'
  · rw [value_one]
    exact_mod_cast h.1.2
  have hs : 0 < (s : ℝ) := by exact_mod_cast h.1.1
  apply checkIntervals_sound h.2 h.1.1 _ hx'
  exact_mod_cast (show -(s : ℝ) ≤ s*x by simpa using mul_le_mul_of_nonneg_left hx.1 hs.le)

end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorPositivity
