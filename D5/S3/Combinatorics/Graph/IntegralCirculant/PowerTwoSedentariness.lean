/- GID: D5/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adjacency sedentariness of power-of-two integral circulants. -/

import D5.S3.Arith.RoldanCirculantEnergyP2Q3
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.GraphSpectra

/-! Return amplitudes and the two smallest generator orders of a power-of-two circulant. -/

noncomputable section
open Matrix Finset
open scoped BigOperators Matrix
open D5.S3.Analytic.Certified.FiniteRamanujanDivisorIdentity (ramanujanSum)
open D5.S3.Arith.RoldanCirculantEnergyP2Q3
open D5.S3.Quantum.Dynamics.PolygonalFourierCouplings
  (transform transform_unitary circulant_spectral spectralValue)
open D5.S3.Quantum.Dynamics.CompleteGraphProducts
  (amplitude SedentaryAt phase phase_add phase_norm diag_from_projections)

namespace D5.S3.Combinatorics.Graph.IntegralCirculant.PowerTwoSedentariness

/-- The integral circulant with connection classes specified by proper divisors of the order. -/
def gcdGraph (n : ℕ) [NeZero n] (D : Finset ℕ) (hD : D ⊆ n.properDivisors) :
    SimpleGraph (ZMod n) where
  Adj u v := n.gcd (u - v).val ∈ D
  symm.symm := by
    intro u v huv
    change n.gcd (u - v).val ∈ D at huv
    have h := gcdRow_even n D (u - v)
    rw [neg_sub] at h
    by_contra hvu
    simp [huv, hvu] at h
  loopless := ⟨by
    intro u hu
    change n.gcd (u - u).val ∈ D at hu
    have hh := Nat.mem_properDivisors.mp (hD hu)
    simp at hh⟩

/-- The return amplitude is the average of the Ramanujan eigenvalue phases. -/
theorem return_fourier (n : ℕ) [NeZero n] (D : Finset ℕ)
    (hD : D ⊆ n.properDivisors) (u : ZMod n) (t : ℝ) :
    amplitude (gcdGraph n D hD) u t =
      (∑ j : ZMod n, phase t (∑ d ∈ D, ramanujanSum (n / d) j.val)) / (n : ℂ) := by
  classical
  let b : ZMod n → ℂ := fun k => Complex.ofReal (if n.gcd k.val ∈ D then 1 else 0)
  let A := Matrix.circulant b
  let F := transform n
  let E := spectralValue n b
  have hA : (gcdGraph n D hD).adjMatrix ℂ = A := by
    ext i j
    rw [SimpleGraph.adjMatrix_apply]
    have hp : (gcdGraph n D hD).Adj i j ↔ n.gcd (i - j).val ∈ D := Iff.rfl
    change (if (gcdGraph n D hD).Adj i j then (1 : ℂ) else 0) = b (i - j)
    by_cases h : n.gcd (i - j).val ∈ D <;> simp [b, hp, h]
  have hFF : F * Fᴴ = 1 := transform_unitary n
  have hFF' : Fᴴ * F = 1 := mul_eq_one_comm.mp hFF
  have hFA : F * A = diagonal E * F := circulant_spectral n b
  have hAF : A * Fᴴ = Fᴴ * diagonal E := by
    calc
      _ = Fᴴ * ((F * A) * Fᴴ) := by rw [← mul_assoc, ← mul_assoc, hFF', one_mul]
      _ = _ := by rw [hFA, mul_assoc (diagonal E), hFF, mul_one]
  let P (s : ZMod n) : Matrix (ZMod n) (ZMod n) ℂ := fun i j => Fᴴ i s * F s j
  have hP : ∑ s, P s = 1 := by
    rw [← hFF']
    ext i j
    rw [Matrix.sum_apply, Matrix.mul_apply]
  have hAP (s : ZMod n) : A * P s = E s • P s := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    change (∑ x, A i x * (Fᴴ x s * F s j)) = E s * (Fᴴ i s * F s j)
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← Matrix.mul_apply, hAF, Matrix.mul_diagonal,
      mul_comm (Fᴴ i s)]
  have hdiag (s : ZMod n) : P s u u = (n : ℂ)⁻¹ := by
    change star (F s u) * F s u = _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    simp only [F, transform, norm_div, AddChar.norm_apply, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hs, one_div, inv_pow, hn,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  unfold amplitude
  rw [hA, diag_from_projections A P E hP hAP]
  simp only [hdiag, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show E j = ∑ d ∈ D, ramanujanSum (n / d) j.val from
    gcdRow_dft_ramanujan n D (hD.trans Nat.properDivisors_subset_divisors) j]

private def row (n d j : ℕ) : ℤ :=
  let e := Nat.log 2 (n / d) - 1
  if 2 ^ (e + 1) ∣ j then 2 ^ e else if 2 ^ e ∣ j then -(2 ^ e) else 0

private def eigenvalue (n : ℕ) (D : Finset ℕ) (j : ℕ) : ℤ :=
  ∑ d ∈ D, row n d j

private theorem quotient_power (k d : ℕ) (hd : d ∈ (2 ^ k).properDivisors) :
    ∃ e : ℕ, 2 ^ k / d = 2 ^ (e + 1) := by
  have hdiv := Nat.div_dvd_of_dvd (Nat.mem_properDivisors.mp hd).1
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  cases a with
  | zero =>
    have h := Nat.one_lt_div_of_mem_properDivisors hd
    simp [ha] at h
  | succ e => exact ⟨e, ha⟩

private theorem row_eq (n d j e : ℕ) (h : n / d = 2 ^ (e + 1)) :
    row n d j = if 2 ^ (e + 1) ∣ j then 2 ^ e else if 2 ^ e ∣ j then -(2 ^ e) else 0 := by
  simp only [row, h, Nat.log_pow (by decide : 1 < 2), Nat.add_sub_cancel]

private theorem ramanujan_row (k d j : ℕ) (hd : d ∈ (2 ^ k).properDivisors) :
    ramanujanSum (2 ^ k / d) j = (row (2 ^ k) d j : ℂ) := by
  obtain ⟨e, he⟩ := quotient_power k d hd
  rw [row_eq _ _ _ _ he, he, ramanujan_prime_power_values _ _ _ Nat.prime_two,
    Nat.totient_prime_pow_succ Nat.prime_two]
  norm_num only [Nat.reduceSub, mul_one]
  split_ifs <;> push_cast <;> rfl

private def bit (D : Finset ℕ) (d : ℕ) : ℤ := if d ∈ D then 1 else 0

private def firstSign (j : ℕ) : ℤ := if 2 ∣ j then 1 else -1

private def secondSign (j : ℕ) : ℤ := if 4 ∣ j then 2 else if 2 ∣ j then -2 else 0

private def low (n d j : ℕ) : ℤ :=
  (if d = n / 2 then firstSign j else 0) + (if d = n / 4 then secondSign j else 0)

private theorem row_residue (k d j : ℕ) (hk : 2 ≤ k)
    (hd : d ∈ (2 ^ k).properDivisors) :
    (4 : ℤ) ∣ row (2 ^ k) d j - low (2 ^ k) d j ∧
      (¬ 4 ∣ j → row (2 ^ k) d j = low (2 ^ k) d j) := by
  obtain ⟨e, he⟩ := quotient_power k d hd
  have hdn := (Nat.mem_properDivisors.mp hd).1
  have h2 : 2 ∣ (2 : ℕ) ^ k := by
    simpa using (Nat.pow_dvd_pow 2 (show 1 ≤ k by omega))
  have h4 : 4 ∣ (2 : ℕ) ^ k := by
    simpa using (Nat.pow_dvd_pow 2 hk)
  have hf : d = 2 ^ k / 2 ↔ 2 ^ k / d = 2 := by
    constructor
    · intro h
      rw [h, Nat.div_div_self h2 (by positivity)]
    · intro h
      exact (Nat.div_div_self hdn (by positivity)).symm.trans
        (congrArg (fun x : ℕ => 2 ^ k / x) h)
  have hs : d = 2 ^ k / 4 ↔ 2 ^ k / d = 4 := by
    constructor
    · intro h
      rw [h, Nat.div_div_self h4 (by positivity)]
    · intro h
      exact (Nat.div_div_self hdn (by positivity)).symm.trans
        (congrArg (fun x : ℕ => 2 ^ k / x) h)
  rw [row_eq _ _ _ _ he]
  cases e with
  | zero =>
    have heq : (if 2 ^ (0 + 1) ∣ j then (2 : ℤ) ^ 0
      else if 2 ^ 0 ∣ j then -(2 ^ 0) else 0) = low (2 ^ k) d j := by
      norm_num [low, firstSign, hf, hs, he]
    rw [heq]
    simp
  | succ e =>
    cases e with
    | zero =>
      have heq : (if 2 ^ (0 + 1 + 1) ∣ j then (2 : ℤ) ^ (0 + 1)
        else if 2 ^ (0 + 1) ∣ j then -(2 ^ (0 + 1)) else 0) = low (2 ^ k) d j := by
        norm_num [low, secondSign, hf, hs, he]
      rw [heq]
      simp
    | succ e =>
      have hp (a : ℕ) (ha : 2 ≤ a) : 4 ∣ (2 : ℕ) ^ a := by
        simpa using (Nat.pow_dvd_pow 2 ha)
      have hbig : 4 ∣ (2 : ℕ) ^ (e + 1 + 1) := hp _ (by omega)
      have hbig' : 4 ∣ (2 : ℕ) ^ (e + 1 + 1 + 1) := hp _ (by omega)
      have hgt : 4 < (2 : ℕ) ^ (e + 1 + 1 + 1) := by
        simp only [pow_succ]
        have hpos : 0 < (2 : ℕ) ^ e := by positivity
        omega
      have hnot2 : d ≠ 2 ^ k / 2 := fun h => by
        have := hf.mp h
        omega
      have hnot4 : d ≠ 2 ^ k / 4 := fun h => by
        have := hs.mp h
        omega
      have hbigZ : (4 : ℤ) ∣ (2 : ℤ) ^ (e + 1 + 1) := by exact_mod_cast hbig
      simp only [low, hnot2, hnot4, ite_false, add_zero, sub_zero]
      constructor
      · split_ifs <;> first | exact hbigZ | exact dvd_neg.mpr hbigZ | exact dvd_zero _
      · intro hj
        rw [ite_eq_right (fun h => hj (hbig'.trans h)), ite_eq_right (fun h => hj (hbig.trans h))]

private theorem eigenvalue_residue (k : ℕ) (hk : 2 ≤ k) (D : Finset ℕ)
    (hD : D ⊆ (2 ^ k).properDivisors) (j : ℕ) :
    ∃ q : ℤ, eigenvalue (2 ^ k) D j =
      firstSign j * bit D (2 ^ k / 2) + secondSign j * bit D (2 ^ k / 4) + 4 * q ∧
      (¬ 4 ∣ j → q = 0) := by
  let r := ∑ d ∈ D, (row (2 ^ k) d j - low (2 ^ k) d j)
  have hr : (4 : ℤ) ∣ r :=
    Finset.dvd_sum fun d hd => (row_residue k d j hk (hD hd)).1
  obtain ⟨q, hq⟩ := hr
  have hlow : (∑ d ∈ D, low (2 ^ k) d j) =
      firstSign j * bit D (2 ^ k / 2) + secondSign j * bit D (2 ^ k / 4) := by
    simp only [low, Finset.sum_add_distrib, Finset.sum_ite_eq', bit, mul_ite, mul_one, mul_zero]
  refine ⟨q, ?_, ?_⟩
  · dsimp [r] at hq
    rw [Finset.sum_sub_distrib, hlow] at hq
    unfold eigenvalue
    linarith
  · intro hj
    have hr0 : r = 0 := by
      dsimp [r]
      apply Finset.sum_eq_zero
      intro d hd
      rw [(row_residue k d j hk (hD hd)).2 hj, sub_self]
    omega

private theorem sum_blocks (n m : ℕ) [NeZero n] (hn : m * 4 = n) (f : ℕ → ℂ) :
    (∑ j : ZMod n, f j.val) = ∑ i : Fin m, ∑ r : Fin 4, f (r.val + 4 * i.val) := by
  let e := finProdFinEquiv.trans ((finCongr hn).trans (ZMod.finEquiv n).toEquiv)
  rw [← Fintype.sum_prod_type (fun x : Fin m × Fin 4 => f (x.2.val + 4 * x.1.val))]
  symm
  apply Fintype.sum_equiv e
  intro x
  congr 1
  change x.2.val + 4 * x.1.val = (ZMod.finEquiv n (finCongr hn (finProdFinEquiv x))).val
  rw [D5.S3.ConceptDynamics.Coding.CountedOrderTypeGyration.finEquiv_eq_natCast,
    ZMod.val_natCast_of_lt (finCongr hn (finProdFinEquiv x)).isLt]
  rfl

private theorem phase_quarter_period (a q : ℤ) :
    phase (Real.pi / 2) ((a + 4 * q : ℤ) : ℂ) = phase (Real.pi / 2) (a : ℂ) := by
  push_cast
  rw [phase_add]
  have hq : phase (Real.pi / 2) (4 * (q : ℂ)) = 1 := by
    unfold phase
    push_cast
    rw [show Complex.I * ((Real.pi : ℂ) / 2) * (4 * (q : ℂ)) =
      (q : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [hq, mul_one]

private theorem phase_quarter_opposite (a b : ℤ)
    (ha : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) :
    phase (Real.pi / 2) ((a + 2 * b : ℤ) : ℂ) =
      -phase (Real.pi / 2) ((-a : ℤ) : ℂ) := by
  have htwo : phase (Real.pi / 2) (2 : ℂ) = -1 := by
    unfold phase
    push_cast
    rw [show Complex.I * ((Real.pi : ℂ) / 2) * 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num [htwo, phase]
    rw [show Complex.I * ((Real.pi : ℂ) / 2) * 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  · have h := phase_add (Real.pi / 2) (-1 : ℂ) 2
    rw [htwo, mul_neg, mul_one] at h
    convert h using 1 <;> norm_num

private theorem norm_sum_blocks (m : ℕ) (hm : 0 < m) (z : ℂ) (f : Fin m → ℂ)
    (hz : ‖z‖ = 1) (hf : ∀ i, ‖f i‖ = 1) :
    (1 : ℝ) / 2 ≤ ‖((3 * (m : ℂ)) * z + ∑ i, f i) / ((m : ℂ) * 4)‖ := by
  let T := ∑ i, f i
  have hT : ‖T‖ ≤ (m : ℝ) := by
    calc
      ‖T‖ ≤ ∑ i : Fin m, ‖f i‖ := norm_sum_le _ _
      _ = _ := by simp [hf]
  have hS : 3 * (m : ℝ) ≤ ‖3 * (m : ℂ) * z + T‖ + (m : ℝ) := by
    have h := norm_add_le (3 * (m : ℂ) * z + T) (-T)
    rw [add_neg_cancel_right, norm_neg, norm_mul, norm_mul, hz, mul_one,
      Complex.norm_natCast, show ‖(3 : ℂ)‖ = 3 by norm_num] at h
    linarith
  rw [norm_div, norm_mul, Complex.norm_natCast, show ‖(4 : ℂ)‖ = 4 by norm_num]
  apply (le_div_iff₀ (by positivity : 0 < (m : ℝ) * 4)).2
  change 1 / 2 * ((m : ℝ) * 4) ≤ ‖3 * (m : ℂ) * z + T‖
  linarith

/-- At every vertex of a power-of-two integral circulant, the two smallest generator orders
determine sedentariness, a uniform return floor, and a common zero time. -/
theorem classify (k : ℕ) (hk : 2 ≤ k) (D : Finset ℕ)
    (hD : D ⊆ (2 ^ k).properDivisors) (u : ZMod (2 ^ k)) :
    let G := gcdGraph (2 ^ k) D hD
    let agree := (2 ^ k / 2 ∈ D ↔ 2 ^ k / 4 ∈ D)
    (SedentaryAt G u ↔ agree) ∧
    (agree → ∀ t : ℝ, (1 : ℝ) / 2 ≤ ‖amplitude G u t‖) ∧
    (¬ agree → amplitude G u (Real.pi / 2) = 0) := by
  classical
  dsimp only
  let n : ℕ := 2 ^ k
  let m := n / 4
  have hn : m * 4 = n := Nat.div_mul_cancel (by
    simpa [n] using (Nat.pow_dvd_pow 2 hk))
  have hm : 0 < m := by
    have hn0 : 0 < n := by dsimp [n]; positivity
    omega
  let a := bit D (n / 2)
  let b := bit D (n / 4)
  let L := eigenvalue n D
  have hret (t : ℝ) :
      amplitude (gcdGraph n D hD) u t =
        (∑ i : Fin m, ∑ r : Fin 4, phase t (L (r.val + 4 * i.val) : ℂ)) /
          ((m : ℂ) * 4) := by
    rw [return_fourier]
    have hcast (j : ℕ) : (∑ d ∈ D, ramanujanSum (n / d) j) = (L j : ℂ) := by
      simp only [L, eigenvalue, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro d hd
      exact ramanujan_row k d j (hD hd)
    simp_rw [hcast]
    rw [sum_blocks n m hn (fun j => phase t (L j : ℂ)), ← hn]
    push_cast
    rfl
  have hodd (j : ℕ) (hj : ¬ 2 ∣ j) : L j = -a := by
    obtain ⟨q, he, hq⟩ := eigenvalue_residue k hk D hD j
    have hj4 : ¬ 4 ∣ j := fun h => hj ((by decide : 2 ∣ 4).trans h)
    rw [hq hj4] at he
    simpa [L, n, firstSign, secondSign, hj, hj4, a, b] using he
  have htwo (j : ℕ) (hj : 2 ∣ j) (hj4 : ¬ 4 ∣ j) : L j = a - 2 * b := by
    obtain ⟨q, he, hq⟩ := eigenvalue_residue k hk D hD j
    rw [hq hj4] at he
    simpa [L, n, firstSign, secondSign, hj, hj4, a, b, sub_eq_add_neg, neg_mul] using he
  have heven (j : ℕ) (hj : 2 ∣ j) :
      ∃ q : ℤ, L j = a + 2 * b + 4 * q := by
    by_cases hj4 : 4 ∣ j
    · obtain ⟨q, he, _⟩ := eigenvalue_residue k hk D hD j
      exact ⟨q, by simpa [L, n, firstSign, secondSign, hj, hj4, a, b] using he⟩
    · exact ⟨-b, by rw [htwo j hj hj4]; ring⟩
  have hfloor (h : n / 2 ∈ D ↔ n / 4 ∈ D) (t : ℝ) :
      (1 : ℝ) / 2 ≤ ‖amplitude (gcdGraph n D hD) u t‖ := by
    have hab : a = b := by
      change bit D (n / 2) = bit D (n / 4)
      simp only [bit, h]
    let z := phase t ((-a : ℤ) : ℂ)
    let f (i : Fin m) := phase t (L (4 * i.val) : ℂ)
    have hsum :
        (∑ i : Fin m, ∑ r : Fin 4, phase t (L (r.val + 4 * i.val) : ℂ)) =
          3 * (m : ℂ) * z + ∑ i, f i := by
      have hblock (i : Fin m) :
          (∑ r : Fin 4, phase t (L (r.val + 4 * i.val) : ℂ)) = 3 * z + f i := by
        rw [Fin.sum_univ_four]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by decide, zero_add]
        rw [hodd (1 + 4 * i.val) (by omega), hodd (3 + 4 * i.val) (by omega),
          htwo (2 + 4 * i.val) (by omega) (by omega), show a - 2 * b = -a by omega]
        change f i + z + z + z = 3 * z + f i
        ring
      simp_rw [hblock, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hret, hsum]
    exact norm_sum_blocks m hm z f (by simpa [z] using phase_norm t (-a : ℝ))
      (fun i => by simpa [f] using phase_norm t (L (4 * i.val) : ℝ))
  have hzero (h : ¬ (n / 2 ∈ D ↔ n / 4 ∈ D)) :
      amplitude (gcdGraph n D hD) u (Real.pi / 2) = 0 := by
    have hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by
      by_cases h1 : n / 2 ∈ D <;> by_cases h2 : n / 4 ∈ D <;>
        simp_all [a, b, bit]
    let z := phase (Real.pi / 2) ((-a : ℤ) : ℂ)
    have he (j : ℕ) (hj : 2 ∣ j) : phase (Real.pi / 2) (L j : ℂ) = -z := by
      obtain ⟨q, hq⟩ := heven j hj
      rw [hq, show a + 2 * b + 4 * q = (a + 2 * b) + 4 * q by rfl,
        phase_quarter_period]
      exact phase_quarter_opposite a b hab
    have hblock (i : Fin m) :
        (∑ r : Fin 4, phase (Real.pi / 2) (L (r.val + 4 * i.val) : ℂ)) = 0 := by
      rw [Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by decide, zero_add]
      rw [he (4 * i.val) (by omega), he (2 + 4 * i.val) (by omega),
        hodd (1 + 4 * i.val) (by omega),
        hodd (3 + 4 * i.val) (by omega)]
      change -z + z + -z + z = 0
      ring
    rw [hret]
    simp [hblock]
  refine ⟨⟨?_, fun h => ⟨1 / 2, by norm_num, fun t _ => hfloor h t⟩⟩, hfloor, hzero⟩
  intro hs
  by_contra h
  obtain ⟨C, hC, hb⟩ := hs
  have hh := hb (Real.pi / 2) (by positivity)
  rw [hzero h, norm_zero] at hh
  exact (not_le_of_gt hC) hh

end D5.S3.Combinatorics.Graph.IntegralCirculant.PowerTwoSedentariness
