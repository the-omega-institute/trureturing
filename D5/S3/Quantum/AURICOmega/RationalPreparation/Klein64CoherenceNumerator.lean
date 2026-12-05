/- GID: D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64CoherenceNumerator
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalPreparation/Klein64CoherenceNumerator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At least original matrix height, the signed coherences of two-coordinate preparations are classified by the full nonsplit prime powers of the rational retention numerator. -/

import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

open D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight

namespace D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceNumerator

/-- The normalized Gram readout of two rational rows (u,v) and (w,y).
The squared row lengths give the diagonal entries and their dot product gives
the common off-diagonal entry. -/
private def TwoCoordinates (x z : ℚ) : Prop :=
  ∃ u v w y : ℚ, let T := u^2 + v^2 + w^2 + y^2
                 0 < T ∧ x*T = 2*(u*w + v*y) ∧ z*T = u^2 + v^2 - (w^2 + y^2)

private def amplitude (u v w y : ℚ) (i : Index) : ℚ :=
  if i.1 then ![w,y,0,0] i.2 else ![u,v,0,0] i.2

/-- The trace-normalized outer product of the two rational rows supported on the first two axes. -/
def twoCoordinateInput (u v w y : ℚ) : State :=
  (u^2 + v^2 + w^2 + y^2)⁻¹ • Matrix.vecMulVec (amplitude u v w y) (amplitude u v w y)

private theorem sheet_input (u v w y : ℚ) (ht : 0 < u^2 + v^2 + w^2 + y^2) :
    sheetTrace (twoCoordinateInput u v w y) =
      sheet (2*(u*w+v*y)/(u^2+v^2+w^2+y^2))
        ((u^2+v^2-(w^2+y^2))/(u^2+v^2+w^2+y^2)) := by
  funext s t
  change (∑ i : Axis, (u^2+v^2+w^2+y^2)⁻¹ *
    (amplitude u v w y (s,i)*amplitude u v w y (t,i))) = _
  cases s <;> cases t <;> simp [sheet, amplitude, Fin.sum_univ_four] <;>
    field_simp [ht.ne'] <;> ring

private theorem swap_rows {x z : ℚ} (rows : TwoCoordinates x z) : TwoCoordinates x (-z) := by
  obtain ⟨u,v,w,y,ht,hx,hz⟩ := rows
  refine ⟨w,y,u,v,?_⟩
  dsimp only
  rw [show w^2+y^2+u^2+v^2 = u^2+v^2+w^2+y^2 by ring]
  exact ⟨ht,by linear_combination hx,by linear_combination -hz⟩

/-- Existence of a physical input on the specified two axes in each sheet. -/
def HasTwoCoordinateInput (r : ℚ) (n : ℕ) (X Z : ℚ) : Prop :=
  ∃ u v w y : ℚ, 0 < u^2+v^2+w^2+y^2 ∧
    (step r)^[n+1] (twoCoordinateInput u v w y) = output X Z

private theorem rows_iff_input (r : ℚ) (n : ℕ) (X Z : ℚ) (hm : r^(n+1) ≠ 0) :
    TwoCoordinates (X/r^(n+1)) Z ↔ HasTwoCoordinateInput r n X Z := by
  let e := (-1:ℚ)^(n+1)
  have he : e^2 = 1 := by dsimp [e]; rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have flip (x z : ℚ) (rows : TwoCoordinates x z) : TwoCoordinates x (e*z) := by
    rcases sq_eq_one_iff.mp he with h | h
    · simpa [h] using rows
    · simpa [h] using swap_rows rows
  constructor
  · intro rows
    obtain ⟨u,v,w,y,ht,hx,hz⟩ := flip _ _ rows
    refine ⟨u,v,w,y,ht,?_⟩
    have h := positive_iterate (sheet_input u v w y ht) r n
    rw [← (eq_div_iff ht.ne').mpr hx, ← (eq_div_iff ht.ne').mpr hz] at h
    change _ = output (r^(n+1)*(X/r^(n+1))) (e*(e*Z)) at h
    have cancel : r^(n+1)*(X/r^(n+1)) = X := by field_simp
    simpa only [cancel,← mul_assoc,← sq,he,one_mul] using h
  · rintro ⟨u,v,w,y,ht,h⟩
    let T := u^2+v^2+w^2+y^2
    let x := 2*(u*w+v*y)/T
    let z := (u^2+v^2-(w^2+y^2))/T
    have val : TwoCoordinates x z :=
      ⟨u,v,w,y,ht,div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne'⟩
    have output_eq : output (r^(n+1)*x) (e*z) = output X Z :=
      (positive_iterate (sheet_input u v w y ht) r n).symm.trans h
    have both : (r^(n+1)*x, e*z) = (X,Z) := inject_output output_eq
    obtain ⟨hX,hZ⟩ := Prod.mk.inj both
    rw [← hX,← hZ, mul_div_cancel_left₀ _ hm]
    exact flip _ _ val

/-- Signed coherence at the least positive denominator of an iterated output.
The boolean selects the open or closed observed ellipse. -/
def Occurs (r : ℚ) (n : ℕ) (strict : Bool) (bound : ℕ) (a : ℤ) : Prop :=
  ∃ (X Z : ℚ) (M : ℕ), bound < M ∧
    HasTwoCoordinateInput r n X Z ∧
    IsLeast {H : ℕ | 0 < H ∧ clears H (output X Z)} M ∧
    (M : ℚ) * X / 8 = a ∧
    (if strict then (X/r^(n+1))^2 + Z^2 < 1 else (X/r^(n+1))^2 + Z^2 ≤ 1)

private theorem sq_modEq_neg_one_iff_dvd {m z : ℤ} :
    z ^ 2 ≡ -1 [ZMOD m] ↔ m ∣ z ^ 2 + 1 := by
  rw [Int.modEq_iff_dvd, show -1 - z ^ 2 = -(z ^ 2 + 1) by ring, dvd_neg]

private theorem zmod_sq_iff {m : ℕ} :
    (∃ z : ℤ, (m : ℤ) ∣ z ^ 2 + 1) ↔ ∃ x : ZMod m, x ^ 2 = -1 := by
  rw [ZMod.exists]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow, Int.cast_one,
    add_eq_zero_iff_eq_neg]

private theorem sq_neg_one_prime_pow {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (e : ℕ) :
    ∃ x : ZMod (p ^ (e + 1)), x ^ 2 = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_two] using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  induction e with
  | zero =>
      rw [Nat.zero_add, pow_one]
      obtain ⟨x, hx⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (show p % 4 ≠ 3 by omega)
      exact ⟨x, by simpa [pow_two] using hx.symm⟩
  | succ e ih =>
      -- Lift z to z + m*c, choosing c modulo p to kill the linear term.
      let m := (p : ℤ) ^ (e + 1)
      obtain ⟨z, t, ht⟩ := zmod_sq_iff.mpr ih
      push_cast at ht
      change z ^ 2 + 1 = m * t at ht
      have hpm : (p : ℤ) ∣ m := dvd_pow_self _ (by omega)
      have hroot : (z : ZMod p) ^ 2 = -1 := by
        have hd := hpm.trans (show m ∣ z ^ 2 + 1 from ⟨t, ht⟩)
        have hzmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
        simpa only [Int.cast_add, Int.cast_pow, Int.cast_one, add_eq_zero_iff_eq_neg] using hzmod
      have hz : (z : ZMod p) ≠ 0 := by
        intro h
        simp [h] at hroot
      obtain ⟨c, hc⟩ := ZMod.intCast_surjective (-(t : ZMod p) / (2 * (z : ZMod p)))
      have hc0 : ((t + 2 * z * c : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [hc, mul_comm (2 * (z : ZMod p)), div_mul_cancel₀ _ (mul_ne_zero htwo hz),
          add_neg_cancel]
      have hd : (p : ℤ) ∣ t + 2 * z * c + m * c ^ 2 :=
        dvd_add ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc0) (dvd_mul_of_dvd_left hpm _)
      apply zmod_sq_iff.mp
      use z + m * c
      rw [Nat.cast_pow, pow_succ,
        show (z + m * c) ^ 2 + 1 = m * (t + 2 * z * c + m * c ^ 2) by linear_combination ht]
      exact mul_dvd_mul_left m hd

private theorem sq_neg_one_of_prime_factors {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) :
    ∃ x : ZMod n, x ^ 2 = -1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime_pow p e hp he =>
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      exact sq_neg_one_prime_pow hp (h p hp (dvd_pow_self _ (by omega))) e
  | coprime a b ha hb hab iha ihb =>
      obtain ⟨x, hx⟩ := iha (by omega) (fun p hp hd => h p hp (hd.trans (dvd_mul_right a b)))
      obtain ⟨y, hy⟩ := ihb (by omega) (fun p hp hd => h p hp (hd.trans (dvd_mul_left b a)))
      let crt := ZMod.chineseRemainder hab
      refine ⟨crt.symm (x, y), crt.injective ?_⟩
      rw [map_pow, map_neg, map_one, crt.apply_symm_apply]
      exact Prod.ext hx hy

/-- A square root of minus one modulo n² exists exactly when every prime divisor of
n is 1 modulo 4. This includes n = 1. -/
private theorem neg_one_square_mod_sq_iff {n : ℕ} (hn : 0 < n) :
    (∃ z : ℤ, z ^ 2 ≡ -1 [ZMOD (n : ℤ) ^ 2]) ↔
      ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1 := by
  constructor
  · rintro ⟨z, hz⟩ p hp hd
    let : Fact p.Prime := ⟨hp⟩
    have hdZ : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hd
    have hdSq := (pow_dvd_pow_of_dvd hdZ 2).trans (sq_modEq_neg_one_iff_dvd.mp hz)
    rcases hp.eq_two_or_odd with rfl | hodd
    · have hm : z ^ 2 ≡ -1 [ZMOD 4] :=
        sq_modEq_neg_one_iff_dvd.mpr (by norm_num at hdSq ⊢; exact hdSq)
      change z ^ 2 % 4 = -1 % 4 at hm
      rw [Int.sq_emod_four] at hm
      omega
    · have hroot := (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ 2 + 1) p).mpr
        ((dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans hdSq)
      have hs : (z : ZMod p) ^ 2 = -1 := by
        simpa only [Int.cast_add, Int.cast_pow, Int.cast_one, add_eq_zero_iff_eq_neg] using hroot
      have := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
      omega
  · intro h
    have hs := sq_neg_one_of_prime_factors (n := n ^ 2) (by positivity)
      (fun p hp hd => h p hp (hp.dvd_of_dvd_pow hd))
    obtain ⟨z, hz⟩ := zmod_sq_iff.mpr hs
    exact ⟨z, sq_modEq_neg_one_iff_dvd.mpr (by exact_mod_cast hz)⟩

/-- The full power of each prime other than those congruent to 1 modulo 4
must divide k. Divisibility gives the same condition at k = 0. -/
def FullObstructingPowersDivide (p k : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l % 4 ≠ 1 → l ^ p.factorization l ∣ k

/-- Gcd cancellation removes precisely the obstructing prime powers that divide k in full. -/
private theorem neg_one_square_reduced_iff {p k : ℕ} (hp : 0 < p) :
    (∃ z : ℤ, z ^ 2 ≡ -1 [ZMOD ((p / p.gcd k : ℕ) : ℤ) ^ 2]) ↔
      FullObstructingPowersDivide p k := by
  have hg := Nat.gcd_dvd_left p k
  have hred : 0 < p / p.gcd k := Nat.div_pos (Nat.le_of_dvd hp hg) (Nat.gcd_pos_of_pos_left k hp)
  rw [neg_one_square_mod_sq_iff hred]
  have hpow (l : ℕ) (hl : l.Prime) :
      ¬ l ∣ p / p.gcd k ↔ l ^ p.factorization l ∣ k := by
    rw [hl.dvd_iff_one_le_factorization hred.ne', Nat.factorization_div hg, Finsupp.tsub_apply]
    have heq : ¬ 1 ≤ p.factorization l - (p.gcd k).factorization l ↔
        p.factorization l ≤ (p.gcd k).factorization l := by omega
    rw [heq, ← hl.pow_dvd_iff_le_factorization (Nat.gcd_pos_of_pos_left k hp).ne',
      Nat.dvd_gcd_iff, and_iff_right (Nat.ordProj_dvd p l)]
  constructor
  · intro h l hl hl4
    exact (hpow l hl).mp (fun hd => hl4 (h l hl hd))
  · intro h l hl hd
    by_contra hl4
    exact (hpow l hl).mpr (h l hl hl4) hd

private theorem square_dvd_iff_root {p q k : ℕ} (hp : 0 < p) (cop : p.Coprime q) :
    (∃ C : ℤ, (p : ℤ)^2 ∣ ((k : ℤ) * q)^2 + C^2) ↔
      ∃ z : ℤ, z^2 ≡ -1 [ZMOD ((p / p.gcd k : ℕ) : ℤ)^2] := by
  let g := p.gcd k
  let P := p / g
  let K := k / g
  change _ ↔ ∃ z : ℤ, z^2 ≡ -1 [ZMOD (P : ℤ)^2]
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k hp
  have hp' : (p : ℤ) = (g : ℤ) * P := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p k)).symm
  have hk' : (k : ℤ) = (g : ℤ) * K := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p k)).symm
  have g0 : (g : ℤ)^2 ≠ 0 := by positivity
  constructor
  · rintro ⟨C, T, hT⟩
    have hgC : (g : ℤ)^2 ∣ C^2 := by
      refine ⟨(P : ℤ)^2 * T - ((K : ℤ) * q)^2, ?_⟩
      rw [hp', hk'] at hT
      linear_combination hT
    have hgC' := (IsIntegrallyClosed.pow_dvd_pow_iff (n := 2) (by decide)).mp hgC
    obtain ⟨c, rfl⟩ := hgC'
    have red : ((K : ℤ) * q)^2 + c^2 = (P : ℤ)^2 * T := by
      apply mul_left_cancel₀ g0
      rw [hp', hk'] at hT
      linear_combination hT
    have copPK : P.Coprime K := Nat.coprime_div_gcd_div_gcd hg
    have copPq : P.Coprime q := cop.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left p k))
    have copA : (K * q).Coprime (P^2) := (copPK.symm.mul_left copPq.symm).pow_right 2
    let u := Nat.gcdA (K * q) (P^2)
    let v := Nat.gcdB (K * q) (P^2)
    have bez := Nat.gcd_eq_gcd_ab (K * q) (P^2)
    rw [copA.gcd_eq_one] at bez
    have hbez : 1 = (K : ℤ) * q * u + (P : ℤ)^2 * v := by
      push_cast at bez
      exact bez
    refine ⟨c * u, Int.modEq_iff_dvd.mpr ?_⟩
    refine ⟨-(T * u^2 + v * (1 + (K : ℤ) * q * u)), ?_⟩
    linear_combination -u^2 * red - (1 + (K : ℤ) * q * u) * hbez
  · rintro ⟨z, hz⟩
    obtain ⟨T, hT⟩ := Int.modEq_iff_dvd.mp hz
    refine ⟨(k : ℤ) * q * z, -((K : ℤ) * q)^2 * T, ?_⟩
    rw [hp', hk']
    linear_combination -((g : ℤ) * K * q)^2 * hT

private theorem exists_large_determinant {p q k : ℕ} (hp : 0 < p)
    (h : ∃ C : ℤ, (p : ℤ)^2 ∣ ((k : ℤ) * q)^2 + C^2) (B : ℕ) :
    ∃ (t : ℕ) (C : ℤ), B < t ∧ 0 < C ∧ ((k : ℤ) * q)^2 + C^2 = (p : ℤ)^2 * t := by
  obtain ⟨c, hdiv⟩ := h
  let m := (p : ℤ)^2
  have hm : 0 < m := by dsimp [m]; positivity
  let j := (B : ℤ) + |c| + 1
  let C := c + m * j
  have hC : m * B < C := by
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (abs_nonneg c)
    have hc := neg_abs_le c
    dsimp [C, j]
    linarith only [hm, hmul, hc]
  have hCpos : 0 < C := (mul_nonneg hm.le (Int.natCast_nonneg B)).trans_lt hC
  have hsq : m ∣ C^2 - c^2 := ⟨j * (2 * c + m * j), by dsimp [C]; ring⟩
  have hdivC : m ∣ ((k : ℤ) * q)^2 + C^2 := by
    convert dvd_add hdiv hsq using 1
    ring
  obtain ⟨T, hT⟩ := hdivC
  have hBT : (B : ℤ) < T := by
    apply lt_of_mul_lt_mul_left _ hm.le
    have hs := mul_nonneg hCpos.le (show 0 ≤ C - 1 by omega)
    nlinarith only [hT, hC, hs, sq_nonneg ((k : ℤ) * q)]
  have hTp : 0 ≤ T := (Int.natCast_nonneg B).trans hBT.le
  refine ⟨T.toNat, C, ?_, hCpos, ?_⟩
  · exact_mod_cast (show (B : ℤ) < (T.toNat : ℤ) by rwa [Int.toNat_of_nonneg hTp])
  · rwa [Int.toNat_of_nonneg hTp]

private theorem square_deficit {x z : ℚ} (h : TwoCoordinates x z) :
    ∃ d : ℚ, 1 - x^2 - z^2 = d^2 := by
  obtain ⟨u,v,w,y,ht,hx,hz⟩ := h
  let T := u^2 + v^2 + w^2 + y^2
  change 0 < T at ht
  change x*T = _ at hx
  change z*T = _ at hz
  refine ⟨2*(u*y - v*w)/T, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero 2 ht.ne')]
  calc
    (1 - x^2 - z^2) * T^2 = T^2 - (x*T)^2 - (z*T)^2 := by ring
    _ = _ := by rw [hx,hz]; dsimp [T]; ring

private theorem necessity {r : ℚ} {n p q : ℕ} {a : ℤ} {strict : Bool} {B : ℕ}
    (hp : 0 < p) (hq : 0 < q) (effective : r^(n+1) = (p:ℚ)/q)
    (occurs : Occurs r n strict B a) :
    ∃ C : ℤ, (p : ℤ)^2 ∣ ((a.natAbs : ℤ) * q)^2 + C^2 := by
  obtain ⟨X,Z,M,_,actual,least,scaled,_⟩ := occurs
  have hm : r^(n+1) ≠ 0 := by rw [effective]; positivity
  obtain ⟨d,hd⟩ := square_deficit ((rows_iff_input r n X Z hm).mpr actual)
  rw [effective] at hd
  obtain ⟨s,hs⟩ := least.1.2 (false,0) (false,0)
  obtain ⟨t,ht⟩ := least.1.2 (true,0) (true,0)
  simp [output,sheet] at hs ht
  have hs' : (s:ℚ) = M*(1+Z)/8 := by linarith only [hs]
  have ht' : (t:ℚ) = M*(1-Z)/8 := by linarith only [ht]
  let N := (p:ℤ)^2*s*t - (a*q)^2
  have sq : IsSquare (N : ℚ) := by
    refine ⟨(M:ℚ)*p*d/8, ?_⟩
    dsimp [N]
    push_cast
    rw [hs',ht',←scaled]
    have q0 : (q:ℚ) ≠ 0 := by positivity
    have p0 : (p:ℚ) ≠ 0 := by positivity
    field_simp [p0,q0] at hd
    linear_combination ((M:ℚ)^2 / 64) * hd
  obtain ⟨C,hC⟩ := Rat.isSquare_intCast_iff.mp sq
  dsimp [N] at hC
  refine ⟨C,s*t,?_⟩
  rw [Int.natCast_natAbs,mul_pow,sq_abs]
  linear_combination -hC

private def horizontal (a : ℤ) (t : ℕ) : ℚ := 2*a/(1+t)
private def vertical (t : ℕ) : ℚ := (1-(t:ℚ))/(1+t)

private theorem witness_height (a : ℤ) (t : ℕ) :
    IsLeast {H : ℕ | 0 < H ∧ clears H (output (horizontal a t) (vertical t))} (4*(1+t)) := by
  have d0 : (1+(t:ℚ)) ≠ 0 := by positivity
  have entries (i j : Index) :
      ((4*(1+t) : ℕ) : ℚ) * output (horizontal a t) (vertical t) i j =
      (if i.2=j.2 then (if i.1=j.1 then (if i.1 then (t:ℤ) else 1) else a) else 0 : ℤ) := by
    obtain ⟨s,k⟩ := i
    obtain ⟨v,l⟩ := j
    cases s <;> cases v <;> by_cases h : k=l <;>
      simp [h,output,sheet,horizontal,vertical] <;> field_simp <;> ring
  refine ⟨⟨by positivity, fun i j => ⟨_, entries i j⟩⟩, ?_⟩
  intro H hH
  obtain ⟨z,hz⟩ := hH.2 (false,0) (false,0)
  have hentry := entries (false,0) (false,0)
  change ((4*(1+t):ℕ):ℚ) * output (horizontal a t) (vertical t) (false,0) (false,0) = 1 at hentry
  have eq : (H:ℚ) = (4*(1+t):ℕ)*(z:ℚ) := by
    linear_combination ((4*(1+t):ℕ):ℚ)*hz - (H:ℚ)*hentry
  have hpH : (0:ℚ) < H := by exact_mod_cast hH.1
  rw [eq] at hpH
  have nz : 0 < (z:ℚ) := pos_of_mul_pos_right hpH (by positivity)
  have z1 : (1:ℤ) ≤ z := by exact_mod_cast (show (0:ℤ) < z by exact_mod_cast nz)
  change 4*(1+t) ≤ H
  exact_mod_cast (show ((4*(1+t):ℕ):ℚ) ≤ H by
    rw [eq]; exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast z1))

private theorem sufficiency {r : ℚ} {n p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (effective : r^(n+1) = (p:ℚ)/q) (a : ℤ) (strict : Bool) (B : ℕ)
    (h : ∃ C : ℤ, (p : ℤ)^2 ∣ ((a.natAbs : ℤ)*q)^2 + C^2) :
    Occurs r n strict B a := by
  obtain ⟨t,C,ht,hC,he⟩ := exists_large_determinant hp h B
  have det : ((a:ℚ)*q)^2 + (C:ℚ)^2 = (p:ℚ)^2*t := by
    rw [Int.natCast_natAbs,mul_pow,sq_abs,←mul_pow] at he
    exact_mod_cast he
  have p0 : (p:ℚ) ≠ 0 := by positivity
  have q0 : (q:ℚ) ≠ 0 := by positivity
  have d0 : 1+(t:ℚ) ≠ 0 := by positivity
  have hm : 0 < r^(n+1) := effective ▸ (by positivity)
  have gap : 1 - (horizontal a t / r^(n+1))^2 - (vertical t)^2 =
      (2*(C:ℚ)/((p:ℚ)*(1+t)))^2 := by
    rw [effective]
    unfold horizontal vertical
    field_simp
    linear_combination -4*det
  have Cpos : (0:ℚ) < C := by exact_mod_cast hC
  have pos : 0 < (2*(C:ℚ)/((p:ℚ)*(1+t)))^2 := by positivity
  have inside : (horizontal a t / r^(n+1))^2 + (vertical t)^2 < 1 := by linarith only [pos,gap]
  refine ⟨horizontal a t, vertical t, 4*(1+t), by omega,
    (rows_iff_input r n _ _ hm.ne').mp ?_, witness_height a t, ?_, ?_⟩
  · refine ⟨p,0,(a:ℚ)*q,C,?_⟩
    simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,add_zero,
      zero_mul]
    rw [show (p:ℚ)^2 + ((a:ℚ)*q)^2 + (C:ℚ)^2 = (p:ℚ)^2 * (1+t) by linarith only [det]]
    refine ⟨by positivity,?_,?_⟩
    · rw [effective]
      unfold horizontal
      field_simp
    · unfold vertical
      field_simp
      linear_combination det
  · unfold horizontal
    push_cast
    field_simp
    ring
  · cases strict <;> simp [inside,inside.le]

/-- For either ellipse, each signed coherence occurs above any height bound
exactly when minus one has the indicated square root. The same physical
condition holds exactly when the full nonsplit prime powers divide its magnitude. -/
theorem coherence_numerator_iff (r : ℚ) (n p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (cop : p.Coprime q) (effective : r^(n+1) = (p:ℚ)/q) (strict : Bool) (B : ℕ) (a : ℤ) :
    let occurs := Occurs r n strict B a
    (occurs ↔ ∃ z : ℤ, z^2 ≡ -1 [ZMOD ((p / p.gcd a.natAbs : ℕ) : ℤ)^2]) ∧
    (occurs ↔ FullObstructingPowersDivide p a.natAbs) := by
  dsimp only
  have congruence : Occurs r n strict B a ↔ ∃ z : ℤ,
      z^2 ≡ -1 [ZMOD ((p / p.gcd a.natAbs : ℕ) : ℤ)^2] :=
    (show Occurs r n strict B a ↔ _ from
      ⟨necessity hp hq effective, sufficiency hp hq effective a strict B⟩).trans (square_dvd_iff_root hp cop)
  exact ⟨congruence,congruence.trans (neg_one_square_reduced_iff hp)⟩

end D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceNumerator
