/- GID: D5/S1/Recurrence/Algebraic/BarryConjecture38
   generality: I
   mirror-B: D5/B/S1/Recurrence/Algebraic/BarryConjecture38
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Substitution]
   utility: none
   digest: Barry's two-striped production with even stripe sum forces the Sprugnoli column form. -/

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
Omega original.

Paul Barry's Conjecture 38, with the zero-based production matrix of (10)
and the column formulas of Definition 3.
-/

open PowerSeries
open scoped BigOperators

namespace D5.S1.Recurrence.Algebraic.BarryConjecture38

variable {K : Type*} [Field K]

local notation "S" => PowerSeries K
local notation "x" => (X : PowerSeries K)

private noncomputable def evenPart (a : S) : S := PowerSeries.mk fun n => coeff (2 * n) a
private noncomputable def oddPart (a : S) : S := PowerSeries.mk fun n => coeff (2 * n + 1) a

@[simp] private theorem coeff_evenPart (a : S) (n : ℕ) :
    coeff n (evenPart a) = coeff (2 * n) a := by simp [evenPart]

@[simp] private theorem coeff_oddPart (a : S) (n : ℕ) :
    coeff n (oddPart a) = coeff (2 * n + 1) a := by simp [oddPart]

private theorem oddPart_eq_neg {a b : S} (h : ∀ n, coeff (2 * n + 1) a + coeff (2 * n + 1) b = 0) :
    oddPart b = -oddPart a := by
  ext n
  simp only [coeff_oddPart, map_neg]
  exact eq_neg_of_add_eq_zero_right (h n)

private theorem const_subst {p q : S} (hq : q.constantCoeff = 0) :
    (p.subst q).constantCoeff = p.constantCoeff := by
  simpa only [Algebra.algebraMap_self_apply] using constantCoeff_subst_of_constantCoeff_zero hq p

private theorem inverse_even (d : S) (hd : d.constantCoeff ≠ 0) :
    ∃ H : S, H.constantCoeff = 0 ∧ coeff 2 H = d.constantCoeff ∧
      (∀ n, coeff (2 * n + 1) H = 0) ∧ H = x ^ 2 * d.subst H := by
  let W : S := x * d⁻¹
  have hW0 : W.constantCoeff = 0 := by simp [W]
  have hW1 : coeff 1 W = d.constantCoeff⁻¹ := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, show W = x * d⁻¹ by rfl,
      coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_inv]
  have hw : IsUnit (coeff 1 W) := isUnit_iff_ne_zero.mpr (hW1 ▸ inv_ne_zero hd)
  let V : S := W.substInvOfIsUnit hw
  have hV0 : V.constantCoeff = 0 := constantCoeff_substInvOfIsUnit W hw
  have hV1 : coeff 1 V = d.constantCoeff := by
    rw [show V = W.substInvOfIsUnit hw by rfl, coeff_one_substInvOfIsUnit]
    have hh : ((hw.unit : Kˣ) : K) = d.constantCoeff⁻¹ := hw.unit_spec.trans hW1
    rw [Units.val_inv_eq_inv_val, hh, inv_inv]
  let H : S := V.subst (x ^ 2)
  have h2 : HasSubst (x ^ 2) := HasSubst.X_pow (by decide)
  have hH0 : H.constantCoeff = 0 := by simp [H, hV0]
  have hH1 : coeff 2 H = d.constantCoeff := by simp [H, hV1]
  have hHodd (n : ℕ) : coeff (2 * n + 1) H = 0 := by
    rw [show H = V.subst (x ^ 2) by rfl, coeff_subst_X_pow (by decide)]
    exact ite_eq_right (by omega)
  have hWV : W.subst V = x := subst_substInvOfIsUnit_right W hW0 hw
  have hWH : W.subst H = x ^ 2 := by
    rw [show H = V.subst (x ^ 2) by rfl,
      ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hV0) h2, hWV, subst_X h2]
  have hWd : W * d = x := by
    rw [show W = x * d⁻¹ by rfl, mul_assoc, PowerSeries.inv_mul_cancel d hd, mul_one]
  have hH := congrArg (fun p : S => p.subst H) hWd
  rw [subst_mul (HasSubst.of_constantCoeff_zero' hH0), hWH,
    subst_X (HasSubst.of_constantCoeff_zero' hH0)] at hH
  exact ⟨H, hH0, hH1, hHodd, hH.symm⟩

/-- The even ratio, the odd-column ratio and the first column, with their
coefficient conditions and the three identities that govern the stripes. -/
private theorem series_solution (A B Z : S) (g₀ : K)
    (ha : A.constantCoeff ≠ 0) (hb : B.constantCoeff ≠ 0)
    (hab : ∀ n, coeff (2 * n + 1) A + coeff (2 * n + 1) B = 0) :
    ∃ G R H F : S,
      G.constantCoeff = g₀ ∧ R.constantCoeff = 0 ∧ coeff 1 R = A.constantCoeff ∧
      H.constantCoeff = 0 ∧ coeff 2 H = A.constantCoeff * B.constantCoeff ∧
      H = x * F ∧ coeff 1 F = A.constantCoeff * B.constantCoeff ∧
      (∀ n, coeff (2 * n) F = 0) ∧
      H = x ^ 2 * ((evenPart A).subst H * (evenPart B).subst H +
        H * ((oddPart A).subst H) ^ 2) ∧
      R = x * ((evenPart A).subst H + R * (oddPart A).subst H) ∧
      H = x * (R * (evenPart B).subst H + H * (oddPart B).subst H) ∧
      G = C g₀ + x * (G * (evenPart Z).subst H + G * R * (oddPart Z).subst H) := by
  let D : S := evenPart A * evenPart B + x * oddPart A ^ 2
  have hD : D.constantCoeff = A.constantCoeff * B.constantCoeff := by
    simp [D, evenPart]
  obtain ⟨H, hH0, hH2, hHo, hH⟩ := inverse_even D (hD ▸ mul_ne_zero ha hb)
  let F : S := PowerSeries.mk fun n => coeff (n + 1) H
  have hF : H = x * F := by
    simpa [hH0, F] using sub_const_eq_X_mul_shift H
  have hFe (n : ℕ) : coeff (2 * n) F = 0 := by simpa [F] using hHo n
  have hs : HasSubst H := HasSubst.of_constantCoeff_zero' hH0
  let ae : S := (evenPart A).subst H
  let ao : S := (oddPart A).subst H
  let be : S := (evenPart B).subst H
  let bo : S := (oddPart B).subst H
  let ze : S := (evenPart Z).subst H
  let zo : S := (oddPart Z).subst H
  have hcore : H = x ^ 2 * (ae * be + H * ao ^ 2) := by
    simpa [D, ae, ao, be, subst_add hs, subst_mul hs, subst_X hs, subst_pow hs] using hH
  have hbo : bo = -ao := by
    change (oddPart B).subst H = -((oddPart A).subst H)
    simpa only [coe_substAlgHom] using (show
      substAlgHom hs (oddPart B) = -(substAlgHom hs (oddPart A)) by
        rw [oddPart_eq_neg hab, map_neg])
  let E : S := 1 - x * ao
  have hE : E.constantCoeff = 1 := by simp [E]
  have hEn : E.constantCoeff ≠ 0 := by simp [hE]
  let R : S := (x * ae) * E⁻¹
  have hRE : R * E = x * ae := (eq_mul_inv_iff_mul_eq hEn).mp rfl
  have hR : R = x * (ae + R * ao) := by
    apply (sub_eq_zero.mp)
    calc
      R - x * (ae + R * ao) = R * E - x * ae := by unfold E; ring
      _ = 0 := by rw [hRE, sub_self]
  have hR0 : R.constantCoeff = 0 := by simp [R]
  have hR1 : coeff 1 R = A.constantCoeff := by
    rw [hR, show (1 : ℕ) = 0 + 1 by rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
    simp only [map_add, map_mul, hR0, zero_mul, add_zero]
    change ((evenPart A).subst H).constantCoeff = A.constantCoeff
    rw [const_subst hH0]
    simp [evenPart]
  have hB : H = x * (R * be + H * bo) := by
    apply mul_right_cancel₀ (show E ≠ 0 by
      intro he
      exact hEn (he ▸ map_zero _))
    rw [hbo]
    calc
      H * E = x ^ 2 * (ae * be + H * ao ^ 2) - H * (x * ao) := by
        conv_rhs => rw [← hcore]
        unfold E
        ring
      _ = x * ((R * E) * be + H * (-ao) * E) := by rw [hRE]; unfold E; ring
      _ = (x * (R * be + H * -ao)) * E := by ring
  let J : S := 1 - x * (ze + R * zo)
  have hJ : J.constantCoeff = 1 := by simp [J]
  let G : S := C g₀ * J⁻¹
  have hGJ : G * J = C g₀ := (eq_mul_inv_iff_mul_eq (by simp [hJ])).mp rfl
  have hG : G = C g₀ + x * (G * ze + G * R * zo) := by
    calc
      G = G * J + x * (G * ze + G * R * zo) := by unfold J; ring
      _ = _ := by rw [hGJ]
  have hG0 : G.constantCoeff = g₀ := by simp [G, constantCoeff_inv, hJ]
  exact ⟨G, R, H, F, hG0, hR0, hR1, hH0, hH2.trans hD, hF,
    by simpa [F] using hH2.trans hD, hFe, hcore, hR, hB, hG⟩

open Finset

private theorem coeff_mul_subst_range {H : S} (hH : H.order = 2) (P Q : S) (n : ℕ) :
    coeff n (Q * P.subst H) =
      ∑ r ∈ range (n + 1), coeff n (Q * H ^ r) * coeff r P := by
  have hs : HasSubst H := HasSubst.of_constantCoeff_zero'
    (by exact one_le_order_iff_constCoeff_eq_zero.mp (by rw [hH]; decide))
  have hp (r : ℕ) : (H ^ r).order = (↑(r * 2) : ℕ∞) := by
    rw [order_pow, hH, nsmul_eq_mul, ENat.natCast_mul]
    rfl
  have hsub (j : ℕ) (hj : j ≤ n) : coeff j (P.subst H) =
      ∑ r ∈ range (n + 1), coeff r P * coeff j (H ^ r) := by
    rw [coeff_subst' hs]
    simp only [smul_eq_mul]
    apply finsum_eq_finsetSum_of_support_subset
    intro r hr
    apply Finset.mem_coe.mpr
    rw [mem_range]
    by_contra! h
    apply hr
    change coeff r P * coeff j (H ^ r) = 0
    rw [coeff_of_lt_order j (by rw [hp, ENat.natCast_lt_natCast]; omega), mul_zero]
  rw [coeff_mul]
  calc
    _ = ∑ p ∈ antidiagonal n, ∑ r ∈ range (n + 1),
          (coeff p.1 Q * coeff p.2 (H ^ r)) * coeff r P := by
        apply sum_congr rfl
        intro p hp
        rw [mem_antidiagonal] at hp
        rw [hsub p.2 (by omega), mul_sum]
        apply sum_congr rfl
        intro r _
        ring
    _ = _ := by rw [sum_comm]; simp_rw [coeff_mul, sum_mul]

private theorem sum_range_pairs (f : ℕ → K) (m : ℕ) :
    (∑ i ∈ range (2 * m), f i) =
      (∑ r ∈ range m, f (2 * r)) + ∑ r ∈ range m, f (2 * r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ac_rfl

/-- The matrix in (10), indexed from zero. The coefficient series (B) starts at row 1
of column 2. -/
noncomputable def production (A B Z : S) (i j : ℕ) : K :=
  if j = 0 then coeff i Z
  else if i + 1 < j then 0
  else coeff (i + 1 - j) (if j % 2 = 1 then A else B)

/-- Entries strictly above the diagonal vanish. -/
def LowerTriangular (M : ℕ → ℕ → K) : Prop :=
  ∀ n j, n < j → M n j = 0

/-- Multiplying row `n` by (10) gives row `n+1` in every column. -/
def FollowsProduction (M : ℕ → ℕ → K) (A B Z : S) : Prop :=
  ∀ n j, M (n + 1) j = ∑ i ∈ range (n + 1), M n i * production A B Z i j

/-- The diagonal entries of a lower triangular solution determine the initial stripe terms. -/
private theorem stripe_constants_ne_zero {M : ℕ → ℕ → K} {A B Z : S}
    (hrec : FollowsProduction M A B Z)
    (hdiag : ∀ n, M n n ≠ 0) : A.constantCoeff ≠ 0 ∧ B.constantCoeff ≠ 0 := by
  have hd (n : ℕ) :
      M (n + 1) (n + 1) = M n n * production A B Z n (n + 1) := by
    rw [hrec n (n + 1)]
    apply sum_eq_single_of_mem n (mem_range.mpr (by omega))
    intro i hi hin
    have hh : i + 1 < n + 1 := by
      have := mem_range.mp hi
      omega
    simp [production, hh]
  have h1 := hd 0
  have h2 := hd 1
  norm_num [production, coeff_zero_eq_constantCoeff_apply] at h1 h2
  constructor
  · intro h
    exact hdiag 1 (by simpa only [h, mul_zero] using h1)
  · intro h
    exact hdiag 2 (by simpa only [h, mul_zero] using h2)

private theorem sum_shifted_stripe (D : ℕ → K) (P : S) (n j : ℕ)
    (hD : ∀ i, n < i → D i = 0) :
    (∑ i ∈ range (n + 1), D i * (if j ≤ i then coeff (i - j) P else 0)) =
      (∑ r ∈ range (n + 1), D (j + 2 * r) * coeff (2 * r) P) +
      ∑ r ∈ range (n + 1), D (j + (2 * r + 1)) * coeff (2 * r + 1) P := by
  let f (i : ℕ) := D i * (if j ≤ i then coeff (i - j) P else 0)
  change (∑ i ∈ range (n + 1), f i) = _
  calc
    _ = ∑ i ∈ range (j + 2 * (n + 1)), f i := by
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range, Nat.not_lt] at hi
      simp [f, hD i (by omega)]
    _ = ∑ i ∈ range (2 * (n + 1)), f (j + i) := by
      rw [sum_range_add, sum_eq_zero (f := f) (s := range j), zero_add]
      intro i hi
      simp [f, show ¬j ≤ i by have := mem_range.mp hi; omega]
    _ = _ := by
      rw [sum_range_pairs]
      simp [f]

/-- Column series of the candidate, before the change (H=xf_2). -/
private noncomputable def column (G R H : S) (j : ℕ) : S :=
  if j % 2 = 0 then G * H ^ (j / 2) else G * R * H ^ (j / 2)

@[simp] private theorem column_even (G R H : S) (m : ℕ) :
    column G R H (2 * m) = G * H ^ m := by
  simp [column, show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]

@[simp] private theorem column_odd (G R H : S) (m : ℕ) :
    column G R H (2 * m + 1) = G * R * H ^ m := by
  simp [column, show (2 * m + 1) / 2 = m by omega]

private noncomputable def candidate (G R H : S) (n j : ℕ) : K := coeff n (column G R H j)

private theorem column_order_bound (G R H : S) (hR : R.order = 1) (hH : H.order = 2) (j : ℕ) :
    (↑j : ℕ∞) ≤ (column G R H j).order := by
  have hp (m : ℕ) : (H ^ m).order = (↑(2 * m) : ℕ∞) := by
    rw [order_pow, hH, nsmul_eq_mul, ENat.natCast_mul, mul_comm]
    rfl
  by_cases hj : j % 2 = 0
  · rw [column, ite_eq_left hj, order_mul, hp]
    have hh : 2 * (j / 2) = j := by omega
    rw [hh]
    exact le_add_of_nonneg_left zero_le
  · rw [column, ite_eq_right hj, order_mul, order_mul, hR, hp, add_assoc]
    have hh : 1 + 2 * (j / 2) = j := by omega
    rw [← ENat.natCast_one, ← ENat.natCast_add, hh]
    exact le_add_of_nonneg_left zero_le

private theorem candidate_lowerTriangular (G R H : S) (hR : R.order = 1) (hH : H.order = 2) :
    LowerTriangular (candidate G R H) := by
  intro n j hnj
  apply coeff_of_lt_order n
  exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr hnj) (column_order_bound G R H hR hH j)

private theorem coeff_stripe (G R H P L U : S) (n j : ℕ)
    (hR : R.order = 1) (hH : H.order = 2)
    (he : ∀ r, column G R H (j + 2 * r) = L * H ^ r)
    (ho : ∀ r, column G R H (j + (2 * r + 1)) = U * H ^ r) :
    coeff n (L * (evenPart P).subst H + U * (oddPart P).subst H) =
      ∑ i ∈ range (n + 1), candidate G R H n i *
        (if j ≤ i then coeff (i - j) P else 0) := by
  rw [map_add, coeff_mul_subst_range hH, coeff_mul_subst_range hH,
    sum_shifted_stripe _ _ _ _ (fun i hi => candidate_lowerTriangular G R H hR hH n i hi)]
  simp only [candidate, he, ho, coeff_evenPart, coeff_oddPart]

private theorem coeff_even_start (G R H P : S) (n m : ℕ)
    (hR : R.order = 1) (hH : H.order = 2) :
    coeff n ((G * H ^ m) * (evenPart P).subst H +
      (G * R * H ^ m) * (oddPart P).subst H) =
      ∑ i ∈ range (n + 1), candidate G R H n i *
        (if 2 * m ≤ i then coeff (i - 2 * m) P else 0) := by
  apply coeff_stripe G R H P _ _ n (2 * m) hR hH
  · intro r
    rw [show 2 * m + 2 * r = 2 * (m + r) by omega, column_even, pow_add]
    ring
  · intro r
    rw [show 2 * m + (2 * r + 1) = 2 * (m + r) + 1 by omega, column_odd, pow_add]
    ring

private theorem coeff_odd_start (G R H P : S) (n m : ℕ)
    (hR : R.order = 1) (hH : H.order = 2) :
    coeff n ((G * R * H ^ m) * (evenPart P).subst H +
      (G * H ^ (m + 1)) * (oddPart P).subst H) =
      ∑ i ∈ range (n + 1), candidate G R H n i *
        (if 2 * m + 1 ≤ i then coeff (i - (2 * m + 1)) P else 0) := by
  apply coeff_stripe G R H P _ _ n (2 * m + 1) hR hH
  · intro r
    rw [show 2 * m + 1 + 2 * r = 2 * (m + r) + 1 by omega, column_odd, pow_add]
    ring
  · intro r
    rw [show 2 * m + 1 + (2 * r + 1) = 2 * (m + 1 + r) by omega, column_even, pow_add]
    ring

private theorem production_odd (A B Z : S) (i m : ℕ) :
    production A B Z i (2 * m + 1) =
      if 2 * m ≤ i then coeff (i - 2 * m) A else 0 := by
  have hpar : (2 * m + 1) % 2 = 1 := by omega
  by_cases hi : 2 * m ≤ i
  · simp [production, hpar, hi, show ¬i + 1 < 2 * m + 1 by omega,
      show i + 1 - (2 * m + 1) = i - 2 * m by omega]
  · simp [production, hi, show i + 1 < 2 * m + 1 by omega]

private theorem production_even_succ (A B Z : S) (i m : ℕ) :
    production A B Z i (2 * (m + 1)) =
      if 2 * m + 1 ≤ i then coeff (i - (2 * m + 1)) B else 0 := by
  have hj : 2 * (m + 1) ≠ 0 := by omega
  by_cases hi : 2 * m + 1 ≤ i
  · simp [production, hj, hi, show ¬i + 1 < 2 * (m + 1) by omega,
      show i + 1 - 2 * (m + 1) = i - (2 * m + 1) by omega]
  · simp [production, hj, hi, show i + 1 < 2 * (m + 1) by omega]

/-- All three column recurrences give the finite production identity. -/
private theorem candidate_followsProduction (A B Z G R H : S) (g₀ : K)
    (hR : R.order = 1) (hH : H.order = 2)
    (hr : R = x * ((evenPart A).subst H + R * (oddPart A).subst H))
    (hh : H = x * (R * (evenPart B).subst H + H * (oddPart B).subst H))
    (hg : G = C g₀ + x * (G * (evenPart Z).subst H + G * R * (oddPart Z).subst H)) :
    FollowsProduction (candidate G R H) A B Z := by
  intro n j
  have hz : candidate G R H (n + 1) 0 =
      ∑ i ∈ range (n + 1), candidate G R H n i * production A B Z i 0 := by
    have hc : column G R H 0 = G := by
      simpa only [Nat.mul_zero, pow_zero, mul_one] using column_even G R H 0
    change coeff (n + 1) (column G R H 0) = _
    conv_lhs => rw [hc, hg]
    rw [map_add, coeff_C, ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul]
    simpa [production, candidate] using coeff_even_start G R H Z n 0 hR hH
  have hodd (m : ℕ) : candidate G R H (n + 1) (2 * m + 1) =
      ∑ i ∈ range (n + 1), candidate G R H n i * production A B Z i (2 * m + 1) := by
    have hc : column G R H (2 * m + 1) =
        x * ((G * H ^ m) * (evenPart A).subst H +
          (G * R * H ^ m) * (oddPart A).subst H) := by
      rw [column_odd]
      calc
        G * R * H ^ m =
            G * (x * ((evenPart A).subst H + R * (oddPart A).subst H)) * H ^ m :=
          congrArg (fun f : S => G * f * H ^ m) hr
        _ = _ := by ring
    change coeff (n + 1) (column G R H (2 * m + 1)) = _
    rw [hc, coeff_succ_X_mul]
    simpa only [production_odd] using coeff_even_start G R H A n m hR hH
  have heven (m : ℕ) : candidate G R H (n + 1) (2 * (m + 1)) =
      ∑ i ∈ range (n + 1), candidate G R H n i * production A B Z i (2 * (m + 1)) := by
    have hc : column G R H (2 * (m + 1)) =
        x * ((G * R * H ^ m) * (evenPart B).subst H +
          (G * H ^ (m + 1)) * (oddPart B).subst H) := by
      rw [column_even]
      calc
        G * H ^ (m + 1) = (G * H ^ m) * H := by rw [pow_succ, mul_assoc]
        _ = (G * H ^ m) * (x * (R * (evenPart B).subst H + H * (oddPart B).subst H)) :=
          congrArg (fun f : S => (G * H ^ m) * f) hh
        _ = _ := by rw [pow_succ]; ring
    change coeff (n + 1) (column G R H (2 * (m + 1))) = _
    rw [hc, coeff_succ_X_mul]
    simpa only [production_even_succ] using coeff_odd_start G R H B n m hR hH
  by_cases hj : j = 0
  · simpa only [hj] using hz
  by_cases hpar : j % 2 = 0
  · have he : j = 2 * (j / 2 - 1 + 1) := by omega
    conv_lhs => rw [he]
    conv_rhs => rw [he]
    exact heven (j / 2 - 1)
  · have ho : j = 2 * (j / 2) + 1 := by omega
    conv_lhs => rw [ho]
    conv_rhs => rw [ho]
    exact hodd (j / 2)

/-- The first row uniquely determines all rows under the production identity. -/
private theorem row_uniqueness {M N : ℕ → ℕ → K} {A B Z : S}
    (hM : FollowsProduction M A B Z) (hN : FollowsProduction N A B Z)
    (h₀ : ∀ j, M 0 j = N 0 j) : ∀ n j, M n j = N n j := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih =>
    intro j
    rw [hM, hN]
    simp only [ih]

/-- Definition 3 over a field, with oddness expressed by vanishing even coefficients. -/
def IsSprugnoli (M : ℕ → ℕ → K) : Prop :=
  ∃ g f₁ f₂ : S,
    g.constantCoeff ≠ 0 ∧ f₁.constantCoeff = 0 ∧ coeff 1 f₁ ≠ 0 ∧
    f₂.constantCoeff = 0 ∧ coeff 1 f₂ ≠ 0 ∧ (∀ r, coeff (2 * r) f₂ = 0) ∧
    (∀ n m, M n (2 * m) = coeff n (g * (x * f₂) ^ m)) ∧
    (∀ n m, M n (2 * m + 1) = coeff n (g * f₁ * (x * f₂) ^ m))

/-- An infinite lower triangular matrix with a right inverse has nonzero diagonal.
The right inverse may be any matrix because each product row is a finite sum. -/
private theorem diagonal_ne_zero_of_rightInverse {M N : ℕ → ℕ → K}
    (hMN : ∀ n j, (∑ i ∈ range (n + 1), M n i * N i j) = if n = j then 1 else 0) :
    ∀ n, M n n ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hz : ∀ i, i < n → N i n = 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i hii =>
        intro hin
        have h := hMN i n
        rw [ite_eq_right (Nat.ne_of_lt hin),
          sum_eq_single_of_mem i (mem_range.mpr (by omega))] at h
        · exact (mul_eq_zero.mp h).resolve_left (ih i hin)
        · intro k hk hki
          have hki : k < i := by have := mem_range.mp hk; omega
          rw [hii k hki (hki.trans hin), mul_zero]
    have h := hMN n n
    rw [ite_eq_left rfl, sum_eq_single_of_mem n (mem_range.mpr (by omega))] at h
    · intro hM
      rw [hM, zero_mul] at h
      exact zero_ne_one h
    · intro i hi hin
      rw [hz i (by have := mem_range.mp hi; omega), mul_zero]

/-- The two column formulas, with the leading coefficients determined by the stripes. -/
private theorem reconstruct {M : ℕ → ℕ → K} {A B Z : S}
    (htri : LowerTriangular M) (hdiag : ∀ n, M n n ≠ 0)
    (hrec : FollowsProduction M A B Z)
    (heven : ∀ r, coeff (2 * r + 1) (A + B) = 0) :
    ∃ g f₁ f₂ : S,
      g.constantCoeff = M 0 0 ∧ f₁.constantCoeff = 0 ∧ coeff 1 f₁ = A.constantCoeff ∧
      coeff 1 f₂ = A.constantCoeff * B.constantCoeff ∧ (∀ r, coeff (2 * r) f₂ = 0) ∧
      (∀ n m, M n (2 * m) = coeff n (g * (x * f₂) ^ m)) ∧
      (∀ n m, M n (2 * m + 1) = coeff n (g * f₁ * (x * f₂) ^ m)) := by
  obtain ⟨ha, hb⟩ := stripe_constants_ne_zero hrec hdiag
  obtain ⟨G, R, H, F, hG0, hR0, hR1, hH0, hH2, hHF, hF1, hFe, _, hr, hh, hg⟩ :=
    series_solution A B Z (M 0 0) ha hb (by simpa only [map_add] using heven)
  have hordR : R.order = 1 := by
    apply (order_eq_nat (n := 1)).mpr
    refine ⟨hR1 ▸ ha, ?_⟩
    intro i hi
    have : i = 0 := by omega
    simpa only [this, coeff_zero_eq_constantCoeff_apply] using hR0
  have hordH : H.order = 2 := by
    apply (order_eq_nat (n := 2)).mpr
    refine ⟨hH2 ▸ mul_ne_zero ha hb, ?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa only [coeff_zero_eq_constantCoeff_apply] using hH0
    · rw [hHF, show (1 : ℕ) = 0 + 1 by rfl, coeff_succ_X_mul]
      simpa only [Nat.mul_zero] using hFe 0
  have hfirst (j : ℕ) : M 0 j = candidate G R H 0 j := by
    by_cases hj : j = 0
    · subst j
      simpa [candidate, column, coeff_zero_eq_constantCoeff_apply] using hG0.symm
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
      rw [htri 0 j hjpos, candidate_lowerTriangular G R H hordR hordH 0 j hjpos]
  have hmatch := row_uniqueness hrec
    (candidate_followsProduction A B Z G R H (M 0 0) hordR hordH hr hh hg) hfirst
  refine ⟨G, R, F, hG0, hR0, hR1, hF1, hFe, ?_, ?_⟩
  · intro n m
    simpa only [candidate, column_even, hHF] using hmatch n (2 * m)
  · intro n m
    simpa only [candidate, column_odd, hHF] using hmatch n (2 * m + 1)

/-- Conjecture 38 over any field. A right inverse is sufficient for the
invertibility hypothesis, since the proof uses only the nonzero diagonal. -/
theorem result {M : ℕ → ℕ → K} {A B Z : S}
    (htri : LowerTriangular M)
    (hinv : ∃ N : ℕ → ℕ → K,
      ∀ n j, (∑ i ∈ range (n + 1), M n i * N i j) = if n = j then 1 else 0)
    (hrec : FollowsProduction M A B Z)
    (heven : ∀ r, coeff (2 * r + 1) (A + B) = 0) :
    IsSprugnoli M := by
  obtain ⟨N, hMN⟩ := hinv
  have hdiag := diagonal_ne_zero_of_rightInverse hMN
  obtain ⟨ha, hb⟩ := stripe_constants_ne_zero hrec hdiag
  obtain ⟨g, f₁, f₂, hg, hf₁0, hf₁1, hf₂1, hf₂e, he, ho⟩ :=
    reconstruct htri hdiag hrec heven
  exact ⟨g, f₁, f₂, hg ▸ hdiag 0, hf₁0, hf₁1 ▸ ha,
    by simpa only [Nat.mul_zero, coeff_zero_eq_constantCoeff_apply] using hf₂e 0,
    hf₂1 ▸ mul_ne_zero ha hb, hf₂e, he, ho⟩

end D5.S1.Recurrence.Algebraic.BarryConjecture38
