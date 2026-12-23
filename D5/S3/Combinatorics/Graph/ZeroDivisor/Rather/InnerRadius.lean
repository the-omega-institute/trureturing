/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/InnerRadius
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/Rather/InnerRadius
   mirror-E: none(waiver:unbounded-prime-power-graph-family)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic]
   utility: none
   digest: The shifted independence expression is nonzero in the punctured closed half disk. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
The shifted independence expression is nonzero in the punctured closed half disk.
admission_basis: escape-witness
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open Finset

namespace RatherAnnulus

private theorem nonzero_of_dominant {a b : ℂ} (h : ‖b‖ < ‖a‖) : a + b ≠ 0 := by
  intro hz
  have he : b = -a := eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hz)
  rw [he, norm_neg] at h
  exact (lt_irrefl _ h)

theorem half_decay {u : ℕ} (hu : 4 ≤ u) :
    (u : ℝ) * (1 / 2 : ℝ) ^ u ≤ 1 / 4 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
  clear hu
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 4 + (n + 1) = (4 + n) + 1 by omega, pow_succ, Nat.cast_add, Nat.cast_one]
    have hn : (1 : ℝ) ≤ (↑(4 + n) : ℝ) := by exact_mod_cast (show 1 ≤ 4 + n by omega)
    calc
      ((↑(4 + n) : ℝ) + 1) * ((1 / 2 : ℝ) ^ (4 + n) * (1 / 2)) ≤
          (↑(4 + n) : ℝ) * (1 / 2 : ℝ) ^ (4 + n) := by
        have h : 0 ≤ (1 / 2 : ℝ) ^ (4 + n) := by positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) h]
      _ ≤ 1 / 4 := ih

private theorem norm_pow_le_half {y : ℂ} (hy : ‖y‖ ≤ 1 / 2)
    {a b : ℕ} (hab : a ≤ b) : ‖y ^ b‖ ≤ (1 / 2 : ℝ) ^ a := by
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hy _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab)

private theorem norm_low_term_le {y : ℂ} (hy : ‖y‖ ≤ 1 / 2)
    {a b e : ℕ} (hb : 2 ≤ b) (he : a ≤ e) :
    ‖(y ^ b - 1) * y ^ e‖ ≤ (5 / 4 : ℝ) * (1 / 2) ^ a := by
  have hbnd := norm_pow_le_half hy hb
  norm_num only [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hbnd
  have hsub : ‖y ^ b - 1‖ ≤ (5 / 4 : ℝ) := by
    have h := norm_sub_le (y ^ b) (1 : ℂ)
    rw [norm_one] at h
    linarith
  rw [norm_mul]
  exact mul_le_mul hsub (norm_pow_le_half hy he) (norm_nonneg _) (by norm_num)

/-- Inner dominance after taking out the least power. The exceptional low-layer term
has gap at least two, and the other layers have the stated exponent and mass bounds. -/
private theorem inner_dominance {ι : Type*} (s : Finset ι) {y : ℂ} (hy : ‖y‖ ≤ 1 / 2)
    {u k a e₀ b₀ c : ℕ} (hu : 4 ≤ u) (hk : 4 * k ≤ u) (ha : u ≤ a)
    (he₀ : 2 ≤ e₀) (hb₀ : 2 ≤ b₀) (hc : 1 ≤ c)
    (e b : ℕ → ℕ) (he : ∀ i ∈ range k, u ≤ e i)
    (hb : ∀ i ∈ range k, 2 ≤ b i)
    (gap weight : ι → ℕ) (hg : ∀ i ∈ s, u + 2 ≤ gap i)
    (hw : 2 * (∑ i ∈ s, weight i) < u) :
    (c : ℂ) * (y - 1) +
      (y ^ a + (y ^ b₀ - 1) * y ^ e₀ +
        (∑ i ∈ range k, (y ^ b i - 1) * y ^ e i) +
        (y - 1) * (∑ i ∈ s, (weight i : ℂ) * y ^ gap i)) ≠ 0 := by
  have hmain : (1 / 2 : ℝ) ≤ ‖(c : ℂ) * (y - 1)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) y
    rw [norm_one, norm_sub_rev] at h
    have hhalf : (1 / 2 : ℝ) ≤ ‖y - 1‖ := by linarith
    rw [norm_mul, Complex.norm_natCast]
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    simpa using mul_le_mul hc' hhalf (by norm_num) (by positivity)
  have hA := norm_pow_le_half hy (hu.trans ha)
  norm_num only [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num] at hA
  have h₀ := norm_low_term_le hy hb₀ he₀
  norm_num only [show (5 / 4 : ℝ) * (1 / 2 : ℝ) ^ 2 = 5 / 16 by norm_num] at h₀
  have hmass := half_decay hu
  have hK : (k : ℝ) ≤ (u : ℝ) / 4 := by
    have : (4 : ℝ) * k ≤ u := by exact_mod_cast hk
    linarith
  have hlow : ‖∑ i ∈ range k, (y ^ b i - 1) * y ^ e i‖ ≤ 5 / 64 := by
    calc
      _ ≤ ∑ i ∈ range k, ‖(y ^ b i - 1) * y ^ e i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range k, (5 / 4 : ℝ) * (1 / 2) ^ u :=
        sum_le_sum fun i hi => norm_low_term_le hy (hb i hi) (he i hi)
      _ ≤ 5 / 64 := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        have h := mul_le_mul_of_nonneg_right hK
          (show 0 ≤ (5 / 4 : ℝ) * (1 / 2) ^ u by positivity)
        linarith only [h, hmass]
  have hy₁ : ‖y - 1‖ ≤ (3 / 2 : ℝ) := by
    have h := norm_sub_le y (1 : ℂ)
    rw [norm_one] at h
    linarith
  have hW : (∑ i ∈ s, (weight i : ℝ)) < (u : ℝ) / 2 := by
    have h : (2 : ℝ) * (↑(∑ i ∈ s, weight i) : ℝ) < u := by exact_mod_cast hw
    push_cast at h
    linarith
  have hhigh : ‖(y - 1) * (∑ i ∈ s, (weight i : ℂ) * y ^ gap i)‖ < 3 / 64 := by
    have hs : ‖∑ i ∈ s, (weight i : ℂ) * y ^ gap i‖ ≤
        (∑ i ∈ s, (weight i : ℝ)) * (1 / 2) ^ (u + 2) := by
      rw [sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_pow_le_half hy (hg i hi)) (by positivity)
    rw [norm_mul]
    calc
      _ ≤ (3 / 2 : ℝ) * ((∑ i ∈ s, (weight i : ℝ)) * (1 / 2) ^ (u + 2)) :=
        mul_le_mul hy₁ hs (norm_nonneg _) (by norm_num)
      _ < (3 / 2 : ℝ) * ((u : ℝ) / 2 * (1 / 2) ^ (u + 2)) := by gcongr
      _ ≤ 3 / 64 := by
        rw [pow_add]
        norm_num
        linarith only [hmass]
  apply nonzero_of_dominant
  apply lt_of_lt_of_le _ hmain
  calc
    _ ≤ ‖y ^ a + (y ^ b₀ - 1) * y ^ e₀ +
        (∑ i ∈ range k, (y ^ b i - 1) * y ^ e i)‖ +
        ‖(y - 1) * (∑ i ∈ s, (weight i : ℂ) * y ^ gap i)‖ := norm_add_le _ _
    _ ≤ (‖y ^ a‖ + ‖(y ^ b₀ - 1) * y ^ e₀‖) +
        ‖∑ i ∈ range k, (y ^ b i - 1) * y ^ e i‖ +
        ‖(y - 1) * (∑ i ∈ s, (weight i : ℂ) * y ^ gap i)‖ := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < 1 / 2 := by linarith
end RatherAnnulus

open scoped BigOperators
open Finset

namespace RatherAnnulus

def u (p h : ℕ) : ℕ := p ^ (h - 1)
def k (h : ℕ) : ℕ := (h - 1) / 2
def start (h : ℕ) : ℕ := k h + 1
def d (p h : ℕ) : ℕ := (p - 1) * u p h
def c (p q h : ℕ) : ℕ := (q - 1) * u p h
def b (p h j : ℕ) : ℕ := (p - 1) * p ^ (h - 1 - j)
def t (p q h j : ℕ) : ℕ := (q - 1) * (u p h - p ^ j)
def f (p q h j : ℕ) : ℕ := p ^ h - p ^ (h - j) + t p q h j
def l (p q h j : ℕ) : ℕ := p ^ h - p ^ j + t p q h j

/-- The complex evaluation of the shifted expression of Rather's Theorem 3.4. -/
noncomputable def shifted (p q h : ℕ) (y : ℂ) : ℂ :=
  y ^ c p q h +
    (∑ j ∈ range (start h), (y ^ b p h j - 1) * y ^ f p q h j) +
    (y - 1) * ∑ j ∈ Ico (start h) h, (b p h j : ℂ) * y ^ l p q h j

private theorem pow_eq_mul_u {p h : ℕ} (hh : 1 ≤ h) : p ^ h = p * u p h := by
  unfold u
  rw [← pow_succ']
  congr 1
  omega

private theorem u_eq_mul_prev {p h : ℕ} (hh : 2 ≤ h) :
    u p h = p * p ^ (h - 2) := by
  unfold u
  rw [← pow_succ']
  congr 1
  omega

private theorem pow_bound {p i j : ℕ} (hp : 2 ≤ p) (hij : i ≤ j) :
    p ^ i ≤ p ^ j :=
  Nat.pow_le_pow_right (by omega) hij

private theorem u_ge_four {p h : ℕ} (hp : 2 ≤ p) (hh : 3 ≤ h) : 4 ≤ u p h := by
  calc
    4 = 2 ^ 2 := rfl
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp _
    _ ≤ u p h := pow_bound hp (by omega)

private theorem two_mul_le_pow_two {n : ℕ} (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 2 + (i + 1) = (2 + i) + 1 by omega, pow_succ]
    omega

private theorem k_bound {p h : ℕ} (hp : 2 ≤ p) (hh : 3 ≤ h) : 4 * k h ≤ u p h := by
  unfold k u
  calc
    _ ≤ 2 * (h - 1) := by omega
    _ ≤ 2 ^ (h - 1) := two_mul_le_pow_two (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hp _

private theorem b_ge_two {p h j : ℕ} (hp : 2 ≤ p) (hh : 3 ≤ h)
    (hj : j < start h) : 2 ≤ b p h j := by
  have hidx : 1 ≤ h - 1 - j := by unfold start k at hj; omega
  have hpow := pow_bound (p := p) hp hidx
  rw [pow_one] at hpow
  unfold b
  exact hp.trans (hpow.trans (by
    simpa using Nat.mul_le_mul_right (p ^ (h - 1 - j)) (show 1 ≤ p - 1 by omega)))

private theorem f_zero_gap {p q h : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hh : 3 ≤ h) :
    d p h + 2 ≤ f p q h 0 := by
  have hlarge : p + 2 ≤ u p h := calc
    _ ≤ p ^ 2 := by nlinarith
    _ ≤ _ := pow_bound hp (by omega)
  have hmulBound := Nat.mul_le_mul_right (u p h - 1) (show p ≤ q - 1 by omega)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one] at hmulBound
  unfold f t d
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, zero_add]
  rw [Nat.mul_sub_right_distrib, Nat.one_mul]
  have hmul : u p h ≤ p * u p h := by
    simpa using Nat.mul_le_mul_right (u p h) (show 1 ≤ p by omega)
  omega

private theorem f_succ_gap {p q h j : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hh : 3 ≤ h) (hj₀ : 1 ≤ j) (hj : j < start h) :
    d p h + u p h ≤ f p q h j := by
  have hj' : j ≤ h - 2 := by unfold start k at hj; omega
  have hpj := pow_bound (p := p) hp hj'
  have hU := u_eq_mul_prev (p := p) (by omega : 2 ≤ h)
  have hT := Nat.mul_le_mul (show p ≤ q - 1 by omega)
    (show (p - 1) * p ^ (h - 2) ≤ u p h - p ^ j by
      rw [Nat.mul_sub_right_distrib, Nat.one_mul, ← hU]
      omega)
  have ht : d p h ≤ t p q h j := by
    unfold t d
    rw [hU]
    rw [hU] at hT
    simpa only [Nat.mul_left_comm] using hT
  have hpow : p ^ (h - j) ≤ u p h := pow_bound hp (by omega)
  have hU' : d p h ≤ p ^ h - p ^ (h - j) := by
    rw [pow_eq_mul_u (p := p) (by omega : 1 ≤ h)]
    unfold d
    rw [Nat.mul_sub_right_distrib, Nat.one_mul]
    omega
  have hdu : u p h ≤ d p h := by
    unfold d
    simpa using Nat.mul_le_mul_right (u p h) (show 1 ≤ p - 1 by omega)
  unfold f
  omega

private theorem c_gap {p q h : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    d p h + u p h ≤ c p q h := by
  have hmulBound := Nat.mul_le_mul_right (u p h) (show p ≤ q - 1 by omega)
  unfold c d
  rw [Nat.mul_sub_right_distrib, Nat.one_mul]
  have h' : u p h ≤ p * u p h := by
    simpa using Nat.mul_le_mul_right (u p h) (show 1 ≤ p by omega)
  omega

private theorem l_last {p q h : ℕ} (hh : 1 ≤ h) : l p q h (h - 1) = d p h := by
  unfold l t
  change p ^ h - u p h + (q - 1) * (u p h - u p h) = d p h
  rw [pow_eq_mul_u hh, Nat.sub_self, Nat.mul_zero, Nat.add_zero, d,
    Nat.mul_sub_right_distrib, Nat.one_mul]

private theorem b_last {p h : ℕ} : b p h (h - 1) = p - 1 := by
  simp [b]

private theorem l_gap {p q h j : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hh : 3 ≤ h)
    (hj : j < h - 1) : d p h + (u p h + 2) ≤ l p q h j := by
  have hpj := pow_bound (p := p) hp (show j ≤ h - 2 by omega)
  have hprev := u_eq_mul_prev (p := p) (by omega : 2 ≤ h)
  have htwo := Nat.mul_le_mul_right (p ^ (h - 2)) hp
  have hu := u_ge_four hp hh
  have hgap : u p h + 2 ≤ 3 * (u p h - p ^ j) := by omega
  have ht := Nat.mul_le_mul_right (u p h - p ^ j) (show 2 ≤ q - 1 by omega)
  have hpju : p ^ j ≤ u p h := pow_bound hp (by omega)
  have hup : u p h ≤ p * u p h := by
    simpa using Nat.mul_le_mul_right (u p h) (show 1 ≤ p by omega)
  have hsplit : p * u p h - p ^ j = (p - 1) * u p h + (u p h - p ^ j) := by
    rw [Nat.mul_sub_right_distrib, Nat.one_mul]
    omega
  unfold l t d
  rw [pow_eq_mul_u (p := p) (by omega : 1 ≤ h), hsplit]
  omega

/-- The weights in any consecutive block of valuation layers telescope. -/
theorem sum_layer_weights {p a z h : ℕ} (hp : 1 ≤ p) (haz : a ≤ z) (hzh : z ≤ h) :
    ∑ j ∈ Ico a z, b p h j = p ^ (h - a) - p ^ (h - z) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le haz
  clear haz
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : a + n < h := by omega
    have hpow : p ^ (h - (a + n)) = p * p ^ (h - 1 - (a + n)) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [show a + (n + 1) = (a + n) + 1 by omega,
      sum_Ico_succ_top (show a ≤ a + n by omega), ih (by omega)]
    have hle : p ^ (h - (a + n)) ≤ p ^ (h - a) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hE : h - (a + n + 1) = h - 1 - (a + n) := by omega
    rw [hE, b, Nat.mul_sub_right_distrib, Nat.one_mul, ← hpow]
    have hle' : p ^ (h - 1 - (a + n)) ≤ p ^ (h - (a + n)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

private theorem inner_weight_bound {p h : ℕ} (hp : 2 ≤ p) (hh : 3 ≤ h) :
    2 * (∑ j ∈ Ico (start h) (h - 1), b p h j) < u p h := by
  have hs : start h ≤ h - 1 := by unfold start k; omega
  have he : h - start h ≤ h - 2 := by unfold start k; omega
  have htwo := Nat.mul_le_mul_right (p ^ (h - 2)) hp
  have hpow := pow_bound (p := p) hp he
  have hu := u_eq_mul_prev (p := p) (by omega : 2 ≤ h)
  have huPos : 0 < u p h := Nat.pow_pos (by omega)
  rw [sum_layer_weights (by omega) hs (by omega),
    show h - (h - 1) = 1 by omega, pow_one]
  omega

/-- The shifted sparse expression has no nonzero zero in the closed inner disk. -/
theorem shifted_nonzero_inner {p q h : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hh : 3 ≤ h)
    {y : ℂ} (hy₀ : y ≠ 0) (hy : ‖y‖ ≤ 1 / 2) : shifted p q h y ≠ 0 := by
  let a := d p h
  have hs : start h ≤ h - 1 := by unfold start k; omega
  have hca : a ≤ c p q h := (Nat.le_add_right _ _).trans (c_gap hp hpq)
  have hfa (j : ℕ) (hj : j < start h) : a ≤ f p q h j := by
    by_cases hz : j = 0
    · subst j
      exact (Nat.le_add_right _ _).trans (f_zero_gap hp hpq hh)
    · exact (Nat.le_add_right _ _).trans (f_succ_gap hp hpq hh (by omega) hj)
  have hla (j : ℕ) (hj : j ∈ Ico (start h) (h - 1)) : a ≤ l p q h j :=
    (Nat.le_add_right _ _).trans (l_gap hp hpq hh (mem_Ico.mp hj).2)
  let P := y ^ (c p q h - a) + (y ^ b p h 0 - 1) * y ^ (f p q h 0 - a) +
    (∑ i ∈ range (k h), (y ^ b p h (i + 1) - 1) * y ^ (f p q h (i + 1) - a)) +
    (y - 1) * ∑ j ∈ Ico (start h) (h - 1), (b p h j : ℂ) * y ^ (l p q h j - a)
  have hmain := inner_dominance (Ico (start h) (h - 1)) hy
    (u_ge_four hp hh) (k_bound hp hh)
    (show u p h ≤ c p q h - a by have := c_gap (h := h) hp hpq; omega)
    (show 2 ≤ f p q h 0 - a by have := f_zero_gap hp hpq hh; omega)
    (b_ge_two hp hh (show 0 < start h from Nat.zero_lt_succ _))
    (show 1 ≤ p - 1 by omega)
    (fun i => f p q h (i + 1) - a) (fun i => b p h (i + 1))
    (fun i hi => by
      have hbnd := f_succ_gap hp hpq hh (j := i + 1) (by omega)
        (show i + 1 < start h from Nat.succ_lt_succ (mem_range.mp hi))
      omega)
    (fun i hi => b_ge_two hp hh (Nat.succ_lt_succ (mem_range.mp hi)))
    (fun j => l p q h j - a) (b p h)
    (fun j hj => by have := l_gap hp hpq hh (mem_Ico.mp hj).2; omega)
    (inner_weight_bound hp hh)
  have heq : shifted p q h y = y ^ a * ((↑(p - 1) : ℂ) * (y - 1) + P) := by
    have hpows (e : ℕ) (he : a ≤ e) : y ^ a * y ^ (e - a) = y ^ e := by
      rw [← pow_add, show a + (e - a) = e by omega]
    have hsplit := sum_Ico_succ_top hs (fun j => (b p h j : ℂ) * y ^ l p q h j)
    rw [show h - 1 + 1 = h by omega, l_last (by omega : 1 ≤ h), b_last] at hsplit
    unfold shifted
    rw [hsplit]
    have hlow : y ^ a * (∑ j ∈ range (start h),
        (y ^ b p h j - 1) * y ^ (f p q h j - a)) =
        ∑ j ∈ range (start h), (y ^ b p h j - 1) * y ^ f p q h j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mul_left_comm, hpows _ (hfa _ (mem_range.mp hj))]
    have hhigh : y ^ a * (∑ j ∈ Ico (start h) (h - 1),
        (b p h j : ℂ) * y ^ (l p q h j - a)) =
        ∑ j ∈ Ico (start h) (h - 1), (b p h j : ℂ) * y ^ l p q h j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mul_left_comm, hpows _ (hla _ hj)]
    have hsplitLow (g : ℕ → ℂ) :
        ∑ j ∈ range (start h), g j = (∑ i ∈ range (k h), g (i + 1)) + g 0 :=
      sum_range_succ' _ _
    rw [hsplitLow] at hlow
    rw [mul_add, hsplitLow] at hlow
    dsimp only [P]
    simp only [mul_add]
    rw [hpows _ hca, mul_left_comm (y ^ a) (y - 1), hhigh, hsplitLow]
    have haeq : y ^ d p h = y ^ a := rfl
    rw [haeq]
    linear_combination -hlow

  rw [heq]
  exact mul_ne_zero (pow_ne_zero _ hy₀) hmain


end RatherAnnulus
