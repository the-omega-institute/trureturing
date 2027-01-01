/- GID: D5/S3/QuadraticForms/NineCpsdRotation
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/NineCpsdRotation
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact coprime modular rotation and real row-budget transitions with unique terminal equality in the order-nine weighted tetris construction. -/
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
set_option autoImplicit false
namespace D5.S3.QuadraticForms.NineCpsdRotation

theorem nextResidue (p q k : ℕ) (hp : p<q) :
    ((k+1)*p)%q = ((k*p)%q+p)%q := by
  rw [Nat.add_mul, one_mul, Nat.add_mod, Nat.mod_eq_of_lt hp]

theorem strictResidue (p q k : ℕ) (_hq : 0<q) (hc : q.Coprime p)
    (hk : 0<k) (hkq : k<q) : 0<(k*p)%q := by
  by_contra! hz
  have h0 : (k*p)%q=0 := by omega
  have hdiv : q ∣ k*p := Nat.dvd_of_mod_eq_zero h0
  have hd : q∣k := hc.dvd_of_dvd_mul_right hdiv
  exact (not_le_of_gt hkq) (Nat.le_of_dvd hk hd)

theorem wrapEquality (p q k : ℕ) (hp : 0<p) (hpq : p<q)
    (hc : q.Coprime p) (hk : 0<k) (hkq : k<q) :
    (k*p)%q+p=q ↔ k+1=q := by
  constructor
  · intro h
    have h0 : ((k+1)*p)%q=0 := by rw [nextResidue p q k hpq,h,Nat.mod_self]
    have hd : q∣(k+1) := hc.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)
    have hle := Nat.le_of_dvd (by omega : 0<k+1) hd
    omega
  · intro h
    have h0 : ((k+1)*p)%q=0 := by rw [h]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_right q p)
    rw [nextResidue p q k hpq] at h0
    have hr := Nat.mod_lt (k*p) (by omega : 0<q)
    by_cases hlt : (k*p)%q+p<q
    · rw [Nat.mod_eq_of_lt hlt] at h0
      omega
    · have hge : q≤(k*p)%q+p := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : (k*p)%q+p-q<q)] at h0
      omega

theorem nextResidueLow (p q k : ℕ) (hpq : p<q) (h : (k*p)%q+p<q) :
    ((k+1)*p)%q=(k*p)%q+p := by
  rw [nextResidue p q k hpq, Nat.mod_eq_of_lt h]

theorem nextResidueHigh (p q k : ℕ) (hpq : p<q) (h : q<(k*p)%q+p) :
    ((k+1)*p)%q=(k*p)%q+p-q := by
  have hr := Nat.mod_lt (k*p) (by omega : 0<q)
  rw [nextResidue p q k hpq, Nat.mod_eq_sub_mod h.le,
    Nat.mod_eq_of_lt (by omega : (k*p)%q+p-q<q)]


noncomputable section

def specialBudget (p q k : ℕ) : ℝ := 3/4+(1/4)*((↑((k*p)%q):ℝ)/(q:ℝ))
def drift (p q : ℕ) : ℝ := (p:ℝ)/(8*(q:ℝ))

theorem specialBudgetBounds (p q k : ℕ) (hq : 0<q) :
    3/4≤specialBudget p q k ∧ specialBudget p q k<1 := by
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hr : (↑((k*p)%q):ℝ)<q := by exact_mod_cast Nat.mod_lt (k*p) hq
  have h0 : (0:ℝ)≤(↑((k*p)%q):ℝ) := by positivity
  have hdiv : (↑((k*p)%q):ℝ)/(q:ℝ)<1 := (div_lt_one hqr).2 hr
  have hdiv0 : 0≤(↑((k*p)%q):ℝ)/(q:ℝ) := div_nonneg h0 hqr.le
  unfold specialBudget
  constructor <;> linarith

theorem driftBounds (p q : ℕ) (hp : 0<p) (hpq : p<q) :
    0<drift p q ∧ drift p q<1/8 := by
  have hqr : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hpr : (0:ℝ)<p := by exact_mod_cast hp
  have hpqr : (p:ℝ)<q := by exact_mod_cast hpq
  unfold drift
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0<8*(q:ℝ))).2
    linarith

theorem lowBudgetUpdate (p q k : ℕ) (hpq : p<q) (h : (k*p)%q+p<q) :
    specialBudget p q (k+1)=specialBudget p q k+2*drift p q := by
  unfold specialBudget drift
  rw [nextResidueLow p q k hpq h, Nat.cast_add]
  have hq : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by omega)
  field_simp
  ring

theorem highBudgetUpdate (p q k : ℕ) (hpq : p<q) (h : q<(k*p)%q+p) :
    specialBudget p q (k+1)=specialBudget p q k+2*drift p q-1/4 := by
  unfold specialBudget drift
  rw [nextResidueHigh p q k hpq h, Nat.cast_sub h.le, Nat.cast_add]
  have hq : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by omega)
  field_simp
  ring

theorem terminalBudget (p q k : ℕ) (hp : 0<p) (hpq : p<q)
    (hc : q.Coprime p) (hk : 0<k) (hkq : k<q) :
    specialBudget p q k+2*drift p q=1 ↔ k+1=q := by
  rw [← wrapEquality p q k hp hpq hc hk hkq]
  have hq : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by omega)
  unfold specialBudget drift
  constructor
  · intro h
    field_simp at h
    have hr : (↑((k*p)%q):ℝ)+(p:ℝ)=(q:ℝ) := by linarith
    exact_mod_cast hr
  · intro h
    have hr : (↑((k*p)%q):ℝ)+(p:ℝ)=(q:ℝ) := by exact_mod_cast h
    field_simp
    linarith

end
end D5.S3.QuadraticForms.NineCpsdRotation
