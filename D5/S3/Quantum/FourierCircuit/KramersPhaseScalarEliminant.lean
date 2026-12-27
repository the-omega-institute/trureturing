/- GID: D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant
   mirror-E: none(waiver:exact-unit-cubic-affine-gate-eliminant)
   anchors: []
   utility: none
   digest: Exact nonnegative scalar elimination of a finite real affine gate family on the three unit cubic phases. -/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open scoped ComplexConjugate BigOperators
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.KramersPhaseScalarEliminant

/-- Real affine residual on a complex comparison phase. -/
def gate (c : ℝ) (G h : ℂ) : ℝ := c+2*(G*h).re

/-- Sum of squared gate residuals, with no sign cancellation. -/
def score {ι : Type*} (s : Finset ι) (c : ι→ℝ) (G : ι→ℂ) (h : ℂ) : ℝ :=
    ∑ i ∈ s, (gate (c i) (G i) h)^2

/-- Constant coefficient of the reduced gate-square sum. -/
def coeffU {ι : Type*} (s : Finset ι) (c : ι→ℝ) (G : ι→ℂ) : ℝ :=
    ∑ i ∈ s, ((c i)^2+2*Complex.normSq (G i))

/-- Linear coefficient after reducing the sum of gate squares on
the unit cubic h^3=k. The conjugate of k is its inverse. -/
def coeffV {ι : Type*} (s : Finset ι) (c : ι→ℝ) (G : ι→ℂ) (k : ℂ) : ℂ :=
    ∑ i ∈ s, (2*(c i:ℂ)*G i+conj k*(conj (G i))^2)

/-- Quadratic coefficient; this equals conj k * conj coeffV for
a unit cubic. -/
def coeffW {ι : Type*} (s : Finset ι) (c : ι→ℝ) (G : ι→ℂ) (k : ℂ) : ℂ :=
    ∑ i ∈ s, ((G i)^2+2*(c i:ℂ)*conj k*conj (G i))

/-- The rank-independent real scalar eliminant. -/
def delta {ι : Type*} (s : Finset ι) (c : ι→ℝ) (G : ι→ℂ) (k : ℂ) : ℝ :=
    (coeffU s c G)^3+2*(k*(coeffV s c G k)^3).re-
      3*coeffU s c G*Complex.normSq (coeffV s c G k)

private theorem ofReal_gate (c : ℝ) (G h : ℂ) :
    (gate c G h:ℂ)=(c:ℂ)+G*h+conj (G*h) := by
  apply Complex.ext <;> simp [gate,Complex.mul_re,Complex.mul_im] <;> ring

/-- At a unit cubic phase, a single squared affine gate has the
explicit reduced quadratic coefficients. -/
theorem gate_square_reduction (c : ℝ) (G k h : ℂ)
    (hh : Complex.normSq h=1) (hc : h^3=k) :
    ((gate c G h)^2:ℂ) =
      ((c^2+2*Complex.normSq G:ℝ):ℂ)+
      (2*(c:ℂ)*G+conj k*(conj G)^2)*h+
      (G^2+2*(c:ℂ)*conj k*conj G)*h^2 := by
  have hunit : h*conj h=1 := by
    rw [Complex.mul_conj,hh]
    norm_num
  have hbar2 : (conj h)^2=conj k*h := by
    rw [← hc,map_pow]
    calc
      _ = (conj h)^2*(h*conj h) := by rw [hunit,mul_one]
      _ = _ := by ring
  have hbar : conj h=conj k*h^2 := by
    rw [← hc,map_pow]
    calc
      _ = conj h*(h*conj h)^2 := by rw [hunit,one_pow,mul_one]
      _ = _ := by ring
  have hG : G*conj G=(Complex.normSq G:ℂ) := Complex.mul_conj G
  rw [ofReal_gate,map_mul,Complex.ofReal_add,
      Complex.ofReal_pow,Complex.ofReal_mul]
  norm_num
  linear_combination 2*G*conj G*hunit+2*hG+
    (conj G)^2*hbar2+2*(c:ℂ)*conj G*hbar

/-- The reduced quadratic exactly evaluates the full finite score
at every unit cubic root. -/
theorem score_reduction {ι : Type*} (s : Finset ι) (c : ι→ℝ) (G : ι→ℂ)
    (k h : ℂ) (hh : Complex.normSq h=1) (hc : h^3=k) :
    (score s c G h:ℂ)=(coeffU s c G:ℂ)+coeffV s c G k*h+
      coeffW s c G k*h^2 := by
  unfold score coeffU coeffV coeffW
  rw [Complex.ofReal_sum,Complex.ofReal_sum,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.ofReal_pow]
  exact gate_square_reduction (c i) (G i) k h hh hc

/-- The quadratic coefficient is the reciprocal-unit conjugate
of the linear coefficient. -/
theorem coeffW_eq_conj_coeffV {ι : Type*} (s : Finset ι) (c : ι→ℝ) (G : ι→ℂ)
    (k : ℂ) (hk : Complex.normSq k=1) :
    coeffW s c G k=conj k*conj (coeffV s c G k) := by
  have hunit : k*conj k=1 := by rw [Complex.mul_conj,hk]; norm_num
  unfold coeffW coeffV
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [map_add,map_mul,map_pow,Complex.conj_ofReal,map_ofNat,
    Complex.conj_conj]
  linear_combination -(G i)^2*hunit

end D5.S3.Quantum.FourierCircuit.KramersPhaseScalarEliminant


open scoped ComplexConjugate BigOperators
namespace D5.S3.Quantum.FourierCircuit.KramersPhaseScalarEliminant

/-- Exact primitive third-turn phase. -/
def omega : ℂ := ⟨-1/2,Real.sqrt 3/2⟩

theorem omega_quadratic : omega^2+omega+1=0 := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega,pow_two,Complex.mul_re]
    nlinarith
  · simp [omega,pow_two,Complex.mul_im]
    ring

theorem omega_cube : omega^3=1 := by
  linear_combination (omega-1)*omega_quadratic

theorem omega_norm : Complex.normSq omega=1 := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  simp [omega,Complex.normSq_apply,←pow_two]
  nlinarith

/-- Exact product of the three linear evaluations around a cubic
root orbit, requiring only the third-turn quadratic identity. -/
theorem cubic_cycle_product (a b c w : ℂ) (hw : w^2+w+1=0) :
    (a+b+c)*(a+b*w+c*w^2)*(a+b*w^2+c*w)=a^3+b^3+c^3-3*a*b*c := by
  have h3 : w^3=1 := by linear_combination (w-1)*hw
  have h4 : w^4=w := by
    calc
      _ = w^3*w := by ring
      _ = _ := by rw [h3,one_mul]
  have hs : w+w^2= -1 := by linear_combination hw
  have he : (a+b*w+c*w^2)*(a+b*w^2+c*w)=a^2+b^2+c^2-a*b-a*c-b*c := by
    calc
      _ = a^2+a*(b+c)*(w+w^2)+(b^2+c^2)*w^3+b*c*(w^2+w^4) := by ring
      _ = _ := by rw [h3,h4,hs,add_comm (w^2) w,hs]; ring
  calc
    _ = (a+b+c)*((a+b*w+c*w^2)*(a+b*w^2+c*w)) := by ring
    _ = _ := by rw [he]; ring

private theorem conj_sum_real (z : ℂ) :
    z+conj z=2*(z.re:ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

/-- The real scalar is exactly the three-by-three norm resultant
in complex coefficient form. -/
theorem delta_complex_identity {ι : Type*} (s : Finset ι)
    (c : ι→ℝ) (G : ι→ℂ) (k : ℂ) (hk : Complex.normSq k=1) :
    (delta s c G k:ℂ)=
      (coeffU s c G:ℂ)^3+k*(coeffV s c G k)^3+
      k^2*(coeffW s c G k)^3-
      3*k*(coeffU s c G:ℂ)*(coeffV s c G k)*(coeffW s c G k) := by
  let u : ℂ := coeffU s c G
  let v := coeffV s c G k
  let w := coeffW s c G k
  have hkw : k*conj k=1 := by rw [Complex.mul_conj,hk]; norm_num
  have hw : w=conj k*conj v := coeffW_eq_conj_coeffV s c G k hk
  have h1 : k^2*w^3=conj (k*v^3) := by
    rw [hw,map_mul,map_pow]
    calc
      _ = (k*conj k)^2*conj k*(conj v)^3 := by ring
      _ = _ := by rw [hkw,one_pow,one_mul]
  have h2 : k*v*w=(Complex.normSq v:ℂ) := by
    rw [hw]
    calc
      _ = (k*conj k)*(v*conj v) := by ring
      _ = _ := by rw [hkw,one_mul,Complex.mul_conj]
  have hs := conj_sum_real (k*v^3)
  unfold delta
  change (((coeffU s c G)^3+2*(k*v^3).re-
      3*coeffU s c G*Complex.normSq v:ℝ):ℂ)=
      u^3+k*v^3+k^2*w^3-3*k*u*v*w
  rw [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_pow,
      Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul]
  norm_num only [Complex.ofReal_ofNat]
  change u^3+2*((k*v^3).re:ℂ)-3*u*(Complex.normSq v:ℂ)=_
  linear_combination -hs-h1+3*u*h2

/-- The scalar eliminant is the exact product of the three real
sum-of-squares scores around any unit cubic root. -/
theorem delta_cycle_product {ι : Type*} (s : Finset ι)
    (c : ι→ℝ) (G : ι→ℂ) (k h : ℂ)
    (hk : Complex.normSq k=1) (hh : Complex.normSq h=1) (hc : h^3=k) :
    delta s c G k=score s c G h*score s c G (h*omega)*
      score s c G (h*omega^2) := by
  let u : ℂ := coeffU s c G
  let v := coeffV s c G k
  let w := coeffW s c G k
  have hh1 : Complex.normSq (h*omega)=1 := by
    rw [Complex.normSq_mul,hh,omega_norm,mul_one]
  have hh2 : Complex.normSq (h*omega^2)=1 := by
    rw [Complex.normSq_mul,map_pow,hh,omega_norm]
    norm_num
  have hc1 : (h*omega)^3=k := by rw [mul_pow,hc,omega_cube,mul_one]
  have ho23 : (omega^2)^3=1 := by
    calc
      _ = (omega^3)^2 := by ring
      _ = _ := by rw [omega_cube,one_pow]
  have hc2 : (h*omega^2)^3=k := by rw [mul_pow,hc,ho23,mul_one]
  have ho4 : (omega^2)^2=omega := by
    calc
      _ = omega^3*omega := by ring
      _ = _ := by rw [omega_cube,one_mul]
  apply Complex.ofReal_injective
  rw [delta_complex_identity s c G k hk,Complex.ofReal_mul,Complex.ofReal_mul,
    score_reduction _ _ _ _ _ hh hc,score_reduction _ _ _ _ _ hh1 hc1,
    score_reduction _ _ _ _ _ hh2 hc2]
  change u^3+k*v^3+k^2*w^3-3*k*u*v*w=
    (u+v*h+w*h^2)*(u+v*(h*omega)+w*(h*omega)^2)*
      (u+v*(h*omega^2)+w*(h*omega^2)^2)
  symm
  calc
    _ = (u+v*h+w*h^2)*(u+(v*h)*omega+(w*h^2)*omega^2)*
      (u+(v*h)*omega^2+(w*h^2)*omega) := by
        rw [mul_pow,mul_pow,ho4]
        ring
    _ = u^3+(v*h)^3+(w*h^2)^3-3*u*(v*h)*(w*h^2) :=
      cubic_cycle_product u (v*h) (w*h^2) omega omega_quadratic
    _ = u^3+h^3*v^3+(h^3)^2*w^3-3*h^3*u*v*w := by ring
    _ = _ := by rw [hc]

end D5.S3.Quantum.FourierCircuit.KramersPhaseScalarEliminant


open scoped ComplexConjugate BigOperators
namespace D5.S3.Quantum.FourierCircuit.KramersPhaseScalarEliminant

/-- A unit complex cubic target has a unit root. The exact complex
logarithm/exponential identity supplies a root without approximation. -/
theorem unit_cubic_root_exists (k : ℂ) (hk : Complex.normSq k=1) :
    ∃ h : ℂ, Complex.normSq h=1 ∧ h^3=k := by
  have hk0 : k≠0 := by
    intro he
    rw [he,Complex.normSq_zero] at hk
    norm_num at hk
  let h := Complex.exp (Complex.log k/3)
  have hcube : h^3=k := by
    dsimp [h]
    rw [← Complex.exp_nat_mul]
    have he : ((3:ℕ):ℂ)*(Complex.log k/3)=Complex.log k := by
      push_cast
      ring
    rw [he,Complex.exp_log hk0]
  have hs := congrArg Complex.normSq hcube
  rw [map_pow,hk] at hs
  have hf : (Complex.normSq h-1)*((Complex.normSq h)^2+Complex.normSq h+1)=0 := by
    linear_combination hs
  have hp : 0<((Complex.normSq h)^2+Complex.normSq h+1) := by
    nlinarith [Complex.normSq_nonneg h,sq_nonneg (Complex.normSq h)]
  exact ⟨h,sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt hp)),hcube⟩

/-- Both remaining third-turn phase choices remain unit roots of
the same cubic. -/
theorem unit_cubic_phase_turns (k h : ℂ)
    (hh : Complex.normSq h=1) (hc : h^3=k) :
    (Complex.normSq (h*omega)=1 ∧ (h*omega)^3=k) ∧
    (Complex.normSq (h*omega^2)=1 ∧ (h*omega^2)^3=k) := by
  have hh1 : Complex.normSq (h*omega)=1 := by
    rw [Complex.normSq_mul,hh,omega_norm,mul_one]
  have hc1 : (h*omega)^3=k := by rw [mul_pow,hc,omega_cube,mul_one]
  have hh2 : Complex.normSq (h*omega^2)=1 := by
    rw [Complex.normSq_mul,map_pow,hh,omega_norm]
    norm_num
  have ho23 : (omega^2)^3=1 := by
    calc
      _ = (omega^3)^2 := by ring
      _ = _ := by rw [omega_cube,one_pow]
  have hc2 : (h*omega^2)^3=k := by rw [mul_pow,hc,ho23,mul_one]
  exact ⟨⟨hh1,hc1⟩,⟨hh2,hc2⟩⟩

/-- Every finite real sum-of-squares score is nonnegative. -/
theorem score_nonneg {ι : Type*} (s : Finset ι)
    (c : ι→ℝ) (G : ι→ℂ) (h : ℂ) :
    0≤score s c G h := by
  unfold score
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-- A finite score vanishes exactly when every gate vanishes. -/
theorem score_zero_iff {ι : Type*} (s : Finset ι)
    (c : ι→ℝ) (G : ι→ℂ) (h : ℂ) :
    score s c G h=0 ↔ ∀ i ∈ s, gate (c i) (G i) h=0 := by
  unfold score
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  constructor
  · intro hs i hi
    exact (sq_eq_zero_iff.mp (hs i hi))
  · intro hs i hi
    rw [hs i hi]
    norm_num

/-- Universal nonnegativity of the scalar eliminant for every
finite family of real affine unit-cubic phase residuals. -/
theorem delta_nonneg {ι : Type*} (s : Finset ι)
    (c : ι→ℝ) (G : ι→ℂ) (k : ℂ) (hk : Complex.normSq k=1) :
    0≤delta s c G k := by
  obtain ⟨h,hh,hc⟩ := unit_cubic_root_exists k hk
  rw [delta_cycle_product s c G k h hk hh hc]
  exact mul_nonneg (mul_nonneg (score_nonneg _ _ _ _) (score_nonneg _ _ _ _))
    (score_nonneg _ _ _ _)

/-- Exact rank-independent scalar eliminant iff criterion: one
common unit cubic phase exists iff the real scalar is zero.
No rank or nondegeneracy assumption on the gate family. -/
theorem delta_zero_iff {ι : Type*} (s : Finset ι)
    (c : ι→ℝ) (G : ι→ℂ) (k : ℂ) (hk : Complex.normSq k=1) :
    delta s c G k=0 ↔
      ∃ h : ℂ, Complex.normSq h=1 ∧ h^3=k ∧
        ∀ i ∈ s, gate (c i) (G i) h=0 := by
  constructor
  · intro hz
    obtain ⟨h,hh,hc⟩ := unit_cubic_root_exists k hk
    have hp := delta_cycle_product s c G k h hk hh hc
    rw [hz] at hp
    have ⟨⟨hh1,hc1⟩,⟨hh2,hc2⟩⟩ := unit_cubic_phase_turns k h hh hc
    rcases mul_eq_zero.mp hp.symm with h12|h3
    · rcases mul_eq_zero.mp h12 with h0|h1
      · exact ⟨h,hh,hc,(score_zero_iff s c G h).mp h0⟩
      · exact ⟨h*omega,hh1,hc1,(score_zero_iff s c G _).mp h1⟩
    · exact ⟨h*omega^2,hh2,hc2,(score_zero_iff s c G _).mp h3⟩
  · rintro ⟨h,hh,hc,hs⟩
    rw [delta_cycle_product s c G k h hk hh hc,
      (score_zero_iff s c G h).mpr hs,zero_mul,zero_mul]

/-- Strict positivity is an exact certificate that no common
unit cubic phase solves the full gate family. -/
theorem delta_pos_iff {ι : Type*} (s : Finset ι)
    (c : ι→ℝ) (G : ι→ℂ) (k : ℂ) (hk : Complex.normSq k=1) :
    0<delta s c G k ↔
      ¬∃ h : ℂ, Complex.normSq h=1 ∧ h^3=k ∧
        ∀ i ∈ s, gate (c i) (G i) h=0 := by
  rw [← delta_zero_iff s c G k hk]
  constructor
  · intro hp
    exact ne_of_gt hp
  · intro hn
    exact lt_of_le_of_ne (delta_nonneg s c G k hk) (Ne.symm hn)

end D5.S3.Quantum.FourierCircuit.KramersPhaseScalarEliminant
