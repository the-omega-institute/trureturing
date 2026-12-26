/- GID: D5/S3/LatticeGauge/KleinGrid/KleinZeroModes
   generality: G
   mirror-B: D5/B/S3/LatticeGauge/KleinGrid/KleinZeroModes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zero modes of flux-pi hopping operators on Klein grids: number, form and supports. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.HoppingOperator
import D5.S3.LatticeGauge.KleinGrid.GaugeForm
import D5.S3.LatticeGauge.KleinGrid.WeightClasses
import D5.S3.LatticeGauge.KleinGrid.TwistedModes

/-!
# Zero modes on the Klein-bottle grid

Let `n m` be even. The reference operator has square `4 cos² θ + 4 cos² φ_k` on the modes, so a
twisted function is in its kernel exactly if it changes sign under `u ↦ u + 2` and under
`v ↦ v + 2`. Such a function is determined by its four values on `{0,1}²`. The row twist forces `n`
even and `h = (-1)^{n/2}`. The twist by `(u,v) ↦ (-u,v+m)` forces `κ² = (-1)^m` and halves the
number of free values, which leaves a kernel of dimension two.

* `klein_kernel` gives the kernel in the reference gauge by explicit trigonometric functions.
* `klein_nullity` gives the dimension of the kernel for every weight.
* `klein_zero_modes` describes the supports of the two zero modes, which do not depend on the gauge.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset ComplexConjugate
open scoped Real

namespace D5.S3.LatticeGauge.KleinGrid.KleinZeroModes

open HoppingOperator GaugeForm WeightClasses TwistedModes
open private int_periodic_induction colHol_norm klein_exists_unitary
  from D5.S3.LatticeGauge.KleinGrid.GaugeForm
open private klein_rowHol_sign prod_mem_phaseGroup from D5.S3.LatticeGauge.KleinGrid.WeightClasses
open private eigenspace_eq_span_of_basis halfMode_lap exists_basis_klein refHop_even refHop_odd
  expMode_lap refHop_sq_kleinMode from D5.S3.LatticeGauge.KleinGrid.TwistedModes

section Kernel

variable {n m : ℕ}

/-- `f(u+2,v) = -f(u,v)` and `f(u,v+2) = -f(u,v)`. -/
private def antiSpace : Submodule ℂ (ℤ → ℤ → ℂ) where
  carrier := {f | (∀ u v, f (u + 2) v = -f u v) ∧ ∀ u v, f u (v + 2) = -f u v}
  add_mem' := by
    rintro f g ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun u v => by simp only [Pi.add_apply, h1, h3]; ring,
      fun u v => by simp only [Pi.add_apply, h2, h4]; ring⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c f ⟨h1, h2⟩
    exact ⟨fun u v => by simp only [Pi.smul_apply, smul_eq_mul, h1]; ring,
      fun u v => by simp only [Pi.smul_apply, smul_eq_mul, h2]; ring⟩

private lemma antiSpace_sub {f : ℤ → ℤ → ℂ} (hf : f ∈ antiSpace) (u v : ℤ) :
    f (u - 1) v = -f (u + 1) v ∧ f u (v - 1) = -f u (v + 1) := by
  have h1 := hf.1 (u - 1) v
  have h2 := hf.2 u (v - 1)
  rw [show u - 1 + 2 = u + 1 by ring] at h1
  rw [show v - 1 + 2 = v + 1 by ring] at h2
  rw [h1, h2]; simp

private lemma refHop_of_anti {f : ℤ → ℤ → ℂ} (hf : f ∈ antiSpace) :
    hop (refHor n) (refVer n) f = 0 := by
  ext u v
  obtain ⟨h1, h2⟩ := antiSpace_sub hf u v
  by_cases hn : Even n
  · rw [refHop_even hn, h1, h2]; simp
  · rw [refHop_odd hn, h1, h2]; simp

private lemma lap_anti {F : ℤ → ℂ} (hF : ∀ u, F (u + 1) + F (u - 1) = 0) (u : ℤ) :
    F (u + 2) = -F u := by
  have := hF (u + 1)
  rw [show u + 1 + 1 = u + 2 by ring, add_sub_cancel_right] at this
  linear_combination this

/-- The kernel of the reference operator consists of the antiperiodic functions. -/
private lemma ref_ker_iff [NeZero n] [NeZero m] (hnm : Even (n * m)) {h κ : ℂ}
    (hh : h = 1 ∨ h = -1) (hκ : ‖κ‖ = 1) {f : ℤ → ℤ → ℂ} (hf : f ∈ kleinSpace n m h κ) :
    hop (refHor n) (refVer n) f = 0 ↔ f ∈ antiSpace := by
  refine ⟨fun h0 => ?_, refHop_of_anti⟩
  obtain ⟨α, rfl⟩ : ∃ α : ℝ, κ = Complex.exp (α * Complex.I) :=
    ⟨Complex.arg κ, by simpa [hκ] using (Complex.norm_mul_exp_arg_mul_I κ).symm⟩
  obtain ⟨b, hb⟩ := exists_basis_klein n m hh α
  let T := (refWeight n m hnm).op h (Complex.exp (α * Complex.I))
  have hT : ∀ p, (T ^ 2) (b p) =
      ((4 * Real.cos p.2 ^ 2 + 4 * Real.cos (phi m α p.1) ^ 2 : ℝ) : ℂ) • b p := by
    intro p
    rw [pow_two, Module.End.mul_apply]
    apply Subtype.ext
    change hop (refHor n) (refVer n) (hop (refHor n) (refVer n) (b p : ℤ → ℤ → ℂ)) = _
    rw [hb, refHop_sq_kleinMode hnm, Submodule.coe_smul, hb]
  have hmem : (⟨f, hf⟩ : kleinSpace n m h (Complex.exp (α * Complex.I))) ∈
      (T ^ 2).eigenspace 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul, pow_two, Module.End.mul_apply]
    have : T ⟨f, hf⟩ = 0 := Subtype.ext h0
    rw [this, map_zero]
  rw [eigenspace_eq_span_of_basis b _ _ hT] at hmem
  have hle : Submodule.span ℂ (Set.range fun i : {p : (Σ k : Fin (2 * m), theta n h k) //
      ((4 * Real.cos p.2 ^ 2 + 4 * Real.cos (phi m α p.1) ^ 2 : ℝ) : ℂ) = 0} => b i) ≤
      antiSpace.comap (kleinSpace n m h (Complex.exp (α * Complex.I))).subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply, hb]
    rw [Complex.ofReal_eq_zero] at hp
    have a1 := sq_nonneg (Real.cos p.2)
    have a2 := sq_nonneg (Real.cos (phi m α p.1))
    have h1 : Real.cos p.2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have h2 : Real.cos (phi m α p.1) = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    constructor
    · intro u v
      unfold kleinMode
      rw [lap_anti (F := halfMode p.1 p.2) (fun u => by rw [halfMode_lap, h1]; simp) u, neg_mul]
    · intro u v
      unfold kleinMode
      rw [lap_anti (F := fun v => Complex.exp (phi m α p.1 * v * Complex.I))
        (fun v => by rw [expMode_lap, h2]; simp) v, mul_neg]
  exact hle hmem

private lemma anti_line {G : ℤ → ℂ} (hG : ∀ x, G (x + 2) = -G x) (x : ℤ) :
    G x = G 0 * (Real.cos (π * x / 2) : ℂ) + G 1 * (Real.sin (π * x / 2) : ℂ) := by
  refine int_periodic_induction (N := 2) (P := fun x => G x = G 0 * (Real.cos (π * x / 2) : ℂ) +
    G 1 * (Real.sin (π * x / 2) : ℂ)) two_pos ?_ ?_ x
  · intro x h1 h2
    have : x = 0 ∨ x = 1 := by push_cast at h2; omega
    rcases this with rfl | rfl <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · intro x
    push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have e : π * ((x : ℝ) + 2) / 2 = π * x / 2 + π := by ring
    rw [hG, e, Real.cos_add_pi, Real.sin_add_pi]
    push_cast
    constructor <;> intro h <;> linear_combination -h

private lemma cq_add_two (x : ℤ) : (Real.cos (π * ((x + 2 : ℤ) : ℝ) / 2) : ℂ) =
    -(Real.cos (π * x / 2) : ℂ) ∧ (Real.sin (π * ((x + 2 : ℤ) : ℝ) / 2) : ℂ) =
    -(Real.sin (π * x / 2) : ℂ) := by
  have e : π * (((x + 2 : ℤ) : ℝ)) / 2 = π * x / 2 + π := by push_cast; ring
  rw [e, Real.cos_add_pi, Real.sin_add_pi]
  constructor <;> push_cast <;> rfl

private lemma anti_expand {f : ℤ → ℤ → ℂ} (hf : f ∈ antiSpace) (u v : ℤ) :
    f u v = f 0 0 * ((Real.cos (π * u / 2) : ℂ) * (Real.cos (π * v / 2) : ℂ)) +
      f 1 0 * ((Real.sin (π * u / 2) : ℂ) * (Real.cos (π * v / 2) : ℂ)) +
      f 0 1 * ((Real.cos (π * u / 2) : ℂ) * (Real.sin (π * v / 2) : ℂ)) +
      f 1 1 * ((Real.sin (π * u / 2) : ℂ) * (Real.sin (π * v / 2) : ℂ)) := by
  rw [anti_line (G := fun u => f u v) (fun x => hf.1 x v) u, anti_line (hf.2 0) v,
    anti_line (hf.2 1) v]
  ring

private lemma anti_add_two_mul {G : ℤ → ℂ} (hG : ∀ x, G (x + 2) = -G x) (x : ℤ) (j : ℕ) :
    G (x + 2 * j) = (-1) ^ j * G x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show x + 2 * ((j + 1 : ℕ) : ℤ) = x + 2 * j + 2 by push_cast; ring, hG, ih, pow_succ]; ring

private lemma ker_cond {h κ : ℂ} (hh : h = 1 ∨ h = -1) {f : ℤ → ℤ → ℂ}
    (hf : f ∈ kleinSpace n m h κ) (hA : f ∈ antiSpace) (hne : f ≠ 0) :
    Even n ∧ h = (-1) ^ (n / 2) ∧ κ ^ 2 = (-1) ^ m := by
  obtain ⟨u, v, hp⟩ : ∃ u v, f u v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (by ext u v; exact hcon u v)
  have hhh : h * h = 1 := by rcases hh with rfl | rfl <;> norm_num
  have hn : Even n := by
    by_contra hn
    have h1 := anti_add_two_mul (G := fun u => f u v) (fun x => hA.1 x v) u n
    have h2 : f (u + 2 * n) v = f u v := by
      rw [show u + 2 * (n : ℤ) = u + n + n by ring, hf.1, hf.1, ← mul_assoc, hhh, one_mul]
    rw [h2, (Nat.not_even_iff_odd.mp hn).neg_one_pow] at h1
    exact hp (by linear_combination h1 / 2)
  refine ⟨hn, ?_, ?_⟩
  · have h1 := anti_add_two_mul (G := fun u => f u v) (fun x => hA.1 x v) u (n / 2)
    have h2 : (2 : ℤ) * ((n / 2 : ℕ) : ℤ) = n := by exact_mod_cast Nat.two_mul_div_two_of_even hn
    rw [h2, hf.1] at h1
    exact mul_right_cancel₀ hp h1
  · have h1 := anti_add_two_mul (hA.2 u) v m
    have h2 : f u (v + 2 * m) = κ ^ 2 * f u v := by
      have h3 := hf.2 (-u) (v + m)
      rw [neg_neg, hf.2] at h3
      rw [show v + 2 * (m : ℤ) = v + m + m by ring, h3]; ring
    rw [h2] at h1
    exact mul_right_cancel₀ hp h1

end Kernel

section KernelExplicit

variable {n m : ℕ}

private noncomputable def cC (x : ℤ) : ℂ := (Real.cos (π * x / 2) : ℂ)
private noncomputable def cS (x : ℤ) : ℂ := (Real.sin (π * x / 2) : ℂ)
private noncomputable def cE (s : ℂ) (x : ℤ) : ℂ := cC x + Complex.I * s * cS x

private lemma cC_add_two (x : ℤ) : cC (x + 2) = -cC x := (cq_add_two x).1
private lemma cS_add_two (x : ℤ) : cS (x + 2) = -cS x := (cq_add_two x).2
private lemma cE_add_two (s : ℂ) (x : ℤ) : cE s (x + 2) = -cE s x := by
  unfold cE; rw [cC_add_two, cS_add_two]; ring

private lemma cC_neg (x : ℤ) : cC (-x) = cC x := by
  unfold cC
  rw [show π * ((-x : ℤ) : ℝ) / 2 = -(π * x / 2) by push_cast; ring, Real.cos_neg]
private lemma cS_neg (x : ℤ) : cS (-x) = -cS x := by
  unfold cS
  rw [show π * ((-x : ℤ) : ℝ) / 2 = -(π * x / 2) by push_cast; ring, Real.sin_neg]; push_cast; rfl

private lemma cC_add_one (x : ℤ) : cC (x + 1) = -cS x := by
  unfold cC cS
  rw [show π * ((x + 1 : ℤ) : ℝ) / 2 = π * x / 2 + π / 2 by push_cast; ring,
    Real.cos_add_pi_div_two]
  push_cast; rfl
private lemma cS_add_one (x : ℤ) : cS (x + 1) = cC x := by
  unfold cC cS
  rw [show π * ((x + 1 : ℤ) : ℝ) / 2 = π * x / 2 + π / 2 by push_cast; ring,
    Real.sin_add_pi_div_two]

private lemma cE_add_one {s : ℂ} (hs : s = 1 ∨ s = -1) (x : ℤ) :
    cE s (x + 1) = Complex.I * s * cE s x := by
  unfold cE
  have h1 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [cC_add_one, cS_add_one]
  linear_combination (-(cS x) * s ^ 2) * Complex.I_mul_I + cS x * h1

private lemma cC_zero : cC 0 = 1 := by simp [cC]
private lemma cS_zero : cS 0 = 0 := by simp [cS]
private lemma cC_one : cC 1 = 0 := by simp [cC, -Complex.ofReal_cos]
private lemma cS_one : cS 1 = 1 := by simp [cS, -Complex.ofReal_sin]

private lemma sep_mem_anti {F G : ℤ → ℂ} (hF : ∀ x, F (x + 2) = -F x) (hG : ∀ x, G (x + 2) = -G x) :
    (fun u v => F u * G v) ∈ antiSpace :=
  ⟨fun u v => by simp only [hF]; ring, fun u v => by simp only [hG]; ring⟩

private lemma add_even_anti {G : ℤ → ℂ} (hG : ∀ x, G (x + 2) = -G x) {N : ℕ} (hN : Even N) (x : ℤ) :
    G (x + N) = (-1) ^ (N / 2) * G x := by
  have h2 : (N : ℤ) = 2 * ((N / 2 : ℕ) : ℤ) :=
    by exact_mod_cast (Nat.two_mul_div_two_of_even hN).symm
  rw [h2, anti_add_two_mul hG]

private lemma add_odd_anti {G : ℤ → ℂ} (hG : ∀ x, G (x + 2) = -G x) {N : ℕ} (hN : Odd N) (x : ℤ) :
    G (x + N) = (-1) ^ ((N - 1) / 2) * G (x + 1) := by
  have h2 : (N : ℤ) = 1 + 2 * (((N - 1) / 2 : ℕ) : ℤ) := by obtain ⟨j, rfl⟩ := hN; omega
  rw [h2, ← add_assoc, anti_add_two_mul hG]

private lemma sep_mem_klein {F G : ℤ → ℂ} {h κ : ℂ} (hF : ∀ x, F (x + n) = h * F x)
    (hG : ∀ u v, F (-u) * G (v + m) = κ * (F u * G v)) :
    (fun u v => F u * G v) ∈ kleinSpace n m h κ :=
  ⟨fun u v => by simp only [hF]; ring, hG⟩

/-- Criterion for the kernel in the reference gauge. -/
private lemma ref_ker_eq_span [NeZero n] [NeZero m] (hnm : Even (n * m)) {h κ : ℂ}
    (hh : h = 1 ∨ h = -1) (hκ : ‖κ‖ = 1) (P Q : ℤ → ℤ → ℂ) (hP : P ∈ kleinSpace n m h κ)
    (hQ : Q ∈ kleinSpace n m h κ) (hP' : P ∈ antiSpace) (hQ' : Q ∈ antiSpace)
    (hspan : ∀ f ∈ kleinSpace n m h κ, f ∈ antiSpace → ∃ x y : ℂ, x • P + y • Q = f) :
    (LinearMap.ker ((refWeight n m hnm).op h κ)).map (kleinSpace n m h κ).subtype =
      Submodule.span ℂ {P, Q} := by
  have key : ∀ f, f ∈ (LinearMap.ker ((refWeight n m hnm).op h κ)).map (kleinSpace n m h κ).subtype
    ↔
      f ∈ kleinSpace n m h κ ∧ f ∈ antiSpace := by
    intro f
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨f, hf⟩, h0, rfl⟩
      exact ⟨hf, (ref_ker_iff hnm hh hκ hf).mp (congrArg Subtype.val (LinearMap.mem_ker.mp h0))⟩
    · rintro ⟨hf, hA⟩
      exact ⟨⟨f, hf⟩, LinearMap.mem_ker.mpr (Subtype.ext ((ref_ker_iff hnm hh hκ hf).mpr hA)), rfl⟩
  ext f
  rw [key, Submodule.mem_span_pair]
  constructor
  · rintro ⟨h1, h2⟩; exact hspan f h1 h2
  · rintro ⟨x, y, rfl⟩
    exact ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hQ),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hP') (Submodule.smul_mem _ _ hQ')⟩

private lemma pow_sign (N : ℕ) : (-1 : ℂ) ^ N = 1 ∨ (-1 : ℂ) ^ N = -1 := neg_one_pow_eq_or ℂ N

private lemma klein_kernel_cos [NeZero n] [NeZero m] (hn : Even n) (hm : Even m) :
    (LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2)) ((-1) ^ (m / 2)))).map
        (kleinSpace n m _ _).subtype =
      Submodule.span ℂ
        {fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * (Real.cos (π * v / 2) : ℂ),
          fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * (Real.sin (π * v / 2) : ℂ)} := by
  refine ref_ker_eq_span (hn.mul_right m) (pow_sign _) (by simp) (fun u v => cC u * cC v)
    (fun u v => cC u * cS v) ?_ ?_ (sep_mem_anti cC_add_two cC_add_two)
    (sep_mem_anti cC_add_two cS_add_two) ?_
  · exact sep_mem_klein (add_even_anti cC_add_two hn)
      (fun u v => by rw [cC_neg, add_even_anti cC_add_two hm]; ring)
  · exact sep_mem_klein (add_even_anti cC_add_two hn)
      (fun u v => by rw [cC_neg, add_even_anti cS_add_two hm]; ring)
  · intro f hf hA
    have hz : ∀ v, f 1 v = 0 := by
      intro v
      have h1 := hf.2 1 v
      rw [add_even_anti (hA.2 (-1)) hm] at h1
      have h2 := (antiSpace_sub hA 0 v).1
      norm_num at h2
      rw [h2] at h1
      rcases pow_sign (m / 2) with e | e <;> rw [e] at h1
      · linear_combination (-1 / 2) * h1
      · linear_combination (1 / 2) * h1
    refine ⟨f 0 0, f 0 1, ?_⟩
    ext u v
    rw [anti_expand hA u v, hz, hz]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cC, cS]
    ring

private lemma klein_kernel_sin [NeZero n] [NeZero m] (hn : Even n) (hm : Even m) :
    (LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2)) (-(-1) ^ (m / 2)))).map
        (kleinSpace n m _ _).subtype =
      Submodule.span ℂ
        {fun u v : ℤ => (Real.sin (π * u / 2) : ℂ) * (Real.sin (π * v / 2) : ℂ),
          fun u v : ℤ => (Real.sin (π * u / 2) : ℂ) * (Real.cos (π * v / 2) : ℂ)} := by
  refine ref_ker_eq_span (hn.mul_right m) (pow_sign _) (by simp) (fun u v => cS u * cS v)
    (fun u v => cS u * cC v) ?_ ?_ (sep_mem_anti cS_add_two cS_add_two)
    (sep_mem_anti cS_add_two cC_add_two) ?_
  · exact sep_mem_klein (add_even_anti cS_add_two hn)
      (fun u v => by rw [cS_neg, add_even_anti cS_add_two hm]; ring)
  · exact sep_mem_klein (add_even_anti cS_add_two hn)
      (fun u v => by rw [cS_neg, add_even_anti cC_add_two hm]; ring)
  · intro f hf hA
    have hz : ∀ v, f 0 v = 0 := by
      intro v
      have h1 := hf.2 0 v
      rw [neg_zero, add_even_anti (hA.2 0) hm] at h1
      rcases pow_sign (m / 2) with e | e <;> rw [e] at h1
      · linear_combination (1 / 2) * h1
      · linear_combination (-1 / 2) * h1
    refine ⟨f 1 1, f 1 0, ?_⟩
    ext u v
    rw [anti_expand hA u v, hz, hz]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cC, cS]
    ring

private lemma cE_eq_exp {s : ℝ} (hs : s = 1 ∨ s = -1) (v : ℤ) :
    cE s v = Complex.exp (Complex.I * s * π * v / 2) := by
  have e : Complex.I * s * π * v / 2 = ((s * (π * v / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold cE cC cS
  rcases hs with rfl | rfl
  · rw [one_mul]; push_cast; ring
  · rw [neg_one_mul, Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma klein_kernel_exp [NeZero n] [NeZero m] (hn : Even n) (hm : Odd m) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    (LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2))
        (Complex.I * s * (-1) ^ ((m - 1) / 2)))).map (kleinSpace n m _ _).subtype =
      Submodule.span ℂ
        {fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * Complex.exp (Complex.I * s * π * v / 2),
          fun u v : ℤ => (Real.sin (π * u / 2) : ℂ) *
            Complex.exp (-(Complex.I * s * π * v / 2))} := by
  have hs' : (s : ℂ) = 1 ∨ (s : ℂ) = -1 := by
    rcases hs with rfl | rfl
    · left; simp
    · right; simp
  have hs2 : -(s : ℂ) = 1 ∨ -(s : ℂ) = -1 := by rcases hs' with e | e <;> rw [e] <;> simp
  have hss : (s : ℂ) * s = 1 := by rcases hs' with e | e <;> rw [e] <;> simp
  have hnorm : ‖Complex.I * s * (-1 : ℂ) ^ ((m - 1) / 2)‖ = 1 := by
    rcases hs' with e | e <;> rw [e] <;> simp
  have e1 : (fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * Complex.exp (Complex.I * s * π * v / 2)) =
      fun u v => cC u * cE s v := by
    ext u v; rw [cE_eq_exp hs]; rfl
  have e2 : (fun u v : ℤ => (Real.sin (π * u / 2) : ℂ) *
      Complex.exp (-(Complex.I * s * π * v / 2))) = fun u v => cS u * cE (-s) v := by
    ext u v
    have h1 : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
    have h2 := cE_eq_exp h1 v
    rw [Complex.ofReal_neg] at h2
    rw [h2]
    unfold cS
    congr 2; ring
  rw [e1, e2]
  refine ref_ker_eq_span (hn.mul_right m) (pow_sign _) hnorm (fun u v => cC u * cE s v)
    (fun u v => cS u * cE (-s) v) ?_ ?_ (sep_mem_anti cC_add_two (cE_add_two s))
    (sep_mem_anti cS_add_two (cE_add_two (-s))) ?_
  · exact sep_mem_klein (add_even_anti cC_add_two hn)
      (fun u v => by rw [cC_neg, add_odd_anti (cE_add_two s) hm, cE_add_one hs']; ring)
  · exact sep_mem_klein (add_even_anti cS_add_two hn)
      (fun u v => by rw [cS_neg, add_odd_anti (cE_add_two (-s)) hm, cE_add_one hs2]; ring)
  · intro f hf hA
    have hp : ((-1 : ℂ) ^ ((m - 1) / 2)) * (-1) ^ ((m - 1) / 2) = 1 := by rw [← mul_pow]; simp
    have h01 : f 0 1 = Complex.I * s * f 0 0 := by
      have h1 := hf.2 0 0
      rw [neg_zero, add_odd_anti (hA.2 0) hm, zero_add] at h1
      linear_combination (-1 : ℂ) ^ ((m - 1) / 2) * h1 -
        (f 0 1 - Complex.I * s * f 0 0) * hp
    have h11 : f 1 1 = -(Complex.I * s * f 1 0) := by
      have h1 := hf.2 1 0
      have h2 := (antiSpace_sub hA 0 1).1
      norm_num at h2
      rw [add_odd_anti (hA.2 (-1)) hm, zero_add, h2] at h1
      linear_combination (-(-1 : ℂ) ^ ((m - 1) / 2)) * h1 -
        (f 1 1 + Complex.I * s * f 1 0) * hp
    refine ⟨f 0 0, f 1 0, ?_⟩
    ext u v
    rw [anti_expand hA u v, h01, h11]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cE, cC, cS]
    ring

/-- **Kernel in the reference gauge.** Let `n` be even and `h = (-1)^{n/2}`. The kernel of the
reference operator on the functions twisted by `(h, κ)` is spanned by the following pairs.
For even `m` and `κ = (-1)^{m/2}`: `cos(πu/2) cos(πv/2)` and `cos(πu/2) sin(πv/2)`.
For even `m` and `κ = -(-1)^{m/2}`: `sin(πu/2) sin(πv/2)` and `sin(πu/2) cos(πv/2)`.
For odd `m` and `κ = i s (-1)^{(m-1)/2}` with `s = ±1`: `cos(πu/2) e^{isπv/2}` and
`sin(πu/2) e^{-isπv/2}`. -/
theorem klein_kernel (n m : ℕ) [NeZero n] [NeZero m] (hn : Even n) :
    (Even m →
      (LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2)) ((-1) ^ (m / 2)))).map
          (kleinSpace n m _ _).subtype =
        Submodule.span ℂ
          {fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * (Real.cos (π * v / 2) : ℂ),
            fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * (Real.sin (π * v / 2) : ℂ)} ∧
      (LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2)) (-(-1) ^ (m / 2)))).map
          (kleinSpace n m _ _).subtype =
        Submodule.span ℂ
          {fun u v : ℤ => (Real.sin (π * u / 2) : ℂ) * (Real.sin (π * v / 2) : ℂ),
            fun u v : ℤ => (Real.sin (π * u / 2) : ℂ) * (Real.cos (π * v / 2) : ℂ)}) ∧
    (Odd m → ∀ s : ℝ, s = 1 ∨ s = -1 →
      (LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2))
          (Complex.I * s * (-1) ^ ((m - 1) / 2)))).map (kleinSpace n m _ _).subtype =
        Submodule.span ℂ
          {fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * Complex.exp (Complex.I * s * π * v / 2),
            fun u v : ℤ =>
              (Real.sin (π * u / 2) : ℂ) * Complex.exp (-(Complex.I * s * π * v / 2))}) :=
  ⟨fun hm => ⟨klein_kernel_cos hn hm, klein_kernel_sin hn hm⟩, fun hm _ hs =>
    klein_kernel_exp hn hm hs⟩

end KernelExplicit

section Nullity

variable {n m : ℕ}

private lemma finrank_span_two (P Q : ℤ → ℤ → ℂ) (a b c d : ℤ) (h1 : P a b = 1) (h2 : Q a b = 0)
    (h3 : P c d = 0) (h4 : Q c d = 1) :
    Module.finrank ℂ (Submodule.span ℂ ({P, Q} : Set (ℤ → ℤ → ℂ))) = 2 := by
  have hli : LinearIndependent ℂ ![P, Q] := by
    rw [LinearIndependent.pair_iff]
    intro x y h
    have e1 := congrFun (congrFun h a) b
    have e2 := congrFun (congrFun h c) d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3, h4, Pi.zero_apply] at e1 e2
    exact ⟨by linear_combination e1, by linear_combination e2⟩
  have := finrank_span_eq_card hli
  rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at this

private lemma finrank_map_subtype {W : Submodule ℂ (ℤ → ℤ → ℂ)} (K : Submodule ℂ W) :
    Module.finrank ℂ (K.map W.subtype) = Module.finrank ℂ K :=
  Submodule.finrank_map_subtype_eq W K

private lemma exists_sign_of_sq (hm : Odd m) {κ : ℂ} (hκ : κ ^ 2 = (-1) ^ m) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ κ = Complex.I * s * (-1) ^ ((m - 1) / 2) := by
  have h1 : κ ^ 2 = (Complex.I * (-1 : ℂ) ^ ((m - 1) / 2)) ^ 2 := by
    rw [hκ, hm.neg_one_pow, mul_pow, Complex.I_sq, ← pow_mul, mul_comm _ 2, pow_mul]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with e | e
  · exact ⟨1, Or.inl rfl, by rw [e]; push_cast; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [e]; push_cast; ring⟩

private lemma ref_nullity [NeZero n] [NeZero m] (hn : Even n) {κ : ℂ} (hκ : κ ^ 2 = (-1) ^ m) :
    Module.finrank ℂ (LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2)) κ)) =
      2 := by
  rcases Nat.even_or_odd m with hm | hm
  · have h1 : κ ^ 2 = ((-1 : ℂ) ^ (m / 2)) ^ 2 := by
      rw [hκ, ← pow_mul, Nat.div_mul_cancel hm.two_dvd]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with rfl | rfl
    · rw [← finrank_map_subtype, klein_kernel_cos hn hm]
      exact finrank_span_two _ _ 0 0 0 1 (by simp) (by simp) (by simp [-Complex.ofReal_cos])
        (by simp [-Complex.ofReal_sin])
    · rw [← finrank_map_subtype, klein_kernel_sin hn hm]
      exact finrank_span_two _ _ 1 1 1 0 (by simp [-Complex.ofReal_sin])
        (by simp [-Complex.ofReal_cos]) (by simp) (by simp [-Complex.ofReal_sin])
  · obtain ⟨s, hs, rfl⟩ := exists_sign_of_sq hm hκ
    rw [← finrank_map_subtype, klein_kernel_exp hn hm hs]
    exact finrank_span_two _ _ 0 0 1 0 (by simp) (by simp) (by simp [-Complex.ofReal_cos])
      (by simp [-Complex.ofReal_sin])

private lemma ker_transport {W W' : Submodule ℂ (ℤ → ℤ → ℂ)} (T : Module.End ℂ W)
    (T' : Module.End ℂ W') (Φ : W ≃ₗ[ℂ] W') (hΦ : ∀ f, T' (Φ f) = Φ (T f)) :
    LinearMap.ker T' = (LinearMap.ker T).map (Φ : W →ₗ[ℂ] W') := by
  ext g
  rw [Submodule.mem_map]
  constructor
  · intro hg
    refine ⟨Φ.symm g, ?_, by simp⟩
    rw [LinearMap.mem_ker] at hg ⊢
    apply Φ.injective
    rw [← hΦ, Φ.apply_symm_apply, hg, map_zero]
  · rintro ⟨f, hf, rfl⟩
    rw [LinearMap.mem_ker] at hf ⊢
    change T' (Φ f) = 0
    rw [hΦ, hf, map_zero]

private lemma klein_nullity_two [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (hn : Even n)
    (hh : rowHol n s.hor 0 = (-1) ^ (n / 2)) (hκ : colHol m s.ver ^ 2 = (-1) ^ m) :
    Module.finrank ℂ (LinearMap.ker s.D) = 2 := by
  obtain ⟨μ, Φ, -, -, hD⟩ := klein_exists_unitary s (hn.mul_right m) hh rfl
  rw [ker_transport _ _ Φ hD, LinearEquiv.finrank_map_eq, ref_nullity hn hκ]

private lemma klein_singular_iff [NeZero n] [NeZero m] (s : KleinFluxWeight n m)
    (hnm : Even (n * m)) :
    LinearMap.ker s.D ≠ ⊥ ↔
      Even n ∧ rowHol n s.hor 0 = (-1) ^ (n / 2) ∧ colHol m s.ver ^ 2 = (-1) ^ m := by
  constructor
  · intro hne
    obtain ⟨μ, Φ, -, -, hD⟩ := klein_exists_unitary s hnm rfl rfl
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [ker_transport _ _ Φ hD, Submodule.mem_map] at hg
    obtain ⟨f, hf, rfl⟩ := hg
    have hh := klein_rowHol_sign s hnm
    have h0 : hop (refHor n) (refVer n) (f : ℤ → ℤ → ℂ) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hf)
    have hA := (ref_ker_iff hnm hh (colHol_norm s.isPiFlux) f.2).mp h0
    refine ker_cond hh f.2 hA fun hf0 => hg0 ?_
    have : f = 0 := Subtype.ext hf0
    rw [this, map_zero]
  · rintro ⟨hn, h1, h2⟩ h0
    have := klein_nullity_two s hn h1 h2
    rw [h0, finrank_bot] at this
    exact two_ne_zero this.symm

/-- **Number of zero modes.** Let `n m` be even and let `h` and `κ` be the row and column holonomies
of a flux-`π` weight on `K_{n,m}`. The kernel of `D` has dimension `2` if `n` is even,
`h = (-1)^{n/2}` and `κ² = (-1)^m`, and `D` is invertible in all other cases. For a real weight the
condition is that `n` and `m` are even and `h = (-1)^{n/2}`. -/
theorem klein_nullity [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (hnm : Even (n * m)) :
    Module.finrank ℂ (LinearMap.ker s.D) =
      (if Even n ∧ rowHol n s.hor 0 = (-1) ^ (n / 2) ∧ colHol m s.ver ^ 2 = (-1) ^ m
        then 2 else 0) ∧
    (IsRealSign s.hor s.ver → Module.finrank ℂ (LinearMap.ker s.D) =
      if Even n ∧ Even m ∧ rowHol n s.hor 0 = (-1) ^ (n / 2) then 2 else 0) := by
  have h1 : Module.finrank ℂ (LinearMap.ker s.D) =
      if Even n ∧ rowHol n s.hor 0 = (-1) ^ (n / 2) ∧ colHol m s.ver ^ 2 = (-1) ^ m
        then 2 else 0 := by
    split_ifs with h
    · exact klein_nullity_two s h.1 h.2.1 h.2.2
    · have h0 := not_not.mp fun h0 => h ((klein_singular_iff s hnm).mp h0)
      rw [h0, finrank_bot]
  refine ⟨h1, fun hs => ?_⟩
  have hκ : colHol m s.ver ^ 2 = 1 := by
    have h : colHol m s.ver ∈ signs :=
      prod_mem_phaseGroup (S := signs) inferInstance (fun i => (hs 0 i).2) m
    exact sq_eq_one_iff.mpr h
  have hm : colHol m s.ver ^ 2 = (-1) ^ m ↔ Even m := by
    rw [hκ]
    rcases Nat.even_or_odd m with h | h
    · simp [h, h.neg_one_pow]
    · simp only [h.neg_one_pow, Nat.not_even_iff_odd.mpr h, iff_false]; norm_num
  rw [h1]
  exact if_congr (by rw [hm]; tauto) rfl rfl

/-- `cos(πx/2)` is `±1` at even and `0` at odd integers; `sin(πx/2)` the reverse. -/
private lemma half_values (x : ℤ) :
    (Even x → (Real.cos (π * x / 2) = 1 ∨ Real.cos (π * x / 2) = -1) ∧ Real.sin (π * x / 2) = 0) ∧
    (Odd x → Real.cos (π * x / 2) = 0 ∧
      (Real.sin (π * x / 2) = 1 ∨ Real.sin (π * x / 2) = -1)) := by
  constructor
  · rintro ⟨j, rfl⟩
    have e : π * ((j + j : ℤ) : ℝ) / 2 = j * π := by push_cast; ring
    rw [e]
    refine ⟨?_, Real.sin_int_mul_pi j⟩
    rw [Real.cos_int_mul_pi]
    rcases Int.even_or_odd j with h | h
    · left; exact h.neg_one_zpow
    · right; exact h.neg_one_zpow
  · rintro ⟨j, rfl⟩
    have e : π * ((2 * j + 1 : ℤ) : ℝ) / 2 = j * π + π / 2 := by push_cast; ring
    rw [e, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_int_mul_pi, neg_zero,
      Real.cos_int_mul_pi]
    refine ⟨rfl, ?_⟩
    rcases Int.even_or_odd j with h | h
    · left; exact h.neg_one_zpow
    · right; exact h.neg_one_zpow

private lemma norm_cC (x : ℤ) : ‖cC x‖ = if Even x then 1 else 0 := by
  obtain ⟨h1, h2⟩ := half_values x
  unfold cC
  split_ifs with h
  · rcases (h1 h).1 with e | e <;> rw [e] <;> simp
  · rw [(h2 (Int.not_even_iff_odd.mp h)).1]; simp

private lemma norm_cS (x : ℤ) : ‖cS x‖ = if Even x then 0 else 1 := by
  obtain ⟨h1, h2⟩ := half_values x
  unfold cS
  split_ifs with h
  · rw [(h1 h).2]; simp
  · rcases (h2 (Int.not_even_iff_odd.mp h)).2 with e | e <;> rw [e] <;> simp

/-- **Supports of the zero modes.** Let `n` be even, `h = (-1)^{n/2}` and `κ² = (-1)^m`. The kernel
of `D` is spanned by two functions of modulus `0` or `1`, whatever the gauge.
For even `m` each of them lives on one residue class of `(u,v)` mod `2`: these are `(0,0)` and
`(0,1)` if `κ = (-1)^{m/2}`, and `(1,1)` and `(1,0)` if `κ = -(-1)^{m/2}`. So there is one zero mode
on each checkerboard sublattice. For odd `m` and `κ² = -1` one of them lives on the even columns and
the other on the odd columns. -/
theorem klein_zero_modes [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (hn : Even n)
    (hh : rowHol n s.hor 0 = (-1) ^ (n / 2)) :
    (Even m → colHol m s.ver = (-1) ^ (m / 2) → ∃ ψ₀ ψ₁ : kleinSpace n m 1 1,
      LinearMap.ker s.D = Submodule.span ℂ {ψ₀, ψ₁} ∧
      (∀ u v, ‖(ψ₀ : ℤ → ℤ → ℂ) u v‖ = if Even u ∧ Even v then 1 else 0) ∧
      ∀ u v, ‖(ψ₁ : ℤ → ℤ → ℂ) u v‖ = if Even u ∧ Odd v then 1 else 0) ∧
    (Even m → colHol m s.ver = -(-1) ^ (m / 2) → ∃ ψ₀ ψ₁ : kleinSpace n m 1 1,
      LinearMap.ker s.D = Submodule.span ℂ {ψ₀, ψ₁} ∧
      (∀ u v, ‖(ψ₀ : ℤ → ℤ → ℂ) u v‖ = if Odd u ∧ Odd v then 1 else 0) ∧
      ∀ u v, ‖(ψ₁ : ℤ → ℤ → ℂ) u v‖ = if Odd u ∧ Even v then 1 else 0) ∧
    (Odd m → colHol m s.ver ^ 2 = -1 → ∃ ψ₀ ψ₁ : kleinSpace n m 1 1,
      LinearMap.ker s.D = Submodule.span ℂ {ψ₀, ψ₁} ∧
      (∀ u v, ‖(ψ₀ : ℤ → ℤ → ℂ) u v‖ = if Even u then 1 else 0) ∧
      ∀ u v, ‖(ψ₁ : ℤ → ℤ → ℂ) u v‖ = if Odd u then 1 else 0) := by
  have main : ∀ {κ : ℂ} (P Q : ℤ → ℤ → ℂ), colHol m s.ver = κ →
      (LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2)) κ)).map
        (kleinSpace n m _ _).subtype = Submodule.span ℂ {P, Q} →
      ∃ ψ₀ ψ₁ : kleinSpace n m 1 1, LinearMap.ker s.D = Submodule.span ℂ {ψ₀, ψ₁} ∧
        (∀ u v, ‖(ψ₀ : ℤ → ℤ → ℂ) u v‖ = ‖P u v‖) ∧ ∀ u v, ‖(ψ₁ : ℤ → ℤ → ℂ) u v‖ = ‖Q u v‖ := by
    intro κ P Q hκ hK
    obtain ⟨μ, Φ, hμ, hΦ, hD⟩ := klein_exists_unitary s (hn.mul_right m) hh hκ
    have hP : P ∈ Submodule.span ℂ ({P, Q} : Set (ℤ → ℤ → ℂ)) := Submodule.subset_span (by simp)
    have hQ : Q ∈ Submodule.span ℂ ({P, Q} : Set (ℤ → ℤ → ℂ)) := Submodule.subset_span (by simp)
    rw [← hK, Submodule.mem_map] at hP hQ
    obtain ⟨p, -, rfl⟩ := hP
    obtain ⟨q, -, rfl⟩ := hQ
    refine ⟨Φ p, Φ q, ?_, fun u v => ?_, fun u v => ?_⟩
    · have e : LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2)) κ) =
          Submodule.span ℂ {p, q} := by
        apply Submodule.map_injective_of_injective (kleinSpace n m _ _).injective_subtype
        rw [hK, Submodule.map_span, Set.image_pair]
      rw [ker_transport _ _ Φ hD, e, Submodule.map_span, Set.image_pair]
      rfl
    · rw [hΦ, norm_mul, hμ, one_mul]; rfl
    · rw [hΦ, norm_mul, hμ, one_mul]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hm hκ
    obtain ⟨ψ₀, ψ₁, h1, h2, h3⟩ := main _ _ hκ (klein_kernel_cos hn hm)
    refine ⟨ψ₀, ψ₁, h1, fun u v => ?_, fun u v => ?_⟩
    · rw [h2, norm_mul]
      change ‖cC u‖ * ‖cC v‖ = _
      rw [norm_cC, norm_cC]
      by_cases hu : Even u <;> by_cases hv : Even v <;> simp [hu, hv]
    · rw [h3, norm_mul]
      change ‖cC u‖ * ‖cS v‖ = _
      rw [norm_cC, norm_cS]
      by_cases hu : Even u <;> by_cases hv : Even v <;> simp [← Int.not_even_iff_odd, hu, hv]
  · intro hm hκ
    obtain ⟨ψ₀, ψ₁, h1, h2, h3⟩ := main _ _ hκ (klein_kernel_sin hn hm)
    refine ⟨ψ₀, ψ₁, h1, fun u v => ?_, fun u v => ?_⟩
    · rw [h2, norm_mul]
      change ‖cS u‖ * ‖cS v‖ = _
      rw [norm_cS, norm_cS]
      by_cases hu : Even u <;> by_cases hv : Even v <;> simp [← Int.not_even_iff_odd, hu, hv]
    · rw [h3, norm_mul]
      change ‖cS u‖ * ‖cC v‖ = _
      rw [norm_cS, norm_cC]
      by_cases hu : Even u <;> by_cases hv : Even v <;> simp [← Int.not_even_iff_odd, hu, hv]
  · intro hm hκ
    obtain ⟨σ, hs, hκ'⟩ := exists_sign_of_sq hm (hκ.trans hm.neg_one_pow.symm)
    obtain ⟨ψ₀, ψ₁, h1, h2, h3⟩ := main _ _ hκ' (klein_kernel_exp hn hm hs)
    have e : ∀ v : ℤ, Complex.I * σ * π * v / 2 = ((σ * π * v / 2 : ℝ) : ℂ) * Complex.I := by
      intro v; push_cast; ring
    refine ⟨ψ₀, ψ₁, h1, fun u v => ?_, fun u v => ?_⟩
    · rw [h2, norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact norm_cC u
    · rw [h3, norm_mul, e, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
      refine (norm_cS u).trans ?_
      by_cases hu : Even u <;> simp [← Int.not_even_iff_odd, hu]

end Nullity

end D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
