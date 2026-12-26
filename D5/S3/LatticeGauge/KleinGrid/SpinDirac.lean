/- GID: D5/S3/LatticeGauge/KleinGrid/SpinDirac
   generality: G
   mirror-B: D5/B/S3/LatticeGauge/KleinGrid/SpinDirac
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lattice Dirac operators of flat pin structures split into two flux-pi operators. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.HoppingOperator
import D5.S3.LatticeGauge.KleinGrid.GaugeForm
import D5.S3.LatticeGauge.KleinGrid.WeightClasses
import D5.S3.LatticeGauge.KleinGrid.TwistedModes
import D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
import D5.S3.LatticeGauge.KleinGrid.PinStructures

/-!
# The lattice Dirac operator on the flat Klein bottle

Let `γ₁`, `γ₂` be anticommuting Hermitian matrices on `ℂ²` with square `1`. The lattice Dirac
operator is `(D Ψ)(p) = -i ∑_μ γ_μ (Ψ(p + e_μ) - Ψ(p - e_μ))` on spinors with `Ψ(u+n,v) = ε Ψ(u,v)`
and `Ψ(-u,v+m) = c γ₂ Ψ(u,v)`. These are the spinors of the pin structure `T = ε`, `G = c γ₂`.

Let `n` be even. The substitution `Ψ(u,v) = i^{u+v} γ₁^u γ₂^v χ(u,v)` removes the matrices from the
operator. In a basis of eigenvectors of the matrix that remains in the gluing condition the operator
splits into two hopping operators with flux `π`. The number of zero modes then follows from the
Klein-bottle grid. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset ComplexConjugate
open scoped Real

namespace D5.S3.LatticeGauge.KleinGrid.SpinDirac

open HoppingOperator GaugeForm WeightClasses TwistedModes KleinZeroModes PinStructures
open private sgn_mul_self from D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open private conj_mul_one klein_exists_unitary from D5.S3.LatticeGauge.KleinGrid.GaugeForm
open private exists_klein_weight from D5.S3.LatticeGauge.KleinGrid.WeightClasses
open private refHop_even from D5.S3.LatticeGauge.KleinGrid.TwistedModes
open private pow_sign from D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
open private exists_eigenframe from D5.S3.LatticeGauge.KleinGrid.PinStructures

section Pin

variable {n m : ℕ}

/-- The spinors `Ψ : ℤ² → ℂ²` with `Ψ(u+n,v) = ε Ψ(u,v)` and `Ψ(-u,v+m) = c γ₂ Ψ(u,v)`. -/
def spinorSpace (n m : ℕ) (γ₂ : Matrix (Fin 2) (Fin 2) ℂ) (ε c : ℂ) :
    Submodule ℂ (ℤ → ℤ → Fin 2 → ℂ) where
  carrier := {Ψ | (∀ u v, Ψ (u + n) v = ε • Ψ u v) ∧
    ∀ u v, Ψ (-u) (v + m) = c • γ₂.mulVec (Ψ u v)}
  add_mem' := by
    rintro f g ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun u v => by simp only [Pi.add_apply, h1, h3, smul_add],
      fun u v => by simp only [Pi.add_apply, h2, h4, Matrix.mulVec_add, smul_add]⟩
  zero_mem' := ⟨fun u v => (smul_zero ε).symm, fun u v => by
    change (0 : Fin 2 → ℂ) = c • γ₂.mulVec 0
    rw [Matrix.mulVec_zero, smul_zero]⟩
  smul_mem' := by
    rintro a f ⟨h1, h2⟩
    exact ⟨fun u v => by simp only [Pi.smul_apply, h1, smul_comm a],
      fun u v => by simp only [Pi.smul_apply, h2, Matrix.mulVec_smul, smul_comm a]⟩

/-- `(D Ψ)(p) = -i ∑_μ γ_μ (Ψ(p+e_μ) - Ψ(p-e_μ))` on all functions `ℤ² → ℂ²`. -/
noncomputable def diracHop (γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (ℤ → ℤ → Fin 2 → ℂ) →ₗ[ℂ] (ℤ → ℤ → Fin 2 → ℂ) where
  toFun Ψ u v := -Complex.I • (γ₁.mulVec (Ψ (u + 1) v - Ψ (u - 1) v) +
    γ₂.mulVec (Ψ u (v + 1) - Ψ u (v - 1)))
  map_add' f g := by
    ext u v : 2
    simp only [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_sub]
    module
  map_smul' a f := by
    ext u v : 2
    simp only [Pi.smul_apply, Matrix.mulVec_smul, Matrix.mulVec_sub, RingHom.id_apply]
    module

private lemma diracHop_mem {γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℂ} (hγ : IsCliffordPair γ₁ γ₂) {ε c : ℂ}
    {Ψ : ℤ → ℤ → Fin 2 → ℂ} (h : Ψ ∈ spinorSpace n m γ₂ ε c) :
    diracHop γ₁ γ₂ Ψ ∈ spinorSpace n m γ₂ ε c := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro u v
    simp only [diracHop, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show u + (n : ℤ) + 1 = u + 1 + n by ring, show u + (n : ℤ) - 1 = u - 1 + n by ring]
    simp only [h1, Matrix.mulVec_smul, Matrix.mulVec_sub]
    module
  · intro u v
    simp only [diracHop, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show -u + 1 = -(u - 1) by ring, show -u - 1 = -(u + 1) by ring,
      show v + (m : ℤ) + 1 = v + 1 + m by ring, show v + (m : ℤ) - 1 = v - 1 + m by ring]
    simp only [h2, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      hγ.anti, Matrix.neg_mulVec]
    module

/-- The lattice Dirac operator on the spinors of the pin structure `(ε, c)`. -/
noncomputable def dirac {γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℂ} (hγ : IsCliffordPair γ₁ γ₂) (n m : ℕ)
    (ε c : ℂ) : Module.End ℂ (spinorSpace n m γ₂ ε c) :=
  (diracHop γ₁ γ₂).restrict fun _ h => diracHop_mem hγ h

/-- `γ^u` for an involution `γ`. -/
private noncomputable def alt (γ : Matrix (Fin 2) (Fin 2) ℂ) (u : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if Even u then 1 else γ

private lemma alt_add_one {γ : Matrix (Fin 2) (Fin 2) ℂ} (h : γ * γ = 1) (u : ℤ) :
    γ * alt γ (u + 1) = alt γ u := by
  unfold alt; by_cases hu : Even u <;> simp [hu, h, parity_simps]

private lemma alt_sub_one {γ : Matrix (Fin 2) (Fin 2) ℂ} (h : γ * γ = 1) (u : ℤ) :
    γ * alt γ (u - 1) = alt γ u := by
  unfold alt; by_cases hu : Even u <;> simp [hu, h, parity_simps]

private lemma alt_neg (γ : Matrix (Fin 2) (Fin 2) ℂ) (u : ℤ) : alt γ (-u) = alt γ u := by
  unfold alt; simp

private lemma alt_add {γ : Matrix (Fin 2) (Fin 2) ℂ} (h : γ * γ = 1) (u w : ℤ) :
    alt γ (u + w) = alt γ u * alt γ w := by
  unfold alt; by_cases hu : Even u <;> by_cases hw : Even w <;> simp [hu, hw, h, parity_simps]

private lemma alt_unitary {γ : Matrix (Fin 2) (Fin 2) ℂ} (h : γ * γ = 1)
    (hγ : γ.IsHermitian) (u : ℤ) :
    (alt γ u).conjTranspose * alt γ u = 1 := by
  unfold alt; by_cases hu : Even u <;> simp [hu, h, hγ.eq]

private lemma alt_anti {γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℂ} (hγ : IsCliffordPair γ₁ γ₂) (u : ℤ) :
    γ₂ * alt γ₁ u = (-1 : ℂ) ^ u • (alt γ₁ u * γ₂) := by
  unfold alt
  by_cases hu : Even u
  · simp [hu, hu.neg_one_zpow]
  · rw [(Int.not_even_iff_odd.mp hu).neg_one_zpow]; simp [hu, hγ.anti]

/-- The matrix `i^{u+v} γ₁^u γ₂^v`. -/
private noncomputable def spinRot (γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℂ) (u v : ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ := Complex.I ^ (u + v) • (alt γ₁ u * alt γ₂ v)

variable {γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℂ}

private lemma I_zpow_add_one (k : ℤ) : Complex.I ^ (k + 1) = Complex.I * Complex.I ^ k := by
  rw [zpow_add_one₀ Complex.I_ne_zero]; ring

private lemma I_zpow_sub_one (k : ℤ) : Complex.I ^ (k - 1) = -Complex.I * Complex.I ^ k := by
  rw [zpow_sub_one₀ Complex.I_ne_zero, Complex.inv_I]; ring

private lemma spinRot_u_add (hγ : IsCliffordPair γ₁ γ₂) (u v : ℤ) :
    γ₁ * spinRot γ₁ γ₂ (u + 1) v = Complex.I • spinRot γ₁ γ₂ u v := by
  unfold spinRot
  rw [Matrix.mul_smul, ← mul_assoc, alt_add_one hγ.sq₁, smul_smul,
    show u + 1 + v = u + v + 1 by ring, I_zpow_add_one]

private lemma spinRot_u_sub (hγ : IsCliffordPair γ₁ γ₂) (u v : ℤ) :
    γ₁ * spinRot γ₁ γ₂ (u - 1) v = -Complex.I • spinRot γ₁ γ₂ u v := by
  unfold spinRot
  rw [Matrix.mul_smul, ← mul_assoc, alt_sub_one hγ.sq₁, smul_smul,
    show u - 1 + v = u + v - 1 by ring, I_zpow_sub_one]

private lemma spinRot_v_add (hγ : IsCliffordPair γ₁ γ₂) (u v : ℤ) :
    γ₂ * spinRot γ₁ γ₂ u (v + 1) = (Complex.I * (-1) ^ u) • spinRot γ₁ γ₂ u v := by
  unfold spinRot
  rw [Matrix.mul_smul, ← mul_assoc, alt_anti hγ, Matrix.smul_mul, mul_assoc, alt_add_one hγ.sq₂,
    smul_smul, smul_smul, ← add_assoc, I_zpow_add_one]
  congr 1; ring

private lemma spinRot_v_sub (hγ : IsCliffordPair γ₁ γ₂) (u v : ℤ) :
    γ₂ * spinRot γ₁ γ₂ u (v - 1) = (-Complex.I * (-1) ^ u) • spinRot γ₁ γ₂ u v := by
  unfold spinRot
  rw [Matrix.mul_smul, ← mul_assoc, alt_anti hγ, Matrix.smul_mul, mul_assoc, alt_sub_one hγ.sq₂,
    smul_smul, smul_smul, ← add_sub_assoc, I_zpow_sub_one]
  congr 1; ring

private lemma I_pow_even {k : ℕ} (hk : Even k) : Complex.I ^ (k : ℤ) = (-1) ^ (k / 2) := by
  obtain ⟨j, rfl⟩ := hk.two_dvd
  rw [Nat.mul_div_cancel_left _ two_pos, zpow_natCast, pow_mul, Complex.I_sq]

private lemma I_zpow_neg (u : ℤ) : Complex.I ^ (-u) = (-1) ^ u * Complex.I ^ u := by
  have h : ((-1 : ℂ)) ^ u = Complex.I ^ u * Complex.I ^ u := by
    rw [← mul_zpow, Complex.I_mul_I]
  rw [zpow_neg, h]
  have h0 : Complex.I ^ u ≠ 0 := zpow_ne_zero _ Complex.I_ne_zero
  have h1 : (Complex.I ^ u * Complex.I ^ u) * (Complex.I ^ u * Complex.I ^ u) = 1 := by
    rw [← h]; exact sgn_mul_self u
  field_simp
  linear_combination -h1

private lemma spinRot_t (hn : Even n) (u v : ℤ) :
    spinRot γ₁ γ₂ (u + n) v = (-1 : ℂ) ^ (n / 2) • spinRot γ₁ γ₂ u v := by
  unfold spinRot
  have e : alt γ₁ (u + n) = alt γ₁ u := by
    have : Even (n : ℤ) := by exact_mod_cast hn
    unfold alt; simp [this, parity_simps]
  rw [e, smul_smul, show u + (n : ℤ) + v = n + (u + v) by ring, zpow_add₀ Complex.I_ne_zero,
    I_pow_even hn]

private lemma spinRot_g (hγ : IsCliffordPair γ₁ γ₂) (u v : ℤ) :
    spinRot γ₁ γ₂ (-u) (v + m) =
      Complex.I ^ m • (γ₂ * spinRot γ₁ γ₂ u v * (γ₂ * alt γ₂ m)) := by
  unfold spinRot
  rw [Matrix.mul_smul, ← mul_assoc γ₂, alt_anti hγ, alt_neg, alt_add hγ.sq₂]
  have e : alt γ₁ u * γ₂ * alt γ₂ v * (γ₂ * alt γ₂ m) = alt γ₁ u * (alt γ₂ v * alt γ₂ m) := by
    have : γ₂ * alt γ₂ v * γ₂ = alt γ₂ v := by
      unfold alt; by_cases hv : Even v <;> simp [hv, hγ.sq₂]
    calc _ = alt γ₁ u * ((γ₂ * alt γ₂ v * γ₂) * alt γ₂ m) := by simp only [mul_assoc]
      _ = _ := by rw [this]
  simp only [Matrix.smul_mul, smul_smul, e]
  congr 1
  rw [show -u + (v + (m : ℤ)) = -u + (v + m) by ring, zpow_add₀ Complex.I_ne_zero,
    zpow_add₀ Complex.I_ne_zero, zpow_add₀ Complex.I_ne_zero, I_zpow_neg, zpow_natCast]
  ring

private lemma spinRot_unitary (hγ : IsCliffordPair γ₁ γ₂) (u v : ℤ) :
    (spinRot γ₁ γ₂ u v).conjTranspose * spinRot γ₁ γ₂ u v = 1 := by
  unfold spinRot
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  have e : (alt γ₂ v).conjTranspose * (alt γ₁ u).conjTranspose * (alt γ₁ u * alt γ₂ v) = 1 := by
    calc _ = (alt γ₂ v).conjTranspose * ((alt γ₁ u).conjTranspose * alt γ₁ u) * alt γ₂ v := by
          simp only [mul_assoc]
      _ = 1 := by rw [alt_unitary hγ.sq₁ hγ.herm₁, mul_one, alt_unitary hγ.sq₂ hγ.herm₂]
  rw [e]
  have : star (Complex.I ^ (u + v)) * Complex.I ^ (u + v) = 1 := by
    have h1 : ‖Complex.I ^ (u + v)‖ = 1 := by simp
    exact conj_mul_one h1
  rw [this, one_smul]

end Pin

section PinDecomposition

variable {n m : ℕ} {γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℂ}

private lemma exists_frame (hγ : IsCliffordPair γ₁ γ₂) :
    ∃ U : ℤ → ℤ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ u v, (U u v).conjTranspose * U u v = 1) ∧
      (∀ u v, γ₁ * U (u + 1) v = Complex.I • U u v) ∧
      (∀ u v, γ₁ * U (u - 1) v = -Complex.I • U u v) ∧
      (∀ u v, γ₂ * U u (v + 1) = (Complex.I * (-1) ^ u) • U u v) ∧
      (∀ u v, γ₂ * U u (v - 1) = (-Complex.I * (-1) ^ u) • U u v) ∧
      (∀ (n : ℕ) u v, Even n → U (u + n) v = (-1 : ℂ) ^ (n / 2) • U u v) ∧
      ∀ (m : ℕ) u v, U (-u) (v + m) =
        Complex.I ^ m • (γ₂ * (U u v * Matrix.diagonal ![1, (-1) ^ (m + 1)])) := by
  obtain ⟨W, hW, hWZ⟩ := exists_eigenframe hγ
  refine ⟨fun u v => spinRot γ₁ γ₂ u v * W, fun u v => ?_, fun u v => ?_, fun u v => ?_,
    fun u v => ?_,
    fun u v => ?_, fun n u v hn => ?_, fun m u v => ?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc _ = W.conjTranspose * ((spinRot γ₁ γ₂ u v).conjTranspose * spinRot γ₁ γ₂ u v) * W := by
          simp only [mul_assoc]
      _ = 1 := by rw [spinRot_unitary hγ, mul_one, hW]
  · rw [← mul_assoc, spinRot_u_add hγ, Matrix.smul_mul]
  · rw [← mul_assoc, spinRot_u_sub hγ, Matrix.smul_mul]
  · rw [← mul_assoc, spinRot_v_add hγ, Matrix.smul_mul]
  · rw [← mul_assoc, spinRot_v_sub hγ, Matrix.smul_mul]
  · beta_reduce; rw [spinRot_t hn, Matrix.smul_mul]
  · have e : γ₂ * alt γ₂ m * W = W * Matrix.diagonal ![1, (-1) ^ (m + 1)] := by
      rcases Nat.even_or_odd m with hm | hm
      · have h1 : Even (m : ℤ) := by exact_mod_cast hm
        have h2 : (-1 : ℂ) ^ (m + 1) = -1 := hm.add_one.neg_one_pow
        rw [h2, ← hWZ]; simp [alt, h1]
      · have h1 : ¬ Even (m : ℤ) := by rw [Int.not_even_iff_odd]; exact_mod_cast hm
        have h2 : (-1 : ℂ) ^ (m + 1) = 1 := hm.add_one.neg_one_pow
        have h3 : Matrix.diagonal ![(1 : ℂ), 1] = 1 := by
          rw [← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> rfl
        rw [h2, h3, mul_one]; simp [alt, h1, hγ.sq₂]
    beta_reduce
    rw [spinRot_g hγ, Matrix.smul_mul]
    congr 1
    calc _ = γ₂ * (spinRot γ₁ γ₂ u v * (γ₂ * alt γ₂ m * W)) := by simp only [mul_assoc]
      _ = _ := by rw [e]; simp only [mul_assoc]

private lemma norm_sq_mulVec {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U.conjTranspose * U = 1)
    (x : Fin 2 → ℂ) : ∑ i, ‖U.mulVec x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have e : ∀ y : Fin 2 → ℂ, ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) = dotProduct (star y) y := by
    intro y
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast; rfl
  have h : dotProduct (star (U.mulVec x)) (U.mulVec x) = dotProduct (star x) x := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  rw [← e, ← e] at h
  exact_mod_cast h

private lemma mulVec_injective {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U.conjTranspose * U = 1)
    {x y : Fin 2 → ℂ} (h : U.mulVec x = U.mulVec y) : x = y := by
  have := congrArg U.conjTranspose.mulVec h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.one_mulVec] at this

private lemma vec_eq_iff {a b c d : ℂ} : (![a, b] : Fin 2 → ℂ) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma smul_vec (r a b : ℂ) : r • (![a, b] : Fin 2 → ℂ) = ![r * a, r * b] := by
  ext i; fin_cases i <;> rfl

private lemma spinor_mem_iff (hγ : IsCliffordPair γ₁ γ₂) (hn : Even n) {ε c h κ κ' : ℂ}
    (hh : h = ε * (-1) ^ (n / 2)) (hκ : κ * Complex.I ^ m = c) (hκ' : κ' = (-1) ^ (m + 1) * κ)
    {U : ℤ → ℤ → Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ u v, (U u v).conjTranspose * U u v = 1)
    (hUn : ∀ (n : ℕ) u v, Even n → U (u + n) v = (-1 : ℂ) ^ (n / 2) • U u v)
    (hUm : ∀ (m : ℕ) u v, U (-u) (v + m) =
        Complex.I ^ m • (γ₂ * (U u v * Matrix.diagonal ![1, (-1) ^ (m + 1)])))
    (f g : ℤ → ℤ → ℂ) :
    (fun u v => (U u v).mulVec ![f u v, g u v]) ∈ spinorSpace n m γ₂ ε c ↔
      f ∈ kleinSpace n m h κ ∧ g ∈ kleinSpace n m h κ' := by
  have hσ : ((-1 : ℂ) ^ (n / 2)) * (-1) ^ (n / 2) = 1 := by rw [← mul_pow]; simp
  have hτ : ((-1 : ℂ) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by rw [← mul_pow]; simp
  have hI : Complex.I ^ m ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have A : ∀ u v, (U (u + n) v).mulVec ![f (u + n) v, g (u + n) v] = ε • (U u v).mulVec ![f u v,
    g u v] ↔
      f (u + n) v = h * f u v ∧ g (u + n) v = h * g u v := by
    intro u v
    rw [hUn n u v hn, Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, smul_vec,
      smul_vec,
      hh]
    constructor
    · intro h1
      obtain ⟨h2, h3⟩ := vec_eq_iff.mp (mulVec_injective (hU u v) h1)
      exact ⟨by linear_combination (-1 : ℂ) ^ (n / 2) * h2 - f (u + n) v * hσ,
        by linear_combination (-1 : ℂ) ^ (n / 2) * h3 - g (u + n) v * hσ⟩
    · rintro ⟨h2, h3⟩
      rw [vec_eq_iff.mpr ⟨?_, ?_⟩]
      · rw [h2]; linear_combination ε * f u v * hσ
      · rw [h3]; linear_combination ε * g u v * hσ
  have B : ∀ u v, (U (-u) (v + m)).mulVec ![f (-u) (v + m), g (-u) (v + m)] =
      c • γ₂.mulVec ((U u v).mulVec ![f u v, g u v]) ↔
      f (-u) (v + m) = κ * f u v ∧ g (-u) (v + m) = κ' * g u v := by
    intro u v
    have e : (Matrix.diagonal ![(1 : ℂ), (-1) ^ (m + 1)]).mulVec ![f (-u) (v + m), g (-u) (v + m)] =
        ![f (-u) (v + m), (-1) ^ (m + 1) * g (-u) (v + m)] := by
      ext i; rw [Matrix.mulVec_diagonal]; fin_cases i <;> simp
    rw [hUm m u v, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
        smul_vec,
      smul_vec]
    have hγu : γ₂.conjTranspose * γ₂ = 1 := by rw [hγ.herm₂.eq, hγ.sq₂]
    constructor
    · intro h1
      obtain ⟨h2, h3⟩ := vec_eq_iff.mp (mulVec_injective (hU u v) (mulVec_injective hγu h1))
      refine ⟨mul_left_cancel₀ hI ?_, mul_left_cancel₀ hI ?_⟩
      · rw [h2, ← hκ]; ring
      · rw [← hκ] at h3
        rw [hκ']
        linear_combination (-1 : ℂ) ^ (m + 1) * h3 - Complex.I ^ m * g (-u) (v + m) * hτ
    · rintro ⟨h2, h3⟩
      rw [vec_eq_iff.mpr ⟨?_, ?_⟩]
      · rw [h2, ← hκ]; ring
      · rw [h3, ← hκ, hκ']; linear_combination Complex.I ^ m * κ * g u v * hτ
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun u v => ((A u v).mp (h1 u v)).1, fun u v => ((B u v).mp (h2 u v)).1⟩,
      ⟨fun u v => ((A u v).mp (h1 u v)).2, fun u v => ((B u v).mp (h2 u v)).2⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun u v => (A u v).mpr ⟨h1 u v, h3 u v⟩, fun u v => (B u v).mpr ⟨h2 u v, h4 u v⟩⟩

private lemma dirac_frame (hn : Even n) {U : ℤ → ℤ → Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : ∀ u v, γ₁ * U (u + 1) v = Complex.I • U u v)
    (h2 : ∀ u v, γ₁ * U (u - 1) v = -Complex.I • U u v)
    (h3 : ∀ u v, γ₂ * U u (v + 1) = (Complex.I * (-1) ^ u) • U u v)
    (h4 : ∀ u v, γ₂ * U u (v - 1) = (-Complex.I * (-1) ^ u) • U u v) (f g : ℤ → ℤ → ℂ) :
    diracHop γ₁ γ₂ (fun u v => (U u v).mulVec ![f u v, g u v]) = fun u v =>
      (U u v).mulVec ![hop (refHor n) (refVer n) f u v, hop (refHor n) (refVer n) g u v] := by
  ext u v : 2
  simp only [diracHop, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, h2, h3, h4]
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← Matrix.mulVec_add]
  congr 1
  ext i
  fin_cases i
  · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Fin.zero_eta,
      Matrix.cons_val_zero]
    rw [refHop_even hn]
    linear_combination -(f (u + 1) v + f (u - 1) v + (-1) ^ u * (f u (v + 1) + f u (v - 1))) *
      Complex.I_mul_I
  · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [refHop_even hn]
    linear_combination -(g (u + 1) v + g (u - 1) v + (-1) ^ u * (g u (v + 1) + g u (v - 1))) *
      Complex.I_mul_I

private lemma spinor_ref (hγ : IsCliffordPair γ₁ γ₂) (hn : Even n) {ε c h κ κ' : ℂ}
    (hh : h = ε * (-1) ^ (n / 2)) (hκ : κ * Complex.I ^ m = c) (hκ' : κ' = (-1) ^ (m + 1) * κ) :
    ∃ Θ : (kleinSpace n m h κ × kleinSpace n m h κ') ≃ₗ[ℂ] spinorSpace n m γ₂ ε c,
      (∀ f u v, ∑ i, ‖(Θ f : ℤ → ℤ → Fin 2 → ℂ) u v i‖ ^ 2 =
        ‖(f.1 : ℤ → ℤ → ℂ) u v‖ ^ 2 + ‖(f.2 : ℤ → ℤ → ℂ) u v‖ ^ 2) ∧
      ∀ f, dirac hγ n m ε c (Θ f) = Θ ((refWeight n m (hn.mul_right m)).op _ _ f.1,
        (refWeight n m (hn.mul_right m)).op _ _ f.2) := by
  obtain ⟨U, hU, h1, h2, h3, h4, hUn, hUm⟩ := exists_frame hγ
  have key := spinor_mem_iff hγ hn hh hκ hκ' hU hUn hUm
  let L : (kleinSpace n m h κ × kleinSpace n m h κ') →ₗ[ℂ] spinorSpace n m γ₂ ε c :=
    { toFun := fun f => ⟨fun u v => (U u v).mulVec ![(f.1 : ℤ → ℤ → ℂ) u v, (f.2 : ℤ → ℤ → ℂ) u v],
        (key _ _).mpr ⟨f.1.2, f.2.2⟩⟩
      map_add' := fun f g => by
        apply Subtype.ext
        ext u v : 2
        change (U u v).mulVec _ = (U u v).mulVec _ + (U u v).mulVec _
        rw [← Matrix.mulVec_add]
        congr 1
        ext i; fin_cases i <;> rfl
      map_smul' := fun a f => by
        apply Subtype.ext
        ext u v : 2
        change (U u v).mulVec _ = a • (U u v).mulVec _
        rw [← Matrix.mulVec_smul]
        congr 1
        ext i; fin_cases i <;> rfl }
  have hL : Function.Bijective L := by
    constructor
    · intro f g hfg
      have h5 : ∀ u v, (f.1 : ℤ → ℤ → ℂ) u v = (g.1 : ℤ → ℤ → ℂ) u v ∧
          (f.2 : ℤ → ℤ → ℂ) u v = (g.2 : ℤ → ℤ → ℂ) u v := fun u v =>
        vec_eq_iff.mp (mulVec_injective (hU u v)
          (congrFun (congrFun (congrArg Subtype.val hfg) u) v))
      apply Prod.ext
      · apply Subtype.ext; ext u v; exact (h5 u v).1
      · apply Subtype.ext; ext u v; exact (h5 u v).2
    · rintro ⟨Ψ, hΨ⟩
      have e : (fun u v => (U u v).mulVec ![(U u v).conjTranspose.mulVec (Ψ u v) 0,
          (U u v).conjTranspose.mulVec (Ψ u v) 1]) = Ψ := by
        ext u v : 2
        have e1 : (![(U u v).conjTranspose.mulVec (Ψ u v) 0,
          (U u v).conjTranspose.mulVec (Ψ u v) 1] : Fin 2 → ℂ) =
              (U u v).conjTranspose.mulVec (Ψ u v) := by
          ext i; fin_cases i <;> rfl
        rw [e1, Matrix.mulVec_mulVec, mul_eq_one_comm.mp (hU u v), Matrix.one_mulVec]
      obtain ⟨h5, h6⟩ := (key _ _).mp (e.symm ▸ hΨ)
      exact ⟨(⟨_, h5⟩, ⟨_, h6⟩), Subtype.ext e⟩
  refine ⟨LinearEquiv.ofBijective L hL, fun f u v => ?_, fun f => ?_⟩
  · change ∑ i, ‖(U u v).mulVec _ i‖ ^ 2 = _
    rw [norm_sq_mulVec (hU u v), Fin.sum_univ_two]; rfl
  · apply Subtype.ext
    exact dirac_frame hn h1 h2 h3 h4 _ _

private lemma spinor_flux (hγ : IsCliffordPair γ₁ γ₂) (hn : Even n) {ε c κ : ℂ}
    (s s' : KleinFluxWeight n m) (hh : rowHol n s.hor 0 = ε * (-1) ^ (n / 2))
    (hh' : rowHol n s'.hor 0 = ε * (-1) ^ (n / 2)) (hκ : κ * Complex.I ^ m = c)
    (hs : colHol m s.ver = κ) (hs' : colHol m s'.ver = (-1) ^ (m + 1) * κ) :
    ∃ Φ : (kleinSpace n m 1 1 × kleinSpace n m 1 1) ≃ₗ[ℂ] spinorSpace n m γ₂ ε c,
      (∀ f u v, ∑ i, ‖(Φ f : ℤ → ℤ → Fin 2 → ℂ) u v i‖ ^ 2 =
        ‖(f.1 : ℤ → ℤ → ℂ) u v‖ ^ 2 + ‖(f.2 : ℤ → ℤ → ℂ) u v‖ ^ 2) ∧
      ∀ f, dirac hγ n m ε c (Φ f) = Φ (s.D f.1, s'.D f.2) := by
  obtain ⟨Θ, h1, h2⟩ := spinor_ref (n := n) (m := m) hγ hn (ε := ε) rfl hκ rfl
  obtain ⟨μ, A, hμ, hA, hAD⟩ := klein_exists_unitary s (hn.mul_right m) hh hs
  obtain ⟨μ', B, hμ', hB, hBD⟩ := klein_exists_unitary s' (hn.mul_right m) hh' hs'
  have nA : ∀ f u v, ‖(A.symm f : ℤ → ℤ → ℂ) u v‖ = ‖(f : ℤ → ℤ → ℂ) u v‖ := by
    intro f u v
    have := hA (A.symm f) u v
    rw [A.apply_symm_apply] at this
    rw [this, norm_mul, hμ, one_mul]
  have nB : ∀ f u v, ‖(B.symm f : ℤ → ℤ → ℂ) u v‖ = ‖(f : ℤ → ℤ → ℂ) u v‖ := by
    intro f u v
    have := hB (B.symm f) u v
    rw [B.apply_symm_apply] at this
    rw [this, norm_mul, hμ', one_mul]
  refine ⟨(A.symm.prodCongr B.symm).trans Θ, fun f u v => ?_, fun f => ?_⟩
  · rw [LinearEquiv.trans_apply, h1, ← nA, ← nB]; rfl
  · rw [LinearEquiv.trans_apply, h2, LinearEquiv.trans_apply]
    congr 1
    apply Prod.ext
    · change _ = A.symm (s.D f.1)
      rw [LinearEquiv.eq_symm_apply, ← hAD]
      change s.D (A (A.symm f.1)) = _
      rw [A.apply_symm_apply]
    · change _ = B.symm (s'.D f.2)
      rw [LinearEquiv.eq_symm_apply, ← hBD]
      change s'.D (B (B.symm f.2)) = _
      rw [B.apply_symm_apply]

/-- **Spin diagonalisation.** Let `n` be even and give the spinors the pin structure `(ε, c)`. Put
`h = ε (-1)^{n/2}` and `κ = c i^{-m}`. The lattice Dirac operator is unitarily equivalent to the
direct sum of two operators of flux-`π` weights on `K_{n,m}`, one with holonomies `(h, κ)` and one
with holonomies `(h, -(-1)^m κ)`. For even `m` these are `κ = (-1)^{m/2} c` and `-κ`; for odd `m`
they agree, and `s' = s` gives two copies of one operator. -/
theorem dirac_equiv (hγ : IsCliffordPair γ₁ γ₂) (hn : Even n) {ε c : ℂ} (s s' : KleinFluxWeight n m)
    (hh : rowHol n s.hor 0 = ε * (-1) ^ (n / 2)) (hh' : rowHol n s'.hor 0 = ε * (-1) ^ (n / 2))
    (hκ : colHol m s.ver = c * Complex.I ^ (-(m : ℤ)))
    (hκ' : colHol m s'.ver = -(-1) ^ m * (c * Complex.I ^ (-(m : ℤ)))) :
    ∃ Φ : (kleinSpace n m 1 1 × kleinSpace n m 1 1) ≃ₗ[ℂ] spinorSpace n m γ₂ ε c,
      (∀ f u v, ∑ i, ‖(Φ f : ℤ → ℤ → Fin 2 → ℂ) u v i‖ ^ 2 =
        ‖(f.1 : ℤ → ℤ → ℂ) u v‖ ^ 2 + ‖(f.2 : ℤ → ℤ → ℂ) u v‖ ^ 2) ∧
      ∀ f, dirac hγ n m ε c (Φ f) = Φ (s.D f.1, s'.D f.2) := by
  refine spinor_flux hγ hn s s' hh hh' ?_ hκ (by rw [hκ', pow_succ]; ring)
  rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), mul_one]

private lemma finrank_ker_prodMap {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (A : Module.End ℂ V)
    (B : Module.End ℂ W) : Module.finrank ℂ (LinearMap.ker (A.prodMap B)) =
      Module.finrank ℂ (LinearMap.ker A) + Module.finrank ℂ (LinearMap.ker B) := by
  let e : LinearMap.ker (A.prodMap B) ≃ₗ[ℂ] LinearMap.ker A × LinearMap.ker B :=
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨(x.1.1, x.2.1), Prod.ext x.1.2 x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

private lemma finrank_ker_congr {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (T : Module.End ℂ V) (S : Module.End ℂ W) (Φ : V ≃ₗ[ℂ] W)
    (h : ∀ x, S (Φ x) = Φ (T x)) :
    Module.finrank ℂ (LinearMap.ker S) = Module.finrank ℂ (LinearMap.ker T) := by
  have e : LinearMap.ker S = (LinearMap.ker T).map (Φ : V →ₗ[ℂ] W) := by
    ext y
    obtain ⟨x, rfl⟩ := Φ.surjective y
    rw [LinearMap.mem_ker, h, Φ.map_eq_zero_iff, Submodule.mem_map]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨z, hz, hzx⟩
      rw [← Φ.injective hzx]; exact hz
  rw [e, LinearEquiv.finrank_map_eq]

/-- If `ε² ≠ 1`, no spinor satisfies both gluing conditions except zero. -/
private lemma spinor_eq_zero {ε c : ℂ} (hε : ε ^ 2 ≠ 1) (Ψ : spinorSpace n m γ₂ ε c) : Ψ = 0 := by
  apply Subtype.ext
  ext u v : 2
  have a1 := Ψ.2.2 (-u + n) (v - m)
  have a2 := Ψ.2.2 (-u) (v - m)
  have a3 := Ψ.2.1 (u - n) v
  have a4 := Ψ.2.1 (-u) (v - m)
  rw [sub_add_cancel] at a1 a2 a3
  rw [show -(-u + (n : ℤ)) = u - n by ring, a4, Matrix.mulVec_smul, smul_comm] at a1
  rw [neg_neg] at a2
  rw [← a2] at a1
  rw [a1, smul_smul] at a3
  have a5 : (ε ^ 2 - 1) • (Ψ : ℤ → ℤ → Fin 2 → ℂ) u v = 0 := by
    rw [sub_smul, one_smul, pow_two, ← a3, sub_self]
  exact (smul_eq_zero.mp a5).resolve_left (sub_ne_zero.mpr hε)

/-- **Zero modes of the lattice Dirac operator.** Let `n` be even and `|c| = 1`. The kernel of the
Dirac operator has dimension `4` if `ε = 1` and `c² = 1`, and it is zero otherwise. For `ε = ±1`
this covers the four structures `c = ±1` of type pin⁺ and the four structures `c = ±i` of type pin⁻,
and exactly the two pin⁺ structures with `ε = 1` have zero modes. For `ε² ≠ 1` the only spinor is
zero. -/
theorem dirac_zero_modes [NeZero n] [NeZero m] (hγ : IsCliffordPair γ₁ γ₂) (hn : Even n) {ε c : ℂ}
    (hc : ‖c‖ = 1) :
    Module.finrank ℂ (LinearMap.ker (dirac hγ n m ε c)) = if ε = 1 ∧ c ^ 2 = 1 then 4 else 0 := by
  by_cases hε : ε ^ 2 = 1
  swap
  · rw [ite_eq_right (fun h => hε (by rw [h.1, one_pow])), show LinearMap.ker (dirac hγ n m ε c) = ⊥
      from eq_bot_iff.mpr fun x _ => by rw [spinor_eq_zero hε x]; simp, finrank_bot]
  replace hε := sq_eq_one_iff.mp hε
  have hnm : Even (n * m) := hn.mul_right m
  have hσ : ((-1 : ℂ) ^ (n / 2)) * (-1) ^ (n / 2) = 1 := by rw [← mul_pow]; simp
  have hI : Complex.I ^ m ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hh1 : ε * (-1) ^ (n / 2) = 1 ∨ ε * (-1) ^ (n / 2) = -1 := by
    rcases hε with rfl | rfl <;> rcases pow_sign (n / 2) with e | e <;> rw [e] <;> norm_num
  have hκ1 : ‖c * (Complex.I ^ m)⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_I, one_pow, hc]; norm_num
  have hκ2 : ‖(-1) ^ (m + 1) * (c * (Complex.I ^ m)⁻¹)‖ = 1 := by
    rw [norm_mul, hκ1, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hh2 : (ε * (-1) ^ (n / 2)) ^ 2 = (-1) ^ (n * m) := by
    rw [hnm.neg_one_pow]; exact sq_eq_one_iff.mpr hh1
  have hhn : ‖ε * (-1) ^ (n / 2)‖ = 1 := by rcases hh1 with e | e <;> rw [e] <;> simp
  obtain ⟨s, h1, h2, -⟩ :=
    exists_klein_weight (n := n) (m := m) (S := phases) inferInstance hhn hh2 hκ1
  obtain ⟨s', h1', h2', -⟩ :=
    exists_klein_weight (n := n) (m := m) (S := phases) inferInstance hhn hh2 hκ2
  obtain ⟨Φ, -, hΦ⟩ := spinor_flux hγ hn s s' h1 h1' (c := c)
    (by rw [mul_assoc, inv_mul_cancel₀ hI, mul_one]) h2 h2'
  have hfr : Module.finrank ℂ (LinearMap.ker (dirac hγ n m ε c)) =
      Module.finrank ℂ (LinearMap.ker s.D) + Module.finrank ℂ (LinearMap.ker s'.D) := by
    rw [← finrank_ker_prodMap]
    exact finrank_ker_congr (s.D.prodMap s'.D) _ Φ hΦ
  have hI2 : (Complex.I ^ m) ^ 2 = (-1) ^ m := by rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]
  have hs2 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  have e1 : colHol m s.ver ^ 2 = (-1) ^ m ↔ c ^ 2 = 1 := by
    rw [h2, mul_pow, inv_pow, hI2]
    have h3 : ((-1 : ℂ) ^ m)⁻¹ = (-1) ^ m := by
      rcases pow_sign m with e | e <;> rw [e] <;> norm_num
    rw [h3]
    constructor
    · intro h; linear_combination (-1 : ℂ) ^ m * h + (1 - c ^ 2) * hs2
    · intro h; rw [h, one_mul]
  have e2 : colHol m s'.ver ^ 2 = colHol m s.ver ^ 2 := by
    rw [h2', h2, mul_pow, ← pow_mul, mul_comm (m + 1), pow_mul]; simp
  have e3 : ε * (-1) ^ (n / 2) = (-1) ^ (n / 2) ↔ ε = 1 := by
    constructor
    · intro h; linear_combination (-1 : ℂ) ^ (n / 2) * h + (1 - ε) * hσ
    · intro h; rw [h, one_mul]
  have hn1 : Module.finrank ℂ (LinearMap.ker s.D) = if ε = 1 ∧ c ^ 2 = 1 then 2 else 0 := by
    rw [(klein_nullity s hnm).1, h1]
    exact if_congr (by rw [e3, e1]; tauto) rfl rfl
  have hn2 : Module.finrank ℂ (LinearMap.ker s'.D) = if ε = 1 ∧ c ^ 2 = 1 then 2 else 0 := by
    rw [(klein_nullity s' hnm).1, h1']
    exact if_congr (by rw [e3, e2, e1]; tauto) rfl rfl
  rw [hfr, hn1, hn2]
  split_ifs <;> rfl

end PinDecomposition

end D5.S3.LatticeGauge.KleinGrid.SpinDirac
