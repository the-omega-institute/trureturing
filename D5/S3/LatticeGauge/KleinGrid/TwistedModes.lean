/- GID: D5/S3/LatticeGauge/KleinGrid/TwistedModes
   generality: G
   mirror-B: D5/B/S3/LatticeGauge/KleinGrid/TwistedModes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trigonometric eigenmodes form a basis of the twisted functions on the Klein grid. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.HoppingOperator
import D5.S3.LatticeGauge.KleinGrid.GaugeForm

/-!
# Trigonometric modes on the Klein-bottle grid

For `h = ±1` and `κ = e^{iα}` the functions on `ℤ²` with `f(u+n,v) = h f(u,v)` and
`f(-u,v+m) = κ f(u,v)` have a basis of products of a half-line mode in `u` and an exponential in
`v`. Put `φ_k = (α + πk)/m`. For even `k` the mode is `cos(θu) e^{iφ_k v}` with `θ ∈ [0,π]`, for odd
`k` it is `sin(θu) e^{iφ_k v}` with `θ ∈ (0,π)`, and in both cases `e^{inθ} = h`. The factor
`(-1)^k` from `e^{iφ_k m} = (-1)^k κ` is compensated by the parity of the half-line mode.

The number of modes is `n m`, which is also an upper bound for the dimension because a twisted
function is determined by its values on `[0,n) × [0,m)`.

For even `n` the reference operator couples `θ` with `π - θ`, for odd `n` it couples `k` with
`k + m`. In both cases its square is diagonal in the basis, with entries `4 cos² θ + 4 cos² φ_k`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset ComplexConjugate
open scoped Real

namespace D5.S3.LatticeGauge.KleinGrid.TwistedModes

open HoppingOperator GaugeForm
open private sgn_mul_self sgn_conj from D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open private int_periodic_induction from D5.S3.LatticeGauge.KleinGrid.GaugeForm

/-! ### Linear algebra: operators that are diagonal in a basis -/

section Diagonal

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

private lemma charpoly_roots_of_basis [Fintype ι] [Module.Finite ℂ V] (b : Module.Basis ι ℂ V)
    (T : Module.End ℂ V) (μ : ι → ℂ) (h : ∀ i, T (b i) = μ i • b i) :
    T.charpoly.roots = univ.val.map μ := by
  classical
  have hM : LinearMap.toMatrix b b T = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, h, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [← LinearMap.charpoly_toMatrix T b, hM, Matrix.charpoly_diagonal]
  have := Polynomial.roots_multiset_prod_X_sub_C (univ.val.map μ)
  rw [Multiset.map_map] at this
  exact this

variable [Finite ι]

private lemma mem_eigenspace_iff_of_basis (b : Module.Basis ι ℂ V)
    (T : Module.End ℂ V) (μ : ι → ℂ) (h : ∀ i, T (b i) = μ i • b i) (ν : ℂ) (x : V) :
    x ∈ T.eigenspace ν ↔ ∀ i, μ i ≠ ν → b.repr x i = 0 := by
  cases nonempty_fintype ι
  have hT : ∀ i, b.repr (T x) i = μ i * b.repr x i := by
    intro i
    have hx : T x = ∑ j, (μ j * b.repr x j) • b j := by
      conv_lhs => rw [← b.sum_repr x, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h, smul_smul, mul_comm]
    rw [hx, b.repr_sum_self]
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro hx i hi
    have := hT i
    rw [hx] at this
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    have h2 : (μ i - ν) * b.repr x i = 0 := by linear_combination -this
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hi)
  · intro hx
    apply b.repr.injective
    ext i
    rw [hT]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hi : μ i = ν
    · rw [hi]
    · rw [hx i hi]; simp

private lemma eigenspace_eq_span_of_basis (b : Module.Basis ι ℂ V)
    (T : Module.End ℂ V) (μ : ι → ℂ) (h : ∀ i, T (b i) = μ i • b i) (ν : ℂ) :
    T.eigenspace ν = Submodule.span ℂ (Set.range fun i : {i // μ i = ν} => b i) := by
  cases nonempty_fintype ι
  apply le_antisymm
  · intro x hx
    rw [mem_eigenspace_iff_of_basis b T μ h] at hx
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : μ i = ν
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [hx i hi, zero_smul]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    simp only [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    rw [h, hi]

private lemma finrank_eigenspace_of_basis (b : Module.Basis ι ℂ V)
    (T : Module.End ℂ V) (μ : ι → ℂ) (h : ∀ i, T (b i) = μ i • b i) (ν : ℂ) :
    Module.finrank ℂ (T.eigenspace ν) = Nat.card {i // μ i = ν} := by
  classical
  cases nonempty_fintype ι
  rw [eigenspace_eq_span_of_basis b T μ h ν, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)

private lemma hasEigenvalue_iff_of_basis (b : Module.Basis ι ℂ V)
    (T : Module.End ℂ V) (μ : ι → ℂ) (h : ∀ i, T (b i) = μ i • b i) (ν : ℂ) :
    T.HasEigenvalue ν ↔ ∃ i, μ i = ν := by
  constructor
  · intro hν
    by_contra hne
    push Not at hne
    apply hν
    rw [eq_bot_iff]
    intro x hx
    rw [mem_eigenspace_iff_of_basis b T μ h] at hx
    rw [Submodule.mem_bot]
    apply b.repr.injective
    ext i
    simp [hx i (hne i)]
  · rintro ⟨i, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (h i), b.ne_zero i⟩

/-- A family `w i = a i • e i + b i • e (σ i)` with nonzero 2x2 determinants is again a basis. -/
private lemma exists_basis_pair (e : Module.Basis ι ℂ V) (w : ι → V) (σ : ι → ι)
    (x y : ι → ℂ) (hw : ∀ i, w i = x i • e i + y i • e (σ i)) (hσ : ∀ i, σ (σ i) = i)
    (hdet : ∀ i, σ i ≠ i → x i * x (σ i) - y i * y (σ i) ≠ 0)
    (hfix : ∀ i, σ i = i → x i + y i ≠ 0) :
    ∃ b : Module.Basis ι ℂ V, ∀ i, b i = w i := by
  classical
  cases nonempty_fintype ι
  have := e.finiteDimensional_of_finite
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : w i ∈ Submodule.span ℂ (Set.range w) := Submodule.subset_span ⟨i, rfl⟩
    have h2 : w (σ i) ∈ Submodule.span ℂ (Set.range w) := Submodule.subset_span ⟨σ i, rfl⟩
    by_cases hi : σ i = i
    · have hne := hfix i hi
      have : e i = (x i + y i)⁻¹ • w i := by
        rw [hw, hi, ← add_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ h1
    · have hne := hdet i hi
      have : e i = (x i * x (σ i) - y i * y (σ i))⁻¹ • (x (σ i) • w i - y i • w (σ i)) := by
        rw [hw, hw (σ i), hσ, eq_inv_smul_iff₀ hne]
        module
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
  have hcard : Fintype.card ι = Module.finrank ℂ V := (Module.finrank_eq_card_basis e).symm
  exact ⟨Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hsp hcard) hsp,
    fun i => by simp⟩

end Diagonal

/-! ### Eigenfunctions -/

/-- `Θ(k)`: the finite set of all `θ` with `e^{inθ} = h`, in `[0,π]` for even `k` and in `(0,π)` for
odd `k`. It is written as a filter of the arguments of the `n`-th roots of `h`. -/
noncomputable def theta (n : ℕ) (h : ℂ) (k : ℕ) : Finset ℝ := by
  classical
  exact ((Polynomial.nthRoots n h).toFinset.image Complex.arg).filter fun θ =>
    (if Even k then θ ∈ Set.Icc 0 π else θ ∈ Set.Ioo 0 π) ∧ Complex.exp (n * θ * Complex.I) = h

/-- `φ_k = (α + π k) / m`. -/
noncomputable def phi (m : ℕ) (α : ℝ) (k : ℕ) : ℝ := (α + π * k) / m

private lemma mem_theta {n : ℕ} [NeZero n] {h : ℂ} {k : ℕ} {θ : ℝ} :
    θ ∈ theta n h k ↔ (if Even k then θ ∈ Set.Icc 0 π else θ ∈ Set.Ioo 0 π) ∧
      Complex.exp (n * θ * Complex.I) = h := by
  classical
  unfold theta
  rw [mem_filter]
  refine ⟨fun h => h.2, fun hθ => ⟨?_, hθ⟩⟩
  rw [mem_image]
  have hI : θ ∈ Set.Icc 0 π := by
    have := hθ.1
    split_ifs at this
    · exact this
    · exact Set.Ioo_subset_Icc_self this
  refine ⟨Complex.exp (θ * Complex.I), ?_, ?_⟩
  · rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (NeZero.pos n), ← Complex.exp_nat_mul,
      ← mul_assoc]
    exact hθ.2
  · rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [hI.1, hI.2, Real.pi_pos]

private lemma theta_exp {n : ℕ} [NeZero n] {h : ℂ} (hh : h = 1 ∨ h = -1) {k : ℕ} {θ : ℝ}
    (hθ : θ ∈ theta n h k) : ((Real.cos (n * θ) : ℝ) : ℂ) = h ∧ Real.sin (n * θ) = 0 := by
  have h2 := (mem_theta.mp hθ).2
  have h3 : Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) = h := by push_cast; exact h2
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h3
  have him : Real.sin (n * θ) = 0 := by
    have := congrArg Complex.im h3
    rcases hh with rfl | rfl <;> simpa [-Complex.ofReal_cos, -Complex.ofReal_sin] using this
  refine ⟨?_, him⟩
  rw [him] at h3
  simpa using h3

private lemma mem_theta_nat {n : ℕ} [NeZero n] {h : ℂ} (hh : h = 1 ∨ h = -1) {k : ℕ} {θ : ℝ} :
    θ ∈ theta n h k ↔ ∃ j : ℕ, j ≤ n ∧ (¬ Even k → 0 < j ∧ j < n) ∧ (-1 : ℂ) ^ j = h ∧
      θ = π * j / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  constructor
  · intro hθ
    obtain ⟨hc, hs⟩ := theta_exp hh hθ
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hs
    have hθ' : θ = π * j / n := by field_simp; linarith
    have hI := (mem_theta.mp hθ).1
    have hI' : θ ∈ Set.Icc 0 π := by
      split_ifs at hI
      · exact hI
      · exact Set.Ioo_subset_Icc_self hI
    have hj0 : 0 ≤ j := by
      have : (0 : ℝ) ≤ j := by
        by_contra hneg
        push Not at hneg
        have : π * j / n < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hneg) hn
        linarith [hI'.1]
      exact_mod_cast this
    lift j to ℕ using hj0
    have key : ∀ x : ℝ, θ = π * x / n → θ * n = π * x := fun x hx => by rw [hx]; field_simp
    have e1 := key _ hθ'
    push_cast at e1
    refine ⟨j, ?_, ?_, ?_, by rw [hθ']; push_cast; rfl⟩
    · have : (j : ℝ) ≤ n := by
        have : π * j ≤ π * n := by rw [← e1]; nlinarith [hI'.2]
        exact le_of_mul_le_mul_left this Real.pi_pos
      exact_mod_cast this
    · intro hk
      rw [ite_eq_right hk] at hI
      constructor
      · rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; exfalso; simp at hθ'; linarith [hI.1]
        · exact h0
      · have : (j : ℝ) < n := by
          have : π * j < π * n := by rw [← e1]; nlinarith [hI.2]
          exact lt_of_mul_lt_mul_left this Real.pi_pos.le
        exact_mod_cast this
    · rw [← hc, ← hj]
      push_cast
      have := Real.cos_nat_mul_pi j
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, this]
      push_cast; rfl
  · rintro ⟨j, hjn, hjk, hjh, rfl⟩
    have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    rw [mem_theta]
    constructor
    · split_ifs with hk
      · exact ⟨by positivity,
          by rw [div_le_iff₀ hn]; exact mul_le_mul_of_nonneg_left hjn' Real.pi_pos.le⟩
      · obtain ⟨h1, h2⟩ := hjk hk
        have h1' : (0 : ℝ) < j := by exact_mod_cast h1
        have h2' : (j : ℝ) < n := by exact_mod_cast h2
        exact ⟨by positivity, by rw [div_lt_iff₀ hn]; exact mul_lt_mul_of_pos_left h2' Real.pi_pos⟩
    · rw [← hjh]
      have : (n : ℂ) * ((π * j / n : ℝ) : ℂ) * Complex.I = j * (π * Complex.I) := by
        have : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
        push_cast; field_simp
      rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma theta_congr (n : ℕ) (h : ℂ) {k l : ℕ} (hkl : Even k ↔ Even l) :
    theta n h k = theta n h l := by
  unfold theta; simp only [hkl]

private lemma card_theta_zero_one (n : ℕ) [NeZero n] {h : ℂ} (hh : h = 1 ∨ h = -1) :
    (theta n h 0).card + (theta n h 1).card = n := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hinj : Function.Injective fun j : ℕ => π * (j : ℝ) / n := by
    intro a b hab
    simp only at hab
    have hp := Real.pi_pos.ne'
    field_simp at hab
    exact_mod_cast hab
  have h0 : theta n h 0 = ((range (n + 1)).filter fun j => (-1 : ℂ) ^ j = h).image
      fun j : ℕ => π * (j : ℝ) / n := by
    ext θ
    rw [mem_theta_nat hh, mem_image]
    constructor
    · rintro ⟨j, h1, -, h3, rfl⟩
      exact ⟨j, by simp [h3]; omega, rfl⟩
    · rintro ⟨j, h1, rfl⟩
      simp only [mem_filter, mem_range] at h1
      exact ⟨j, by omega, by simp, h1.2, rfl⟩
  have h1 : theta n h 1 = ((range (n - 1)).filter fun j => (-1 : ℂ) ^ (j + 1) = h).image
      fun j : ℕ => π * ((j + 1 : ℕ) : ℝ) / n := by
    ext θ
    rw [mem_theta_nat hh, mem_image]
    constructor
    · rintro ⟨j, h1, h2, h3, rfl⟩
      obtain ⟨h4, h5⟩ := h2 (by decide)
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact ⟨i, by simp [h3]; omega, rfl⟩
    · rintro ⟨j, h1, rfl⟩
      simp only [mem_filter, mem_range] at h1
      exact ⟨j + 1, by omega, fun _ => by omega, h1.2, rfl⟩
  have hinj' : Function.Injective fun j : ℕ => π * ((j + 1 : ℕ) : ℝ) / n := fun a b hab =>
    Nat.succ_injective (hinj hab)
  rw [h0, h1, card_image_of_injective _ hinj, card_image_of_injective _ hinj', card_filter,
    card_filter]
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  rw [sum_range_succ' _ (N + 1), sum_range_succ _ N, Nat.add_sub_cancel]
  have key : ∀ j : ℕ, (if (-1 : ℂ) ^ (j + 1) = h then 1 else 0)
      + (if (-1 : ℂ) ^ j = h then 1 else 0) = 1 := by
    intro j
    rcases neg_one_pow_eq_or ℂ j with e | e <;> rcases hh with rfl | rfl <;>
      rw [pow_succ, e] <;> norm_num
  have hs : ∀ M : ℕ, (∑ j ∈ range M, if (-1 : ℂ) ^ (j + 1) = h then 1 else 0)
      + (∑ j ∈ range M, if (-1 : ℂ) ^ (j + 1) = h then 1 else 0)
      + (if (-1 : ℂ) ^ (M + 1) = h then 1 else 0) + (if (-1 : ℂ) ^ 0 = h then 1 else 0) =
        M + 1 := by
    intro M
    induction M with
    | zero => simpa using key 0
    | succ M ih =>
      rw [sum_range_succ]
      have := key (M + 1)
      omega
  have := hs N
  omega

private lemma sum_card_theta (n m : ℕ) [NeZero n] {h : ℂ} (hh : h = 1 ∨ h = -1) :
    ∑ k : Fin (2 * m), (theta n h k).card = n * m := by
  rw [Fin.sum_univ_eq_sum_range fun k => (theta n h k).card]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      theta_congr n h (k := 2 * m) (l := 0) (by simp),
      theta_congr n h (k := 2 * m + 1) (l := 1) (by simp [parity_simps]), add_assoc,
      card_theta_zero_one n hh]
    ring

/-! ### Dimension and eigenbasis on the Klein-bottle grid -/

/-- A twisted function is determined by its values on the box `[0,n) × [0,m)`. -/
private lemma eq_zero_of_box {n m : ℕ} [NeZero n] [NeZero m] {h κ : ℂ} (σ : ℤ → ℤ)
    (hσ : ∀ u, σ (σ u) = u) {f : ℤ → ℤ → ℂ} (h1 : ∀ u v, f (u + n) v = h * f u v)
    (h2 : ∀ u v, f (σ u) (v + m) = κ * f u v)
    (h0 : ∀ u v : ℕ, u < n → v < m → f u v = 0) (u v : ℤ) : f u v = 0 := by
  by_cases hh : h = 0
  · have := h1 (u - n) v
    rwa [sub_add_cancel, hh, zero_mul] at this
  by_cases hκ : κ = 0
  · have := h2 (σ u) (v - m)
    rwa [sub_add_cancel, hσ, hκ, zero_mul] at this
  revert u
  refine int_periodic_induction (P := fun v => ∀ u, f u v = 0) (NeZero.pos m) ?_ ?_ v
  · intro v hv0 hv u
    refine int_periodic_induction (P := fun u => f u v = 0) (NeZero.pos n) ?_ ?_ u
    · intro u hu0 hu
      lift u to ℕ using hu0
      lift v to ℕ using hv0
      exact h0 u v (by exact_mod_cast hu) (by exact_mod_cast hv)
    · intro u
      simp only [h1, mul_eq_zero, hh, false_or]
  · intro v
    constructor
    · intro H u
      rw [← hσ u, h2, H, mul_zero]
    · intro H u
      have := H (σ u)
      rw [h2] at this
      exact (mul_eq_zero.mp this).resolve_left hκ

/-- Restriction to the box. -/
private def boxRes (n m : ℕ) : (ℤ → ℤ → ℂ) →ₗ[ℂ] (Fin n × Fin m → ℂ) where
  toFun f p := f (p.1 : ℕ) (p.2 : ℕ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma boxRes_klein_injective (n m : ℕ) [NeZero n] [NeZero m] (h κ : ℂ) :
    Function.Injective ((boxRes n m).comp (kleinSpace n m h κ).subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨f, h1, h2⟩ hf
  ext u v
  exact eq_zero_of_box (fun u => -u) neg_neg h1 h2
    (fun u v hu hv => congrFun hf (⟨u, hu⟩, ⟨v, hv⟩)) u v

private lemma boxRes_torus_injective (n m : ℕ) [NeZero n] [NeZero m] (h h' : ℂ) :
    Function.Injective ((boxRes n m).comp (torusSpace n m h h').subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨f, h1, h2⟩ hf
  ext u v
  exact eq_zero_of_box id (fun _ => rfl) h1 h2
    (fun u v hu hv => congrFun hf (⟨u, hu⟩, ⟨v, hv⟩)) u v

instance (n m : ℕ) [NeZero n] [NeZero m] (h κ : ℂ) : Module.Finite ℂ (kleinSpace n m h κ) :=
  Module.Finite.of_injective _ (boxRes_klein_injective n m h κ)

instance (n m : ℕ) [NeZero n] [NeZero m] (h h' : ℂ) : Module.Finite ℂ (torusSpace n m h h') :=
  Module.Finite.of_injective _ (boxRes_torus_injective n m h h')

private lemma finrank_klein_le (n m : ℕ) [NeZero n] [NeZero m] (h κ : ℂ) :
    Module.finrank ℂ (kleinSpace n m h κ) ≤ n * m := by
  have := LinearMap.finrank_le_finrank_of_injective (boxRes_klein_injective n m h κ)
  simpa using this

private lemma finrank_torus_le (n m : ℕ) [NeZero n] [NeZero m] (h h' : ℂ) :
    Module.finrank ℂ (torusSpace n m h h') ≤ n * m := by
  have := LinearMap.finrank_le_finrank_of_injective (boxRes_torus_injective n m h h')
  simpa using this

/-- Separated functions `B k j u * A k v` are independent if the `A k` are, and the `B k ·` are. -/
private lemma linearIndependent_sep {K : Type*} {J : K → Type*} [Finite K] [∀ k, Finite (J k)]
    (A : K → ℤ → ℂ) (B : ∀ k, J k → ℤ → ℂ) (hA : LinearIndependent ℂ A)
    (hB : ∀ k, LinearIndependent ℂ (B k)) :
    LinearIndependent ℂ fun (p : Σ k, J k) (u v : ℤ) => B p.1 p.2 u * A p.1 v := by
  cases nonempty_fintype K
  have (k : K) := Fintype.ofFinite (J k)
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨k, j⟩
  have h1 : ∀ u k, ∑ j, c ⟨k, j⟩ * B k j u = 0 := by
    intro u
    refine Fintype.linearIndependent_iff.mp hA _ ?_
    ext v
    have := congrFun (congrFun hc u) v
    rw [Fintype.sum_sigma] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sum_mul] at this ⊢
    rw [← this]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  refine Fintype.linearIndependent_iff.mp (hB k) (fun j => c ⟨k, j⟩) ?_ j
  ext u
  simpa using h1 u k

/-- `F ↦ F(u+1) + F(u-1)` -/
private def lap : Module.End ℂ (ℤ → ℂ) where
  toFun F u := F (u + 1) + F (u - 1)
  map_add' f g := by ext u; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `F ↦ F(v+1)` -/
private def shft : Module.End ℂ (ℤ → ℂ) where
  toFun F u := F (u + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `cos θu` for even `k`, `sin θu` for odd `k`. -/
noncomputable def halfMode (k : ℕ) (θ : ℝ) (u : ℤ) : ℂ :=
  if Even k then (Real.cos (θ * u) : ℂ) else (Real.sin (θ * u) : ℂ)

private lemma halfMode_lap (k : ℕ) (θ : ℝ) (u : ℤ) :
    halfMode k θ (u + 1) + halfMode k θ (u - 1) = (2 * Real.cos θ : ℝ) * halfMode k θ u := by
  unfold halfMode
  split_ifs
  · rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
    push_cast [mul_add, mul_sub]
    simp only [mul_one, Complex.cos_add, Complex.cos_sub]
    ring
  · rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
    push_cast [mul_add, mul_sub]
    simp only [mul_one, Complex.sin_add, Complex.sin_sub]
    ring

private lemma halfMode_independent (n : ℕ) [NeZero n] (h : ℂ) (k : ℕ) :
    LinearIndependent ℂ fun θ : theta n h k => halfMode k θ := by
  refine Module.End.eigenvectors_linearIndependent' lap
    (fun θ : theta n h k => ((2 * Real.cos θ : ℝ) : ℂ)) ?_ _ ?_
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : (2 * Real.cos a : ℝ) = 2 * Real.cos b := Complex.ofReal_injective hab
    have mem : ∀ x, x ∈ theta n h k → x ∈ Set.Icc 0 π := by
      intro x hx
      have := (mem_theta.mp hx).1
      split_ifs at this
      · exact this
      · exact Set.Ioo_subset_Icc_self this
    ext
    exact Real.injOn_cos (mem a ha) (mem b hb) (by linarith)
  · rintro ⟨θ, hθ⟩
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · ext u; exact halfMode_lap k θ u
    · intro h0
      by_cases hk : Even k
      · have := congrFun h0 0
        simp [halfMode, hk] at this
      · have := congrFun h0 1
        have hI := (mem_theta.mp hθ).1
        rw [ite_eq_right hk] at hI
        have hs := Real.sin_pos_of_pos_of_lt_pi hI.1 hI.2
        simp only [halfMode, hk, ite_false, Int.cast_one, mul_one, Pi.zero_apply,
          Complex.ofReal_eq_zero] at this
        exact hs.ne' this

private lemma phi_mul (m : ℕ) [NeZero m] (α : ℝ) (k : ℕ) : phi m α k * m = α + π * k := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  unfold phi; field_simp

/-- `e^{iφ_k m} = (-1)^k e^{iα}`. -/
private lemma exp_phi_mul (m : ℕ) [NeZero m] (α : ℝ) (k : ℕ) :
    Complex.exp (phi m α k * m * Complex.I) = (-1) ^ k * Complex.exp (α * Complex.I) := by
  rw [← Complex.ofReal_natCast m, ← Complex.ofReal_mul, phi_mul]
  push_cast
  rw [add_mul, Complex.exp_add, mul_comm]
  congr 1
  rw [show (π : ℂ) * k * Complex.I = k * (π * Complex.I) by ring, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

private lemma expMode_independent (m : ℕ) [NeZero m] (α : ℝ) :
    LinearIndependent ℂ fun (k : Fin (2 * m)) (v : ℤ) =>
      Complex.exp (phi m α k * v * Complex.I) := by
  refine Module.End.eigenvectors_linearIndependent' shft
    (fun k : Fin (2 * m) => Complex.exp (phi m α k * Complex.I)) ?_ _ ?_
  · intro a b hab
    simp only at hab
    rw [Complex.exp_eq_exp_iff_exists_int] at hab
    obtain ⟨z, hz⟩ := hab
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have h1 : phi m α a = phi m α b + z * (2 * π) := by
      have : (phi m α a : ℂ) = phi m α b + z * (2 * π) := by
        have hI := Complex.I_ne_zero
        apply mul_right_cancel₀ hI
        rw [hz]; ring
      exact_mod_cast this
    have h2 : (a : ℝ) = b + z * (2 * m) := by
      have e1 := phi_mul m α a
      have e2 := phi_mul m α b
      rw [h1] at e1
      have : π * (a : ℝ) = π * (b + z * (2 * m)) := by linear_combination e2 - e1
      exact mul_left_cancel₀ Real.pi_pos.ne' this
    have h3 : ((a : ℕ) : ℤ) = (b : ℕ) + z * (2 * m) := by exact_mod_cast h2
    have ha := a.2
    have hb := b.2
    ext
    have hz0 : z = 0 := by
      have ha' : ((a : ℕ) : ℤ) < 2 * m := by exact_mod_cast ha
      have hb' : ((b : ℕ) : ℤ) < 2 * m := by exact_mod_cast hb
      have hm' : (0 : ℤ) < 2 * m := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · nlinarith
      · nlinarith
    rw [hz0] at h3
    omega
  · intro k
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · ext v
      simp only [shft, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    · intro h0
      have := congrFun h0 0
      simp at this

/-- `cos(θu) e^{iφ_k v}` for even `k`, `sin(θu) e^{iφ_k v}` for odd `k`. -/
noncomputable def kleinMode (m : ℕ) (α : ℝ) (k : ℕ) (θ : ℝ) (u v : ℤ) : ℂ :=
  halfMode k θ u * Complex.exp (phi m α k * v * Complex.I)

private lemma halfMode_add {n : ℕ} [NeZero n] {h : ℂ} (hh : h = 1 ∨ h = -1) {k : ℕ} {θ : ℝ}
    (hθ : θ ∈ theta n h k) (u : ℤ) : halfMode k θ (u + n) = h * halfMode k θ u := by
  obtain ⟨hc, hs⟩ := theta_exp hh hθ
  rw [← hc]
  unfold halfMode
  have e : θ * ((u + n : ℤ) : ℝ) = θ * u + n * θ := by push_cast; ring
  split_ifs <;> rw [e, ← Complex.ofReal_mul]
  · rw [Real.cos_add, hs]; congr 1; ring
  · rw [Real.sin_add, hs]; congr 1; ring

private lemma halfMode_neg (k : ℕ) (θ : ℝ) (u : ℤ) :
    halfMode k θ (-u) = (-1) ^ k * halfMode k θ u := by
  unfold halfMode
  split_ifs with hk
  · rw [hk.neg_one_pow]; push_cast; rw [mul_neg, Complex.cos_neg, one_mul]
  · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow]; push_cast; rw [mul_neg, Complex.sin_neg]; ring

private lemma kleinMode_mem {n m : ℕ} [NeZero n] [NeZero m] {h : ℂ} (hh : h = 1 ∨ h = -1) (α : ℝ)
    {k : ℕ} {θ : ℝ} (hθ : θ ∈ theta n h k) :
    kleinMode m α k θ ∈ kleinSpace n m h (Complex.exp (α * Complex.I)) := by
  constructor
  · intro u v
    unfold kleinMode; rw [halfMode_add hh hθ]; ring
  · intro u v
    unfold kleinMode
    have e : Complex.exp (phi m α k * ((v + m : ℤ) : ℂ) * Complex.I) =
        Complex.exp (phi m α k * v * Complex.I) * ((-1) ^ k * Complex.exp (α * Complex.I)) := by
      rw [← exp_phi_mul m α k, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [halfMode_neg, e]
    have : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
      rw [← mul_pow]; simp
    linear_combination (halfMode k θ u * Complex.exp (phi m α k * v * Complex.I) *
      Complex.exp (α * Complex.I)) * this

private lemma exists_basis_klein (n m : ℕ) [NeZero n] [NeZero m] {h : ℂ} (hh : h = 1 ∨ h = -1)
    (α : ℝ) : ∃ b : Module.Basis (Σ k : Fin (2 * m), theta n h k) ℂ
      (kleinSpace n m h (Complex.exp (α * Complex.I))),
      ∀ p, (b p : ℤ → ℤ → ℂ) = kleinMode m α p.1 p.2 := by
  classical
  let e : (Σ k : Fin (2 * m), theta n h k) → kleinSpace n m h (Complex.exp (α * Complex.I)) :=
    fun p => ⟨kleinMode m α p.1 p.2, kleinMode_mem hh α p.2.2⟩
  have hli : LinearIndependent ℂ e := by
    apply LinearIndependent.of_comp (kleinSpace n m h (Complex.exp (α * Complex.I))).subtype
    exact linearIndependent_sep
      (fun (k : Fin (2 * m)) (v : ℤ) => Complex.exp (phi m α k * v * Complex.I))
      (fun k (θ : theta n h k) => halfMode k θ) (expMode_independent m α)
      (fun k => halfMode_independent n h k)
  have hc : Fintype.card (Σ k : Fin (2 * m), theta n h k) = n * m := by
    rw [Fintype.card_sigma, ← sum_card_theta n m hh]
    exact sum_congr rfl fun k _ => Fintype.card_coe _
  have hcard : Fintype.card (Σ k : Fin (2 * m), theta n h k) =
      Module.finrank ℂ (kleinSpace n m h (Complex.exp (α * Complex.I))) :=
    le_antisymm hli.fintype_card_le_finrank (hc ▸ finrank_klein_le n m _ _)
  have : Nonempty (Σ k : Fin (2 * m), theta n h k) := by
    rw [← Fintype.card_pos_iff, hc]
    exact Nat.mul_pos (NeZero.pos n) (NeZero.pos m)
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, fun p => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]⟩

/-! ### Action of the reference operator on the modes -/

variable {n m : ℕ}

private lemma refHop_even (hn : Even n) (f : ℤ → ℤ → ℂ) (u v : ℤ) :
    hop (refHor n) (refVer n) f u v =
      f (u + 1) v + f (u - 1) v + (-1) ^ u * (f u (v + 1) + f u (v - 1)) := by
  simp only [hop, refHor, refVer, hn, ite_true, LinearMap.coe_mk, AddHom.coe_mk, map_one, sgn_conj]
  ring

private lemma refHop_odd (hn : ¬ Even n) (f : ℤ → ℤ → ℂ) (u v : ℤ) :
    hop (refHor n) (refVer n) f u v =
      (-1) ^ v * (f (u + 1) v + f (u - 1) v) + (f u (v + 1) + f u (v - 1)) := by
  simp only [hop, refHor, refVer, hn, ite_false, LinearMap.coe_mk, AddHom.coe_mk, map_one, sgn_conj]
  ring

private lemma expMode_lap (x : ℝ) (v : ℤ) :
    Complex.exp (x * ((v + 1 : ℤ) : ℂ) * Complex.I) + Complex.exp (x * ((v -
      1 : ℤ) : ℂ) * Complex.I)
      = (2 * Real.cos x : ℝ) * Complex.exp (x * v * Complex.I) := by
  have e1 : (x : ℂ) * ((v + 1 : ℤ) : ℂ) * Complex.I = x * v * Complex.I + x * Complex.I := by
    push_cast; ring
  have e2 : (x : ℂ) * ((v - 1 : ℤ) : ℂ) * Complex.I = x * v * Complex.I + -(x * Complex.I) := by
    push_cast; ring
  rw [e1, e2, Complex.exp_add, Complex.exp_add]
  have := Complex.two_cos x
  push_cast
  rw [this]
  rw [neg_mul]; ring

private lemma sgn_ofReal (u : ℤ) : ((-1 : ℂ) ^ u) = (((-1 : ℝ) ^ u : ℝ) : ℂ) := by push_cast; rfl

private lemma halfMode_reflect (k : ℕ) (θ : ℝ) (u : ℤ) :
    (-1) ^ u * halfMode k θ u = (-1) ^ k * halfMode k (π - θ) u := by
  have e : (π - θ) * (u : ℝ) = u * π - θ * u := by ring
  have hc := Real.cos_int_mul_pi u
  have hs := Real.sin_int_mul_pi u
  unfold halfMode
  split_ifs with hk
  · rw [hk.neg_one_pow, one_mul, e, Real.cos_sub, hc, hs, sgn_ofReal, ← Complex.ofReal_mul]
    congr 1; ring
  · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow, e, Real.sin_sub, hc, hs, sgn_ofReal,
      ← Complex.ofReal_mul]
    push_cast; ring

private lemma refHop_kleinMode_even (hn : Even n) (α : ℝ) (k : ℕ) (θ : ℝ) :
    hop (refHor n) (refVer n) (kleinMode m α k θ) =
      ((2 * Real.cos θ : ℝ) : ℂ) • kleinMode m α k θ +
      (((-1) ^ k * (2 * Real.cos (phi m α k)) : ℝ) : ℂ) • kleinMode m α k (π - θ) := by
  ext u v
  rw [refHop_even hn]
  have h1 := halfMode_lap k θ u
  have h2 := expMode_lap (phi m α k) v
  have h3 := halfMode_reflect k θ u
  simp only [kleinMode, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← mul_add, h2, ← add_mul, h1]
  push_cast at h3 ⊢
  linear_combination (2 * Complex.cos (phi m α k) *
    Complex.exp (phi m α k * v * Complex.I)) * h3

private lemma phi_add (m : ℕ) [NeZero m] (α : ℝ) (k : ℕ) : phi m α (k + m) = phi m α k + π := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  unfold phi; push_cast; field_simp; ring

private lemma kleinMode_shift [NeZero m] (hm : Even m) (α : ℝ) (k : ℕ) (θ : ℝ) (u v : ℤ) :
    kleinMode m α (k + m) θ u v = (-1) ^ v * kleinMode m α k θ u v := by
  unfold kleinMode halfMode
  have h1 : Even (k + m) ↔ Even k := by simp [parity_simps, hm]
  have h2 : Complex.exp (phi m α (k + m) * v * Complex.I) =
      (-1) ^ v * Complex.exp (phi m α k * v * Complex.I) := by
    rw [phi_add, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp only [h1, h2]; ring

private lemma refHop_kleinMode_odd [NeZero m] (hn : ¬ Even n) (hm : Even m) (α : ℝ) (k : ℕ)
    (θ : ℝ) : hop (refHor n) (refVer n) (kleinMode m α k θ) =
      ((2 * Real.cos (phi m α k) : ℝ) : ℂ) • kleinMode m α k θ +
      ((2 * Real.cos θ : ℝ) : ℂ) • kleinMode m α (k + m) θ := by
  ext u v
  rw [refHop_odd hn]
  have h1 := halfMode_lap k θ u
  have h2 := expMode_lap (phi m α k) v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kleinMode_shift hm]
  simp only [kleinMode]
  rw [← mul_add, h2, ← add_mul, h1]
  ring

private lemma refHop_sq_kleinMode [NeZero m] (hnm : Even (n * m)) (α : ℝ) (k : ℕ) (θ : ℝ) :
    hop (refHor n) (refVer n) (hop (refHor n) (refVer n) (kleinMode m α k θ)) =
      ((4 * Real.cos θ ^ 2 + 4 * Real.cos (phi m α k) ^ 2 : ℝ) : ℂ) • kleinMode m α k θ := by
  by_cases hn : Even n
  · rw [refHop_kleinMode_even hn, map_add, map_smul, map_smul, refHop_kleinMode_even hn,
      refHop_kleinMode_even hn, Real.cos_pi_sub, sub_sub_cancel]
    have : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    push_cast
    match_scalars
    · linear_combination 4 * Complex.cos (phi m α k) ^ 2 * this
    · ring
  · have hm := (Nat.even_mul.mp hnm).resolve_left hn
    have e : kleinMode m α (k + m + m) θ = kleinMode m α k θ := by
      ext u v
      rw [kleinMode_shift hm, kleinMode_shift hm, ← mul_assoc, sgn_mul_self, one_mul]
    rw [refHop_kleinMode_odd hn hm, map_add, map_smul, map_smul, refHop_kleinMode_odd hn hm,
      refHop_kleinMode_odd hn hm, phi_add, Real.cos_add_pi, e]
    push_cast
    match_scalars <;> ring

/-- **Eigenmodes.** Let `h = ±1` and `κ = e^{iα}`. The functions `cos(θu) e^{iφ_k v}` for even `k`
and `sin(θu) e^{iφ_k v}` for odd `k`, with `0 ≤ k < 2m` and `θ ∈ Θ(k)`, form a basis of the
functions on `ℤ²` twisted by `(h, κ)`. There are `n m` of them, the number of vertices of `K_{n,m}`.
For even `n m` the square of the reference operator is diagonal in this basis, with entries
`4 cos² θ + 4 cos² φ_k`. -/
theorem klein_mode_basis (n m : ℕ) [NeZero n] [NeZero m] {h κ : ℂ} (hh : h = 1 ∨ h = -1) {α : ℝ}
    (hκ : κ = Complex.exp (α * Complex.I)) :
    (∃ b : Module.Basis (Σ k : Fin (2 * m), theta n h k) ℂ (kleinSpace n m h κ),
      (∀ p, (b p : ℤ → ℤ → ℂ) = kleinMode m α p.1 p.2) ∧
      ∀ (hnm : Even (n * m)) (p), ((refWeight n m hnm).op h κ ^ 2) (b p) =
        ((4 * Real.cos p.2 ^ 2 + 4 * Real.cos (phi m α p.1) ^ 2 : ℝ) : ℂ) • b p) ∧
    Module.finrank ℂ (kleinSpace n m h κ) = n * m := by
  subst hκ
  obtain ⟨b, hb⟩ := exists_basis_klein n m hh α
  refine ⟨⟨b, hb, fun hnm p => Subtype.ext ?_⟩, ?_⟩
  · have e : ((((refWeight n m hnm).op h (Complex.exp (α * Complex.I)) ^ 2) (b p) :
        kleinSpace n m h (Complex.exp (α * Complex.I))) : ℤ → ℤ → ℂ) =
        hop (refHor n) (refVer n) (hop (refHor n) (refVer n) (b p : ℤ → ℤ → ℂ)) := by
      rw [pow_two]; rfl
    rw [e, hb p, refHop_sq_kleinMode hnm]
    change _ = _ • (b p : ℤ → ℤ → ℂ)
    rw [hb p]
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma, ← sum_card_theta n m hh]
  exact sum_congr rfl fun k _ => Fintype.card_coe _

end D5.S3.LatticeGauge.KleinGrid.TwistedModes
