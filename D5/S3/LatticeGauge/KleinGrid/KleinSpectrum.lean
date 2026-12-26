/- GID: D5/S3/LatticeGauge/KleinGrid/KleinSpectrum
   generality: G
   mirror-B: D5/B/S3/LatticeGauge/KleinGrid/KleinSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full spectrum of flux-pi hopping operators on Klein grids and their double cover. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.HoppingOperator
import D5.S3.LatticeGauge.KleinGrid.GaugeForm
import D5.S3.LatticeGauge.KleinGrid.WeightClasses
import D5.S3.LatticeGauge.KleinGrid.TwistedModes

/-!
# The spectrum on the Klein-bottle grid

Let `n m` be even and let `s` be a flux-`π` weight on `K_{n,m}` with row holonomy `h = ±1` and
column holonomy `κ = e^{iα}`. The gauge form reduces its operator `D` to the reference operator on
twisted functions, and the trigonometric modes diagonalise the square of the latter.

* `klein_spectrum`: `D²` has the eigenvalues `4 cos² θ + 4 cos² φ_k`. The operator `D` acts on pairs
  of modes by the matrix `[[A, B], [B, -A]]`, which gives the eigenvalues `±2 √(cos² θ + cos² φ_k)`.
  For even `n` the modes with `θ = π/2` are unpaired and have the eigenvalues `(-1)^k 2 cos φ_k`.
* `klein_double_cover`: the operators for `κ` and `-κ` together are the operator on the orientation
  double cover, the `n × 2m` torus.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset ComplexConjugate
open scoped Real

namespace D5.S3.LatticeGauge.KleinGrid.KleinSpectrum

open HoppingOperator GaugeForm WeightClasses TwistedModes
open private sgn_mul_self from D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open private klein_exists_unitary from D5.S3.LatticeGauge.KleinGrid.GaugeForm
open private klein_rowHol_sign from D5.S3.LatticeGauge.KleinGrid.WeightClasses
open private charpoly_roots_of_basis exists_basis_pair mem_theta mem_theta_nat theta_congr
  exists_basis_klein refHop_kleinMode_even phi_add kleinMode_shift refHop_kleinMode_odd
  refHop_sq_kleinMode from D5.S3.LatticeGauge.KleinGrid.TwistedModes

section Spectrum

/-- An operator acting by `[[A, B], [B, -A]]` on pairs of basis vectors has an explicit
eigenbasis. -/
private lemma exists_eigenbasis_pair {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Finite ι]
    (e : Module.Basis ι ℂ V) (T : Module.End ℂ V) (σ : ι → ι) (hσ : ∀ i, σ (σ i) = i)
    (A B l : ι → ℝ) (hT : ∀ i, T (e i) = (A i : ℂ) • e i + (B i : ℂ) • e (σ i))
    (hA : ∀ i, A (σ i) = -A i) (hB : ∀ i, B (σ i) = B i)
    (hl : ∀ i, σ i ≠ i → l (σ i) = -l i ∧ l i ^ 2 = A i ^ 2 + B i ^ 2 ∧
      (A i + l i ≠ 0 ∨ B i ≠ 0))
    (hfix : ∀ i, σ i = i → l i = B i) :
    ∃ b : Module.Basis ι ℂ V, ∀ i, T (b i) = (l i : ℂ) • b i := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_pair e
    (fun i => (if σ i = i then (1 : ℂ) else (A i + l i : ℝ)) • e i +
      (if σ i = i then (0 : ℂ) else (B i : ℝ)) • e (σ i)) σ
    (fun i => if σ i = i then (1 : ℂ) else (A i + l i : ℝ))
    (fun i => if σ i = i then (0 : ℂ) else (B i : ℝ)) (fun i => rfl) hσ
    (by
      intro i hi
      have hi' : ¬ σ (σ i) = σ i := by rw [hσ]; exact fun h => hi h.symm
      obtain ⟨h1, h2, h3⟩ := hl i hi
      simp only [hi, hi', ite_false]
      rw [hA, hB, h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.ofReal_ne_zero]
      intro h0
      have : (A i + l i) ^ 2 + B i ^ 2 = 0 := by linear_combination -h0
      have a1 := sq_nonneg (A i + l i)
      have a2 := sq_nonneg (B i)
      rcases h3 with h3 | h3
      · exact h3 (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
      · exact h3 (pow_eq_zero_iff two_ne_zero |>.mp (by linarith)))
    (by intro i hi; simp [hi])
  refine ⟨b, fun i => ?_⟩
  rw [hb]
  by_cases hi : σ i = i
  · have hA0 : A i = 0 := by have := hA i; rw [hi] at this; linarith
    simp only [hi, ite_true, one_smul, zero_smul, add_zero]
    rw [hT, hi, hA0, hfix i hi]; simp
  · obtain ⟨h1, h2, -⟩ := hl i hi
    simp only [hi, ite_false]
    rw [map_add, map_smul, map_smul, hT, hT (σ i), hσ, hA, hB]
    have h2' : (l i : ℂ) ^ 2 = (A i : ℂ) ^ 2 + (B i : ℂ) ^ 2 := by exact_mod_cast h2
    push_cast
    match_scalars
    · linear_combination -h2'
    · ring

variable {n m : ℕ}
private lemma map_univ_sigma {β : Type*} (N : ℕ) (Θ : ℕ → Finset ℝ) (g : ℕ → ℝ → β) :
    (univ : Finset (Σ k : Fin N, Θ k)).val.map (fun p => g p.1 p.2) =
      (range N).val.bind fun k => (Θ k).val.map (g k) := by
  rw [← Finset.univ_sigma_univ]
  change ((univ : Finset (Fin N)).val.sigma fun k => (univ : Finset (Θ k)).val).map _ = _
  rw [Multiset.sigma, Multiset.map_bind]
  have h1 : ∀ k : Fin N,
    ((univ : Finset (Θ k)).val.map (Sigma.mk (β := fun k : Fin N => Θ k) k)).map
      (fun p : Σ k : Fin N, Θ k => g p.1 p.2) = (Θ k).val.map (g k) := by
    intro k
    rw [Multiset.map_map]
    have : (univ : Finset (Θ k)).val = (Θ k).val.attach := rfl
    rw [this]
    conv_rhs => rw [← Multiset.attach_map_val (Θ k).val, Multiset.map_map]
    rfl
  simp only [h1]
  have h2 : (range N).val = (univ : Finset (Fin N)).val.map (fun k : Fin N => (k : ℕ)) := by
    have := Fin.map_valEmbedding_univ (n := N)
    rw [Nat.Iio_eq_range] at this
    rw [← this, Finset.map_val]; rfl
  rw [h2, Multiset.bind_map]

/-- The eigenbasis of `D²` for an arbitrary flux-`π` weight. -/
private lemma klein_exists_basis_sq [NeZero n] [NeZero m] (s : KleinFluxWeight n m)
    (hnm : Even (n * m)) {α : ℝ} (hα : colHol m s.ver = Complex.exp (α * Complex.I)) :
    ∃ b : Module.Basis (Σ k : Fin (2 * m), theta n (rowHol n s.hor 0) k) ℂ (kleinSpace n m 1 1),
      ∀ p, (s.D ^ 2) (b p) =
        ((4 * Real.cos p.2 ^ 2 + 4 * Real.cos (phi m α p.1) ^ 2 : ℝ) : ℂ) • b p := by
  obtain ⟨μ, Φ, -, -, hD⟩ := klein_exists_unitary s hnm rfl hα
  obtain ⟨b, hb⟩ := exists_basis_klein n m (klein_rowHol_sign s hnm) α
  refine ⟨b.map Φ, fun p => ?_⟩
  rw [Module.Basis.map_apply, pow_two, Module.End.mul_apply, hD, hD, ← map_smul]
  congr 1
  apply Subtype.ext
  change hop (refHor n) (refVer n) (hop (refHor n) (refVer n) (b p : ℤ → ℤ → ℂ)) = _
  rw [hb, refHop_sq_kleinMode hnm, Submodule.coe_smul, hb]

private lemma klein_spectrum_sq [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (hnm : Even (n * m))
    {α : ℝ} (hα : colHol m s.ver = Complex.exp (α * Complex.I)) :
    (s.D ^ 2).charpoly.roots =
      (range (2 * m)).val.bind fun k => (theta n (rowHol n s.hor 0) k).val.map fun θ =>
        ((4 * Real.cos θ ^ 2 + 4 * Real.cos (phi m α k) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨b, hb⟩ := klein_exists_basis_sq s hnm hα
  rw [charpoly_roots_of_basis b _ _ hb]
  exact map_univ_sigma (2 * m) (theta n (rowHol n s.hor 0))
    (fun k θ => ((4 * Real.cos θ ^ 2 + 4 * Real.cos (phi m α k) ^ 2 : ℝ) : ℂ))

end Spectrum

section SpectrumD

variable {n m : ℕ}

private lemma theta_reflect [NeZero n] (hn : Even n) {h : ℂ} (hh : h = 1 ∨ h = -1) {k : ℕ} {θ : ℝ}
    (hθ : θ ∈ theta n h k) : π - θ ∈ theta n h k := by
  rw [mem_theta_nat hh] at hθ ⊢
  obtain ⟨j, h1, h2, h3, rfl⟩ := hθ
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨n - j, by omega, fun hk => by have := h2 hk; omega, ?_, ?_⟩
  · rw [← h3]
    have : (-1 : ℂ) ^ (n - j) * (-1) ^ j = 1 := by
      rw [← pow_add, Nat.sub_add_cancel h1, hn.neg_one_pow]
    have h4 : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : ℂ) ^ j * this - (-1 : ℂ) ^ (n - j) * h4
  · rw [Nat.cast_sub h1]; field_simp

private lemma mem_theta_Icc [NeZero n] {h : ℂ} {k : ℕ} {θ : ℝ} (hθ : θ ∈ theta n h k) :
    θ ∈ Set.Icc 0 π := by
  have := (mem_theta.mp hθ).1
  split_ifs at this
  · exact this
  · exact Set.Ioo_subset_Icc_self this

private lemma cos_pos_of_theta [NeZero n] {h : ℂ} {k : ℕ} {θ : ℝ} (hθ : θ ∈ theta n h k)
    (h1 : θ < π / 2) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(mem_theta_Icc hθ).1, Real.pi_pos], h1⟩

/-- For odd `n` no `θ ∈ Θ(k)` has `cos θ = 0`. -/
private lemma cos_ne_zero_of_odd [NeZero n] (hn : ¬ Even n) {h : ℂ} (hh : h = 1 ∨ h = -1) {k : ℕ}
    {θ : ℝ} (hθ : θ ∈ theta n h k) : Real.cos θ ≠ 0 := by
  obtain ⟨j, h1, -, -, rfl⟩ := (mem_theta_nat hh).mp hθ
  rw [Real.cos_ne_zero_iff]
  intro z hz
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hp := Real.pi_pos.ne'
  have h2 : (2 * j : ℝ) = (2 * z + 1) * n := by field_simp at hz; linarith
  have h3 : 2 * (j : ℤ) = (2 * z + 1) * n := by exact_mod_cast h2
  apply hn
  have h4 : Even ((2 * z + 1) * (n : ℤ)) := ⟨j, by rw [← h3]; ring⟩
  rcases Int.even_mul.mp h4 with h5 | h5
  · exact absurd h5 (by simp [parity_simps])
  · exact_mod_cast h5

/-- The eigenvalue attached to `(k,θ)` for even `n`. -/
private noncomputable def eigEven (m : ℕ) (α : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  if θ < π / 2 then 2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2)
  else if θ = π / 2 then (-1) ^ k * (2 * Real.cos (phi m α k))
  else -(2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2))

/-- The eigenvalue attached to `(k,θ)` for odd `n`. -/
private noncomputable def eigOdd (m : ℕ) (α : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  if k < m then 2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2)
  else -(2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2))

private lemma ref_exists_eigenbasis_even [NeZero n] [NeZero m] (hn : Even n) (hnm : Even (n * m))
    {h : ℂ} (hh : h = 1 ∨ h = -1) (α : ℝ) :
    ∃ b : Module.Basis (Σ k : Fin (2 * m), theta n h k) ℂ
      (kleinSpace n m h (Complex.exp (α * Complex.I))),
      ∀ p, (refWeight n m hnm).op _ _ (b p) = (eigEven m α p.1 p.2 : ℂ) • b p := by
  obtain ⟨e, he⟩ := exists_basis_klein n m hh α
  refine exists_eigenbasis_pair e _ (fun p => ⟨p.1, π - p.2, theta_reflect hn hh p.2.2⟩)
    (fun p => ?_) (fun p => 2 * Real.cos p.2)
      (fun p => (-1) ^ (p.1 : ℕ) * (2 * Real.cos (phi m α p.1)))
    _ (fun p => ?_) (fun p => ?_) (fun p => rfl) (fun p hp => ?_) (fun p hp => ?_)
  · obtain ⟨k, θ, hθ⟩ := p; simp
  · apply Subtype.ext
    change hop (refHor n) (refVer n) (e p : ℤ → ℤ → ℂ) = _
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, he, he,
      refHop_kleinMode_even hn]
  · simp only [Real.cos_pi_sub]; ring
  · obtain ⟨k, θ, hθ⟩ := p
    have hne : θ ≠ π / 2 := by
      intro h0; apply hp; subst h0; congr 2; ring
    have hsq : (2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2)) ^ 2 =
        (2 * Real.cos θ) ^ 2 + ((-1) ^ (k : ℕ) * (2 * Real.cos (phi m α k))) ^ 2 := by
      have h1 : (((-1 : ℝ)) ^ (k : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow ((-1 : ℝ) ^ (k : ℕ)), h1]; ring
    have hs := Real.sqrt_nonneg (Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2)
    simp only [eigEven, Real.cos_pi_sub, neg_sq]
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : ¬ π - θ < π / 2 := by linarith
      have h3 : ¬ π - θ = π / 2 := by intro h; linarith
      simp only [h1, h2, h3, ite_true, ite_false]
      refine ⟨trivial, hsq, Or.inl ?_⟩
      have := cos_pos_of_theta hθ h1
      positivity
    · have h2 : π - θ < π / 2 := by linarith
      have h3 : ¬ θ < π / 2 := by linarith
      simp only [h2, h3, hne, ite_true, ite_false, neg_neg]
      refine ⟨trivial, by rw [neg_sq]; exact hsq, Or.inl ?_⟩
      have := cos_pos_of_theta (theta_reflect hn hh hθ) h2
      rw [Real.cos_pi_sub] at this
      linarith
  · obtain ⟨k, θ, hθ⟩ := p
    have h0 : θ = π / 2 := by
      have := congrArg (fun q : (Σ k : Fin (2 * m), theta n h k) => (q.2 : ℝ)) hp
      simp only at this
      linarith
    simp [eigEven, h0]

private lemma ref_exists_eigenbasis_odd [NeZero n] [NeZero m] (hn : ¬ Even n) (hnm : Even (n * m))
    {h : ℂ} (hh : h = 1 ∨ h = -1) (α : ℝ) :
    ∃ b : Module.Basis (Σ k : Fin (2 * m), theta n h k) ℂ
      (kleinSpace n m h (Complex.exp (α * Complex.I))),
      ∀ p, (refWeight n m hnm).op _ _ (b p) = (eigOdd m α p.1 p.2 : ℂ) • b p := by
  have hm := (Nat.even_mul.mp hnm).resolve_left hn
  have hm0 := NeZero.pos m
  obtain ⟨e, he⟩ := exists_basis_klein n m hh α
  let τ : ℕ → ℕ := fun k => if k < m then k + m else k - m
  have hτ : ∀ k, k < 2 * m → τ k < 2 * m ∧ τ (τ k) = k ∧ τ k ≠ k ∧ (Even (τ k) ↔ Even k) ∧
      (τ k < m ↔ ¬ k < m) := by
    intro k hk
    simp only [τ]
    split_ifs with h1 h2 h3
    · omega
    · refine ⟨by omega, by omega, by omega, by simp [parity_simps, hm], by omega⟩
    · refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      rw [Nat.even_sub (by omega)]; simp [hm]
    · omega
  have hφ : ∀ k, k < 2 * m → Real.cos (phi m α (τ k)) = -Real.cos (phi m α k) := by
    intro k hk
    simp only [τ]
    split_ifs with h1
    · rw [phi_add, Real.cos_add_pi]
    · have := phi_add m α (k - m)
      rw [Nat.sub_add_cancel (by omega)] at this
      rw [this, Real.cos_add_pi, neg_neg]
  have hmode : ∀ k, k < 2 * m → ∀ θ, kleinMode m α (τ k) θ = kleinMode m α (k + m) θ := by
    intro k hk θ
    simp only [τ]
    split_ifs with h1
    · rfl
    · ext u v
      obtain ⟨i, rfl⟩ : ∃ i, k = i + m := ⟨k - m, by omega⟩
      rw [Nat.add_sub_cancel, kleinMode_shift hm, kleinMode_shift hm, ← mul_assoc, sgn_mul_self,
        one_mul]
  refine exists_eigenbasis_pair e _ (fun p => ⟨⟨τ p.1, (hτ p.1 p.1.2).1⟩, p.2,
      by rw [theta_congr n h (hτ p.1 p.1.2).2.2.2.1]; exact p.2.2⟩)
    (fun p => ?_) (fun p => 2 * Real.cos (phi m α p.1)) (fun p => 2 * Real.cos p.2)
    _ (fun p => ?_) (fun p => ?_) (fun p => rfl) (fun p hp => ?_) (fun p hp => ?_)
  · obtain ⟨⟨k, hk⟩, θ, hθ⟩ := p
    have := (hτ k hk).2.1
    simp only
    congr 1
    · exact Fin.ext this
    · congr 1
      · rw [this]
      · simp [this]
  · apply Subtype.ext
    change hop (refHor n) (refVer n) (e p : ℤ → ℤ → ℂ) = _
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, he, he,
      refHop_kleinMode_odd hn hm, hmode _ p.1.2]
  · simp only [hφ _ p.1.2]; ring
  · obtain ⟨⟨k, hk⟩, θ, hθ⟩ := p
    have hs : Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2 ≥ 0 := by positivity
    simp only [eigOdd, hφ k hk, neg_sq, (hτ k hk).2.2.2.2]
    refine ⟨by split_ifs <;> simp, ?_, Or.inr ?_⟩
    · split_ifs <;> simp only [neg_sq, mul_pow, Real.sq_sqrt hs] <;> ring
    · exact mul_ne_zero two_ne_zero (cos_ne_zero_of_odd hn hh hθ)
  · obtain ⟨⟨k, hk⟩, θ, hθ⟩ := p
    exfalso
    apply (hτ k hk).2.2.1
    exact congrArg (fun q : (Σ k : Fin (2 * m), theta n h k) => (q.1 : ℕ)) hp

private lemma klein_exists_eigenbasis [NeZero n] [NeZero m] (s : KleinFluxWeight n m)
    (hnm : Even (n * m)) {α : ℝ} (hα : colHol m s.ver = Complex.exp (α * Complex.I)) :
    ∃ b : Module.Basis (Σ k : Fin (2 * m), theta n (rowHol n s.hor 0) k) ℂ (kleinSpace n m 1 1),
      ∀ p, s.D (b p) =
        ((if Even n then eigEven m α p.1 p.2 else eigOdd m α p.1 p.2 : ℝ) : ℂ) • b p := by
  obtain ⟨μ, Φ, -, -, hD⟩ := klein_exists_unitary s hnm rfl hα
  by_cases hn : Even n
  · obtain ⟨b, hb⟩ := ref_exists_eigenbasis_even (m := m) hn hnm (klein_rowHol_sign s hnm) α
    exact ⟨b.map Φ, fun p => by rw [Module.Basis.map_apply, hD, hb, map_smul, ite_eq_left hn]⟩
  · obtain ⟨b, hb⟩ := ref_exists_eigenbasis_odd (m := m) hn hnm (klein_rowHol_sign s hnm) α
    exact ⟨b.map Φ, fun p => by rw [Module.Basis.map_apply, hD, hb, map_smul, ite_eq_right hn]⟩

private lemma bind_pair {β γ : Type*} (S : Multiset β) (f g : β → γ) :
    (S.bind fun x => {f x, g x}) = S.map f + S.map g := by
  simp only [Multiset.insert_eq_cons]
  rw [Multiset.bind_cons, Multiset.bind_singleton]
private lemma klein_spectrum_even [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (hn : Even n)
    {α : ℝ} (hα : colHol m s.ver = Complex.exp (α * Complex.I)) :
    s.D.charpoly.roots =
      ((range (2 * m)).val.bind fun k =>
        ((theta n (rowHol n s.hor 0) k).filter fun θ => θ < π / 2).val.bind fun θ =>
          {((2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2) : ℝ) : ℂ),
            ((-(2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2)) : ℝ) : ℂ)}) +
      ((range (2 * m)).filter fun k => π / 2 ∈ theta n (rowHol n s.hor 0) k).val.map fun k =>
        (((-1) ^ k * (2 * Real.cos (phi m α k)) : ℝ) : ℂ) := by
  have hnm : Even (n * m) := hn.mul_right m
  obtain ⟨b, hb⟩ := klein_exists_eigenbasis s hnm hα
  simp only [hn, ite_true] at hb
  rw [charpoly_roots_of_basis b _ _ hb]
  rw [map_univ_sigma (2 * m) (theta n (rowHol n s.hor 0)) (fun k θ => ((eigEven m α k θ : ℝ) : ℂ))]
  set h := rowHol n s.hor 0
  have hh : h = 1 ∨ h = -1 := klein_rowHol_sign s hnm
  have hlast : (((range (2 * m)).filter fun k => π / 2 ∈ theta n h k).val.map fun k =>
      (((-1) ^ k * (2 * Real.cos (phi m α k)) : ℝ) : ℂ)) = (range (2 * m)).val.bind fun k =>
        if π / 2 ∈ theta n h k then {(((-1) ^ k * (2 * Real.cos (phi m α k)) : ℝ) : ℂ)} else 0 := by
    rw [Finset.filter_val]
    induction (range (2 * m)).val using Multiset.induction_on with
    | empty => simp
    | cons a S ih =>
      rw [Multiset.cons_bind, ← ih, Multiset.filter_cons, Multiset.map_add]
      split_ifs <;> simp
  rw [hlast, ← Multiset.bind_add]
  refine Multiset.bind_congr fun k _ => ?_
  classical
  rw [bind_pair, ← Multiset.filter_add_not (fun θ => θ < π / 2) (theta n h k).val, Multiset.map_add,
    ← Multiset.filter_add_not (fun θ => θ = π / 2)
      ((theta n h k).val.filter fun θ => ¬ θ < π / 2), Multiset.map_add]
  rw [add_comm (Multiset.map _ (Multiset.filter (fun θ => θ = π / 2) _)), ← add_assoc]
  congr 1
  · congr 1
    · rw [Finset.filter_val]
      refine Multiset.map_congr rfl fun θ hθ => ?_
      rw [eigEven, ite_eq_left (Multiset.mem_filter.mp hθ).2]
    · have e : ((theta n h k).filter fun θ => θ < π / 2).map (Equiv.subLeft π).toEmbedding =
          ((theta n h k).filter fun θ => ¬ θ < π / 2).filter fun θ => ¬ θ = π / 2 := by
        ext θ
        simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding, Equiv.subLeft_apply]
        constructor
        · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨theta_reflect hn hh h1, by linarith⟩, fun h => by linarith⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨π - θ, ⟨theta_reflect hn hh h1, ?_⟩, by ring⟩
          have : π / 2 < θ := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
          linarith
      rw [← Finset.filter_val, ← Finset.filter_val, ← e, Finset.map_val, Multiset.map_map]
      refine Multiset.map_congr rfl fun θ hθ => ?_
      have h1 : θ < π / 2 := (Finset.mem_filter.mp hθ).2
      simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.subLeft_apply]
      rw [eigEven, ite_eq_right (by linarith), ite_eq_right (by intro h; linarith),
        Real.cos_pi_sub, neg_sq]
  · rw [← Finset.filter_val, ← Finset.filter_val, Finset.filter_filter]
    have e : (theta n h k).filter (fun θ => ¬ θ < π / 2 ∧ θ = π / 2) =
        if π / 2 ∈ theta n h k then {π / 2} else ∅ := by
      ext θ
      split_ifs with h1
      · simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2.2, fun h => ⟨h ▸ h1, by rw [h]; exact lt_irrefl _, h⟩⟩
      · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨h2, -, rfl⟩; exact h1 h2
    rw [e]
    split_ifs
    · simp [eigEven]
    · simp
private lemma klein_spectrum_odd [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (hn : Odd n)
    (hm : Even m) {α : ℝ} (hα : colHol m s.ver = Complex.exp (α * Complex.I)) :
    s.D.charpoly.roots =
      (range m).val.bind fun k => (theta n (rowHol n s.hor 0) k).val.bind fun θ =>
          {((2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2) : ℝ) : ℂ),
            ((-(2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2)) : ℝ) : ℂ)} := by
  have hnm : Even (n * m) := hm.mul_left n
  obtain ⟨b, hb⟩ := klein_exists_eigenbasis s hnm hα
  simp only [Nat.not_even_iff_odd.mpr hn, ite_false] at hb
  rw [charpoly_roots_of_basis b _ _ hb]
  rw [map_univ_sigma (2 * m) (theta n (rowHol n s.hor 0)) (fun k θ => ((eigOdd m α k θ : ℝ) : ℂ))]
  simp only [bind_pair]
  rw [Finset.range_val, two_mul, Multiset.range_add, Multiset.add_bind, Multiset.bind_map,
    ← Multiset.bind_add]
  refine Multiset.bind_congr fun k hk => ?_
  have hk' : k < m := Multiset.mem_range.mp hk
  rw [add_comm m k, theta_congr n _ (k := k + m) (l := k) (by simp [parity_simps, hm])]
  congr 1
  · refine Multiset.map_congr rfl fun θ _ => ?_
    rw [eigOdd, ite_eq_left hk']
  · refine Multiset.map_congr rfl fun θ _ => ?_
    rw [eigOdd, ite_eq_right (by omega), phi_add, Real.cos_add_pi, neg_sq]

/-- **Spectrum of `D`.** Let `n m` be even, `h` the row holonomy, `κ = e^{iα}` the column holonomy
and `φ_k = (α+πk)/m`. The roots of the characteristic polynomial, with multiplicities, are the
following. For `D²` they are `4 cos² θ + 4 cos² φ_k` for `0 ≤ k < 2m` and `θ ∈ Θ(k)`. For `D` and
even `n` they are `±2 √(cos² θ + cos² φ_k)` for `0 ≤ k < 2m` and `θ ∈ Θ(k)` with `θ < π/2`, together
with `(-1)^k 2 cos φ_k` for each `k` with `π/2 ∈ Θ(k)`. For `D` and odd `n` they are
`±2 √(cos² θ + cos² φ_k)` for `0 ≤ k < m` and `θ ∈ Θ(k)`. -/
theorem klein_spectrum [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (hnm : Even (n * m))
    {α : ℝ} (hα : colHol m s.ver = Complex.exp (α * Complex.I)) :
    ((s.D ^ 2).charpoly.roots =
      (range (2 * m)).val.bind fun k => (theta n (rowHol n s.hor 0) k).val.map fun θ =>
        ((4 * Real.cos θ ^ 2 + 4 * Real.cos (phi m α k) ^ 2 : ℝ) : ℂ)) ∧
    (Even n → s.D.charpoly.roots =
      ((range (2 * m)).val.bind fun k =>
        ((theta n (rowHol n s.hor 0) k).filter fun θ => θ < π / 2).val.bind fun θ =>
          {((2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2) : ℝ) : ℂ),
            ((-(2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2)) : ℝ) : ℂ)}) +
      ((range (2 * m)).filter fun k => π / 2 ∈ theta n (rowHol n s.hor 0) k).val.map fun k =>
        (((-1) ^ k * (2 * Real.cos (phi m α k)) : ℝ) : ℂ)) ∧
    (Odd n → s.D.charpoly.roots =
      (range m).val.bind fun k => (theta n (rowHol n s.hor 0) k).val.bind fun θ =>
          {((2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2) : ℝ) : ℂ),
            ((-(2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2)) : ℝ) : ℂ)}) :=
  ⟨klein_spectrum_sq s hnm hα, fun hn => klein_spectrum_even s hn hα,
    fun hn => klein_spectrum_odd s hn
    ((Nat.even_mul.mp hnm).resolve_left (Nat.not_even_iff_odd.mpr hn)) hα⟩

end SpectrumD

/-! ### The orientation double cover -/

section Cover

variable {n m : ℕ}

/-- The lift of a weight on `K_{n,m}` to the `n × 2m` torus, its orientation double cover. -/
def cover (s : KleinWeight n m) : TorusWeight n (2 * m) where
  hor := s.hor
  ver := s.ver
  hor_t := s.hor_t
  ver_t := s.ver_t
  hor_t' u v := by
    calc s.hor u (v + ((2 * m : ℕ) : ℤ)) = s.hor (-(-u - 1) - 1) (v + m + m) := by
          congr 1 <;> push_cast <;> ring
      _ = s.hor u v := by rw [s.hor_g, s.hor_g, Complex.conj_conj]
  ver_t' u v := by
    calc s.ver u (v + ((2 * m : ℕ) : ℤ)) = s.ver (- -u) (v + m + m) := by
          congr 1 <;> push_cast <;> ring
      _ = s.ver u v := by rw [s.ver_g, s.ver_g]

/-- **Orientation double cover.** For a sign `h` and any `κ` the operators of `s` on the functions
twisted by `(h, κ)` and by `(h, -κ)` together give the operator of `cover s` on the functions on the
`n × 2m` torus twisted by `(h, κ²)`, by `(f,g) ↦ f + g`; the functions twisted by `(h, κ)` are those
on which the deck map `F ↦ F(-u, v+m)` acts as `κ`. For `κ = 0` all these spaces are zero. -/
theorem klein_double_cover (s : KleinWeight n m) {h κ : ℂ} (hh : h = 1 ∨ h = -1) :
    (∃ Ψ : (kleinSpace n m h κ × kleinSpace n m h (-κ)) ≃ₗ[ℂ] torusSpace n (2 * m) h (κ ^ 2),
      (∀ f g, (Ψ (f, g) : ℤ → ℤ → ℂ) = (f : ℤ → ℤ → ℂ) + (g : ℤ → ℤ → ℂ)) ∧
      ∀ f g, (cover s).op h (κ ^ 2) (Ψ (f, g)) = Ψ (s.op h κ f, s.op h (-κ) g)) ∧
    ∀ F : ℤ → ℤ → ℂ, F ∈ kleinSpace n m h κ ↔
      F ∈ torusSpace n (2 * m) h (κ ^ 2) ∧ ∀ u v, F (-u) (v + m) = κ * F u v := by
  have e2 : ∀ v : ℤ, v + ((2 * m : ℕ) : ℤ) = v + m + m := by intro v; push_cast; ring
  have key : ∀ {l : ℂ} {f : ℤ → ℤ → ℂ}, l ^ 2 = κ ^ 2 → f ∈ kleinSpace n m h l →
      f ∈ torusSpace n (2 * m) h (κ ^ 2) := by
    intro l f hl hf
    refine ⟨hf.1, fun u v => ?_⟩
    have h1 := hf.2 (-u) (v + m)
    rw [neg_neg, hf.2, ← mul_assoc, ← pow_two, hl] at h1
    rw [e2, h1]
  have hhh : h * h = 1 := by rcases hh with rfl | rfl <;> norm_num
  refine ⟨?_, fun F => ⟨fun hF => ⟨key rfl hF, hF.2⟩, fun hF => ⟨hF.1.1, hF.2⟩⟩⟩
  have hdeck : ∀ {F : ℤ → ℤ → ℂ}, F ∈ torusSpace n (2 * m) h (κ ^ 2) → ∀ l : ℂ, l ≠ 0 →
      l ^ 2 = κ ^ 2 → (fun u v => (F u v + l⁻¹ * F (-u) (v + m)) / 2) ∈ kleinSpace n m h l := by
    intro F hF l hl hl2
    constructor
    · intro u v
      have h1 := hF.1 (-(u + n)) (v + m)
      rw [show -(u + (n : ℤ)) + n = -u by ring] at h1
      have h2 := hF.1 u v
      linear_combination (1 / 2) * h2 - (l⁻¹ * h / 2) * h1 -
        (l⁻¹ / 2 * F (-(u + n)) (v + m)) * hhh
    · intro u v
      have h1 := hF.2 u v
      rw [e2, ← hl2] at h1
      beta_reduce
      rw [neg_neg, h1]
      field_simp; ring
  let Ψ₀ : (kleinSpace n m h κ × kleinSpace n m h (-κ)) →ₗ[ℂ] torusSpace n (2 * m) h (κ ^ 2) :=
    { toFun := fun p => ⟨(p.1 : ℤ → ℤ → ℂ) + (p.2 : ℤ → ℤ → ℂ),
        Submodule.add_mem _ (key rfl p.1.2) (key (neg_sq κ) p.2.2)⟩
      map_add' := fun p q => by
        apply Subtype.ext; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun c p => by
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_add, RingHom.id_apply] }
  have hbij : Function.Bijective Ψ₀ := by
    rcases eq_or_ne κ 0 with rfl | hκ
    · have hT : ∀ F ∈ torusSpace n (2 * m) h (0 ^ 2), F = 0 := by
        intro F hF
        ext u v
        have h1 := hF.2 u (v - (2 * m : ℕ))
        rw [sub_add_cancel] at h1
        rw [h1]; simp
      refine ⟨fun p q _ => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_), fun F =>
        ⟨0, Subtype.ext ?_⟩⟩
      · rw [hT _ (key rfl p.1.2), hT _ (key rfl q.1.2)]
      · rw [hT _ (key (neg_sq 0) p.2.2), hT _ (key (neg_sq 0) q.2.2)]
      · rw [hT _ F.2, map_zero]; rfl
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨f, g⟩ h0
      have h1 : ∀ u v, (f : ℤ → ℤ → ℂ) u v + (g : ℤ → ℤ → ℂ) u v = 0 := fun u v =>
        congrFun (congrFun (congrArg Subtype.val h0) u) v
      have h2 : ∀ u v, (f : ℤ → ℤ → ℂ) u v - (g : ℤ → ℤ → ℂ) u v = 0 := by
        intro u v
        have h3 := h1 (-u) (v + m)
        rw [f.2.2, g.2.2] at h3
        apply mul_left_cancel₀ hκ
        linear_combination h3
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · ext u v
        change (f : ℤ → ℤ → ℂ) u v = 0
        linear_combination (h1 u v + h2 u v) / 2
      · ext u v
        change (g : ℤ → ℤ → ℂ) u v = 0
        linear_combination (h1 u v - h2 u v) / 2
    · rintro ⟨F, hF⟩
      refine ⟨(⟨_, hdeck hF κ hκ rfl⟩, ⟨_, hdeck hF (-κ) (neg_ne_zero.mpr hκ) (neg_sq κ)⟩), ?_⟩
      apply Subtype.ext
      ext u v
      change (F u v + κ⁻¹ * F (-u) (v + m)) / 2 + (F u v + (-κ)⁻¹ * F (-u) (v + m)) / 2 = F u v
      rw [inv_neg]; ring
  refine ⟨LinearEquiv.ofBijective Ψ₀ hbij, fun f g => rfl, fun f g => ?_⟩
  apply Subtype.ext
  change hop s.hor s.ver ((f : ℤ → ℤ → ℂ) + (g : ℤ → ℤ → ℂ)) = _
  rw [map_add]
  rfl

end Cover

end D5.S3.LatticeGauge.KleinGrid.KleinSpectrum
