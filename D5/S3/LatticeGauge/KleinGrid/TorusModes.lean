/- GID: D5/S3/LatticeGauge/KleinGrid/TorusModes
   generality: G
   mirror-B: D5/B/S3/LatticeGauge/KleinGrid/TorusModes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zero modes and spectral gap of flux-pi hopping operators on even torus grids. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.HoppingOperator
import D5.S3.LatticeGauge.KleinGrid.GaugeForm
import D5.S3.LatticeGauge.KleinGrid.WeightClasses
import D5.S3.LatticeGauge.KleinGrid.TwistedModes
import D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
import D5.S3.LatticeGauge.KleinGrid.KleinGap

/-!
# Zero modes and gap on the torus grid

Let `n` and `m` be even. A flux-`π` weight on the `n × m` torus with row holonomy `h = e^{2iα}` and
column holonomy `h' = e^{2iβ}` is gauge equivalent to the reference operator on functions twisted by
`(h, h')`. The square of the reference operator is diagonal in the plane waves
`e^{iφ_l(α) u} e^{iφ_k(β) v}` with `φ_l(α) = (α + πl)/(n/2)` and `φ_k(β) = (β + πk)/(m/2)`, with
entries `4 cos² φ_l(α) + 4 cos² φ_k(β)`.

The kernel consists of the functions that change sign under `u ↦ u + 2` and under `v ↦ v + 2`. All
four values on `{0,1}²` are free, in contrast to the Klein-bottle grid. So the nullity is four in
exactly one gauge class and zero in all others.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset ComplexConjugate
open scoped Real

namespace D5.S3.LatticeGauge.KleinGrid.TorusModes

open HoppingOperator GaugeForm WeightClasses TwistedModes KleinZeroModes KleinGap
open private sgn_add_one sgn_sub_one sgn_mul_self from D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open private rowHol_norm colHol_norm torus_exists_unitary
  from D5.S3.LatticeGauge.KleinGrid.GaugeForm
open private prod_mem_phaseGroup from D5.S3.LatticeGauge.KleinGrid.WeightClasses
open private eigenspace_eq_span_of_basis hasEigenvalue_iff_of_basis finrank_torus_le
  linearIndependent_sep exp_phi_mul expMode_independent refHop_even expMode_lap
  from D5.S3.LatticeGauge.KleinGrid.TwistedModes
open private antiSpace refHop_of_anti lap_anti anti_expand cC cS cC_add_two cS_add_two cC_zero
  cS_zero cC_one cS_one sep_mem_anti add_even_anti ker_transport norm_cC norm_cS
  from D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
open private gapB_le gapB_attained half_phase_gap from D5.S3.LatticeGauge.KleinGrid.KleinGap

section TorusSpectrum

private noncomputable def torusMode (N M : ℕ) (α β : ℝ) (k l : ℕ) (u v : ℤ) : ℂ :=
  Complex.exp (phi N α l * u * Complex.I) * Complex.exp (phi M β k * v * Complex.I)

private lemma expMode_period (N : ℕ) [NeZero N] (α : ℝ) (l : ℕ) (u : ℤ) :
    Complex.exp (phi N α l * ((u + (2 * N : ℕ) : ℤ) : ℂ) * Complex.I) =
      Complex.exp (2 * α * Complex.I) * Complex.exp (phi N α l * u * Complex.I) := by
  have e : (phi N α l : ℂ) * ((u + (2 * N : ℕ) : ℤ) : ℂ) * Complex.I =
      phi N α l * N * Complex.I + phi N α l * N * Complex.I + phi N α l * u * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_add, exp_phi_mul]
  have h1 : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; simp
  have h2 : Complex.exp (2 * α * Complex.I) =
      Complex.exp (α * Complex.I) * Complex.exp (α * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h2]
  linear_combination (Complex.exp (α * Complex.I) * Complex.exp (α * Complex.I) *
    Complex.exp (phi N α l * u * Complex.I)) * h1

private lemma torusMode_sq {n : ℕ} (hn : Even n) (N M : ℕ) (α β : ℝ) (k l : ℕ) :
    hop (refHor n) (refVer n) (hop (refHor n) (refVer n) (torusMode N M α β k l)) =
      ((4 * Real.cos (phi N α l) ^ 2 + 4 * Real.cos (phi M β k) ^ 2 : ℝ) : ℂ) •
        torusMode N M α β k l := by
  have h1 : hop (refHor n) (refVer n) (torusMode N M α β k l) = fun u v =>
      (2 * Real.cos (phi N α l) : ℝ) * torusMode N M α β k l u v +
        (-1) ^ u * ((2 * Real.cos (phi M β k) : ℝ) * torusMode N M α β k l u v) := by
    ext u v
    rw [refHop_even hn]
    unfold torusMode
    rw [← add_mul, ← mul_add, expMode_lap, expMode_lap]; ring
  ext u v
  rw [h1, refHop_even hn]
  have e1 := expMode_lap (phi N α l) u
  have e2 := expMode_lap (phi M β k) v
  have s1 := sgn_mul_self u
  simp only [sgn_add_one, sgn_sub_one, Pi.smul_apply, smul_eq_mul, torusMode]
  push_cast at e1 e2 ⊢
  generalize Complex.exp (phi N α l * (u + 1) * Complex.I) = A1 at *
  generalize Complex.exp (phi N α l * (u - 1) * Complex.I) = A2 at *
  generalize Complex.exp (phi N α l * u * Complex.I) = A0 at *
  generalize Complex.exp (phi M β k * (v + 1) * Complex.I) = B1 at *
  generalize Complex.exp (phi M β k * (v - 1) * Complex.I) = B2 at *
  generalize Complex.exp (phi M β k * v * Complex.I) = B0 at *
  linear_combination ((2 * Complex.cos (phi N α l) -
    (-1) ^ u * (2 * Complex.cos (phi M β k))) * B0) *
      e1 + ((-1) ^ u * A0 * (2 * Complex.cos (phi N α l) +
        (-1) ^ u * (2 * Complex.cos (phi M β k)))) *
      e2 + (4 * Complex.cos (phi M β k) ^ 2 * A0 * B0) * s1

private lemma exists_basis_torus (N M : ℕ) [NeZero N] [NeZero M] (α β : ℝ) :
    ∃ b : Module.Basis (Σ _ : Fin (2 * M), Fin (2 * N)) ℂ
      (torusSpace (2 * N) (2 * M) (Complex.exp (2 * α * Complex.I))
        (Complex.exp (2 * β * Complex.I))),
      ∀ p, (b p : ℤ → ℤ → ℂ) = torusMode N M α β p.1 p.2 := by
  classical
  let e : (Σ _ : Fin (2 * M), Fin (2 * N)) → torusSpace (2 * N) (2 * M)
      (Complex.exp (2 * α * Complex.I)) (Complex.exp (2 * β * Complex.I)) :=
    fun p => ⟨torusMode N M α β p.1 p.2, by
      constructor
      · intro u v; unfold torusMode; rw [expMode_period]; ring
      · intro u v; unfold torusMode; rw [expMode_period]; ring⟩
  have hli : LinearIndependent ℂ e := by
    apply LinearIndependent.of_comp (torusSpace (2 * N) (2 * M) (Complex.exp (2 * α * Complex.I))
        (Complex.exp (2 * β * Complex.I))).subtype
    exact linearIndependent_sep
      (fun (k : Fin (2 * M)) (v : ℤ) => Complex.exp (phi M β k * v * Complex.I))
      (fun _ (l : Fin (2 * N)) (u : ℤ) => Complex.exp (phi N α l * u * Complex.I))
      (expMode_independent M β) (fun _ => expMode_independent N α)
  have hc : Fintype.card (Σ _ : Fin (2 * M), Fin (2 * N)) = 2 * N * (2 * M) := by
    rw [Fintype.card_sigma]; simp; ring
  have hN : NeZero (2 * N) := ⟨by have := NeZero.ne N; omega⟩
  have hM : NeZero (2 * M) := ⟨by have := NeZero.ne M; omega⟩
  have hcard : Fintype.card (Σ _ : Fin (2 * M), Fin (2 * N)) =
      Module.finrank ℂ (torusSpace (2 * N) (2 * M) (Complex.exp (2 * α * Complex.I))
        (Complex.exp (2 * β * Complex.I))) :=
    le_antisymm hli.fintype_card_le_finrank (hc ▸ finrank_torus_le (2 * N) (2 * M) _ _)
  have : Nonempty (Σ _ : Fin (2 * M), Fin (2 * N)) :=
    ⟨⟨⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩⟩⟩
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, fun p => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]⟩

private lemma exists_half_phase {h : ℂ} (hh : ‖h‖ = 1) :
    ∃ α : ℝ, h = Complex.exp (2 * α * Complex.I) :=
  ⟨Complex.arg h / 2, by
    have := (Complex.norm_mul_exp_arg_mul_I h).symm
    rw [hh, Complex.ofReal_one, one_mul] at this
    conv_lhs => rw [this]
    congr 1; push_cast; ring⟩

private lemma ref_torus_ker_iff {n m : ℕ} [NeZero n] [NeZero m] (hn : Even n) (hm : Even m) {h h' :
    ℂ}
    (hh : ‖h‖ = 1) (hh' : ‖h'‖ = 1) {f : ℤ → ℤ → ℂ} (hf : f ∈ torusSpace n m h h') :
    hop (refHor n) (refVer n) f = 0 ↔ f ∈ antiSpace := by
  refine ⟨fun h0 => ?_, refHop_of_anti⟩
  obtain ⟨N, rfl⟩ := hn.two_dvd
  obtain ⟨M, rfl⟩ := hm.two_dvd
  have : NeZero N := ⟨by rintro rfl; exact NeZero.ne (2 * 0) rfl⟩
  have : NeZero M := ⟨by rintro rfl; exact NeZero.ne (2 * 0) rfl⟩
  obtain ⟨α, rfl⟩ := exists_half_phase hh
  obtain ⟨β, rfl⟩ := exists_half_phase hh'
  obtain ⟨b, hb⟩ := exists_basis_torus N M α β
  let T := (refTorusWeight (2 * N) (2 * M) (hn.mul_right _)).op (Complex.exp (2 * α * Complex.I))
    (Complex.exp (2 * β * Complex.I))
  have hT : ∀ p, (T ^ 2) (b p) = ((4 * Real.cos (phi N α p.2) ^ 2 +
      4 * Real.cos (phi M β p.1) ^ 2 : ℝ) : ℂ) • b p := by
    intro p
    rw [pow_two, Module.End.mul_apply]
    apply Subtype.ext
    change hop (refHor _) (refVer _) (hop (refHor _) (refVer _) (b p : ℤ → ℤ → ℂ)) = _
    rw [hb, torusMode_sq hn, Submodule.coe_smul, hb]
  have hmem : (⟨f, hf⟩ : torusSpace (2 * N) (2 * M) (Complex.exp (2 * α * Complex.I))
      (Complex.exp (2 * β * Complex.I))) ∈ (T ^ 2).eigenspace 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul, pow_two, Module.End.mul_apply]
    have : T ⟨f, hf⟩ = 0 := Subtype.ext h0
    rw [this, map_zero]
  rw [eigenspace_eq_span_of_basis b _ _ hT] at hmem
  have hle : Submodule.span ℂ (Set.range fun i : {p : (Σ _ : Fin (2 * M), Fin (2 * N)) //
      ((4 * Real.cos (phi N α p.2) ^ 2 + 4 * Real.cos (phi M β p.1) ^ 2 : ℝ) : ℂ) = 0} => b i) ≤
      antiSpace.comap (torusSpace (2 * N) (2 * M) (Complex.exp (2 * α * Complex.I))
      (Complex.exp (2 * β * Complex.I))).subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply, hb]
    rw [Complex.ofReal_eq_zero] at hp
    have a1 := sq_nonneg (Real.cos (phi N α p.2))
    have a2 := sq_nonneg (Real.cos (phi M β p.1))
    have h1 : Real.cos (phi N α p.2) = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have h2 : Real.cos (phi M β p.1) = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    constructor
    · intro u v
      unfold torusMode
      rw [lap_anti (F := fun u => Complex.exp (phi N α p.2 * u * Complex.I))
        (fun u => by rw [expMode_lap, h1]; simp) u, neg_mul]
    · intro u v
      unfold torusMode
      rw [lap_anti (F := fun v => Complex.exp (phi M β p.1 * v * Complex.I))
        (fun v => by rw [expMode_lap, h2]; simp) v, mul_neg]
  exact hle hmem

variable {n m : ℕ}

private lemma anti_mem_torus (hn : Even n) (hm : Even m) {f : ℤ → ℤ → ℂ} (hA : f ∈ antiSpace) :
    f ∈ torusSpace n m ((-1) ^ (n / 2)) ((-1) ^ (m / 2)) :=
  ⟨fun u v => add_even_anti (G := fun u => f u v) (fun x => hA.1 x v) hn u,
    fun u v => add_even_anti (hA.2 u) hm v⟩

private lemma torus_singular_iff [NeZero n] [NeZero m] (s : TorusFluxWeight n m) (hn : Even n)
    (hm : Even m) : LinearMap.ker s.D ≠ ⊥ ↔
      rowHol n s.hor 0 = (-1) ^ (n / 2) ∧ colHol m s.ver = (-1) ^ (m / 2) := by
  obtain ⟨μ, Φ, -, -, hD⟩ := torus_exists_unitary s (hn.mul_right m) rfl rfl
  have hker := ker_transport _ _ Φ hD
  constructor
  · intro hne
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [hker, Submodule.mem_map] at hg
    obtain ⟨f, hf, rfl⟩ := hg
    have h0 : hop (refHor n) (refVer n) (f : ℤ → ℤ → ℂ) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hf)
    have hA := (ref_torus_ker_iff hn hm (rowHol_norm s.isPiFlux 0) (colHol_norm s.isPiFlux) f.2).mp
      h0
    have hfT := anti_mem_torus hn hm hA
    obtain ⟨u, v, hp⟩ : ∃ u v, (f : ℤ → ℤ → ℂ) u v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hg0
      have : f = 0 := by ext u v; exact hcon u v
      rw [this, map_zero]
    exact ⟨mul_right_cancel₀ hp ((f.2.1 u v).symm.trans (hfT.1 u v)),
      mul_right_cancel₀ hp ((f.2.2 u v).symm.trans (hfT.2 u v))⟩
  · rintro ⟨h1, h2⟩ hbot
    have hA : (fun u v => cC u * cC v) ∈ antiSpace := sep_mem_anti cC_add_two cC_add_two
    have hT := anti_mem_torus hn hm hA
    rw [← h1, ← h2] at hT
    have h3 : Φ ⟨_, hT⟩ ∈ LinearMap.ker s.D := by
      rw [LinearMap.mem_ker, hD]
      have h4 : (refTorusWeight n m (hn.mul_right m)).op _ _ ⟨_, hT⟩ = 0 :=
        Subtype.ext (refHop_of_anti hA)
      exact (congrArg Φ h4).trans Φ.map_zero
    rw [hbot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h3
    have := congrFun (congrFun (congrArg Subtype.val h3) 0) 0
    simp [cC_zero] at this

private noncomputable def qMode : Fin 2 → ℤ → ℂ := ![cC, cS]

private lemma exists_basis_of_span {V ι : Type*} [AddCommGroup V] [Module ℂ V] (K : Submodule ℂ V)
    (W : ι → V) (hW : LinearIndependent ℂ W) (hK : Submodule.span ℂ (Set.range W) = K) :
    ∃ b : Module.Basis ι ℂ K, ∀ a, (b a : V) = W a := by
  subst hK
  exact ⟨Module.Basis.span hW, fun a => by rw [Module.Basis.span_apply]⟩

private noncomputable def gMode (a : Fin 2 × Fin 2) (u v : ℤ) : ℂ := qMode a.1 u * qMode a.2 v

private lemma qMode_add_two (i : Fin 2) (x : ℤ) : qMode i (x + 2) = -qMode i x := by
  fin_cases i
  · exact cC_add_two x
  · exact cS_add_two x

private lemma qMode_val (i j : Fin 2) : qMode i ((j : ℕ) : ℤ) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [qMode, cC_zero, cS_zero, cC_one, cS_one]

private lemma gMode_anti (a : Fin 2 × Fin 2) : gMode a ∈ antiSpace :=
  sep_mem_anti (qMode_add_two _) (qMode_add_two _)

private lemma gMode_independent : LinearIndependent ℂ gMode := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h1 := congrFun (congrFun hc ((a.1 : ℕ) : ℤ)) ((a.2 : ℕ) : ℤ)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gMode, qMode_val, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single a] at h1
  · simpa using h1
  · rintro ⟨x, y⟩ - hne
    by_cases hx : x = a.1
    · have hy : y ≠ a.2 := fun hy => hne (Prod.ext hx hy)
      simp [hy]
    · simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma anti_expand_gMode {f : ℤ → ℤ → ℂ} (hf : f ∈ antiSpace) :
    f = ∑ a : Fin 2 × Fin 2, f ((a.1 : ℕ) : ℤ) ((a.2 : ℕ) : ℤ) • gMode a := by
  ext u v
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gMode, qMode, Matrix.cons_val_zero,
    Matrix.cons_val_one, cC, cS, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  rw [anti_expand hf u v]
  ring

private lemma torus_kernel_family [NeZero n] [NeZero m] (s : TorusFluxWeight n m) (hn : Even n)
    (hm : Even m) (hh : rowHol n s.hor 0 = (-1) ^ (n / 2)) (hh' : colHol m s.ver = (-1) ^ (m / 2)) :
    ∃ W : Fin 2 × Fin 2 → torusSpace n m 1 1, LinearIndependent ℂ W ∧
      Submodule.span ℂ (Set.range W) = LinearMap.ker s.D ∧
      ∃ μ : ℤ → ℤ → ℂ, (∀ u v, ‖μ u v‖ = 1) ∧
        ∀ a u v, (W a : ℤ → ℤ → ℂ) u v = μ u v * gMode a u v := by
  obtain ⟨μ, Φ, hμ, hΦ, hD⟩ := torus_exists_unitary s (hn.mul_right m) hh hh'
  have hker := ker_transport _ _ Φ hD
  obtain ⟨w, hw⟩ : ∃ w : Fin 2 × Fin 2 → torusSpace n m ((-1) ^ (n / 2)) ((-1) ^ (m / 2)),
      ∀ a, (w a : ℤ → ℤ → ℂ) = gMode a :=
    ⟨fun a => ⟨gMode a, anti_mem_torus hn hm (gMode_anti a)⟩, fun a => rfl⟩
  have hw0 : LinearIndependent ℂ w := by
    apply LinearIndependent.of_comp (torusSpace n m _ _).subtype
    have : (torusSpace n m ((-1) ^ (n / 2)) ((-1) ^ (m / 2))).subtype ∘ w = gMode := funext hw
    rw [this]; exact gMode_independent
  have hspan0 : LinearMap.ker ((refTorusWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2))
      ((-1) ^ (m / 2))) = Submodule.span ℂ (Set.range w) := by
    apply le_antisymm
    · intro f hf
      have h0 : hop (refHor n) (refVer n) (f : ℤ → ℤ → ℂ) = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hf)
      have hfA := (ref_torus_ker_iff hn hm (by simp) (by simp) f.2).mp h0
      have e : f = ∑ a : Fin 2 × Fin 2, (f : ℤ → ℤ → ℂ) ((a.1 : ℕ) : ℤ) ((a.2 : ℕ) : ℤ) • w a := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul, hw]
        exact anti_expand_gMode hfA
      rw [e]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      apply Subtype.ext
      change hop (refHor n) (refVer n) (w a : ℤ → ℤ → ℂ) = 0
      rw [hw]; exact refHop_of_anti (gMode_anti a)
  refine ⟨fun a => Φ (w a), hw0.map' Φ.toLinearMap Φ.ker, ?_, μ,
    hμ, fun a u v => by rw [hΦ, hw]⟩
  rw [hker, hspan0, Submodule.map_span, ← Set.range_comp]
  rfl

/-- **Zero modes on the torus.** Let `n` and `m` be even and let `h` and `h'` be the row and column
holonomies of a flux-`π` weight on the `n × m` torus. The kernel of `D` has dimension `4` if
`h = (-1)^{n/2}` and `h' = (-1)^{m/2}`, and `D` is invertible in all other cases. In the singular
case the kernel has a basis of four functions, one for each residue class of `(u,v)` mod `2`, of
modulus `1` on that class and `0` elsewhere. So there are two zero modes on each checkerboard
sublattice. -/
theorem torus_zero_modes [NeZero n] [NeZero m] (s : TorusFluxWeight n m) (hn : Even n)
    (hm : Even m) :
    Module.finrank ℂ (LinearMap.ker s.D) =
      (if rowHol n s.hor 0 = (-1) ^ (n / 2) ∧ colHol m s.ver = (-1) ^ (m / 2) then 4 else 0) ∧
    (rowHol n s.hor 0 = (-1) ^ (n / 2) → colHol m s.ver = (-1) ^ (m / 2) →
      ∃ b : Module.Basis (Fin 2 × Fin 2) ℂ (LinearMap.ker s.D), ∀ (a : Fin 2 × Fin 2) (u v : ℤ),
        ‖((b a : torusSpace n m 1 1) : ℤ → ℤ → ℂ) u v‖ =
          if u % 2 = ((a.1 : ℕ) : ℤ) ∧ v % 2 = ((a.2 : ℕ) : ℤ) then 1 else 0) := by
  have main : rowHol n s.hor 0 = (-1) ^ (n / 2) → colHol m s.ver = (-1) ^ (m / 2) →
      ∃ b : Module.Basis (Fin 2 × Fin 2) ℂ (LinearMap.ker s.D), ∀ (a : Fin 2 × Fin 2) (u v : ℤ),
        ‖((b a : torusSpace n m 1 1) : ℤ → ℤ → ℂ) u v‖ =
          if u % 2 = ((a.1 : ℕ) : ℤ) ∧ v % 2 = ((a.2 : ℕ) : ℤ) then 1 else 0 := by
    intro hh hh'
    obtain ⟨W, hW, hspan, μ, hμ, hWv⟩ := torus_kernel_family s hn hm hh hh'
    obtain ⟨b, hb⟩ := exists_basis_of_span _ W hW hspan
    refine ⟨b, fun a u v => ?_⟩
    have hqn : ∀ (i : Fin 2) (x : ℤ), ‖qMode i x‖ = if x % 2 = ((i : ℕ) : ℤ) then 1 else 0 := by
      intro i x
      fin_cases i
      · change ‖cC x‖ = _
        rw [norm_cC]; simp [Int.even_iff]
      · change ‖cS x‖ = _
        rw [norm_cS]
        rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [Int.even_iff, h]
    rw [hb, hWv, gMode, norm_mul, hμ, one_mul, norm_mul, hqn, hqn]
    by_cases h1 : u % 2 = ((a.1 : ℕ) : ℤ) <;> by_cases h2 : v % 2 = ((a.2 : ℕ) : ℤ) <;> simp [h1,
      h2]
  refine ⟨?_, main⟩
  split_ifs with h
  · obtain ⟨b, -⟩ := main h.1 h.2
    rw [Module.finrank_eq_card_basis b]; simp
  · rw [not_not.mp fun h0 => h ((torus_singular_iff s hn hm).mp h0), finrank_bot]

/-- For an operator whose square is diagonal with entries `4 x² + 4 y²`, the absolute values of the
eigenvalues are the numbers `2 √(x² + y²)`. -/
private lemma abs_eigenvalues_of_sq {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Finite ι]
    (b : Module.Basis ι ℂ V) (T : Module.End ℂ V) (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hT : ∀ i, (T ^ 2) (b i) = ((l i ^ 2 : ℝ) : ℂ) • b i) (r : ℝ) :
    (∃ ν : ℂ, T.HasEigenvalue ν ∧ r = ‖ν‖) ↔ ∃ i, r = l i := by
  constructor
  · rintro ⟨ν, h1, rfl⟩
    have h2 : (T ^ 2).HasEigenvalue (ν ^ 2) := h1.pow 2
    obtain ⟨i, hi⟩ := (hasEigenvalue_iff_of_basis b _ _ hT _).mp h2
    refine ⟨i, ?_⟩
    have h3 := congrArg norm hi
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_pow] at h3
    exact ((sq_eq_sq₀ (hl i) (norm_nonneg _)).mp h3).symm
  · rintro ⟨i, rfl⟩
    by_cases h0 : T (b i) + (l i : ℂ) • b i = 0
    · refine ⟨-(l i : ℂ), Module.End.hasEigenvalue_of_hasEigenvector (x := b i)
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, b.ne_zero i⟩, by simp [abs_of_nonneg (hl i)]⟩
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
    · refine ⟨(l i : ℂ), Module.End.hasEigenvalue_of_hasEigenvector
        (x := T (b i) + (l i : ℂ) • b i) ⟨Module.End.mem_eigenspace_iff.mpr ?_, h0⟩,
        by simp [abs_of_nonneg (hl i)]⟩
      have h1 := hT i
      rw [pow_two, Module.End.mul_apply] at h1
      rw [map_add, map_smul, h1]
      push_cast
      module

/-- **Gap on the torus.** Let `n` and `m` be even, `h = e^{2iα}` and `h' = e^{2iβ}`. The smallest
absolute value of an eigenvalue of `D` is `2 √(sin²(2δ/n) + sin²(2δ'/m))`, where `δ` is the distance
from `α - πn/4` to `πℤ` and `δ'` the distance from `β - πm/4` to `πℤ`. For a real weight it is
`2 √(a² + b²)`, where `a = 0` if `h = (-1)^{n/2}` and `a = sin(π/n)` otherwise, and `b = 0` if
`h' = (-1)^{m/2}` and `b = sin(π/m)` otherwise. -/
theorem torus_gap [NeZero n] [NeZero m] (s : TorusFluxWeight n m) (hn : Even n) (hm : Even m) :
    (∀ α β : ℝ, rowHol n s.hor 0 = Complex.exp (2 * α * Complex.I) →
      colHol m s.ver = Complex.exp (2 * β * Complex.I) →
      IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖}
        (2 * √(Real.sin (phaseDist (n / 2) α / (n / 2 : ℕ)) ^ 2 +
          Real.sin (phaseDist (m / 2) β / (m / 2 : ℕ)) ^ 2))) ∧
    (IsRealSign s.hor s.ver →
      IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖}
        (2 * √((if rowHol n s.hor 0 = (-1) ^ (n / 2) then 0 else Real.sin (π / n)) ^ 2 +
          (if colHol m s.ver = (-1) ^ (m / 2) then 0 else Real.sin (π / m)) ^ 2))) := by
  have hnm : Even (n * m) := hn.mul_right m
  obtain ⟨N, rfl⟩ := hn.two_dvd
  obtain ⟨M, rfl⟩ := hm.two_dvd
  have : NeZero N := ⟨by rintro rfl; exact NeZero.ne (2 * 0) rfl⟩
  have : NeZero M := ⟨by rintro rfl; exact NeZero.ne (2 * 0) rfl⟩
  rw [Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
  have main : ∀ α β : ℝ, rowHol (2 * N) s.hor 0 = Complex.exp (2 * α * Complex.I) →
      colHol (2 * M) s.ver = Complex.exp (2 * β * Complex.I) →
      IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖}
        (2 * √(Real.sin (phaseDist N α / N) ^ 2 + Real.sin (phaseDist M β / M) ^ 2)) := by
    intro α β hα hβ
    obtain ⟨μ, Φ, -, -, hD⟩ := torus_exists_unitary s hnm hα hβ
    obtain ⟨b, hb⟩ := exists_basis_torus N M α β
    let l : (Σ _ : Fin (2 * M), Fin (2 * N)) → ℝ := fun p =>
      2 * √(Real.cos (phi N α p.2) ^ 2 + Real.cos (phi M β p.1) ^ 2)
    have hT : ∀ p, (s.D ^ 2) (b.map Φ p) = ((l p ^ 2 : ℝ) : ℂ) • b.map Φ p := by
      intro p
      rw [Module.Basis.map_apply, pow_two, Module.End.mul_apply, hD, hD, ← map_smul]
      congr 1
      apply Subtype.ext
      change hop (refHor _) (refVer _) (hop (refHor _) (refVer _) (b p : ℤ → ℤ → ℂ)) = _
      rw [hb, torusMode_sq hn, Submodule.coe_smul, hb]
      congr 2
      simp only [l]
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have key := abs_eigenvalues_of_sq (b.map Φ) s.D l (fun p => by positivity) hT
    constructor
    · rw [Set.mem_ofPred_eq, key]
      obtain ⟨i, hi, e1⟩ := gapB_attained (m := N) α
      obtain ⟨j, hj, e2⟩ := gapB_attained (m := M) β
      exact ⟨⟨⟨j, hj⟩, ⟨i, hi⟩⟩, by simp only [l]; rw [e1, e2]⟩
    · intro r hr
      rw [Set.mem_ofPred_eq, key] at hr
      obtain ⟨p, rfl⟩ := hr
      have e1 := gapB_le (m := N) α p.2
      have e2 := gapB_le (m := M) β p.1
      simp only [l]
      gcongr
  refine ⟨main, fun hs => ?_⟩
  obtain ⟨α, hα, hA⟩ := half_phase_gap (N := N) (h := rowHol (2 * N) s.hor 0)
    (prod_mem_phaseGroup (S := signs) inferInstance (fun i => (hs i 0).1) (2 * N))
  obtain ⟨β, hβ, hB⟩ := half_phase_gap (N := M) (h := colHol (2 * M) s.ver)
    (prod_mem_phaseGroup (S := signs) inferInstance (fun i => (hs 0 i).2) (2 * M))
  rw [← hA, ← hB]
  exact main α β hα hβ

end TorusSpectrum

end D5.S3.LatticeGauge.KleinGrid.TorusModes
