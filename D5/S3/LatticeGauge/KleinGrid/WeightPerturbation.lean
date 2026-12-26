/- GID: D5/S3/LatticeGauge/KleinGrid/WeightPerturbation
   generality: G
   mirror-B: D5/B/S3/LatticeGauge/KleinGrid/WeightPerturbation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zero modes on Klein-bottle grids disappear generically and under dimerisation. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.HoppingOperator
import D5.S3.LatticeGauge.KleinGrid.GaugeForm
import D5.S3.LatticeGauge.KleinGrid.WeightClasses
import D5.S3.LatticeGauge.KleinGrid.TwistedModes
import D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
import D5.S3.LatticeGauge.KleinGrid.TorusModes
import D5.S3.LatticeGauge.KleinGrid.ChiralIndex

/-!
# Zero modes are not protected

The index of a hopping operator on an even Klein-bottle grid is zero, so nothing prevents its zero
modes from disappearing under a change of the weights. This file shows that they do.

* `klein_generic_invertible`: the real weights form a real vector space with one coordinate for each
  of the `2 n m` edges. The determinant of `D` is a polynomial in them. It is not the zero
  polynomial because some real weight has an invertible operator: for even `n` a real flux-`π`
  weight, for odd `n` the weight with `1` on the horizontal and `0` on the vertical edges.
* `klein_dimerised_gap`: let `m` be even. In a flux-`π` weight multiply the vertical edges between
  the rows `v` and `v + 1` by `1 + d (-1)^v`. The square of the operator is still diagonal in the
  trigonometric modes, now with entries `4 cos² θ + 4 d² + 4 (1 - d²) cos² φ_k`. Starting from a
  flux-`π` weight with zero modes one gets a gap of exactly `2 min (|d|, 1)` for every real `d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset ComplexConjugate
open scoped Real

namespace D5.S3.LatticeGauge.KleinGrid.WeightPerturbation

open HoppingOperator GaugeForm WeightClasses TwistedModes KleinZeroModes TorusModes ChiralIndex
open private sgn_add_one sgn_sub_one sgn_mul_self sgn_conj sgn_add_even
  from D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open private colHol_norm hop_gauge klein_exists_gauge from D5.S3.LatticeGauge.KleinGrid.GaugeForm
open private klein_rowHol_sign from D5.S3.LatticeGauge.KleinGrid.WeightClasses
open private eq_zero_of_box halfMode_lap exists_basis_klein expMode_lap mem_theta
  from D5.S3.LatticeGauge.KleinGrid.TwistedModes
open private klein_singular_iff from D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
open private abs_eigenvalues_of_sq from D5.S3.LatticeGauge.KleinGrid.TorusModes
open private exists_nonsingular_klein from D5.S3.LatticeGauge.KleinGrid.ChiralIndex

section Unprotected

variable {n m : ℕ}

/-- All edge weights are real. -/
def IsRealWeight (s : KleinWeight n m) : Prop :=
  ∀ u v, (s.hor u v).im = 0 ∧ (s.ver u v).im = 0

/-- The real parts of the weights of the `2 n m` edges `(u,v) → (u+1,v)` (left summand) and
`(u,v) → (u,v+1)` (right summand), `0 ≤ u < n`, `0 ≤ v < m`. -/
def edgeCoord (s : KleinWeight n m) : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℝ :=
  Sum.elim (fun p => (s.hor (p.1 : ℕ) (p.2 : ℕ)).re) fun p => (s.ver (p.1 : ℕ) (p.2 : ℕ)).re

private def boxIdx (n : ℕ) [NeZero n] (u : ℤ) : Fin n :=
  ⟨(u % n).toNat, by
    have h0 : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have h1 := Int.emod_nonneg u h0
    have h2 := Int.emod_lt_of_pos u (b := n) (by have := NeZero.pos n; omega)
    omega⟩

private lemma boxIdx_congr (n : ℕ) [NeZero n] {u u' : ℤ} (h : u % n = u' % n) :
    boxIdx n u = boxIdx n u' := by
  unfold boxIdx; simp only [h]

private lemma boxIdx_cast (n : ℕ) [NeZero n] (i : Fin n) : boxIdx n ((i : ℕ) : ℤ) = i := by
  apply Fin.ext
  change (((i : ℕ) : ℤ) % n).toNat = i
  rw [← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt i.2]

/-- The extension of a function on the box to the function on `ℤ²` invariant under `(u,v) ↦ (u+n,v)`
and `(u,v) ↦ (c-u,v+m)`. -/
private def boxExt [NeZero n] [NeZero m] (c : ℤ) (x : Fin n × Fin m → ℝ) (u v : ℤ) : ℝ :=
  x (boxIdx n (if Even (v / m) then u else c - u), boxIdx m v)

private lemma boxExt_t [NeZero n] [NeZero m] (c : ℤ) (x : Fin n × Fin m → ℝ) (u v : ℤ) :
    boxExt c x (u + n) v = boxExt c x u v := by
  unfold boxExt
  congr 2
  apply boxIdx_congr
  split_ifs
  · simp
  · rw [show c - (u + (n : ℤ)) = c - u + n * (-1) by ring, Int.add_mul_emod_self_left]

private lemma boxExt_g [NeZero n] [NeZero m] (c : ℤ) (x : Fin n × Fin m → ℝ) (u v : ℤ) :
    boxExt c x (c - u) (v + m) = boxExt c x u v := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have h1 : (v + m) / (m : ℤ) = v / m + 1 := by
    rw [show v + (m : ℤ) = v + 1 * m by ring, Int.add_mul_ediv_right _ _ hm]
  unfold boxExt
  rw [h1, boxIdx_congr m (u := v + m) (u' := v) (by simp)]
  congr 2
  have h2 : Even (v / (m : ℤ) + 1) ↔ ¬ Even (v / (m : ℤ)) := Int.even_add_one
  by_cases h : Even (v / (m : ℤ))
  · simp only [h2, h, not_true_eq_false, ite_true, ite_false, sub_sub_cancel]
  · simp only [h2, h, not_false_eq_true, ite_true, ite_false]

private lemma boxExt_box [NeZero n] [NeZero m] (c : ℤ) (x : Fin n × Fin m → ℝ) (p : Fin n × Fin m) :
    boxExt c x (p.1 : ℕ) (p.2 : ℕ) = x p := by
  unfold boxExt
  have h1 : (((p.2 : ℕ) : ℤ) / (m : ℤ)) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by have := p.2.2; omega)
  rw [h1]
  simp [boxIdx_cast]

/-- The real weight with given edge coordinates. -/
private def realWeight [NeZero n] [NeZero m] (x : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℝ) :
    KleinWeight n m where
  hor u v := boxExt (-1) (fun p => x (Sum.inl p)) u v
  ver u v := boxExt 0 (fun p => x (Sum.inr p)) u v
  hor_t u v := by rw [boxExt_t]
  ver_t u v := by rw [boxExt_t]
  hor_g u v := by rw [show -u - 1 = -1 - u by ring, boxExt_g, Complex.conj_ofReal]
  ver_g u v := by rw [show -u = 0 - u by ring, boxExt_g]

private lemma realWeight_coord [NeZero n] [NeZero m]
    (x : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℝ) : edgeCoord (realWeight x) = x := by
  ext p
  rcases p with p | p
  · exact boxExt_box _ (fun p => x (Sum.inl p)) p
  · exact boxExt_box _ (fun p => x (Sum.inr p)) p

private lemma weight_ext {s s' : KleinWeight n m} (h1 : s.hor = s'.hor) (h2 : s.ver = s'.ver) :
    s = s' := by
  cases s; cases s'; simp only at h1 h2; subst h1 h2; rfl

private lemma edgeCoord_injective [NeZero n] [NeZero m] {s s' : KleinWeight n m} (hs : IsRealWeight
    s)
    (hs' : IsRealWeight s') (h : edgeCoord s = edgeCoord s') : s = s' := by
  have hc : ∀ z : ℂ, z.im = 0 → conj z = z := fun z hz => Complex.conj_eq_iff_im.mpr hz
  apply weight_ext
  · ext u v
    have := eq_zero_of_box (n := n) (m := m) (h := 1) (κ := 1) (fun u => -u - 1) (fun u => by ring)
      (f := fun u v => s.hor u v - s'.hor u v) (fun u v => by rw [s.hor_t, s'.hor_t, one_mul])
      (fun u v => by
        rw [s.hor_g, s'.hor_g, hc _ (hs u v).1, hc _ (hs' u v).1, one_mul])
      (fun u v hu hv => by
        have := congrFun h (Sum.inl (⟨u, hu⟩, ⟨v, hv⟩))
        apply sub_eq_zero.mpr
        apply Complex.ext
        · exact this
        · rw [(hs u v).1, (hs' u v).1]) u v
    exact sub_eq_zero.mp this
  · ext u v
    have := eq_zero_of_box (n := n) (m := m) (h := 1) (κ := 1) (fun u => -u) (fun u => by ring)
      (f := fun u v => s.ver u v - s'.ver u v) (fun u v => by rw [s.ver_t, s'.ver_t, one_mul])
      (fun u v => by rw [s.ver_g, s'.ver_g, one_mul])
      (fun u v hu hv => by
        have := congrFun h (Sum.inr (⟨u, hu⟩, ⟨v, hv⟩))
        apply sub_eq_zero.mpr
        apply Complex.ext
        · exact this
        · rw [(hs u v).2, (hs' u v).2]) u v
    exact sub_eq_zero.mp this

private lemma realWeight_isReal [NeZero n] [NeZero m]
    (x : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℝ) : IsRealWeight (realWeight x) :=
  fun _ _ => ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩

private lemma klein_real_weight_coordinates (n m : ℕ) [NeZero n] [NeZero m] :
    Function.Bijective fun s : {s : KleinWeight n m // IsRealWeight s} => edgeCoord s.1 :=
  ⟨fun s s' h => Subtype.ext (edgeCoord_injective s.2 s'.2 h),
    fun x => ⟨⟨realWeight x, realWeight_isReal x⟩, realWeight_coord x⟩⟩

private noncomputable def realOp (n m : ℕ) [NeZero n] [NeZero m] :
    ((Fin n × Fin m) ⊕ (Fin n × Fin m) → ℝ) →ₗ[ℝ] Module.End ℝ (kleinSpace n m 1 1) where
  toFun x := (realWeight x).D.restrictScalars ℝ
  map_add' x y := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    ext u v
    change hop _ _ (f : ℤ → ℤ → ℂ) u v = hop _ _ (f : ℤ → ℤ → ℂ) u v + hop _ _ (f : ℤ → ℤ → ℂ) u v
    simp only [hop, LinearMap.coe_mk, AddHom.coe_mk, realWeight, boxExt, Pi.add_apply,
      Complex.ofReal_add, map_add]
    ring
  map_smul' c x := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    ext u v
    change hop _ _ (f : ℤ → ℤ → ℂ) u v = (c : ℂ) * hop _ _ (f : ℤ → ℤ → ℂ) u v
    simp only [hop, LinearMap.coe_mk, AddHom.coe_mk, realWeight, boxExt, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    ring

private lemma isUnit_iff_coeff {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (T : Module.End ℂ W) : (T.restrictScalars ℝ).charpoly.coeff 0 ≠ 0 ↔ IsUnit T := by
  have h1 : IsUnit T ↔ IsUnit (T.restrictScalars ℝ) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot,
      LinearMap.ker_eq_bot]
    rfl
  rw [h1, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, LinearMap.det_eq_sign_charpoly_coeff]
  simp

/-- The real weight with `1` on the horizontal and `0` on the vertical edges. -/
private def horWeight (n m : ℕ) : KleinWeight n m where
  hor _ _ := 1
  ver _ _ := 0
  hor_t _ _ := rfl
  ver_t _ _ := rfl
  hor_g _ _ := (map_one _).symm
  ver_g _ _ := rfl

private lemma horWeight_ker (hn : Odd n) : LinearMap.ker (horWeight n m).D = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  have h0 : ∀ u v, (f : ℤ → ℤ → ℂ) (u + 1) v + (f : ℤ → ℤ → ℂ) (u - 1) v = 0 := by
    intro u v
    have h1 := congrFun (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hf)) u) v
    change hop (fun _ _ => 1) (fun _ _ => 0) (f : ℤ → ℤ → ℂ) u v = 0 at h1
    simpa [hop] using h1
  have h2 : ∀ u v, (f : ℤ → ℤ → ℂ) (u + 2) v = -(f : ℤ → ℤ → ℂ) u v := by
    intro u v
    have h3 := h0 (u + 1) v
    rw [add_sub_cancel_right, show u + 1 + 1 = u + 2 by ring] at h3
    linear_combination h3
  have h4 : ∀ (k : ℕ) u v, (f : ℤ → ℤ → ℂ) (u + 2 * k) v = (-1) ^ k * (f : ℤ → ℤ → ℂ) u v := by
    intro k u v
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show u + 2 * ((k + 1 : ℕ) : ℤ) = u + 2 * k + 2 by push_cast; ring, h2, ih]; ring
  apply (Submodule.mem_bot ℂ).mpr
  apply Subtype.ext
  ext u v
  have h5 := h4 n u v
  rw [hn.neg_one_pow, show u + 2 * (n : ℤ) = u + n + n by ring, f.2.1, f.2.1] at h5
  change (f : ℤ → ℤ → ℂ) u v = 0
  linear_combination h5 / 2

private lemma exists_real_nonsingular [NeZero n] [NeZero m] :
    ∃ s : KleinWeight n m, IsRealWeight s ∧ LinearMap.ker s.D = ⊥ := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨s, h1, h2⟩ := exists_nonsingular_klein (n := n) (m := m) (hn.mul_right m)
    refine ⟨s.toKleinWeight, fun u v => ?_, h2⟩
    obtain ⟨h3, h4⟩ := h1 u v
    constructor
    · rcases h3 with h | h <;> rw [h] <;> simp
    · rcases h4 with h | h <;> rw [h] <;> simp
  · exact ⟨horWeight n m, fun _ _ => by simp [horWeight], horWeight_ker hn⟩

/-- **Generic invertibility.** The real edge weights on `K_{n,m}` have `2 n m` free coordinates, one
for each edge. There is a nonzero polynomial in these coordinates such that the operator `D` of a
real weight is invertible exactly if the polynomial does not vanish at the weight. -/
theorem klein_generic_invertible [NeZero n] [NeZero m] :
    (Function.Bijective fun s : {s : KleinWeight n m // IsRealWeight s} => edgeCoord s.1) ∧
    ∃ p : MvPolynomial ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ, p ≠ 0 ∧
      ∀ s : KleinWeight n m,
        IsRealWeight s → (MvPolynomial.eval (edgeCoord s) p ≠ 0 ↔ IsUnit s.D) := by
  classical
  have key : ∀ s : KleinWeight n m, IsRealWeight s → (MvPolynomial.eval (edgeCoord s)
      (((realOp n m).polyCharpoly (Pi.basisFun ℝ _)).coeff 0) ≠ 0 ↔ IsUnit s.D) := by
    intro s hs
    have h1 := LinearMap.polyCharpoly_coeff_eval (realOp n m) (Pi.basisFun ℝ _) (edgeCoord s) 0
    have h2 : (Pi.basisFun ℝ ((Fin n × Fin m) ⊕ (Fin n × Fin m))).repr (edgeCoord s) =
        Finsupp.equivFunOnFinite.symm (edgeCoord s) := by ext; simp
    have h3 : s = realWeight (edgeCoord s) :=
      edgeCoord_injective hs (realWeight_isReal _) (realWeight_coord _).symm
    have h4 : realOp n m (edgeCoord s) = s.D.restrictScalars ℝ := by
      change (realWeight (edgeCoord s)).D.restrictScalars ℝ = _
      rw [← h3]
    rw [h4, h2] at h1
    rw [← isUnit_iff_coeff, ← h1]
    rfl
  refine ⟨klein_real_weight_coordinates n m, _, ?_, key⟩
  obtain ⟨s, hs, h2⟩ := exists_real_nonsingular (n := n) (m := m)
  intro h0
  have h3 := (key s hs).mpr ((LinearMap.isUnit_iff_ker_eq_bot _).mpr h2)
  rw [h0, map_zero] at h3
  exact h3 rfl

/-- The weight in which the vertical edges between the rows `v` and `v+1` are multiplied by
`1 + d (-1)^v`. -/
noncomputable def dimerise (s : KleinWeight n m) (hm : Even m) (d : ℝ) :
    KleinWeight n m where
  hor := s.hor
  ver u v := (1 + d * (-1) ^ v) * s.ver u v
  hor_t := s.hor_t
  ver_t u v := by rw [s.ver_t]
  hor_g := s.hor_g
  ver_g u v := by rw [s.ver_g, sgn_add_even hm]

private lemma dimHop (hn : Even n) (d : ℝ) (f : ℤ → ℤ → ℂ) (u v : ℤ) :
    hop (refHor n) (fun u v => (1 + d * (-1) ^ v) * refVer n u v) f u v =
      f (u + 1) v + f (u - 1) v +
        (-1) ^ u * ((1 + d * (-1) ^ v) * f u (v + 1) + (1 - d * (-1) ^ v) * f u (v - 1)) := by
  simp only [hop, refHor, refVer, hn, ite_true, LinearMap.coe_mk, AddHom.coe_mk, map_one, map_mul,
    map_add, map_neg, sgn_conj, Complex.conj_ofReal, sgn_sub_one]
  ring

private lemma dim_algebra (a b d σ ε H0 Hp Hm E0 Ep Em Epp Emm : ℂ) (h1 : Hp + Hm = 2 * a * H0)
    (hσ : σ * σ = 1) (hε : ε * ε = 1) (e0 : Ep + Em = 2 * b * E0) (ep : Epp + E0 = 2 * b * Ep)
    (em : E0 + Emm = 2 * b * Em) :
    (2 * a * Hp * E0 + -σ * Hp * ((1 + d * ε) * Ep + (1 - d * ε) * Em)) +
      (2 * a * Hm * E0 + -σ * Hm * ((1 + d * ε) * Ep + (1 - d * ε) * Em)) +
      σ * ((1 + d * ε) * (2 * a * H0 * Ep + σ * H0 * ((1 + d * -ε) * Epp + (1 - d * -ε) * E0)) +
        (1 - d * ε) * (2 * a * H0 * Em + σ * H0 * ((1 + d * -ε) * E0 + (1 - d * -ε) * Emm))) =
      (4 * a ^ 2 + 4 * d ^ 2 + 4 * (1 - d ^ 2) * b ^ 2) * (H0 * E0) := by
  linear_combination (2 * a * E0 - σ * ((1 + d * ε) * Ep + (1 - d * ε) * Em)) * h1 +
    H0 * ((1 - d ^ 2 * ε ^ 2) * (Epp + Emm) + (2 + 2 * d ^ 2 * ε ^ 2) * E0) * hσ +
    H0 * d ^ 2 * (2 * E0 - Epp - Emm) * hε + H0 * (1 - d ^ 2) * (ep + em + 2 * b * e0)

private lemma dimHop_sq (hn : Even n) (d α : ℝ) (k : ℕ) (θ : ℝ) :
    hop (refHor n) (fun u v => (1 + d * (-1) ^ v) * refVer n u v)
      (hop (refHor n) (fun u v => (1 + d * (-1) ^ v) * refVer n u v) (kleinMode m α k θ)) =
      ((4 * Real.cos θ ^ 2 + 4 * d ^ 2 + 4 * (1 - d ^ 2) * Real.cos (phi m α k) ^ 2 : ℝ) : ℂ) •
        kleinMode m α k θ := by
  let E : ℤ → ℂ := fun v => Complex.exp (phi m α k * v * Complex.I)
  have hE : ∀ v, E (v + 1) + E (v - 1) = 2 * (Real.cos (phi m α k) : ℂ) * E v := by
    intro v; have := expMode_lap (phi m α k) v; rw [Complex.ofReal_mul,
      Complex.ofReal_ofNat] at this
    exact this
  have hH : ∀ u, halfMode k θ (u + 1) + halfMode k θ (u - 1) =
      2 * (Real.cos θ : ℂ) * halfMode k θ u := by
    intro u; have := halfMode_lap k θ u; rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at this
    exact this
  have h1 : hop (refHor n) (fun u v => (1 + d * (-1) ^ v) * refVer n u v) (kleinMode m α k θ) =
      fun u v => 2 * (Real.cos θ : ℂ) * halfMode k θ u * E v +
        (-1) ^ u * halfMode k θ u *
          ((1 + d * (-1) ^ v) * E (v + 1) + (1 - d * (-1) ^ v) * E (v - 1)) := by
    ext u v
    rw [dimHop hn]
    change halfMode k θ (u + 1) * E v + halfMode k θ (u - 1) * E v + (-1) ^ u *
      ((1 + d * (-1) ^ v) * (halfMode k θ u * E (v + 1)) +
        (1 - d * (-1) ^ v) * (halfMode k θ u * E (v - 1))) = _
    linear_combination E v * hH u
  ext u v
  rw [h1, dimHop hn]
  have e0 := hE v
  have ep := hE (v + 1)
  have em := hE (v - 1)
  rw [add_sub_cancel_right] at ep
  rw [sub_add_cancel] at em
  simp only [sgn_add_one, sgn_sub_one, add_sub_cancel_right, sub_add_cancel]
  rw [dim_algebra _ (Real.cos (phi m α k)) _ _ _ _ _ _ _ _ _ _ _ (hH u) (sgn_mul_self u)
    (sgn_mul_self v)
    e0 ep em]
  simp only [Pi.smul_apply, smul_eq_mul, kleinMode, E]
  push_cast
  ring

/-- **Dimerisation.** If in a singular `D` of a flux-`π` weight (with `m` even) the vertical edges
between the rows `v` and `v+1` are multiplied by `1 + d (-1)^v`, the smallest absolute eigenvalue
becomes exactly `2 min (|d|, 1)`, for every real `d`. -/
theorem klein_dimerised_gap [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (hm : Even m)
    (hs : LinearMap.ker s.D ≠ ⊥) (d : ℝ) :
    IsLeast {r : ℝ | ∃ ν : ℂ,
      (dimerise s.toKleinWeight hm d).D.HasEigenvalue ν ∧ r = ‖ν‖} (2 * min |d| 1) := by
  have hnm : Even (n * m) := hm.mul_left n
  obtain ⟨hn, hh, hκ⟩ := (klein_singular_iff s hnm).mp hs
  rw [hm.neg_one_pow] at hκ
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hθ : ∀ k, π / 2 ∈ theta n (rowHol n s.hor 0) k := by
    intro k
    rw [mem_theta, hh]
    constructor
    · split_ifs <;> constructor <;> linarith [Real.pi_pos]
    · obtain ⟨j, hj⟩ := hn
      rw [show n / 2 = j by omega, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
      congr 1; rw [hj]; push_cast; ring
  -- a phase `α` of the column holonomy, a mode with `cos² φ = 1` and a mode with `cos φ = 0`
  obtain ⟨α, hα, ⟨k₁, hk₁⟩, k₀, hk₀⟩ : ∃ α : ℝ, colHol m s.ver = Complex.exp (α * Complex.I) ∧
      (∃ k : Fin (2 * m), Real.cos (phi m α k) ^ 2 = 1) ∧
      ∃ k : Fin (2 * m), Real.cos (phi m α k) = 0 := by
    have hm1 := NeZero.pos m
    obtain ⟨j, hj⟩ := hm
    have hj0 : (j : ℝ) ≠ 0 := by rintro h0; apply hm0; rw [hj]; push_cast; rw [h0]; ring
    have hmj : (m : ℝ) = j + j := by rw [hj]; push_cast; ring
    rcases sq_eq_one_iff.mp hκ with h | h
    · refine ⟨0, by simp [h], ⟨⟨0, by omega⟩, by simp [phi]⟩, ⟨j, by omega⟩, ?_⟩
      rw [show phi m 0 j = π / 2 by unfold phi; rw [hmj]; field_simp; ring, Real.cos_pi_div_two]
    · refine ⟨π, by simp [h], ⟨⟨2 * m - 1, by omega⟩, ?_⟩, ⟨j - 1, by omega⟩, ?_⟩
      · rw [show phi m π (2 * m - 1 : ℕ) = 2 * π by
          unfold phi; rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring]
        simp
      · rw [show phi m π (j - 1 : ℕ) = π / 2 by
          unfold phi; rw [Nat.cast_sub (by omega), hmj]; push_cast; field_simp; ring,
          Real.cos_pi_div_two]
  obtain ⟨μ, Φ, hμ, hΦ, hg⟩ := klein_exists_gauge s hnm rfl hα
  obtain ⟨b, hb⟩ := exists_basis_klein n m (klein_rowHol_sign s hnm) α
  let l : (Σ k : Fin (2 * m), theta n (rowHol n s.hor 0) k) → ℝ := fun p =>
    2 * √(Real.cos p.2 ^ 2 + (d ^ 2 + (1 - d ^ 2) * Real.cos (phi m α p.1) ^ 2))
  -- the last two terms are a convex combination of `d²` and `1`
  have hlow : ∀ x : ℝ, min |d| 1 ^ 2 ≤ d ^ 2 + (1 - d ^ 2) * Real.cos x ^ 2 := by
    intro x
    have h0 : 0 ≤ min |d| 1 := le_min (abs_nonneg d) zero_le_one
    have h1 : min |d| 1 ^ 2 ≤ d ^ 2 := by
      rw [← sq_abs d]; exact pow_le_pow_left₀ h0 (min_le_left _ _) 2
    have h2 : min |d| 1 ^ 2 ≤ 1 := pow_le_one₀ h0 (min_le_right _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (Real.cos_sq_le_one x)),
      mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (Real.cos x))]
  have hl : ∀ p, l p ^ 2 = 4 * Real.cos p.2 ^ 2 + 4 * d ^ 2 +
      4 * (1 - d ^ 2) * Real.cos (phi m α p.1) ^ 2 := by
    intro p
    simp only [l]
    have := (sq_nonneg _).trans (hlow (phi m α p.1))
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hg' : IsGauge μ (refHor n) (fun u v => (1 + d * (-1) ^ v) * refVer n u v) s.hor
      (fun u v => (1 + d * (-1) ^ v) * s.ver u v) := by
    intro u v
    refine ⟨(hg u v).1, ?_⟩
    beta_reduce
    rw [(hg u v).2]; ring
  have hT : ∀ p, ((dimerise s.toKleinWeight hm d).D ^ 2) (b.map Φ p) =
    ((l p ^ 2 : ℝ) : ℂ) • b.map Φ p := by
    intro p
    have e : ((b.map Φ p : kleinSpace n m 1 1) : ℤ → ℤ → ℂ) =
        fun u v => μ u v * kleinMode m α p.1 p.2 u v := by
      rw [Module.Basis.map_apply, ← hb p]; ext u v; exact hΦ (b p) u v
    apply Subtype.ext
    rw [pow_two, Module.End.mul_apply, Submodule.coe_smul]
    change hop s.hor (fun u v => (1 + d * (-1) ^ v) * s.ver u v)
      (hop s.hor (fun u v => (1 + d * (-1) ^ v) * s.ver u v)
        ((b.map Φ p : kleinSpace n m 1 1) : ℤ → ℤ → ℂ)) = _
    rw [e, hop_gauge hg' hμ, hop_gauge hg' hμ, dimHop_sq hn, hl]
    ext u v
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have key := abs_eigenvalues_of_sq (b.map Φ) (dimerise s.toKleinWeight hm d).D l (fun p => by
    positivity) hT
  constructor
  · rw [Set.mem_ofPred_eq, key]
    rcases le_total |d| 1 with hd | hd
    · refine ⟨⟨k₀, ⟨π / 2, hθ k₀⟩⟩, ?_⟩
      simp only [l]
      rw [hk₀, Real.cos_pi_div_two, min_eq_left hd]
      simp [Real.sqrt_sq_eq_abs]
    · refine ⟨⟨k₁, ⟨π / 2, hθ k₁⟩⟩, ?_⟩
      simp only [l]
      rw [hk₁, Real.cos_pi_div_two, min_eq_right hd]
      norm_num
  · intro r hr
    rw [Set.mem_ofPred_eq, key] at hr
    obtain ⟨p, rfl⟩ := hr
    have h1 := Real.le_sqrt_of_sq_le ((hlow (phi m α p.1)).trans
      (le_add_of_nonneg_left (sq_nonneg (Real.cos (p.2 : ℝ)))))
    simp only [l]
    linarith

end Unprotected

end D5.S3.LatticeGauge.KleinGrid.WeightPerturbation
