/- GID: D5/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable
   generality: G
   mirror-B: D5/B/S3/Quantum/Foundation/PhaseRigidity/PhaseChainObservable
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact attainable losses of adjacent balanced phase tests. -/
import D5.S3.Quantum.Foundation.RayPhaseRigidity
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic

/-!
# Exact range of adjacent balanced-ray failure

Source: Quantum Geometry §1.3, issue #44385. The matching classical cosine
minimum is given by Rastelli, Pop and Hekking, Phys. Rev. B 87, 174513,
equations (5)–(8). Alternating signs and interpolation give the full
fixed-endpoint range for the ray observable.

admission_basis: escape-witness
proof_shape: phase_chain_image: content
proof_shape: balanced_failure_of_coordinate_tests: content
proof_shape: sharp_budget_attainment: content
escape_witness: phase_chain_image constructs the two extremal chains and
realizes each intermediate value along a path with the endpoints fixed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate Real
open Set

namespace D5.S3.Quantum.Foundation.PhaseChainObservable

/-- Failure probability for the balanced ray on two diagonal coordinates.
The overlap of the normalized input and its image is the mean of the phases. -/
def balancedFailure (a b : Circle) : ℝ :=
  1 - Complex.normSq (((a : ℂ) + (b : ℂ)) / 2)

/-- Total failure across the adjacent balanced rays. -/
def energy {N : ℕ} (z : Fin (N + 1) → Circle) : ℝ :=
  ∑ j : Fin N, balancedFailure (z j.castSucc) (z j.succ)

/-- The principal angle of the two unit phases in the real plane. -/
def principalAngle (a b : Circle) : ℝ :=
  InnerProductGeometry.angle (a : ℂ) (b : ℂ)

/-- The total failure of equal phase increments across N edges. -/
def equalStepCost (N : ℕ) (t : ℝ) : ℝ :=
  (N : ℝ) * Real.sin (t / (2 * N)) ^ 2

private theorem balancedFailure_chord (a b : Circle) :
    balancedFailure a b = ‖(a : ℂ) - (b : ℂ)‖ ^ 2 / 4 := by
  rw [balancedFailure, Complex.normSq_div, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add, Complex.normSq_sub]
  norm_num [Circle.normSq_coe]
  ring

open Matrix in
/-- One minus the squared overlap for the sum of the two coordinate vectors divided by
`√2`. This is the normalized balanced-ray failure probability when `A` is unitary
and `i ≠ j`. -/
def balancedRayFailure {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (i j : Fin (N + 1)) : ℝ :=
  let r : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹
  let ψ := Pi.single i r + Pi.single j r
  1 - Complex.normSq (star ψ ⬝ᵥ (A *ᵥ ψ))

open Matrix RayPhaseRigidity in
/-- Exact coordinate tests determine unit phases and the adjacent-ray failure law. -/
theorem balanced_failure_of_coordinate_tests {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ)
    (hcoord : ∀ i, PreservesRay A (Pi.single i 1)) :
    ∃ z : Fin (N + 1) → Circle, A = Matrix.diagonal (fun i => (z i : ℂ)) ∧
      ∀ i j, i ≠ j →
        balancedRayFailure A i j = balancedFailure (z i) (z j) ∧
        balancedFailure (z i) (z j) = ‖(z i : ℂ) - (z j : ℂ)‖ ^ 2 / 4 := by
  have hoff (i j : Fin (N + 1)) (hij : i ≠ j) : A i j = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hcoord j)
    simpa [Matrix.mulVec_single_one, Pi.single_apply, hij, Ne.symm hij]
      using (congrFun hc i).symm
  have hd : A = Matrix.diagonal (fun i => A i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hoff i j hij, hij]
  have hu (i : Fin (N + 1)) : ‖A i i‖ = 1 := by
    have hunit := Matrix.mem_unitaryGroup_iff'.mp hA
    have hcol : (star A * A) i i = 1 := by simpa using congrFun (congrFun hunit i) i
    have hp : star (A i i) * A i i = 1 := by
      calc
        _ = (star A * A) i i := by
          rw [Matrix.mul_apply]
          symm
          apply Finset.sum_eq_single i
          · intro k _ hki
            simp [hoff k i hki]
          · simp
        _ = 1 := hcol
    have hn := congrArg norm hp
    simp only [norm_mul, norm_star, norm_one] at hn
    nlinarith [norm_nonneg (A i i)]
  let z : Fin (N + 1) → Circle := fun i => ⟨A i i, mem_sphere_zero_iff_norm.mpr (hu i)⟩
  refine ⟨z, hd, fun i j hij => ⟨?_, balancedFailure_chord _ _⟩⟩
  let r : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹
  have hs : r * r = (2 : ℂ)⁻¹ := by
    have hsq : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [← sq, show r ^ 2 = ((↑(Real.sqrt 2) : ℂ) ^ 2)⁻¹ by
      simp only [r, inv_pow], hsq]
  have hr : star r = r := by simp [r]
  unfold balancedRayFailure balancedFailure
  apply congrArg (fun q : ℂ => 1 - Complex.normSq q)
  change star (Pi.single i r + Pi.single j r) ⬝ᵥ
      (A *ᵥ (Pi.single i r + Pi.single j r)) = ((z i : ℂ) + (z j : ℂ)) / 2
  have hdiag : A = Matrix.diagonal (fun i => (z i : ℂ)) := hd
  simp only [star_add, Pi.star_single, hr, add_dotProduct, single_dotProduct, hdiag,
    Matrix.mulVec_diagonal, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
    Pi.single_eq_of_ne (Ne.symm hij), zero_add, add_zero]
  calc
    _ = ((z i : ℂ) + (z j : ℂ)) * (r * r) := by ring
    _ = _ := by rw [hs, div_eq_mul_inv]

private theorem balancedFailure_cosine (a b : Circle) :
    balancedFailure a b = (1 - (conj (a : ℂ) * (b : ℂ)).re) / 2 := by
  rw [balancedFailure_chord, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Circle.normSq_coe, Circle.normSq_coe]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem principalAngle_arg (a b : Circle) :
    principalAngle a b = |Complex.arg ((b / a : Circle) : ℂ)| := by
  rw [principalAngle, InnerProductGeometry.angle_comm,
    Complex.angle_eq_abs_arg b.coe_ne_zero a.coe_ne_zero]
  rfl

private theorem cos_principalAngle (a b : Circle) :
    Real.cos (principalAngle a b) = (conj (a : ℂ) * (b : ℂ)).re := by
  rw [principalAngle_arg, Real.cos_abs, Complex.cos_arg (b / a).coe_ne_zero,
    Circle.norm_coe, div_one, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, mul_comm]

private theorem angle_le_sum {N : ℕ} (z : Fin (N + 1) → Circle) :
    principalAngle (z 0) (z (Fin.last N)) ≤
      ∑ j : Fin N, principalAngle (z j.castSucc) (z j.succ) := by
  induction N with
  | zero =>
    simp [principalAngle, InnerProductGeometry.angle_self, Circle.coe_ne_zero]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun j => z j.castSucc)
    have ht := InnerProductGeometry.angle_le_angle_add_angle
      (z 0 : ℂ) (z (Fin.last N).castSucc : ℂ) (z (Fin.last (N + 1)) : ℂ)
    exact ht.trans (by
      simpa only [principalAngle, Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last] using
        add_le_add_left h _)

private theorem cosine_jensen {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ π / 2) :
    (∑ i, Real.cos (x i)) ≤ (N : ℝ) * Real.cos ((∑ i, x i) / N) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := strictConcaveOn_cos_Icc.concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : Fin N => (N : ℝ)⁻¹) (p := x)
    (fun _ _ => by positivity)
    (by simp [nsmul_eq_mul, hn])
    (fun i _ => ⟨by linarith [Real.pi_pos, (hx i).1], (hx i).2⟩)
  simp only [smul_eq_mul, ← div_eq_inv_mul, ← Finset.sum_div] at h
  exact (div_le_iff₀ (by exact_mod_cast hN)).mp h |>.trans_eq (mul_comm _ _)

private theorem sum_off_pair {N : ℕ} (x : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    (∑ k, x k) = (∑ k ∈ (Finset.univ.erase i).erase j, x k) + x j + x i := by
  rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
    Finset.sum_erase_add _ _ (Finset.mem_univ _)]

private theorem cosine_sum_le {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i) (ht : (∑ i, x i) ≤ π) :
    (∑ i, Real.cos (x i)) ≤ (N : ℝ) * Real.cos ((∑ i, x i) / N) := by
  by_cases h1 : N = 1
  · subst N
    simp
  by_cases hsmall : ∀ i, x i ≤ π / 2
  · exact cosine_jensen hN x (fun i => ⟨hx i, hsmall i⟩)
  push Not at hsmall
  obtain ⟨i, hi⟩ := hsmall
  have hpair {k : Fin N} (hik : i ≠ k) : x i + x k ≤ π := by
    have hrest : 0 ≤ ∑ l ∈ (Finset.univ.erase i).erase k, x l :=
      Finset.sum_nonneg (fun l _ => hx l)
    rw [sum_off_pair x hik] at ht
    linarith
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  let m := (x i + x j) / 2
  let y := fun k => if k = i ∨ k = j then m else x k
  have hmem (k : Fin N) (hk : k ∈ (Finset.univ.erase i).erase j) :
      y k = x k := by
    simp only [Finset.mem_erase] at hk
    simp [y, hk.1, hk.2.1]
  have hyi : y i = m := by simp [y]
  have hyj : y j = m := by simp [y]
  have hrest : (∑ k ∈ (Finset.univ.erase i).erase j, y k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, x k :=
    Finset.sum_congr rfl hmem
  have hsum : (∑ k, y k) = ∑ k, x k := by
    rw [sum_off_pair y hj.symm, sum_off_pair x hj.symm, hrest, hyi, hyj]
    dsimp [m]
    ring
  have hm : 0 ≤ m ∧ m ≤ π / 2 := by
    dsimp [m]
    constructor <;> linarith [hpair hj.symm, hx i, hx j]
  have hcost : (∑ k, Real.cos (x k)) ≤ ∑ k, Real.cos (y k) := by
    rw [sum_off_pair (fun k => Real.cos (x k)) hj.symm,
      sum_off_pair (fun k => Real.cos (y k)) hj.symm]
    simp only [hyi, hyj]
    have hrestCos : (∑ k ∈ (Finset.univ.erase i).erase j, Real.cos (y k)) =
        ∑ k ∈ (Finset.univ.erase i).erase j, Real.cos (x k) :=
      Finset.sum_congr rfl (fun k hk => congrArg Real.cos (hmem k hk))
    rw [hrestCos]
    have hav : Real.cos (x i) + Real.cos (x j) ≤ 2 * Real.cos m := by
      rw [Real.cos_add_cos]
      exact mul_le_of_le_one_right
        (mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc
          ⟨(by linarith only [Real.pi_pos] : -(π / 2) ≤ 0).trans hm.1, hm.2⟩)) (Real.cos_le_one _)
    linarith
  refine hcost.trans ?_
  rw [← hsum]
  apply cosine_jensen hN y
  intro k
  by_cases hk : k = i ∨ k = j
  · simpa [y, hk] using hm
  · simpa [y, hk] using
      (show 0 ≤ x k ∧ x k ≤ π / 2 from ⟨hx k, by linarith [hpair (Ne.symm (not_or.mp hk).1)]⟩)

private theorem equalStepCost_cosine (N : ℕ) (t : ℝ) :
    equalStepCost N t = (N : ℝ) * ((1 - Real.cos (t / N)) / 2) := by
  unfold equalStepCost
  have h : 2 * (t / (2 * N)) = t / N := by
    by_cases hn : (N : ℝ) = 0
    · simp [hn]
    · field_simp
  rw [← h, Real.cos_two_mul]
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq (t / (2 * N))]

private theorem energy_eq_cosine_sum {N : ℕ} (z : Fin (N + 1) → Circle) :
    energy z = ((N : ℝ) - ∑ j : Fin N,
      Real.cos (principalAngle (z j.castSucc) (z j.succ))) / 2 := by
  simp only [energy, balancedFailure_cosine, cos_principalAngle, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

private theorem minimum_bound {N : ℕ} (hN : 0 < N) (z : Fin (N + 1) → Circle) :
    equalStepCost N (principalAngle (z 0) (z (Fin.last N))) ≤ energy z := by
  let t := principalAngle (z 0) (z (Fin.last N))
  let x : Fin N → ℝ := fun j => principalAngle (z j.castSucc) (z j.succ)
  let S := ∑ j, x j
  have ht : 0 ≤ t := InnerProductGeometry.angle_nonneg _ _
  have htπ : t ≤ π := InnerProductGeometry.angle_le_pi _ _
  have hx (j : Fin N) : 0 ≤ x j := InnerProductGeometry.angle_nonneg _ _
  have hxπ (j : Fin N) : x j ≤ π := InnerProductGeometry.angle_le_pi _ _
  have htS : t ≤ S := angle_le_sum z
  have hS : 0 ≤ S := ht.trans htS
  let y : Fin N → ℝ := fun j => (t / S) * x j
  have hy (j : Fin N) : 0 ≤ y j := mul_nonneg (div_nonneg ht hS) (hx j)
  have hysum : (∑ j, y j) = t := by
    by_cases hzero : S = 0
    · have htz : t = 0 := le_antisymm (hzero ▸ htS) ht
      simp [y, htz]
    · simpa only [y, ← Finset.mul_sum] using div_mul_cancel₀ t hzero
  have hscale : (∑ j, Real.cos (x j)) ≤ ∑ j, Real.cos (y j) := by
    refine Finset.sum_le_sum fun j _ => Real.cos_le_cos_of_nonneg_of_le_pi (hy j) (hxπ j) ?_
    apply mul_le_of_le_one_left (hx j)
    by_cases hzero : S = 0
    · simp [hzero]
    · exact (div_le_one (lt_of_le_of_ne hS (Ne.symm hzero))).mpr htS
  have hj := hscale.trans (cosine_sum_le hN y (fun j => hy j) (hysum.symm ▸ htπ))
  rw [hysum] at hj
  rw [energy_eq_cosine_sum, equalStepCost_cosine]
  change (N : ℝ) * ((1 - Real.cos (t / N)) / 2) ≤
    ((N : ℝ) - ∑ j, Real.cos (x j)) / 2
  linarith

private theorem exists_minimum {N : ℕ} (hN : 0 < N) (a b : Circle) :
    ∃ z : Fin (N + 1) → Circle, z 0 = a ∧ z (Fin.last N) = b ∧
      energy z = equalStepCost N (principalAngle a b) := by
  let t := Complex.arg ((b / a : Circle) : ℂ)
  let d := t / (N : ℝ)
  let z : Fin (N + 1) → Circle := fun j => a * Circle.exp ((j.val : ℝ) * d)
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨z, by simp [z], ?_, ?_⟩
  · have h : (N : ℝ) * d = t := by dsimp [d]; field_simp
    change a * Circle.exp ((N : ℝ) * d) = b
    rw [h, Circle.exp_arg]
    rw [mul_div_left_comm]
    simp
  · have hstep (j : Fin N) :
        z j.succ / z j.castSucc = Circle.exp d := by
      have h : ((j.succ.val : ℕ) : ℝ) * d = (j.val : ℝ) * d + d := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        ring
      simp only [z, h, Fin.val_castSucc, Circle.exp_add]
      rw [← mul_assoc, mul_div_cancel_left]
    have hcos (j : Fin N) :
        Real.cos (principalAngle (z j.castSucc) (z j.succ)) = Real.cos d := by
      rw [cos_principalAngle, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_comm,
        ← div_eq_mul_inv, hstep, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [energy_eq_cosine_sum, equalStepCost_cosine, principalAngle_arg]
    simp only [hcos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change ((N : ℝ) - N * Real.cos d) / 2 =
      (N : ℝ) * ((1 - Real.cos (|t| / N)) / 2)
    have habs : |d| = |t| / N := by
      simp only [d, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ N by positivity)]
    rw [← habs, Real.cos_abs]
    ring

private def alternate {N : ℕ} (z : Fin (N + 1) → Circle) (j : Fin (N + 1)) : Circle :=
  (-(1 : Circle)) ^ j.val * z j

private theorem alternate_first {N : ℕ} (z : Fin (N + 1) → Circle) :
    alternate z 0 = z 0 := by simp [alternate]

private theorem alternate_last {N : ℕ} (z : Fin (N + 1) → Circle) :
    alternate z (Fin.last N) = if Even N then z (Fin.last N) else -z (Fin.last N) := by
  apply Subtype.ext
  by_cases h : Even N
  · simp [alternate, h]
  · have hodd := Nat.not_even_iff_odd.mp h
    simp [alternate, h, hodd.neg_one_pow (α := ℂ)]

private theorem alternate_energy {N : ℕ} (z : Fin (N + 1) → Circle) :
    energy (alternate z) = (N : ℝ) - energy z := by
  have hedge (j : Fin N) :
      balancedFailure (alternate z j.castSucc) (alternate z j.succ) =
        1 - balancedFailure (z j.castSucc) (z j.succ) := by
    have hp : ((-1 : ℂ) ^ j.val) * (-1 : ℂ) ^ j.val = 1 := by
      have he : Even (j.val + j.val) := ⟨j.val, rfl⟩
      rw [← pow_add, he.neg_one_pow]
    simp only [balancedFailure_cosine, alternate, Circle.coe_mul, Circle.coe_pow,
      Circle.coe_neg, Circle.coe_one, Fin.val_castSucc, Fin.val_succ, pow_succ,
      map_mul, map_pow, map_neg, map_one]
    rw [show ((-1 : ℂ) ^ j.val * conj (z j.castSucc : ℂ)) *
        (((-1 : ℂ) ^ j.val * -1) * (z j.succ : ℂ)) =
        - (conj (z j.castSucc : ℂ) * (z j.succ : ℂ)) by
      calc
        _ = - (((-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val) *
              (conj (z j.castSucc : ℂ) * (z j.succ : ℂ))) := by ring
        _ = _ := by rw [hp, one_mul]]
    rw [Complex.neg_re]
    ring
  simp only [energy, hedge, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem continuous_energy {N : ℕ} :
    Continuous (energy : (Fin (N + 1) → Circle) → ℝ) := by
  unfold energy balancedFailure
  fun_prop

private theorem realized_between {N : ℕ} {a b : Circle}
    {l u : Fin (N + 1) → Circle}
    (hla : l 0 = a) (hlb : l (Fin.last N) = b)
    (hua : u 0 = a) (hub : u (Fin.last N) = b)
    {e : ℝ} (he : e ∈ Icc (energy l) (energy u)) :
    e ∈ energy '' {z | z 0 = a ∧ z (Fin.last N) = b} := by
  let d := fun j => Complex.arg ((u j / l j : Circle) : ℂ)
  let path := fun (t : ℝ) (j : Fin (N + 1)) => l j * Circle.exp (t * d j)
  have hpath : Continuous path := by
    refine continuous_pi fun j => continuous_const.mul ?_
    exact Circle.exp.continuous.comp (continuous_id.mul continuous_const)
  have hzero : path 0 = l := by funext j; simp [path]
  have hone : path 1 = u := by
    funext j
    change l j * Circle.exp (1 * Complex.arg ((u j / l j : Circle) : ℂ)) = u j
    rw [one_mul, Circle.exp_arg]
    rw [mul_div_left_comm]
    simp
  have hstay (t : ℝ) : path t 0 = a ∧ path t (Fin.last N) = b := by
    have harg : Complex.arg (1 : ℂ) = 0 := Complex.arg_one
    simp [path, d, hla, hlb, hua, hub, harg]
  have h : e ∈ (energy ∘ path) '' Icc (0 : ℝ) 1 :=
    intermediate_value_Icc zero_le_one (continuous_energy.comp hpath).continuousOn
      (by simpa [Function.comp_def, hzero, hone] using he)
  obtain ⟨t, _, ht⟩ := h
  exact ⟨path t, hstay t, ht⟩

/-- The total adjacent balanced-ray failure has this exact range at fixed endpoints. -/
theorem phase_chain_image {N : ℕ} (hN : 0 < N) (a b : Circle) :
    energy '' {z : Fin (N + 1) → Circle | z 0 = a ∧ z (Fin.last N) = b} =
      Icc (equalStepCost N (principalAngle a b))
        ((N : ℝ) - equalStepCost N
          (if Even N then principalAngle a b else π - principalAngle a b)) := by
  let b' := if Even N then b else -b
  have hangle : principalAngle a b' =
      if Even N then principalAngle a b else π - principalAngle a b := by
    by_cases h : Even N
    · simp [b', h]
    · simp [b', h, principalAngle, InnerProductGeometry.angle_neg_right]
  rw [← hangle]
  have hend (z : Fin (N + 1) → Circle) (hb : z (Fin.last N) = b) :
      alternate z (Fin.last N) = b' := by simp [alternate_last, hb, b']
  apply le_antisymm
  · rintro _ ⟨z, ⟨ha, hb⟩, rfl⟩
    have hlo := minimum_bound hN z
    have hhi := minimum_bound hN (alternate z)
    rw [ha, hb] at hlo
    rw [alternate_first, ha, hend z hb, alternate_energy] at hhi
    exact ⟨hlo, by linarith⟩
  · obtain ⟨l, hla, hlb, hle⟩ := exists_minimum hN a b
    obtain ⟨v, hva, hvb, hve⟩ := exists_minimum hN a b'
    have hub : alternate v (Fin.last N) = b := by
      by_cases h : Even N <;> simp [alternate_last, hvb, b', h]
    intro e he
    apply realized_between hla hlb ((alternate_first v).trans hva) hub
    simpa [hle, alternate_energy, hve] using he

private theorem step_angle_mem {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Icc 0 π) : t / (2 * (N : ℝ)) ∈ Icc 0 (π / 2) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨by positivity [(ht.1)], (div_le_iff₀ (by positivity)).2 (by
    nlinarith [ht.2, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hn)])⟩

private theorem sqrt_cost {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 π) :
    √(equalStepCost N t / (N : ℝ)) = Real.sin (t / (2 * N)) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [equalStepCost, mul_div_cancel_left₀ _ hn, Real.sqrt_sq]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (step_angle_mem hN ht).1
    (by linarith [(step_angle_mem hN ht).2, Real.pi_pos])

private theorem endpoint_failure (a b : Circle) :
    balancedFailure a b = Real.sin (principalAngle a b / 2) ^ 2 := by
  rw [balancedFailure_cosine, ← cos_principalAngle]
  simpa [equalStepCost] using (equalStepCost_cosine 1 (principalAngle a b)).symm

/-- The greatest endpoint failure compatible with a nonnegative total budget is attained.
For zero edges the two endpoints coincide and the greatest failure is zero. -/
theorem sharp_budget_attainment {N : ℕ} (B : ℝ) (hB : 0 ≤ B) :
    IsGreatest
      {e : ℝ | ∃ z : Fin (N + 1) → Circle, energy z ≤ B ∧
        balancedFailure (z 0) (z (Fin.last N)) = e}
      (if N = 0 then 0 else
        Real.sin ((N : ℝ) * Real.arcsin (√(min B (equalStepCost N π) / (N : ℝ)))) ^ 2) := by
  by_cases hzero : N = 0
  · subst N
    have hdiag (z : Fin 1 → Circle) :
        balancedFailure (z 0) (z (Fin.last 0)) = 0 := by
      rw [Fin.last_zero, balancedFailure_chord]
      simp
    simp only [eq_self, ite_true]
    constructor
    · let z : Fin (0 + 1) → Circle := fun _ => 1
      have hz : energy z ≤ B := by simpa [energy] using hB
      exact ⟨z, hz, hdiag z⟩
    · rintro e ⟨z, _, rfl⟩
      exact (hdiag z).le
  have hN : 0 < N := Nat.pos_of_ne_zero hzero
  rw [ite_eq_right hzero]
  let b := min B (equalStepCost N π)
  let d := Real.arcsin (√(b / (N : ℝ)))
  let t := 2 * (N : ℝ) * d
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : 0 ≤ b := le_min hB (by unfold equalStepCost; positivity)
  have hd₀ : 0 ≤ d := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have hsπ := sqrt_cost hN (show π ∈ Icc 0 π from ⟨Real.pi_pos.le, le_rfl⟩)
  have hs : √(b / (N : ℝ)) ≤ Real.sin (π / (2 * N)) := by
    rw [← hsπ]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (min_le_right _ _) hn.le)
  have hdπ : d ≤ π / (2 * N) := by
    have hπ := step_angle_mem hN (show π ∈ Icc 0 π from ⟨Real.pi_pos.le, le_rfl⟩)
    simpa only [Real.arcsin_sin ((by linarith [Real.pi_pos] : -(π / 2) ≤ 0).trans hπ.1) hπ.2]
      using Real.arcsin_le_arcsin hs
  have ht : t ∈ Icc 0 π := by
    refine ⟨by positivity, ?_⟩
    dsimp [t]
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hdπ
  have ht_half : t / 2 = (N : ℝ) * d := by dsimp [t]; ring
  have ht_cost : equalStepCost N t = b := by
    unfold equalStepCost
    rw [show t / (2 * (N : ℝ)) = d by dsimp [t]; field_simp,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg (b / (N : ℝ))])
        (hs.trans (Real.sin_le_one _)),
      Real.sq_sqrt (div_nonneg hb hn.le)]
    field_simp
  change IsGreatest _ (Real.sin ((N : ℝ) * d) ^ 2)
  constructor
  · have hangle : principalAngle 1 (Circle.exp t) = t := by
      rw [principalAngle_arg, div_one, Circle.arg_exp, abs_of_nonneg ht.1]
      · linarith [ht.1, Real.pi_pos]
      · exact ht.2
    obtain ⟨z, hza, hzb, hze⟩ := exists_minimum hN 1 (Circle.exp t)
    refine ⟨z, ?_, ?_⟩
    · rw [hze, hangle, ht_cost]
      exact min_le_left _ _
    · rw [hza, hzb, endpoint_failure, hangle, ht_half]
  · rintro e ⟨z, hz, rfl⟩
    let s := principalAngle (z 0) (z (Fin.last N))
    have hs_mem : s ∈ Icc 0 π :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hsc : equalStepCost N s ≤ b := by
      refine le_min ((minimum_bound hN z).trans hz) ?_
      have hstep := step_angle_mem hN hs_mem
      have hi := Real.sin_le_sin_of_le_of_le_pi_div_two
        ((by linarith [Real.pi_pos] : -(π / 2) ≤ 0).trans hstep.1)
        (step_angle_mem hN (show π ∈ Icc 0 π from ⟨Real.pi_pos.le, le_rfl⟩)).2
        (div_le_div_of_nonneg_right hs_mem.2 (by positivity))
      unfold equalStepCost
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hstep.1
          (by linarith [hstep.2, Real.pi_pos])) hi 2) hn.le
    have hsd : s / (2 * (N : ℝ)) ≤ d := by
      have hstep := step_angle_mem hN hs_mem
      have hop := Real.arcsin_le_arcsin
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsc hn.le))
      rwa [sqrt_cost hN hs_mem, Real.arcsin_sin
        ((by linarith [Real.pi_pos] : -(π / 2) ≤ 0).trans hstep.1) hstep.2] at hop
    have hst : s ≤ t := by
      exact (div_le_iff₀ (show (0 : ℝ) < 2 * N by positivity)).mp hsd |>.trans_eq (mul_comm _ _)
    have hsin : Real.sin (s / 2) ≤ Real.sin (t / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs_mem.1, Real.pi_pos])
        (by linarith [ht.2]) (by linarith)
    rw [← ht_half, endpoint_failure]
    exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hs_mem.1]) (by linarith [hs_mem.2, Real.pi_pos])) hsin 2

end D5.S3.Quantum.Foundation.PhaseChainObservable
