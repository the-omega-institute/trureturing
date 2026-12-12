/- GID: D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact spectrum and angle criterion for prescribed common-anchor edge signs. -/

module

public import D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes
public import D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
import Mathlib.Tactic

/-!
# Prescribed signs on a common-anchor digraph

Every positive magnitude for each signed cycle product is attained by fixing
the shifts at their prescribed signs and choosing the return entries. The
determinant separates those cycle products. On the unit ray, its imaginary
part is one affine equation and its real part is a strict cap, since the
spanning cycle has a prescribed sign and a freely varying positive magnitude.
-/

open Finset
open D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
open D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes
open D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid

@[expose] public section

namespace D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles

/-- Prescribed edge signs use the values (1) and (-1). -/
def IsEdgeSign (u : ℝ) : Prop := u = 1 ∨ u = -1

/-- A native matrix has exactly the allowed arcs, with the given signs on the
forward shifts and the returns. Only the signs on actual arcs are read. -/
def SignedSupport {n : ℕ} (T : Finset (Fin (n + 1))) (shift ret : Fin (n + 1) → ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ExactSupport T A ∧
    (∀ dst src, src.val + 1 = dst.val → 0 < shift src * A dst src) ∧
    (∀ src, AllowedArc T src 0 → 0 < ret src * A 0 src)

/-- The sign of the cycle closed by the return from `j`. -/
noncomputable def cycleSign {n : ℕ} (shift ret : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  ret j * ∏ k : Fin (n + 1), if k < j then shift k else 1

private theorem IsEdgeSign.mul_self {u : ℝ} (hu : IsEdgeSign u) : u * u = 1 :=
  mul_self_eq_one_iff.mpr hu

private theorem cycleSign_mul_self {n : ℕ} {shift ret : Fin (n + 1) → ℝ}
    (hs : ∀ k, IsEdgeSign (shift k)) (hr : ∀ k, IsEdgeSign (ret k)) (j : Fin (n + 1)) :
    cycleSign shift ret j * cycleSign shift ret j = 1 := by
  unfold cycleSign
  rw [mul_mul_mul_comm, (hr j).mul_self, one_mul, ← prod_mul_distrib]
  have h (k : Fin (n + 1)) : (if k < j then shift k else 1) *
      (if k < j then shift k else 1) = 1 := by
    split
    · exact (hs k).mul_self
    · exact one_mul _
  simp [h]

private theorem sign_restore {u : ℝ} (hu : u * u = 1) (m : ℝ) :
    u * (u * m) = m := by rw [← mul_assoc, hu, one_mul]

private theorem cycleWeight_signed_pos {n : ℕ}
    {shift ret w v : Fin (n + 1) → ℝ} {j : Fin (n + 1)}
    (hw : ∀ k, k < j → 0 < shift k * w k) (hv : 0 < ret j * v j) :
    0 < cycleSign shift ret j * cycleWeight w v j := by
  unfold cycleSign cycleWeight
  rw [mul_mul_mul_comm, ← prod_mul_distrib]
  apply mul_pos hv (prod_pos ?_)
  intro k _
  split
  · rename_i hk
    exact hw k hk
  · simp

-- With shifts fixed, the magnitude of each return is the magnitude of its
-- cycle product, since every shift has magnitude one.
private theorem fixed_shifts_realize {n : ℕ}
    (T : Finset (Fin (n + 1))) (shift ret m : Fin (n + 1) → ℝ)
    (hs : ∀ k, IsEdgeSign (shift k)) (hr : ∀ k, IsEdgeSign (ret k))
    (hp : ∀ j, j ∈ insert (Fin.last n) T → 0 < m j)
    (hz : ∀ j, j ∉ insert (Fin.last n) T → m j = 0) :
    SignedSupport T shift ret (anchorMatrix shift (fun j => ret j * m j)) ∧
      (∀ j, cycleWeight shift (fun k => ret k * m k) j = cycleSign shift ret j * m j) := by
  have hrw (j : Fin (n + 1)) : ret j * (ret j * m j) = m j :=
    sign_restore (hr j).mul_self _
  have hsne (j : Fin (n + 1)) : shift j ≠ 0 := by rcases hs j with h | h <;> simp [h]
  have hrne (j : Fin (n + 1)) : ret j ≠ 0 := by rcases hr j with h | h <;> simp [h]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply support_data T _ _ hsne
    intro j
    rw [mul_ne_zero_iff]
    exact ⟨fun h => by by_contra hn; exact h.2 (hz _ hn),
      fun h => ⟨hrne _, (hp _ h).ne'⟩⟩
  · intro dst src h
    have hd : dst ≠ 0 := by
      intro he
      simp [he] at h
    simp [anchorMatrix, hd, h, (hs src).mul_self]
  · intro j hj
    simpa [anchorMatrix, hrw] using hp j (by simpa [AllowedArc] using hj)
  · intro j
    unfold cycleWeight cycleSign
    ring

/-- The signed cycle products are independently realizable with all magnitudes
positive. The polynomial equation is equivalent to an eigenvalue of an actual
real matrix with the prescribed edge signs. -/
theorem signed_spectrum_iff_cycle_products {n : ℕ} (T : Finset (Fin (n + 1)))
    (hT : Fin.last n ∉ T) (shift ret : Fin (n + 1) → ℝ)
    (hs : ∀ k, IsEdgeSign (shift k)) (hr : ∀ k, IsEdgeSign (ret k)) (z : ℂ) :
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      SignedSupport T shift ret A ∧ z ∈ spectrum ℂ (A.map (fun r => (r : ℂ)))) ↔
    ∃ (x : T → ℝ) (y : ℝ), (∀ j, 0 < x j) ∧ 0 < y ∧
      z ^ (n + 1) =
        (∑ j : T, (↑(cycleSign shift ret j * x j) : ℂ) * z ^ (n - j.val.val)) +
          (↑(cycleSign shift ret (Fin.last n) * y) : ℂ) := by
  classical
  constructor
  · rintro ⟨A, hA, hz⟩
    obtain ⟨w, v, _, hv, rfl⟩ := represent_exact hA.1
    have hvzero (j : Fin (n + 1)) (hj : j ∉ insert (Fin.last n) T) : v j = 0 :=
      not_not.mp (mt (hv j).mp hj)
    rw [anchor_spectrum, sub_eq_zero,
      sum_branches T hT _ (fun j hj => by simp [cycleWeight, hvzero j hj])] at hz
    let m (j : Fin (n + 1)) := cycleSign shift ret j * cycleWeight w v j
    have hm (j : Fin (n + 1)) (hj : j ∈ insert (Fin.last n) T) : 0 < m j := by
      apply cycleWeight_signed_pos
      · intro k hk
        let dst : Fin (n + 1) := ⟨k.val + 1, by have := j.isLt; have : k.val < j.val := hk; omega⟩
        have hd : dst ≠ 0 := by
          intro he
          have hval := congrArg Fin.val he
          change k.val + 1 = 0 at hval
          omega
        have hshift : k.val + 1 = dst.val := rfl
        have h := hA.2.1 dst k hshift
        simp only [anchorMatrix, hd, hshift, ite_false, ite_true] at h
        exact h
      · simpa [anchorMatrix] using hA.2.2 j (by simpa [AllowedArc] using hj)
    have hprod (j : Fin (n + 1)) : cycleSign shift ret j * m j = cycleWeight w v j :=
      sign_restore (cycleSign_mul_self hs hr j) _
    refine ⟨fun j => m j, m (Fin.last n), fun j => hm j (mem_insert_of_mem j.2),
      hm _ (mem_insert_self _ _), ?_⟩
    simpa only [hprod, Fin.val_last, Nat.sub_self, pow_zero, mul_one, add_comm] using hz
  · rintro ⟨x, y, hx, hy, hpoly⟩
    let m (j : Fin (n + 1)) : ℝ :=
      if h : j ∈ T then x ⟨j, h⟩ else if j = Fin.last n then y else 0
    have hm (j : T) : m j = x j := by simp [m, j.2]
    have hlast : m (Fin.last n) = y := by simp [m, hT]
    have hp (j : Fin (n + 1)) (hj : j ∈ insert (Fin.last n) T) : 0 < m j := by
      rcases mem_insert.mp hj with rfl | hj
      · simpa only [hlast] using hy
      · exact (hm ⟨j, hj⟩).symm ▸ hx ⟨j, hj⟩
    have hz (j : Fin (n + 1)) (hj : j ∉ insert (Fin.last n) T) : m j = 0 := by
      simp only [mem_insert, not_or] at hj
      simp [m, hj.1, hj.2]
    obtain ⟨hsupp, hprod⟩ := fixed_shifts_realize T shift ret m hs hr hp hz
    refine ⟨anchorMatrix shift (fun j => ret j * m j), hsupp, ?_⟩
    rw [anchor_spectrum, sub_eq_zero, sum_branches T hT _ (fun j hj => by simp [hprod, hz j hj])]
    simpa only [hprod, hm, hlast, Fin.val_last, Nat.sub_self, pow_zero, mul_one, add_comm] using hpoly

private theorem ray_parts {ι : Type*} [Fintype ι] (N : ℕ) (q : ι → ℕ) (θ : ℝ)
    (p : ι → ℝ) (t : ℝ) :
    unitRay θ ^ N = (∑ j, (p j : ℂ) * unitRay θ ^ (q j)) + (t : ℂ) ↔
      (∑ j, p j * Real.sin ((q j : ℝ) * θ)) = Real.sin ((N : ℝ) * θ) ∧
      Real.cos ((N : ℝ) * θ) = (∑ j, p j * Real.cos ((q j : ℝ) * θ)) + t := by
  have hpoly : (unitRay θ ^ N = (∑ j, (p j : ℂ) * unitRay θ ^ (q j)) + (t : ℂ)) ↔
      unitRay θ ^ N + (∑ j, ((-p j : ℝ) : ℂ) * unitRay θ ^ (q j)) +
        ((-t : ℝ) : ℂ) = 0 := by
    simp only [Complex.ofReal_neg, neg_mul, sum_neg_distrib]
    constructor <;> intro h <;> linear_combination h
  rw [hpoly, ray_equations N q θ (fun j => -p j) (-t)]
  simp only [dot, mul_neg, sum_neg_distrib, neg_inj]
  simp_rw [mul_comm (Real.sin (_ * θ)), mul_comm (Real.cos (_ * θ))]
  exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

private theorem signedSupport_smul_iff {n : ℕ} (T : Finset (Fin (n + 1)))
    (shift ret : Fin (n + 1) → ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {r : ℝ} (hr : 0 < r) :
    SignedSupport T shift ret (r • A) ↔ SignedSupport T shift ret A := by
  simp only [SignedSupport, support_smul_iff T A r hr.ne', Matrix.smul_apply, smul_eq_mul,
    mul_left_comm _ r, mul_pos_iff_of_pos_left hr]

private theorem radius_iff_unit {n : ℕ} (T : Finset (Fin (n + 1)))
    (shift ret : Fin (n + 1) → ℝ) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, SignedSupport T shift ret A ∧
      (r : ℂ) * z ∈ spectrum ℂ (A.map (fun t => (t : ℂ)))) ↔
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, SignedSupport T shift ret A ∧
      z ∈ spectrum ℂ (A.map (fun t => (t : ℂ)))) := by
  constructor
  · rintro ⟨A, hA, hz⟩
    refine ⟨r⁻¹ • A, (signedSupport_smul_iff T shift ret A (inv_pos.mpr hr)).2 hA, ?_⟩
    apply (scaled_spectrum (r⁻¹ • A) r hr.ne' z).1
    simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using hz
  · rintro ⟨A, hA, hz⟩
    exact ⟨r • A, (signedSupport_smul_iff T shift ret A hr).2 hA,
      (scaled_spectrum A r hr.ne' z).2 hz⟩

/-- The scalar sign and strict-cap tests at a given angle. -/
def AngleCriterion {n : ℕ} (T : Finset (Fin (n + 1))) (shift ret : Fin (n + 1) → ℝ)
    (θ : ℝ) : Prop :=
  let σ := cycleSign shift ret
  let s := Real.sin (((n + 1 : ℕ) : ℝ) * θ)
  let c := σ (Fin.last n) * Real.cos (((n + 1 : ℕ) : ℝ) * θ)
  let b : T → ℝ := fun j => σ j * Real.sin (((n - j.val.val : ℕ) : ℝ) * θ)
  let a : T → ℝ := fun j => σ (Fin.last n) * σ j * Real.cos (((n - j.val.val : ℕ) : ℝ) * θ)
  signedAngleCriterion s c b a

/-- At every positive radius, actual signed-matrix eigenvalue realizability is
equivalent to the four-alternative angle criterion. The equivalence also
applies at every grid point, since no sine is assumed nonzero. -/
theorem signed_spectral_angle {n : ℕ} (T : Finset (Fin (n + 1))) (hT : Fin.last n ∉ T)
    (shift ret : Fin (n + 1) → ℝ) (hs : ∀ k, IsEdgeSign (shift k))
    (ht : ∀ k, IsEdgeSign (ret k)) (θ r : ℝ) (hr : 0 < r) :
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      SignedSupport T shift ret A ∧
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ spectrum ℂ (A.map (fun t => (t : ℂ)))) ↔
        AngleCriterion T shift ret θ := by
  change (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, SignedSupport T shift ret A ∧
    (r : ℂ) * unitRay θ ∈ spectrum ℂ (A.map (fun t => (t : ℂ)))) ↔ _
  rw [radius_iff_unit T shift ret (unitRay θ) r hr,
    signed_spectrum_iff_cycle_products T hT shift ret hs ht]
  unfold AngleCriterion
  dsimp only
  rw [← exists_positive_iff]
  let σ := cycleSign shift ret
  let q (j : T) := n - j.val.val
  let S := Real.sin (((n + 1 : ℕ) : ℝ) * θ)
  let C := Real.cos (((n + 1 : ℕ) : ℝ) * θ)
  let c (x : T → ℝ) := ∑ j : T, (σ j * x j) * Real.cos ((q j : ℝ) * θ)
  have hσ : σ (Fin.last n) * σ (Fin.last n) = 1 := cycleSign_mul_self hs ht _
  have him (x : T → ℝ) :
      (∑ j : T, (σ j * x j) * Real.sin ((q j : ℝ) * θ)) =
        (fun j : T => σ j * Real.sin ((q j : ℝ) * θ)) ⬝ᵥ x := by
    unfold dotProduct
    apply sum_congr rfl
    intro j _
    ring
  have hre (x : T → ℝ) :
      (fun j : T => σ (Fin.last n) * σ j * Real.cos ((q j : ℝ) * θ)) ⬝ᵥ x =
        σ (Fin.last n) * c x := by
    unfold dotProduct c
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [show
    (∃ (x : T → ℝ) (y : ℝ), (∀ j, 0 < x j) ∧ 0 < y ∧
      unitRay θ ^ (n + 1) =
        (∑ j : T, (↑(σ j * x j) : ℂ) * unitRay θ ^ q j) + ↑(σ (Fin.last n) * y)) ↔
    (∃ (x : T → ℝ) (y : ℝ), (∀ j, 0 < x j) ∧ 0 < y ∧
      ((∑ j : T, (σ j * x j) * Real.sin ((q j : ℝ) * θ)) = S ∧
        C = c x + σ (Fin.last n) * y)) by
    simp only [ray_parts (n + 1) q θ, S, C, c]]
  simp only [him]
  change (∃ (x : T → ℝ) (y : ℝ), (∀ j, 0 < x j) ∧ 0 < y ∧
      ((fun j : T => σ j * Real.sin ((q j : ℝ) * θ)) ⬝ᵥ x = S ∧
        C = c x + σ (Fin.last n) * y)) ↔ _
  constructor
  · rintro ⟨x, y, hx, hy, hsin, hcos⟩
    refine ⟨x, hx, hsin, ?_⟩
    change ((fun j : T => σ (Fin.last n) * σ j * Real.cos ((q j : ℝ) * θ)) ⬝ᵥ x) <
      σ (Fin.last n) * C
    rw [hre]
    rw [hcos, mul_add, ← mul_assoc, hσ, one_mul]
    exact lt_add_of_pos_right _ hy
  · rintro ⟨x, hx, hsin, hcap⟩
    change ((fun j : T => σ (Fin.last n) * σ j * Real.cos ((q j : ℝ) * θ)) ⬝ᵥ x) <
      σ (Fin.last n) * C at hcap
    rw [hre] at hcap
    refine ⟨x, σ (Fin.last n) * (C - c x), hx, ?_, hsin, ?_⟩
    · rw [mul_sub]
      exact sub_pos.mpr hcap
    · rw [sign_restore hσ]
      ring

/-- On any connected subset of an open grid cell, spectral realizability is
the same at every angle and every positive radius. -/
theorem signed_spectral_angle_iff_on_grid_cell {n : ℕ} (T : Finset (Fin (n + 1)))
    (hT : Fin.last n ∉ T) (shift ret : Fin (n + 1) → ℝ)
    (hs : ∀ k, IsEdgeSign (shift k)) (ht : ∀ k, IsEdgeSign (ret k))
    {U : Set ℝ} (hU : IsPreconnected U) (hinside : U ⊆ Set.Ioo (0 : ℝ) Real.pi)
    (hgrid : Disjoint U (angleGrid (n + 1))) {θ φ : ℝ} (hθ : θ ∈ U) (hφ : φ ∈ U)
    (r t : ℝ) (hr : 0 < r) (ht' : 0 < t) :
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      SignedSupport T shift ret A ∧
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ spectrum ℂ (A.map (fun x => (x : ℂ)))) ↔
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      SignedSupport T shift ret A ∧
      (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ spectrum ℂ (A.map (fun x => (x : ℂ)))) := by
  rw [signed_spectral_angle T hT shift ret hs ht θ r hr,
    signed_spectral_angle T hT shift ret hs ht φ t ht']
  exact signed_angle_criterion_iff_on_grid_cell (fun j : T => n - j.val.val)
    (fun j => (Nat.sub_le n j.val.val).trans (Nat.le_succ n))
    (cycleSign shift ret (Fin.last n)) (fun j : T => cycleSign shift ret j)
    hU hinside hgrid hθ hφ

-- An optional anchor loop on a two-cycle can realize z = 1 + i.
example :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      SignedSupport {0} (fun _ => 1) ![1, -1] A ∧
      (1 + Complex.I : ℂ) ∈ spectrum ℂ (A.map (fun t => (t : ℂ))) := by
  classical
  have hshift : ∀ k : Fin 2, IsEdgeSign (1 : ℝ) := fun _ => Or.inl rfl
  have hret : ∀ k : Fin 2, IsEdgeSign (![1, -1] k : ℝ) := by
    intro k
    fin_cases k <;> simp [IsEdgeSign]
  apply (signed_spectrum_iff_cycle_products {0} (by decide) _ _ hshift hret _).2
  refine ⟨fun _ => 2, 2, fun _ => by norm_num, by norm_num, ?_⟩
  have hsingle (f : ({0} : Finset (Fin 2)) → ℂ) :
      (∑ j, f j) = f ⟨0, by simp⟩ := by
    apply Finset.sum_eq_single (⟨0, by simp⟩ : ({0} : Finset (Fin 2)))
    · intro j _ hj
      exact (hj (Subtype.ext (Finset.mem_singleton.mp j.2))).elim
    · intro h
      exact (h (mem_univ _)).elim
  rw [hsingle]
  norm_num [cycleSign, Fin.prod_univ_succ]
  apply Complex.ext <;> norm_num [pow_succ, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im]

-- At z = 3 + 4i the products must be 11 and -150, so fixed signs matter.
example :
    let T : Finset (Fin 3) := {1}
    let z : ℂ := 3 + 4 * Complex.I
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      SignedSupport T (fun _ => 1) ![1, 1, -1] A ∧
      z ∈ spectrum ℂ (A.map (fun t => (t : ℂ)))) ∧
    ¬ (∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      SignedSupport T (fun _ => 1) (fun _ => 1) A ∧
      z ∈ spectrum ℂ (A.map (fun t => (t : ℂ)))) := by
  classical
  intro T z
  have hT : Fin.last 2 ∉ T := by decide
  have hshift : ∀ k : Fin 3, IsEdgeSign (1 : ℝ) := fun _ => Or.inl rfl
  have hret : ∀ k : Fin 3, IsEdgeSign (![1, 1, -1] k : ℝ) := by
    intro k
    fin_cases k <;> simp [IsEdgeSign]
  have hsingle (f : T → ℂ) : (∑ j, f j) = f ⟨1, by simp [T]⟩ := by
    apply Finset.sum_eq_single (⟨1, by simp [T]⟩ : T)
    · intro j _ hj
      exfalso
      exact hj (Subtype.ext (Finset.mem_singleton.mp j.2))
    · intro h
      exact (h (mem_univ _)).elim
  rw [signed_spectrum_iff_cycle_products T hT _ _ hshift hret z,
    signed_spectrum_iff_cycle_products T hT _ _ hshift hshift z]
  constructor
  · refine ⟨fun _ => 11, 150, fun _ => by norm_num, by norm_num, ?_⟩
    rw [hsingle]
    norm_num [T, z, cycleSign, Fin.prod_univ_succ]
    apply Complex.ext <;> norm_num [pow_succ, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im]
  · rintro ⟨x, y, _, hy, hpoly⟩
    rw [hsingle] at hpoly
    norm_num [T, z, cycleSign, Fin.prod_univ_succ] at hpoly
    have hre := congrArg Complex.re hpoly
    have him := congrArg Complex.im hpoly
    norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] at hre him
    linarith

end D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles
