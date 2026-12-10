/- GID: D5/S3/HilbertOperators/ReciprocalLaurentGreen
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/ReciprocalLaurentGreen
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite Hermitian Laurent edge form is nondegenerate and isolates amplitudes at reciprocal-conjugate roots with a perturbation bound. -/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.HilbertOperators.ReciprocalLaurentGreen

open scoped BigOperators ComplexConjugate
open Finset

@[expose] public def characteristic (m : ℕ) (a : ℕ → ℂ) (a0 : ℝ) (z : ℂ) : ℂ :=
  (a0 : ℂ) * z^m + ∑ l ∈ range m,
    (a (l+1) * z^(m+(l+1)) + conj (a (l+1)) * z^(m-(l+1)))

@[expose] public def moment (m : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ l ∈ range m, (l+1 : ℂ) *
    (a (l+1) * z^(m+(l+1)) - conj (a (l+1)) * z^(m-(l+1)))

@[expose] public def edge (m : ℕ) (a : ℕ → ℂ) (x y : ℕ → ℂ) : ℂ :=
  ∑ l ∈ range m, ∑ r ∈ range (l+1),
    (conj (x (m-(l+1)+r)) * a (l+1) * y (m+r) -
      conj (x (m+r)) * conj (a (l+1)) * y (m-(l+1)+r))

private theorem edge_power (m : ℕ) (a : ℕ → ℂ) (xroot yroot : ℂ) :
    edge m a (fun k => xroot^k) (fun k => yroot^k) =
      ∑ l ∈ range m, (conj xroot * yroot)^(m-(l+1)) *
        (∑ r ∈ range (l+1), (conj xroot * yroot)^r) *
        (a (l+1) * yroot^(l+1) - conj (a (l+1)) * (conj xroot)^(l+1)) := by
  unfold edge
  apply sum_congr rfl
  intro l hl
  have hlm : l + 1 ≤ m := by
    have := mem_range.mp hl
    omega
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro r _
  have he : m + r = (m-(l+1)+r)+(l+1) := by omega
  simp only [map_pow, ← pow_add]
  rw [he, pow_add, pow_add]
  ring

private theorem edge_difference (m : ℕ) (a : ℕ → ℂ) (a0 : ℝ) (xroot yroot : ℂ) :
    (conj xroot * yroot - 1) * edge m a (fun k => xroot^k) (fun k => yroot^k) =
      (conj xroot)^m * characteristic m a a0 yroot -
        yroot^m * conj (characteristic m a a0 xroot) := by
  rw [edge_power]
  let q := conj xroot * yroot
  change (q - 1) * (∑ l ∈ range m,
    q^(m-(l+1)) * (∑ r ∈ range (l+1), q^r) *
      (a (l+1)*yroot^(l+1)-conj (a (l+1))*(conj xroot)^(l+1))) = _
  unfold characteristic
  simp only [map_add, map_mul, map_sum, map_pow, Complex.conj_ofReal, starRingEnd_self_apply]
  simp_rw [mul_add, Finset.mul_sum]
  have hc : (conj xroot)^m * (↑a0 * yroot^m) = yroot^m * (↑a0 * (conj xroot)^m) := by ring
  rw [hc, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply sum_congr rfl
  intro l hl
  have hlm : l+1 ≤ m := by
    have := mem_range.mp hl
    omega
  rw [← Finset.mul_sum]
  have hgeom : (q-1)*(∑ r ∈ range (l+1), q^r) = q^(l+1)-1 := by
    rw [mul_comm, geom_sum_mul]
  calc
    (q-1)*(q^(m-(l+1))*(∑ r ∈ range (l+1), q^r) *
      (a (l+1)*yroot^(l+1)-conj (a (l+1))*(conj xroot)^(l+1))) =
      q^(m-(l+1))*((q-1)*(∑ r ∈ range (l+1), q^r)) *
       (a (l+1)*yroot^(l+1)-conj (a (l+1))*(conj xroot)^(l+1)) := by ring
    _ = (q^m-q^(m-(l+1))) *
       (a (l+1)*yroot^(l+1)-conj (a (l+1))*(conj xroot)^(l+1)) := by
      rw [hgeom]
      have hp : q^(m-(l+1))*q^(l+1) = q^m := by rw [← pow_add, Nat.sub_add_cancel hlm]
      calc
        _ = (q^(m-(l+1))*q^(l+1)-q^(m-(l+1))) *
             (a (l+1)*yroot^(l+1)-conj (a (l+1))*(conj xroot)^(l+1)) := by ring
        _ = _ := by rw [hp]
    _ = _ := by
      simp only [q, mul_pow]
      have he₁ : yroot^m = yroot^(m-(l+1))*yroot^(l+1) := by
        rw [← pow_add, Nat.sub_add_cancel hlm]
      have he₂ : (conj xroot)^m = (conj xroot)^(m-(l+1))*(conj xroot)^(l+1) := by
        rw [← pow_add, Nat.sub_add_cancel hlm]
      simp only [pow_add, he₁, he₂]
      ring

private theorem edge_paired (m : ℕ) (a : ℕ → ℂ) (xroot yroot : ℂ)
    (hq : conj xroot * yroot = 1) :
    yroot^m * edge m a (fun k => xroot^k) (fun k => yroot^k) =
      moment m a yroot := by
  rw [edge_power]
  simp only [hq, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_mul, mul_one]
  unfold moment
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro l hl
  have hlm : l+1 ≤ m := by have := mem_range.mp hl; omega
  have hp : yroot^m * (conj xroot)^(l+1) = yroot^(m-(l+1)) := by
    calc
      _ = yroot^(m-(l+1)) * (conj xroot * yroot)^(l+1) := by
        rw [mul_pow, ← mul_assoc, mul_comm (yroot^(m-(l+1))) _, mul_assoc,
          ← pow_add]
        rw [Nat.sub_add_cancel hlm]
        ring
      _ = _ := by simp [hq]
  calc
    _ = (l+1 : ℂ) * (a (l+1)*(yroot^m*yroot^(l+1)) -
          conj (a (l+1))*(yroot^m*(conj xroot)^(l+1))) := by
      push_cast
      ring
    _ = _ := by rw [hp, ← pow_add]

private theorem edge_off_root (m : ℕ) (a : ℕ → ℂ) (a0 : ℝ)
    (xroot yroot : ℂ)
    (hx : characteristic m a a0 xroot = 0)
    (hy : characteristic m a a0 yroot = 0)
    (hq : conj xroot * yroot ≠ 1) :
    edge m a (fun k => xroot^k) (fun k => yroot^k) = 0 := by
  have h := edge_difference m a a0 xroot yroot
  rw [hx,hy,map_zero,mul_zero,mul_zero,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hq)

@[expose] public def synthesis (m : ℕ) (roots : Fin (2*m) → ℂ)
    (amplitudes : Fin (2*m) → ℂ) (k : ℕ) : ℂ :=
  ∑ j, amplitudes j * roots j^k

private theorem edge_synthesis (m : ℕ) (a : ℕ → ℂ) (x : ℕ → ℂ)
    (roots amps : Fin (2*m) → ℂ) :
    edge m a x (synthesis m roots amps) =
      ∑ j, amps j * edge m a x (fun k => roots j^k) := by
  calc
    _ = ∑ l ∈ range m, ∑ r ∈ range (l+1), ∑ j,
        amps j * (conj (x (m-(l+1)+r)) * a (l+1) * roots j^(m+r) -
          conj (x (m+r)) * conj (a (l+1)) * roots j^(m-(l+1)+r)) := by
      unfold edge synthesis
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro r _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      unfold edge
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro l _
      rw [Finset.sum_comm]

private theorem modal_pair (m : ℕ) (a : ℕ → ℂ) (a0 : ℝ)
    (roots : Fin (2*m) → ℂ) (σ : Equiv.Perm (Fin (2*m)))
    (hroots : ∀ j, characteristic m a a0 (roots j) = 0)
    (hinj : Function.Injective roots)
    (hpair : ∀ j, conj (roots (σ j))*roots j = 1)
    (amps : Fin (2*m) → ℂ) (j : Fin (2*m)) :
    roots j^m * edge m a (fun k => roots (σ j)^k) (synthesis m roots amps) =
      moment m a (roots j) * amps j := by
  rw [edge_synthesis, Finset.mul_sum, Finset.sum_eq_single j]
  · have h := edge_paired m a (roots (σ j)) (roots j) (hpair j)
    rw [← mul_assoc, mul_comm (roots j^m) (amps j), mul_assoc, h]
    ring
  · intro i _ hij
    have hn : conj (roots (σ j))*roots i ≠ 1 := by
      intro h
      have hc : conj (roots (σ j))*roots i = conj (roots (σ j))*roots j :=
        h.trans (hpair j).symm
      have hnon : conj (roots (σ j)) ≠ 0 := by
        intro hzero
        have he := hpair j
        rw [hzero, zero_mul] at he
        exact zero_ne_one he
      exact hij (hinj (mul_left_cancel₀ hnon hc))
    rw [edge_off_root m a a0 _ _ (hroots _) (hroots _) hn, mul_zero, mul_zero]
  · simp

private theorem edge_congr_right (m : ℕ) (a : ℕ → ℂ) (x y z : ℕ → ℂ)
    (h : ∀ k, k < 2*m → y k = z k) :
    edge m a x y = edge m a x z := by
  unfold edge
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro r hr
  have h₁ : m-(l+1)+r < 2*m := by
    have := mem_range.mp hl
    have := mem_range.mp hr
    omega
  have h₂ : m+r < 2*m := by
    have := mem_range.mp hl
    have := mem_range.mp hr
    omega
  rw [h _ h₁, h _ h₂]

private theorem synthesis_surjective (m : ℕ) (roots : Fin (2*m) → ℂ)
    (hinj : Function.Injective roots) (x : ℕ → ℂ) :
    ∃ amps, ∀ k, k < 2*m → synthesis m roots amps k = x k := by
  let V : Matrix (Fin (2*m)) (Fin (2*m)) ℂ := Matrix.transpose (Matrix.vandermonde roots)
  have hd : V.det ≠ 0 := by
    dsimp [V]
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  let target : Fin (2*m) → ℂ := fun k => x k
  let amps := V⁻¹.mulVec target
  refine ⟨amps, ?_⟩
  have h : V.mulVec amps = target := by
    change V.mulVec (V⁻¹.mulVec target) = target
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  intro k hk
  have he := congrFun h ⟨k,hk⟩
  change (∑ j, roots j^k * amps j) = x k at he
  unfold synthesis
  simpa only [mul_comm (amps _) _] using he

private def basisTest (i k : ℕ) : ℂ := if k = i then 1 else 0

private theorem edge_nondegenerate (m : ℕ) (a : ℕ → ℂ) (ha : a m ≠ 0)
    (x : ℕ → ℂ) (h : ∀ y, edge m a y x = 0) :
    ∀ k, k < 2*m → x k = 0 := by
  have upper (i : ℕ) (hi : i < m) : x (m+i) = 0 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have he := h (basisTest i)
      have hvalue : edge m a (basisTest i) x = a m * x (m+i) := by
        unfold edge
        rw [Finset.sum_eq_single (m-1)]
        · have hm : m-1+1=m := by omega
          rw [hm, Nat.sub_self]
          simp only [Nat.zero_add]
          simp only [basisTest]
          rw [Finset.sum_eq_single i]
          · simp [show m ≠ 0 by omega]
          · intro r hr hri
            simp [hri, show m+r ≠ i by omega]
          · intro hnot
            exact (hnot (mem_range.mpr hi)).elim
        · intro l hl hlt
          apply Finset.sum_eq_zero
          intro r hr
          have hl' := mem_range.mp hl
          have hr' := mem_range.mp hr
          have hright : m+r ≠ i := by omega
          by_cases hleft : m-(l+1)+r=i
          · have hz := ih r (by omega) (by omega)
            simp [basisTest,hleft,hright,hz]
          · simp [basisTest,hleft,hright]
        · intro hnot
          exact (hnot (mem_range.mpr (by omega))).elim
      rw [hvalue] at he
      exact (mul_eq_zero.mp he).resolve_left ha
  have lower (i : ℕ) (hi : i < m) : x (m-1-i) = 0 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      let k := m-1-i
      have hk : k < m := by dsimp [k]; omega
      have he := h (basisTest (m+k))
      have hvalue : edge m a (basisTest (m+k)) x = -conj (a m) * x k := by
        unfold edge
        rw [Finset.sum_eq_single (m-1)]
        · have hm : m-1+1=m := by omega
          rw [hm, Nat.sub_self]
          simp only [Nat.zero_add]
          rw [Finset.sum_eq_single k]
          · simp [basisTest, show m ≠ 0 by omega]
          · intro r hr hne
            have hr' := mem_range.mp hr
            simp [basisTest, show r ≠ m+k by omega, hne]
          · intro hnot
            exact (hnot (mem_range.mpr hk)).elim
        · intro l hl hlt
          apply Finset.sum_eq_zero
          intro r hr
          have hl' := mem_range.mp hl
          have hr' := mem_range.mp hr
          have hleft : m-(l+1)+r ≠ m+k := by omega
          by_cases hright : r=k
          · have hidx : m - (l+1) + r < m := by omega
            have hin : m - 1 - (m - (l+1) + r) < i := by dsimp [k] at hright; omega
            have hz := ih (m-1-(m-(l+1)+r)) hin (by omega)
            have hrewrite : m-1-(m-1-(m-(l+1)+r)) = m-(l+1)+r := by omega
            rw [hrewrite] at hz
            have hrz : m+r = m+k := by omega
            simp only [basisTest, ite_eq_right hleft, ite_eq_left hrz, map_zero, map_one, zero_mul, one_mul, hz, mul_zero, sub_zero]
          · have hrn : m+r ≠ m+k := by omega
            simp only [basisTest, ite_eq_right hleft, ite_eq_right hrn, map_zero, zero_mul, sub_zero]
        · intro hnot
          exact (hnot (mem_range.mpr (by omega))).elim
      rw [hvalue] at he
      have hn : -conj (a m) ≠ 0 := by
        simpa using ha
      exact (mul_eq_zero.mp he).resolve_left hn
  intro k hk
  by_cases hm : k < m
  · have h := lower (m-1-k) (by omega)
    rwa [show m-1-(m-1-k)=k by omega] at h
  · have h := upper (k-m) (by omega)
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hm)] at h

private theorem edge_swap (m : ℕ) (a : ℕ → ℂ) (x y : ℕ → ℂ) :
    conj (edge m a x y) = -edge m a y x := by
  unfold edge
  simp only [map_sum, map_sub, map_mul, starRingEnd_self_apply, ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro r _
  ring

private theorem moment_ne_zero (m : ℕ) (a : ℕ → ℂ) (a0 : ℝ)
    (roots : Fin (2*m) → ℂ) (σ : Equiv.Perm (Fin (2*m)))
    (ha : a m ≠ 0)
    (hroots : ∀ j, characteristic m a a0 (roots j) = 0)
    (hinj : Function.Injective roots)
    (hpair : ∀ j, conj (roots (σ j))*roots j = 1)
    (j : Fin (2*m)) : moment m a (roots j) ≠ 0 := by
  intro hzero
  let mode : ℕ → ℂ := fun k => roots j^k
  have hr : roots j ≠ 0 := by
    intro hz
    have := hpair j
    rw [hz, mul_zero] at this
    exact zero_ne_one this
  have htest (i : Fin (2*m)) : edge m a (fun k => roots i^k) mode = 0 := by
    by_cases hp : conj (roots i) * roots j = 1
    · have he := edge_paired m a (roots i) (roots j) hp
      rw [hzero] at he
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hr)
    · exact edge_off_root m a a0 _ _ (hroots i) (hroots j) hp
  have hvanish (x : ℕ → ℂ) : edge m a x mode = 0 := by
    obtain ⟨amps, hx⟩ := synthesis_surjective m roots hinj x
    have hmode : edge m a mode (synthesis m roots amps) = 0 := by
      rw [edge_synthesis]
      apply sum_eq_zero
      intro i _
      have he := edge_swap m a (fun k => roots i^k) mode
      rw [htest i, map_zero] at he
      rw [neg_eq_zero.mp he.symm, mul_zero]
    rw [edge_congr_right m a _ _ _ hx] at hmode
    have he := edge_swap m a mode x
    rw [hmode, map_zero] at he
    exact neg_eq_zero.mp he.symm
  have hz := edge_nondegenerate m a ha mode hvanish 0 (by have := j.isLt; omega)
  simp [mode] at hz

/-- The exact sharp edge pairing recovers every local modal coefficient,
including nonunit roots paired by reciprocal conjugation. -/
private theorem modal_extraction_aux (m : ℕ) (a : ℕ → ℂ) (a0 : ℝ)
    (roots : Fin (2*m) → ℂ) (σ : Equiv.Perm (Fin (2*m)))
    (hroots : ∀ j, characteristic m a a0 (roots j) = 0)
    (hinj : Function.Injective roots)
    (hpair : ∀ j, conj (roots (σ j))*roots j = 1)
    (ha : a m ≠ 0) (x : ℕ → ℂ) :
    ∃! amps : Fin (2*m) → ℂ,
      (∀ k, k < 2*m → synthesis m roots amps k = x k) ∧
      (∀ j, amps j = roots j^m * edge m a (fun k => roots (σ j)^k) x /
                       moment m a (roots j)) := by
  have hsimple := moment_ne_zero m a a0 roots σ ha hroots hinj hpair
  obtain ⟨amps,hx⟩ := synthesis_surjective m roots hinj x
  refine ⟨amps,⟨hx,?_⟩,?_⟩
  · intro j
    have he := modal_pair m a a0 roots σ hroots hinj hpair amps j
    rw [edge_congr_right m a _ _ _ hx] at he
    apply (eq_div_iff (hsimple j)).mpr
    rw [he]
    ring
  · intro ys hy
    funext j
    rw [hy.2 j]
    have he := modal_pair m a a0 roots σ hroots hinj hpair amps j
    rw [edge_congr_right m a _ _ _ hx] at he
    rw [he, mul_comm, mul_div_cancel_right₀ _ (hsimple j)]

private theorem edge_sub (m : ℕ) (a : ℕ → ℂ) (t x y : ℕ → ℂ) :
    edge m a t x - edge m a t y = edge m a t (fun k => x k - y k) := by
  unfold edge
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  ring

private theorem edge_bound (m : ℕ) (a : ℕ → ℂ) (t x : ℕ → ℂ) (M : ℝ)
    (hx : ∀ k, k < 2*m → ‖x k‖ ≤ M) :
    ‖edge m a t x‖ ≤
      (∑ l ∈ range m, ∑ r ∈ range (l+1),
        (‖t (m-(l+1)+r)‖ + ‖t (m+r)‖) * ‖a (l+1)‖) * M := by
  unfold edge
  rw [sum_mul]
  calc
    _ ≤ ∑ l ∈ range m, ‖∑ r ∈ range (l+1),
        (conj (t (m-(l+1)+r)) * a (l+1) * x (m+r) -
          conj (t (m+r)) * conj (a (l+1)) * x (m-(l+1)+r))‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro l hl
      rw [sum_mul]
      apply le_trans (norm_sum_le _ _)
      apply sum_le_sum
      intro r hr
      have hleft : m-(l+1)+r < 2*m := by
        have := mem_range.mp hl
        have := mem_range.mp hr
        omega
      have hright : m+r < 2*m := by
        have := mem_range.mp hl
        have := mem_range.mp hr
        omega
      apply le_trans (norm_sub_le _ _)
      simp only [norm_mul, Complex.norm_conj]
      rw [add_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx _ hright) (by positivity))
        (mul_le_mul_of_nonneg_left (hx _ hleft) (by positivity))

/-- Coefficients and a complete list of distinct reciprocal-conjugate modes. -/
public structure Problem where
  m : ℕ
  a : ℕ → ℂ
  a0 : ℝ
  roots : Fin (2*m) → ℂ
  pairing : Equiv.Perm (Fin (2*m))

/-- Read the modal amplitude from one block of boundary values by its paired Green edge. -/
@[expose] public noncomputable def readout (p : Problem) (x : ℕ → ℂ) (j : Fin (2*p.m)) : ℂ :=
  p.roots j^p.m * edge p.m p.a (fun k => p.roots (p.pairing j)^k) x /
    moment p.m p.a (p.roots j)

/-- The finite Hermitian Laurent Green form isolates reciprocal-conjugate root
amplitudes, with a nonvanishing denominator and an explicit perturbation bound. -/
public theorem modal_extraction :
    ∀ p : Problem,
      let observe : (ℕ → ℂ) → Fin (2*p.m) → ℂ := readout p
      p.a p.m ≠ 0 →
      (∀ j, characteristic p.m p.a p.a0 (p.roots j) = 0) →
      Function.Injective p.roots →
      (∀ j, conj (p.roots (p.pairing j)) * p.roots j = 1) →
      (∀ j, moment p.m p.a (p.roots j) ≠ 0) ∧
      (∀ x, (∀ y, edge p.m p.a y x = 0) →
        ∀ k, k < 2*p.m → x k = 0) ∧
      (∀ x, ∃! amps : Fin (2*p.m) → ℂ,
        (∀ k, k < 2*p.m → synthesis p.m p.roots amps k = x k) ∧
        (∀ j, amps j = observe x j)) ∧
      (∀ x y : ℕ → ℂ, ∀ M : ℝ, (∀ k, k < 2*p.m → ‖x k-y k‖ ≤ M) →
        ∀ j, ‖observe x j - observe y j‖ ≤
          ‖p.roots j^p.m‖ / ‖moment p.m p.a (p.roots j)‖ *
          (∑ l ∈ range p.m, ∑ r ∈ range (l+1),
            (‖p.roots (p.pairing j)^(p.m-(l+1)+r)‖ +
              ‖p.roots (p.pairing j)^(p.m+r)‖) * ‖p.a (l+1)‖) * M) := by
  intro p observe ha hroots hinj hpair
  refine ⟨moment_ne_zero p.m p.a p.a0 p.roots p.pairing ha hroots hinj hpair,
    (fun x h => edge_nondegenerate p.m p.a ha x h),
    (fun x => modal_extraction_aux p.m p.a p.a0 p.roots p.pairing hroots hinj hpair ha x),
    ?_⟩
  intro x y M hxy j
  change ‖readout p x j - readout p y j‖ ≤ _
  unfold readout
  rw [← sub_div, ← mul_sub, edge_sub, norm_div, norm_mul]
  have hb := mul_le_mul_of_nonneg_left (edge_bound p.m p.a (fun k => p.roots (p.pairing j)^k)
    (fun k => x k-y k) M hxy)
    (show 0 ≤ ‖p.roots j^p.m‖ / ‖moment p.m p.a (p.roots j)‖ by positivity)
  convert hb using 1 <;> ring

end D5.S3.HilbertOperators.ReciprocalLaurentGreen
