/- GID: D5/S3/Quantum/AURICOmega/SevenSlotThreeCycle/LocalProjections
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The three-cycle fixed locus has points in every p-adic completion. -/

import D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle.Frames
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

open Polynomial

namespace D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle

variable {F : Type*} [Field F] [Fintype F]

private theorem squares_cover_half [DecidableEq F] (S : Finset F)
    (hS : S = Finset.univ.image (fun x : F => x ^ 2)) :
    Fintype.card F ≤ 2 * S.card := by
  subst S
  rw [← Finset.card_univ]
  apply Finset.card_le_mul_card_image
  intro v hv
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hv
  apply le_trans (Finset.card_le_card (t := {a, -a}) ?_)
  · exact (Finset.card_insert_le a {-a}).trans (by simp)
  intro x hx
  have hxs := (Finset.mem_filter.mp hx).2
  have hfactor : (x - a) * (x + a) = 0 := by linear_combination hxs - ha
  rcases mul_eq_zero.mp hfactor with hh | hh
  · simp [sub_eq_zero.mp hh]
  · have heq : x = -a := by linear_combination hh
    simp [heq]

/-- A nonsingular coefficient gives a representation of every element by the binary norm form. -/
private theorem finite_field_binary_norm (hodd : Odd (Fintype.card F)) (c d : F)
    (hc : c ≠ 0) : ∃ x y : F, x ^ 2 + c * y ^ 2 = d := by
  classical
  let S : Finset F := Finset.univ.image (fun x => x ^ 2)
  let g (v : F) := d - c * v
  let T := S.image g
  have hg : Function.Injective g := by
    intro x y heq
    dsimp [g] at heq
    apply mul_left_cancel₀ hc
    exact sub_right_inj.mp heq
  have hcount := squares_cover_half S rfl
  have ht : T.card = S.card := Finset.card_image_of_injective _ hg
  by_contra! hn
  have hdisjoint : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hz
    obtain ⟨v, hv, hv'⟩ := Finset.mem_image.mp hz'
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hv
    apply hn x y
    dsimp [g] at hv'
    linear_combination hx + c * hy - hv'
  have hall : S.card + T.card ≤ Fintype.card F :=
    (Finset.card_union_of_disjoint hdisjoint).symm.trans_le (Finset.card_le_univ _)
  obtain ⟨n, hn⟩ := hodd
  omega

variable {p : ℕ} [Fact p.Prime]

private theorem residue_zero_iff_norm_lt_one (z : ℤ_[p]) :
    PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  change z ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) ↔ _
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    PadicInt.norm_lt_one_iff_dvd]

private theorem norm_derivative_eq_one_of_residue_ne_zero (z : ℤ_[p])
    (h : PadicInt.toZMod z ≠ 0) : ‖z‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one z) (le_of_not_gt (fun hz => h ((residue_zero_iff_norm_lt_one z).2 hz)))

/-- A square root lifts if its mod-p derivative is a unit. -/
private theorem padic_square_of_approximation (c u a : ℤ_[p])
    (r : PadicInt.toZMod (c * a ^ 2 - u) = 0)
    (d : PadicInt.toZMod (2 * c * a) ≠ 0) :
    ∃ x : ℤ_[p], c * x ^ 2 = u := by
  let F : Polynomial ℤ_[p] := C c * X ^ 2 - C u
  have eval (z : ℤ_[p]) : F.aeval z = c * z ^ 2 - u := by simp [F]
  have deriv : F.derivative.aeval a = 2 * c * a := by
    simp [F, Polynomial.derivative_pow] <;> ring
  have h : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [eval, deriv, norm_derivative_eq_one_of_residue_ne_zero _ d, one_pow]
    exact (residue_zero_iff_norm_lt_one _).1 r
  obtain ⟨x, hx, _⟩ := hensels_lemma h
  exact ⟨x, sub_eq_zero.mp ((eval x).symm.trans hx)⟩

variable {p : ℕ} [Fact p.Prime]

private theorem residue_small_ne_zero (n : ℕ) (hn : Nat.Prime n) (hp : p ≠ n) :
    (n : ZMod p) ≠ 0 := by
  intro hz
  have hd := (CharP.cast_eq_zero_iff (ZMod p) p n).1 hz
  exact hp (((Nat.dvd_prime hn).1 hd).resolve_left (Fact.out : p.Prime).ne_one)

private theorem padic_norm_five (h₂ : p ≠ 2) (h₃ : p ≠ 3) (h₅ : p ≠ 5) :
    ∃ x y : ℤ_[p], x ^ 2 + 3 * y ^ 2 = 5 := by
  have hp : p.Prime := Fact.out
  have hpodd : Odd (Fintype.card (ZMod p)) := by
    rw [ZMod.card]
    exact Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h₂)
  have two : (2 : ZMod p) ≠ 0 := residue_small_ne_zero 2 (by decide) h₂
  have three : (3 : ZMod p) ≠ 0 := residue_small_ne_zero 3 (by decide) h₃
  have five : (5 : ZMod p) ≠ 0 := residue_small_ne_zero 5 (by decide) h₅
  obtain ⟨x, y, hs⟩ := finite_field_binary_norm hpodd 3 5 three
  let x₀ : ℤ_[p] := x.val
  let y₀ : ℤ_[p] := y.val
  have hx₀ : PadicInt.toZMod x₀ = x := by simp [x₀]
  have hy₀ : PadicInt.toZMod y₀ = y := by simp [y₀]
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro he
      simp [hx, he, five.symm] at hs
    have lift : PadicInt.toZMod (3 * y₀ ^ 2 - (5 : ℤ_[p])) = 0 := by
      simp only [map_sub, map_mul, map_pow, map_ofNat, hy₀]
      apply sub_eq_zero.mpr
      simpa [hx] using hs
    have derivative : PadicInt.toZMod (2 * 3 * y₀) ≠ 0 := by
      simpa only [map_mul, map_ofNat, hy₀] using mul_ne_zero (mul_ne_zero two three) hy
    obtain ⟨y', hy'⟩ := padic_square_of_approximation _ _ _ lift derivative
    exact ⟨0, y', by simpa using hy'⟩
  · have lift : PadicInt.toZMod (x₀ ^ 2 - (5 - 3 * y₀ ^ 2)) = 0 := by
      simp only [map_sub, map_pow, map_mul, map_ofNat, hx₀, hy₀]
      linear_combination hs
    have derivative : PadicInt.toZMod (2 * x₀) ≠ 0 := by
      simpa only [map_mul, map_ofNat, hx₀] using mul_ne_zero two hx
    obtain ⟨x', hx'⟩ := padic_square_of_approximation 1 (5 - 3 * y₀ ^ 2) x₀
      (by simpa only [one_mul] using lift) (by simpa only [mul_one] using derivative)
    exact ⟨x', y₀, by linear_combination hx'⟩

private theorem ordinary_padic_fixed_projection (h₂ : p ≠ 2) (h₃ : p ≠ 3) (h₅ : p ≠ 5) :
    ∃ P : Matrix (Fin 7) (Fin 7) ℚ_[p], FixedProjection P := by
  obtain ⟨x, y, hxy⟩ := padic_norm_five h₂ h₃ h₅
  have hcast : (x : ℚ_[p]) ^ 2 + 3 * (y : ℚ_[p]) ^ 2 = 5 := by
    simpa only [map_pow, map_add, map_mul, map_ofNat, PadicInt.Coe.ringHom_apply] using
      congrArg (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) hxy
  apply fixed_projection_of_norm
    (a := 0) (b := 2 / 3) (x := (x : ℚ_[p]) / 3) (y := (y : ℚ_[p]) / 3)
  · norm_num
  · rw [div_pow, div_pow]
    linear_combination (1 / 9 : ℚ_[p]) * hcast

local instance two_prime : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance three_prime : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance five_prime : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem padic_two_sqrt_neg_seven : ∃ x : ℤ_[2], x ^ 2 = -7 := by
  let F : Polynomial ℤ_[2] := X ^ 2 + C 7
  have h₁ : F.aeval 1 = (2 : ℤ_[2]) ^ 3 := by norm_num [F]
  have h₂ : F.derivative.aeval 1 = (2 : ℤ_[2]) := by norm_num [F, Polynomial.derivative_pow]
  have h : ‖F.aeval (1 : ℤ_[2])‖ < ‖F.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
    have hnorm : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
    rw [h₁, h₂, norm_pow, hnorm]
    norm_num
  obtain ⟨x, hx, _⟩ := hensels_lemma h
  refine ⟨x, ?_⟩
  simp only [F, map_add, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self_apply] at hx
  exact eq_neg_of_add_eq_zero_left hx

private theorem two_adic_fixed_projection :
    ∃ P : Matrix (Fin 7) (Fin 7) ℚ_[2], FixedProjection P := by
  obtain ⟨x, hx⟩ := padic_two_sqrt_neg_seven
  have hx' : (x : ℚ_[2]) ^ 2 = -7 := by
    simpa only [map_pow, map_neg, map_ofNat, PadicInt.Coe.ringHom_apply] using
      congrArg (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2]) hx
  apply fixed_projection_of_norm (a := 0) (b := 2 / 3) (x := (x : ℚ_[2]) / 3) (y := 2 / 3)
  · norm_num
  · norm_num [div_pow, hx']

private theorem three_adic_fixed_projection :
    ∃ P : Matrix (Fin 7) (Fin 7) ℚ_[3], FixedProjection P := by
  obtain ⟨x, hx⟩ := padic_square_of_approximation (1 : ℤ_[3]) 49735 1
    (by norm_num [map_sub, map_pow, map_ofNat]; decide)
    (by norm_num [map_mul, map_ofNat]; decide)
  have hx' : (x : ℚ_[3]) ^ 2 = 49735 := by
    have h : x ^ 2 = (49735 : ℤ_[3]) := by simpa only [one_mul] using hx
    simpa only [map_pow, map_ofNat, PadicInt.Coe.ringHom_apply] using
      congrArg (PadicInt.Coe.ringHom : ℤ_[3] →+* ℚ_[3]) h
  apply fixed_projection_of_horizontal_product
    (a := 8 / 13) (b := 10 / 39) (x := 0) (y := (x : ℚ_[3]) / 507)
  · norm_num
  · norm_num
  · norm_num [div_pow, hx']

private theorem five_adic_fixed_projection :
    ∃ P : Matrix (Fin 7) (Fin 7) ℚ_[5], FixedProjection P := by
  obtain ⟨x, hx⟩ := padic_square_of_approximation (1 : ℤ_[5]) 3381 1
    (by norm_num [map_sub, map_pow, map_ofNat]; decide)
    (by norm_num [map_mul, map_ofNat]; decide)
  have hx' : (x : ℚ_[5]) ^ 2 = 3381 := by
    have h : x ^ 2 = (3381 : ℤ_[5]) := by simpa only [one_mul] using hx
    simpa only [map_pow, map_ofNat, PadicInt.Coe.ringHom_apply] using
      congrArg (PadicInt.Coe.ringHom : ℤ_[5] →+* ℚ_[5]) h
  apply fixed_projection_of_horizontal_product
    (a := 2 / 5) (b := 8 / 15) (x := (x : ℚ_[5]) / 75) (y := 0)
  · norm_num
  · norm_num
  · norm_num [div_pow, hx']

theorem padic_fixed_projection (p : ℕ) [Fact p.Prime] :
    ∃ P : Matrix (Fin 7) (Fin 7) ℚ_[p], FixedProjection P := by
  rcases eq_or_ne p 2 with rfl | h₂
  · exact two_adic_fixed_projection
  rcases eq_or_ne p 3 with rfl | h₃
  · exact three_adic_fixed_projection
  rcases eq_or_ne p 5 with rfl | h₅
  · exact five_adic_fixed_projection
  exact ordinary_padic_fixed_projection h₂ h₃ h₅

end D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle
