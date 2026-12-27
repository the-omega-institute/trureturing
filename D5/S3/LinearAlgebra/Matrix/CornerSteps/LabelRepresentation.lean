/- GID: D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mod 2, for even n, corner steps, transposes and J-I are label swaps in S_(n+2). -/

import Batteries.Tactic.OpenPrivate
import D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The representation of the symmetric group on `n + 2` labels

Let `n` be even. The symmetric group of the `n + 2` labels `0, 1, …, n, ∞` acts on `𝔽₂ⁿ`, the even
sets of labels modulo complement, written in the basis `{0, k}`. Modulo two the corner step `C_k` is
the transposition `(0 k)`, its transpose is `(k ∞)`, the centre step `M₀ = J - I` is `(0 ∞)`, and
the permutation matrix of `(i j)` is `(i j)`. The representation is faithful for `n ≥ 4`, its image
is a proper subgroup of `SL(n, 𝔽₂)` for `n ≥ 4`, and it preserves the nondegenerate alternating form
`xᵀ M₀ y`. Over the integers `M₀ C_k = C_kᵀ M₀`.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation

open _root_.Matrix hiding transvection
open _root_.Matrix.SpecialLinearGroup (transvection)
open D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
open D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup
open D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
open private transvection_mulVec from
  D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
open private updateRow_eq from D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup
open private eq_top_of_star_swaps from
  D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerStabilizer
open scoped MatrixGroups

variable {n : ℕ}

/-! ### The centre step -/

/-- The centre step `M₀ = J - I`, where all entries of `J` are one. -/
def centreStep (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  (Matrix.of fun _ _ => 1) - 1

/-- The centre step replaces a coordinate by the sum of the others. -/
private theorem centreStep_mulVec {R : Type*} [CommRing R] (x : Fin n → R) (l : Fin n) :
    (centreStep n R *ᵥ x) l = ∑ i, x i - x l := by
  rw [centreStep, sub_mulVec, one_mulVec, Pi.sub_apply]
  simp [mulVec, dotProduct]

private theorem centreStep_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (centreStep n R).map f = centreStep n S := by
  ext i j
  simp [centreStep, Matrix.one_apply, apply_ite f]

/-- **The centre step intertwines a corner step and its transpose.** For every `n` and `k` the
integral matrices satisfy `M₀ C_k = C_kᵀ M₀`. -/
theorem centreStep_mul_cornerStep (k : Fin n) :
    centreStep n ℤ * (cornerStep k).1 = (cornerStep k).1ᵀ * centreStep n ℤ := by
  have h : (cornerStep k).1 = 1 + vecMulVec (Pi.single k 1) (1 - Pi.single k 1) :=
    updateRow_eq k
  have hM : centreStep n ℤ *ᵥ Pi.single k 1 = 1 - Pi.single k 1 := by
    ext l; rw [centreStep_mulVec]; simp
  have hMt : (centreStep n ℤ)ᵀ = centreStep n ℤ := by
    ext i j; simp [centreStep, Matrix.one_apply, eq_comm]
  rw [h, transpose_add, transpose_one, transpose_vecMulVec, mul_add, mul_one, add_mul, one_mul,
    mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hMt, hM]

/-! ### The representation -/

/-- The `n + 2` labels `0, 1, …, n, ∞` as vectors over `𝔽₂`: `0 ↦ 0`, `k ↦ e_k`, `∞ ↦ 1`. -/
def labelVec (n : ℕ) : Fin (n + 2) → Fin n → ZMod 2 :=
  Fin.cons 0 (Fin.snoc (fun k => Pi.single k 1) 1)

/-- The label `k ∈ {1, …, n}`. -/
def coordLabel (k : Fin n) : Fin (n + 2) := k.castSucc.succ

/-- The label `∞`. -/
def inftyLabel (n : ℕ) : Fin (n + 2) := (Fin.last n).succ

private theorem labelVec_zero : labelVec n 0 = 0 := rfl

private theorem labelVec_coordLabel (k : Fin n) : labelVec n (coordLabel k) = Pi.single k 1 := by
  simp [labelVec, coordLabel]

private theorem labelVec_inftyLabel : labelVec n (inftyLabel n) = 1 := by
  simp [labelVec, inftyLabel]

private theorem label_cases {p : Fin (n + 2) → Prop} (h0 : p 0) (hk : ∀ k, p (coordLabel k))
    (ht : p (inftyLabel n)) (a : Fin (n + 2)) : p a :=
  Fin.cases h0 (fun a => Fin.lastCases ht (fun k => hk k) a) a

private theorem coordLabel_injective : Function.Injective (coordLabel (n := n)) := fun _ _ h =>
  Fin.castSucc_injective n (Fin.succ_injective _ h)

private theorem coordLabel_ne_zero (k : Fin n) : coordLabel k ≠ 0 := Fin.succ_ne_zero _

private theorem coordLabel_ne_inftyLabel (k : Fin n) : coordLabel k ≠ inftyLabel n := fun h =>
  (Fin.castSucc_lt_last k).ne (Fin.succ_injective _ h)

private theorem inftyLabel_ne_zero : inftyLabel n ≠ 0 := Fin.succ_ne_zero _

private theorem two_add (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)

private theorem sum_labelVec : ∑ a, labelVec n a = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h1 : ∀ k : Fin n, labelVec n k.castSucc.succ = Pi.single k 1 := labelVec_coordLabel
  have h2 : labelVec n (Fin.last n).succ = 1 := labelVec_inftyLabel
  simp only [h1, h2, labelVec_zero, zero_add]
  have : ∑ k : Fin n, (Pi.single k 1 : Fin n → ZMod 2) = 1 := by
    rw [← Finset.univ_sum_single (1 : Fin n → ZMod 2)]; rfl
  rw [this, two_add]

/-- The matrix over `𝔽₂` attached to a permutation of the labels: the column `j` is
`σ(0) + σ(j)`. -/
def labelMatrix (σ : Equiv.Perm (Fin (n + 2))) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => labelVec n (σ 0) i + labelVec n (σ (coordLabel j)) i

private theorem labelMatrix_mulVec (he : Even n) (σ : Equiv.Perm (Fin (n + 2))) (a : Fin (n + 2)) :
    labelMatrix σ *ᵥ labelVec n a = labelVec n (σ 0) + labelVec n (σ a) := by
  refine label_cases (p := fun a => labelMatrix σ *ᵥ labelVec n a =
    labelVec n (σ 0) + labelVec n (σ a)) ?_ (fun j => ?_) ?_ a
  · rw [labelVec_zero, mulVec_zero, two_add]
  · rw [labelVec_coordLabel, mulVec_single_one]; rfl
  · have h1 : labelMatrix σ *ᵥ labelVec n (inftyLabel n) =
        ∑ j : Fin n, (labelVec n (σ 0) + labelVec n (σ (coordLabel j))) := by
      ext i
      simp [labelVec_inftyLabel, mulVec, dotProduct, labelMatrix, Finset.sum_apply]
    have h2 : ∑ j : Fin n, labelVec n (σ (coordLabel j)) =
        labelVec n (σ 0) + labelVec n (σ (inftyLabel n)) := by
      have h3 := (Equiv.sum_comp σ (labelVec n)).trans sum_labelVec
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at h3
      have h4 : ∑ j : Fin n, labelVec n (σ (coordLabel j)) =
          (labelVec n (σ 0) + (∑ j : Fin n, labelVec n (σ (coordLabel j)) +
            labelVec n (σ (inftyLabel n)))) +
            (labelVec n (σ 0) + labelVec n (σ (inftyLabel n))) := by
        have e1 := two_add (labelVec n (σ 0))
        have e2 := two_add (labelVec n (σ (inftyLabel n)))
        calc _ = ∑ j : Fin n, labelVec n (σ (coordLabel j)) +
              (labelVec n (σ 0) + labelVec n (σ 0)) +
              (labelVec n (σ (inftyLabel n)) + labelVec n (σ (inftyLabel n))) := by
                rw [e1, e2, add_zero, add_zero]
          _ = _ := by abel
      rw [h4]
      change labelVec n (σ 0) + (∑ j : Fin n, labelVec n (σ (coordLabel j)) +
        labelVec n (σ (inftyLabel n))) = 0 at h3
      rw [h3, zero_add]
    rw [h1, Finset.sum_add_distrib, h2]
    have h5 : ∑ _j : Fin n, labelVec n (σ 0) = 0 := by
      have h : ∀ (k : ℕ) (y : Fin n → ZMod 2), Even k → k • y = 0 := by
        rintro _ y ⟨m, rfl⟩
        rw [add_nsmul, two_add]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h _ _ he]
    rw [h5, zero_add]

private theorem labelMatrix_mul (he : Even n) (σ τ : Equiv.Perm (Fin (n + 2))) :
    labelMatrix (σ * τ) = labelMatrix σ * labelMatrix τ := by
  ext i j
  have h1 : (labelMatrix σ * labelMatrix τ) i j =
      (labelMatrix σ *ᵥ (labelVec n (τ 0) + labelVec n (τ (coordLabel j)))) i := rfl
  rw [h1, mulVec_add, labelMatrix_mulVec he, labelMatrix_mulVec he]
  have e1 := congrFun (two_add (labelVec n (σ 0))) i
  simp only [Pi.add_apply, Pi.zero_apply] at e1 ⊢
  change labelVec n (σ (τ 0)) i + labelVec n (σ (τ (coordLabel j))) i = _
  linear_combination -e1

private theorem labelMatrix_one : labelMatrix (1 : Equiv.Perm (Fin (n + 2))) = 1 := by
  ext i j
  change labelVec n 0 i + labelVec n (coordLabel j) i = _
  rw [labelVec_zero, labelVec_coordLabel, Pi.zero_apply, zero_add, Matrix.one_apply,
    Pi.single_apply]

/-- For even `n`, the representation of the symmetric group of the labels `{0, 1, …, n, ∞}` on
`𝔽₂ⁿ` (even subsets of the labels modulo complement, in the basis `{0, k}`). Its range is `Σ_n`. -/
def labelRep (he : Even n) : Equiv.Perm (Fin (n + 2)) →* SL(n, ZMod 2) where
  toFun σ := ⟨labelMatrix σ, by
    have h1 : (labelMatrix σ).det * (labelMatrix σ⁻¹).det = 1 := by
      rw [← det_mul, ← labelMatrix_mul he, mul_inv_cancel, labelMatrix_one, det_one]
    have h2 : ∀ x y : ZMod 2, x * y = 1 → x = 1 := by decide
    exact h2 _ _ h1⟩
  map_one' := Subtype.ext labelMatrix_one
  map_mul' σ τ := Subtype.ext (labelMatrix_mul he σ τ)

private theorem labelRep_mulVec (he : Even n) (σ : Equiv.Perm (Fin (n + 2))) (a : Fin (n + 2)) :
    (labelRep he σ).1 *ᵥ labelVec n a = labelVec n (σ 0) + labelVec n (σ a) :=
  labelMatrix_mulVec he σ a

private theorem labelRep_apply (he : Even n) (σ : Equiv.Perm (Fin (n + 2))) (i j : Fin n) :
    (labelRep he σ).1 i j = labelVec n (σ 0) i + labelVec n (σ (coordLabel j)) i := rfl

private theorem reduction_cornerStep_apply (q : ℕ) (k i j : Fin n) :
    (reduction q (cornerStep k)).1 i j =
      if i = k then 1 else (1 : Matrix (Fin n) (Fin n) (ZMod q)) i j := by
  have : (reduction q (cornerStep k)).1 i j =
      (((1 : Matrix (Fin n) (Fin n) ℤ).updateRow k 1 i j : ℤ) : ZMod q) := rfl
  rw [this, Matrix.updateRow_apply]
  split_ifs
  · simp
  · rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

/-- **The four kinds of transpositions.** For even `n` the reductions modulo two of the corner step
`C_k`, of its transpose, of the centre step `M₀` and of the permutation matrix of `(i j)` are the
images of the transpositions `(0 k)`, `(k ∞)`, `(0 ∞)` and `(i j)` of the labels. -/
theorem labelRep_swap (he : Even n) :
    (∀ k, labelRep he (Equiv.swap 0 (coordLabel k)) = reduction 2 (cornerStep k)) ∧
      (∀ k, labelRep he (Equiv.swap (coordLabel k) (inftyLabel n)) =
        reduction 2 (cornerStep k).transpose) ∧
      (labelRep he (Equiv.swap 0 (inftyLabel n))).1 = centreStep n (ZMod 2) ∧
      ∀ i j, (labelRep he (Equiv.swap (coordLabel i) (coordLabel j))).1 =
        (Equiv.swap i j).permMatrix (ZMod 2) := by
  refine ⟨fun k => ?_, fun k => ?_, ?_, fun i j => ?_⟩
  · apply Subtype.ext
    ext i j
    rw [labelRep_apply, reduction_cornerStep_apply, Equiv.swap_apply_left, labelVec_coordLabel]
    by_cases hj : j = k
    · subst hj
      rw [Equiv.swap_apply_right, labelVec_zero]
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    · rw [Equiv.swap_apply_of_ne_of_ne (coordLabel_ne_zero j)
        (fun h => hj (coordLabel_injective h)), labelVec_coordLabel]
      by_cases hi : i = k
      · subst hi; simp [Ne.symm hj]
      · simp [hi, Matrix.one_apply, Pi.single_apply]
  · apply Subtype.ext
    ext i j
    have h1 : (reduction 2 (cornerStep k).transpose).1 i j =
        (reduction 2 (cornerStep k)).1 j i := rfl
    rw [h1, labelRep_apply, reduction_cornerStep_apply,
      Equiv.swap_apply_of_ne_of_ne (coordLabel_ne_zero k).symm inftyLabel_ne_zero.symm,
      labelVec_zero, Pi.zero_apply, zero_add]
    by_cases hj : j = k
    · subst hj
      rw [Equiv.swap_apply_left, labelVec_inftyLabel]; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hj (coordLabel_injective h))
        (coordLabel_ne_inftyLabel j), labelVec_coordLabel]
      simp [hj, Matrix.one_apply, Pi.single_apply, eq_comm]
  · ext i j
    rw [labelRep_apply, Equiv.swap_apply_left, labelVec_inftyLabel,
      Equiv.swap_apply_of_ne_of_ne (coordLabel_ne_zero j) (coordLabel_ne_inftyLabel j),
      labelVec_coordLabel]
    have h2 : ∀ x : ZMod 2, x = -x := by decide
    simp only [centreStep, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, Pi.one_apply,
      Pi.single_apply, sub_eq_add_neg, ← h2]
  · ext a b
    rw [labelRep_apply,
      Equiv.swap_apply_of_ne_of_ne (coordLabel_ne_zero i).symm (coordLabel_ne_zero j).symm,
      labelVec_zero, Pi.zero_apply, zero_add, coordLabel_injective.swap_apply, labelVec_coordLabel,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    simp only [Pi.single_apply, Equiv.toPEquiv_apply, Option.mem_some_iff]
    congr 1
    rw [eq_iff_iff, ← Equiv.symm_apply_eq, Equiv.symm_swap]

private theorem labelVec_injective (hn : 2 ≤ n) : Function.Injective (labelVec n) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have h01 : ∀ k : Fin n, (Pi.single k 1 : Fin n → ZMod 2) ≠ 0 := fun k h => by
    have := congrFun h k; simp at this
  have h1 : ∀ k : Fin n, (Pi.single k 1 : Fin n → ZMod 2) ≠ 1 := fun k h => by
    obtain ⟨j, hj⟩ := exists_ne k
    have := congrFun h j; simp [hj] at this
  have h10 : (1 : Fin n → ZMod 2) ≠ 0 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp at this
  intro a b
  refine label_cases (p := fun a => labelVec n a = labelVec n b → a = b) ?_ (fun k => ?_) ?_ a <;>
    refine label_cases (p := fun b => labelVec n _ = labelVec n b → _ = b) ?_ (fun l => ?_) ?_ b <;>
    simp only [labelVec_zero, labelVec_coordLabel, labelVec_inftyLabel]
  · simp
  · intro h; exact absurd h.symm (h01 l)
  · intro h; exact absurd h.symm h10
  · intro h; exact absurd h (h01 k)
  · intro h
    have := congrFun h k
    by_cases hkl : k = l
    · rw [hkl]
    · simp [hkl] at this
  · intro h; exact absurd h (h1 k)
  · intro h; exact absurd h h10
  · intro h; exact absurd h.symm (h1 l)
  · simp

private theorem labelRep_injective (hn : 3 ≤ n) (he : Even n) :
    Function.Injective (labelRep he) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have key : ∀ a, labelVec n a = labelVec n (σ 0) + labelVec n (σ a) := by
    intro a
    rw [← labelRep_mulVec he σ a, hσ, SpecialLinearGroup.coe_one, one_mulVec]
  have key' : ∀ b, ∃ a, labelVec n a = labelVec n (σ 0) + labelVec n b := fun b =>
    ⟨σ.symm b, by rw [key, Equiv.apply_symm_apply]⟩
  -- a vector with a zero coordinate and two nonzero coordinates is not a label
  have bad : ∀ (v : Fin n → ZMod 2) (i j k : Fin n), i ≠ j → v i ≠ 0 → v j ≠ 0 → v k = 0 →
      ∀ a, labelVec n a ≠ v := by
    intro v i j k hij hi hj hk a
    refine label_cases (p := fun a => labelVec n a ≠ v) ?_ (fun l => ?_) ?_ a
    · rintro rfl; exact hi rfl
    · rintro rfl
      rw [labelVec_coordLabel] at hi hj
      have h1 : i = l := by by_contra h; simp [h] at hi
      have h2 : j = l := by by_contra h; simp [h] at hj
      exact hij (h1.trans h2.symm)
    · rintro rfl; rw [labelVec_inftyLabel] at hk; exact one_ne_zero hk
  have h0 : σ 0 = 0 := by
    revert key'
    refine label_cases (p := fun x => (∀ b, ∃ a, labelVec n a = labelVec n x + labelVec n b) →
      x = 0) (fun _ => rfl) (fun k h => ?_) (fun h => ?_) (σ 0)
    · exfalso
      obtain ⟨j, hjk, -⟩ := Fin.exists_ne_and_ne_of_two_lt k k hn
      obtain ⟨l, hlk, hlj⟩ := Fin.exists_ne_and_ne_of_two_lt k j hn
      obtain ⟨a, ha⟩ := h (coordLabel j)
      rw [labelVec_coordLabel, labelVec_coordLabel] at ha
      exact bad _ k j l hjk.symm (by simp [hjk.symm]) (by simp [hjk]) (by simp [hlk, hlj]) a ha
    · exfalso
      let k : Fin n := ⟨0, by omega⟩
      obtain ⟨j, hjk, -⟩ := Fin.exists_ne_and_ne_of_two_lt k k hn
      obtain ⟨l, hlk, hlj⟩ := Fin.exists_ne_and_ne_of_two_lt k j hn
      obtain ⟨a, ha⟩ := h (coordLabel k)
      rw [labelVec_coordLabel, labelVec_inftyLabel] at ha
      exact bad _ j l k hlj.symm (by simp [hjk]) (by simp [hlk]) (by simp; decide) a ha
  ext1 a
  apply labelVec_injective (by omega)
  have := key a
  rw [h0, labelVec_zero, zero_add] at this
  exact this.symm

/-- **The invariant form.** For even `n` the form `xᵀ M₀ y` over `𝔽₂` is alternating and has
determinant one, and the representation of the symmetric group of the labels preserves it. -/
theorem labelRep_form (he : Even n) :
    (∀ x : Fin n → ZMod 2, x ⬝ᵥ centreStep n (ZMod 2) *ᵥ x = 0) ∧
      (centreStep n (ZMod 2)).det = 1 ∧
      ∀ σ, (labelRep he σ).1ᵀ * centreStep n (ZMod 2) * (labelRep he σ).1 =
        centreStep n (ZMod 2) := by
  obtain ⟨hswap, -, hinfty, -⟩ := labelRep_swap he
  refine ⟨fun x => ?_, hinfty ▸ (labelRep he _).2, fun σ => ?_⟩
  · have h : ∀ a : ZMod 2, a * a = a := by decide
    have h1 : x ⬝ᵥ centreStep n (ZMod 2) *ᵥ x = (∑ i, x i) * (∑ i, x i) - ∑ i, x i * x i := by
      simp only [dotProduct, centreStep_mulVec, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h1, h (∑ i, x i), Finset.sum_congr rfl fun i _ => h (x i), sub_self]
  · let H : Subgroup (Equiv.Perm (Fin (n + 2))) :=
      { carrier := {σ | (labelRep he σ).1ᵀ * centreStep n (ZMod 2) * (labelRep he σ).1 =
          centreStep n (ZMod 2)}
        one_mem' := by simp
        mul_mem' := by
          intro σ τ hσ hτ
          change (labelRep he σ).1ᵀ * centreStep n (ZMod 2) * (labelRep he σ).1 =
            centreStep n (ZMod 2) at hσ
          change (labelRep he τ).1ᵀ * centreStep n (ZMod 2) * (labelRep he τ).1 =
            centreStep n (ZMod 2) at hτ
          change (labelRep he (σ * τ)).1ᵀ * centreStep n (ZMod 2) * (labelRep he (σ * τ)).1 =
            centreStep n (ZMod 2)
          rw [map_mul, SpecialLinearGroup.coe_mul, transpose_mul]
          calc _ = (labelRep he τ).1ᵀ * ((labelRep he σ).1ᵀ * centreStep n (ZMod 2) *
                (labelRep he σ).1) * (labelRep he τ).1 := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hσ, hτ]
        inv_mem' := by
          intro σ hσ
          change (labelRep he σ).1ᵀ * centreStep n (ZMod 2) * (labelRep he σ).1 =
            centreStep n (ZMod 2) at hσ
          change (labelRep he σ⁻¹).1ᵀ * centreStep n (ZMod 2) * (labelRep he σ⁻¹).1 =
            centreStep n (ZMod 2)
          have h1 : (labelRep he σ).1 * (labelRep he σ⁻¹).1 = 1 := by
            rw [← SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
              SpecialLinearGroup.coe_one]
          have h2 : (labelRep he σ⁻¹).1ᵀ * (labelRep he σ).1ᵀ = 1 := by
            rw [← transpose_mul, h1, transpose_one]
          calc _ = (labelRep he σ⁻¹).1ᵀ * ((labelRep he σ).1ᵀ * centreStep n (ZMod 2) *
                (labelRep he σ).1) * (labelRep he σ⁻¹).1 := by rw [hσ]
            _ = ((labelRep he σ⁻¹).1ᵀ * (labelRep he σ).1ᵀ) * centreStep n (ZMod 2) *
                ((labelRep he σ).1 * (labelRep he σ⁻¹).1) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one] }
    have hsq : ∀ a, (labelRep he (Equiv.swap 0 a)).1 * (labelRep he (Equiv.swap 0 a)).1 = 1 := by
      intro a
      rw [← SpecialLinearGroup.coe_mul, ← map_mul, Equiv.swap_mul_self, map_one,
        SpecialLinearGroup.coe_one]
    have : H = ⊤ := by
      apply eq_top_of_star_swaps 0
      refine label_cases ?_ (fun k => ?_) ?_
      · rw [Equiv.swap_self]; exact H.one_mem
      · change (labelRep he (Equiv.swap 0 (coordLabel k))).1ᵀ * centreStep n (ZMod 2) *
          (labelRep he (Equiv.swap 0 (coordLabel k))).1 = centreStep n (ZMod 2)
        have h1 : (labelRep he (Equiv.swap 0 (coordLabel k))).1ᵀ * centreStep n (ZMod 2) =
            centreStep n (ZMod 2) * (labelRep he (Equiv.swap 0 (coordLabel k))).1 := by
          have h2 := congrArg (fun M => M.map (Int.castRingHom (ZMod 2)))
            (centreStep_mul_cornerStep k)
          simp only [Matrix.map_mul, centreStep_map] at h2
          rw [hswap]
          exact h2.symm
        rw [h1, Matrix.mul_assoc, hsq, Matrix.mul_one]
      · change (labelRep he (Equiv.swap 0 (inftyLabel n))).1ᵀ * centreStep n (ZMod 2) *
          (labelRep he (Equiv.swap 0 (inftyLabel n))).1 = centreStep n (ZMod 2)
        rw [Matrix.mul_assoc, ← hinfty, hsq, Matrix.mul_one,
          hinfty, centreStep, transpose_sub, transpose_one]
        rfl
    exact (this ▸ Subgroup.mem_top σ : σ ∈ H)

/-- `E_ij(1)` does not preserve the form `xᵀ M₀ y`. -/
private theorem transvection_notMem_range (hn : 3 ≤ n) (he : Even n) {i j : Fin n} (hij : i ≠ j) :
    transvection hij (1 : ZMod 2) ∉ (labelRep he).range := by
  rintro ⟨σ, hσ⟩
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
  have h := (labelRep_form he).2.2 σ
  rw [hσ] at h
  have h1 : ((transvection hij (1 : ZMod 2)).1 *ᵥ Pi.single j 1) ⬝ᵥ (centreStep n (ZMod 2) *ᵥ
      ((transvection hij (1 : ZMod 2)).1 *ᵥ Pi.single k 1)) =
      (Pi.single j 1 : Fin n → ZMod 2) ⬝ᵥ (centreStep n (ZMod 2) *ᵥ Pi.single k 1) := by
    conv_rhs => rw [← h]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ (transvection hij (1 : ZMod 2)).1ᵀ,
      vecMul_transpose]
  have hT : ∀ x : Fin n → ZMod 2, (transvection hij (1 : ZMod 2)).1 *ᵥ x =
      x + Pi.single i (x j) := by
    intro x
    rw [transvection_mulVec, one_mul]
  rw [hT, hT] at h1
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hkj.symm, Pi.single_zero, add_zero,
    add_dotProduct, single_one_dotProduct, centreStep_mulVec, Pi.single_eq_of_ne hki.symm,
    sub_zero, Finset.sum_pi_single', Finset.mem_univ, ite_true] at h1
  revert h1; decide

/-- **Faithfulness and properness.** For even `n` the representation of the symmetric group of the
labels is faithful exactly when `n ≥ 4`, and its image `Σ_n` is all of `SL(n, 𝔽₂)` exactly when
`n ≤ 2`. -/
theorem labelRep_injective_iff_and_range_eq_top_iff (he : Even n) :
    (Function.Injective (labelRep he) ↔ 4 ≤ n) ∧ ((labelRep he).range = ⊤ ↔ n ≤ 2) := by
  refine ⟨⟨fun h => ?_, fun hn => labelRep_injective (by omega) he⟩, fun h => ?_, fun hn => ?_⟩
  · by_contra hcon
    obtain rfl | rfl : n = 0 ∨ n = 2 := by obtain ⟨k, rfl⟩ := he; omega
    · have : Equiv.swap (0 : Fin 2) 1 = 1 := h (Subsingleton.elim _ _)
      exact absurd this (by decide)
    · -- `(0 1)(2 ∞)` acts trivially
      have h1 : labelRep he (Equiv.swap 0 1 * Equiv.swap 2 3) = labelRep he 1 := by
        rw [map_one]
        exact Subtype.ext
          (show labelMatrix (n := 2) (Equiv.swap 0 1 * Equiv.swap 2 3) = 1 by decide)
      exact absurd (h h1) (by decide)
  · by_contra hn
    have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    exact transvection_notMem_range (by omega) he hij (h ▸ Subgroup.mem_top _)
  · rw [eq_top_iff, ← ((map_reduction_cornerGroup n 2).1).2 (Or.inl hn), cornerGroup,
      MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨_, (labelRep_swap he).1 k⟩

end D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation
