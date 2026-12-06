/- GID: D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cubic Weyl contact constructs matrix units and explicit right-ideal coordinates. -/

module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum

/-!
# Cubic Weyl spectral projections

The character polynomial gives actual self-adjoint idempotents in any complex
unital star algebra. The Weyl relation annihilates both nonconstant compressed
Fourier modes, giving the exact contact constant and normalized partial isometry.
This is the classical Weyl--Heisenberg argument, following the research proof in
trureturing-requests #1669 (comment 7453749562); no novelty is claimed.
-/

@[expose] public section

noncomputable section

namespace D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The character polynomial for the marked cubic eigenvalue `lam`. -/
def spectralProjection (X : A) (lam : ℂ) : A :=
  (1 / 3 : ℂ) • (1 + (lam⁻¹ • X) + (lam⁻¹ • X) ^ 2)

/-- The normalized contact from the `X` spectral corner to the `Y` corner. -/
def polarContact (X Y : A) (lam ν : ℂ) : A :=
  (Real.sqrt 3 : ℂ) • (spectralProjection Y ν * spectralProjection X lam)

private def average (U : A) : A := (1 / 3 : ℂ) • (1 + U + U ^ 2)

private theorem average_right (U : A) (hU : U ^ 3 = 1) :
    average U * U = average U := by
  unfold average
  rw [smul_mul_assoc, add_mul, add_mul, one_mul, ← pow_two, ← pow_succ, hU]
  congr 1
  abel

private theorem average_left (U : A) (hU : U ^ 3 = 1) :
    U * average U = average U := by
  unfold average
  rw [mul_smul_comm, mul_add, mul_add, mul_one, ← pow_two, ← pow_succ', hU]
  congr 1
  abel

private theorem average_idempotent (U : A) (hU : U ^ 3 = 1) :
    average U * average U = average U := by
  have h1 := average_right U hU
  have h2 : average U * U ^ 2 = average U := by
    rw [pow_two, ← mul_assoc, h1, h1]
  change average U * ((1 / 3 : ℂ) • (1 + U + U ^ 2)) = average U
  rw [mul_smul_comm, mul_add, mul_add, mul_one, h1, h2]
  module

private theorem average_star [StarRing A] [StarModule ℂ A] (U : A)
    (hU : U ^ 3 = 1) (hu : U ∈ unitary A) :
    star (average U) = average U := by
  have hs : star U = U ^ 2 := by
    calc
      star U = star U * U ^ 3 := by rw [hU, mul_one]
      _ = (star U * U) * U ^ 2 := by noncomm_ring
      _ = U ^ 2 := by rw [hu.1, one_mul]
  have hs2 : star (U ^ 2) = U := by
    rw [star_pow, hs, ← pow_mul]
    change U ^ (3 + 1) = U
    rw [pow_succ, hU, one_mul]
  unfold average
  simp only [star_smul, star_add, star_one, hs, hs2]
  norm_num
  module

private theorem normalize_cube (X : A) (lam : ℂ) (hX : X ^ 3 = 1)
    (hlam : lam ^ 3 = 1) : (lam⁻¹ • X) ^ 3 = 1 := by
  rw [smul_pow, inv_pow, hlam, inv_one, hX, one_smul]

private theorem normalize_unitary [StarRing A] [StarModule ℂ A] (X : A)
    (lam : ℂ) (hu : X ∈ unitary A)
    (hlam : lam ^ 3 = 1) : lam⁻¹ • X ∈ unitary A := by
  have hlam0 : lam ≠ 0 := by intro hz; simp [hz] at hlam
  have hn := Complex.norm_eq_one_of_pow_eq_one hlam (by norm_num : 3 ≠ 0)
  have hc : lam⁻¹ = star lam := Complex.inv_eq_conj hn
  apply Unitary.smul_mem_of_mem _ hu
  rw [hc]
  apply Unitary.star_mem
  constructor <;> simp [← hc, hlam0]

private theorem compressed_mode (U V : A) (c : ℂ) (hU : U ^ 3 = 1)
    (hUV : U * V = c • (V * U)) (hc : c ≠ 1) :
    average U * V * average U = 0 := by
  have he : average U * V * average U = c • (average U * V * average U) := by
    calc
      average U * V * average U = (average U * U) * V * average U := by
        rw [average_right U hU]
      _ = average U * (U * V) * average U := by simp only [mul_assoc]
      _ = c • (average U * V * (U * average U)) := by
        rw [hUV]
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = c • (average U * V * average U) := by rw [average_left U hU, mul_assoc]
  have hz : (1 - c) • (average U * V * average U) = 0 := by
    rw [sub_smul, one_smul, ← he, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hc))

private theorem average_compression (U V : A) (c : ℂ) (hU : U ^ 3 = 1)
    (hUV : U * V = c • (V * U)) (hc : c ≠ 1) (hc2 : c ^ 2 ≠ 1) :
    average U * average V * average U = (1 / 3 : ℂ) • average U := by
  have hUV2 : U * V ^ 2 = c ^ 2 • (V ^ 2 * U) := by
    calc
      U * V ^ 2 = (U * V) * V := by noncomm_ring
      _ = (c • (V * U)) * V := congrArg (fun W => W * V) hUV
      _ = c • (V * (U * V)) := by simp only [smul_mul_assoc, mul_assoc]
      _ = c ^ 2 • (V ^ 2 * U) := by
        rw [hUV, mul_smul_comm, smul_smul, pow_two]
        simp only [pow_two, mul_assoc]
  have h1 := compressed_mode U V c hU hUV hc
  have h2 := compressed_mode U (V ^ 2) (c ^ 2) hU hUV2 hc2
  change average U * ((1 / 3 : ℂ) • (1 + V + V ^ 2)) * average U = _
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
    average_idempotent U hU, h1, h2, add_zero]

/-- The character polynomial is a star projection, and its right ideal is exactly
the marked eigenspace of left multiplication by the original unitary. -/
theorem spectralProjection_spec [StarRing A] [StarModule ℂ A] (X : A) (lam : ℂ) (hX : X ^ 3 = 1)
    (hu : X ∈ unitary A) (hlam : lam ^ 3 = 1) :
    IsStarProjection (spectralProjection X lam) ∧
    X * spectralProjection X lam = lam • spectralProjection X lam ∧
    spectralProjection X lam * X = lam • spectralProjection X lam ∧
    ∀ a : A, spectralProjection X lam * a = a ↔ X * a = lam • a := by
  let U := lam⁻¹ • X
  have hU : U ^ 3 = 1 := normalize_cube X lam hX hlam
  have hlam0 : lam ≠ 0 := by intro hz; simp [hz] at hlam
  have hXU : lam • U = X := by simp [U, smul_smul, hlam0]
  have hE : spectralProjection X lam = average U := rfl
  have hl : X * spectralProjection X lam = lam • spectralProjection X lam := by
    rw [hE, ← hXU, smul_mul_assoc, average_left U hU]
  have hr : spectralProjection X lam * X = lam • spectralProjection X lam := by
    rw [hE, ← hXU, mul_smul_comm, average_right U hU]
  refine ⟨⟨?_, ?_⟩, hl, hr, ?_⟩
  · rw [hE]
    exact average_idempotent U hU
  · rw [hE]
    exact average_star U hU (normalize_unitary X lam hu hlam)
  · intro a
    constructor
    · intro ha
      calc
        X * a = X * (spectralProjection X lam * a) := by rw [ha]
        _ = lam • a := by rw [← mul_assoc, hl, smul_mul_assoc, ha]
    · intro ha
      have hUa : U * a = a := by simp [U, ha, smul_smul, hlam0]
      have hU2a : U ^ 2 * a = a := by rw [pow_two, mul_assoc, hUa, hUa]
      rw [hE]
      unfold average
      rw [smul_mul_assoc, add_mul, add_mul, one_mul, hUa, hU2a]
      module

/-- Exact two-sided cubic Weyl compression and its normalized partial isometry.
Neither compression identity is an assumption. All marks with cube one are included. -/
theorem contact [StarRing A] [StarModule ℂ A] (X Y : A) (ζ lam ν : ℂ)
    (hX : X ^ 3 = 1) (hY : Y ^ 3 = 1)
    (uX : X ∈ unitary A) (uY : Y ∈ unitary A) (hζ : IsPrimitiveRoot ζ 3)
    (hXY : X * Y = ζ • (Y * X)) (hlam : lam ^ 3 = 1) (hν : ν ^ 3 = 1) :
    let E := spectralProjection X lam
    let F := spectralProjection Y ν
    let P := polarContact X Y lam ν
    IsStarProjection E ∧ IsStarProjection F ∧
    (∀ a : A, E * a = a ↔ X * a = lam • a) ∧
    (∀ a : A, F * a = a ↔ Y * a = ν • a) ∧
    E * F * E = (1 / 3 : ℂ) • E ∧
    F * E * F = (1 / 3 : ℂ) • F ∧
    star P * P = E ∧ P * star P = F := by
  dsimp only
  let U := lam⁻¹ • X
  let V := ν⁻¹ • Y
  have hU : U ^ 3 = 1 := normalize_cube X lam hX hlam
  have hV : V ^ 3 = 1 := normalize_cube Y ν hY hν
  have hUV : U * V = ζ • (V * U) := by
    dsimp [U, V]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hXY, smul_smul]
    module
  have hVU : V * U = ζ ^ 2 • (U * V) := by
    have hz : ζ ^ 2 * ζ = 1 := by
      calc
        ζ ^ 2 * ζ = ζ ^ 3 := by ring
        _ = 1 := hζ.pow_eq_one
    calc
      V * U = (ζ ^ 2 * ζ) • (V * U) := by rw [hz, one_smul]
      _ = ζ ^ 2 • (U * V) := by rw [← smul_smul, ← hUV]
  have hz2 : IsPrimitiveRoot (ζ ^ 2) 3 := hζ.pow_of_coprime 2 (by decide)
  have hEF : spectralProjection X lam * spectralProjection Y ν * spectralProjection X lam =
      (1 / 3 : ℂ) • spectralProjection X lam :=
    average_compression U V ζ hU hUV (hζ.ne_one (by norm_num))
      (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  have hFE : spectralProjection Y ν * spectralProjection X lam * spectralProjection Y ν =
      (1 / 3 : ℂ) • spectralProjection Y ν :=
    average_compression V U (ζ ^ 2) hV hVU (hz2.ne_one (by norm_num))
      (hz2.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  obtain ⟨hpE, _, _, heig⟩ := spectralProjection_spec X lam hX uX hlam
  obtain ⟨hpF, _, _, hfig⟩ := spectralProjection_spec Y ν hY uY hν
  have hs : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨hpE, hpF, heig, hfig, hEF, hFE, ?_, ?_⟩
  · unfold polarContact
    simp only [star_smul, star_mul, hpE.isSelfAdjoint.star_eq,
      hpF.isSelfAdjoint.star_eq, Complex.star_def, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, smul_smul, hs]
    rw [show (spectralProjection X lam * spectralProjection Y ν) *
        (spectralProjection Y ν * spectralProjection X lam) =
        spectralProjection X lam * spectralProjection Y ν * spectralProjection X lam by
      simp only [mul_assoc, ← mul_assoc (spectralProjection Y ν), hpF.isIdempotentElem.eq]]
    rw [hEF, smul_smul]
    norm_num
  · unfold polarContact
    simp only [star_smul, star_mul, hpE.isSelfAdjoint.star_eq,
      hpF.isSelfAdjoint.star_eq, Complex.star_def, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, smul_smul, hs]
    rw [show (spectralProjection Y ν * spectralProjection X lam) *
        (spectralProjection X lam * spectralProjection Y ν) =
        spectralProjection Y ν * spectralProjection X lam * spectralProjection Y ν by
      simp only [mul_assoc, ← mul_assoc (spectralProjection X lam), hpE.isIdempotentElem.eq]]
    rw [hFE, smul_smul]
    norm_num

private theorem mark_cube (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3) (i : Fin 3) :
    (ζ ^ (i : ℕ)) ^ 3 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- Cubic character orthogonality and the resolution of the identity. -/
theorem spectral_resolution [StarRing A] [StarModule ℂ A] (X : A) (ζ : ℂ)
    (hX : X ^ 3 = 1) (uX : X ∈ unitary A) (hζ : IsPrimitiveRoot ζ 3) :
    (∀ i j : Fin 3, i ≠ j →
      spectralProjection X (ζ ^ (i : ℕ)) * spectralProjection X (ζ ^ (j : ℕ)) = 0) ∧
    (∑ i : Fin 3, spectralProjection X (ζ ^ (i : ℕ))) = 1 := by
  constructor
  · intro i j hij
    have hi := spectralProjection_spec X (ζ ^ (i : ℕ)) hX uX (mark_cube ζ hζ i)
    have hj := spectralProjection_spec X (ζ ^ (j : ℕ)) hX uX (mark_cube ζ hζ j)
    have hne : ζ ^ (i : ℕ) ≠ ζ ^ (j : ℕ) := by
      intro h
      exact hij (Fin.ext (hζ.pow_inj i.isLt j.isLt h))
    have he : (ζ ^ (i : ℕ) - ζ ^ (j : ℕ)) •
        (spectralProjection X (ζ ^ (i : ℕ)) * spectralProjection X (ζ ^ (j : ℕ))) = 0 := by
      rw [sub_smul, ← smul_mul_assoc, ← hi.2.2.1, mul_assoc, hj.2.1,
        mul_smul_comm, sub_self]
    exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  · have hinv : ζ⁻¹ = ζ ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      simpa only [← pow_succ'] using hζ.pow_eq_one
    have hfour : (ζ ^ 2) ^ 2 = ζ := by
      calc
        (ζ ^ 2) ^ 2 = ζ ^ 3 * ζ := by ring
        _ = ζ := by rw [hζ.pow_eq_one, one_mul]
    have hinv2 : (ζ ^ 2)⁻¹ = ζ := by rw [← inv_pow, hinv, hfour]
    have hchar : 1 + ζ + ζ ^ 2 = 0 := by
      simpa [Finset.sum_range_succ] using hζ.geom_sum_eq_zero (by norm_num : 1 < 3)
    rw [show (∑ i : Fin 3, spectralProjection X (ζ ^ (i : ℕ))) =
        spectralProjection X 1 + spectralProjection X ζ + spectralProjection X (ζ ^ 2) by
      simp [Fin.sum_univ_succ, add_assoc]]
    simp only [spectralProjection, smul_pow]
    rw [hinv2, hinv, hfour]
    simp only [inv_one, one_smul, one_pow]
    calc
      _ = (1 : A) + (1 / 3 : ℂ) • ((1 + ζ + ζ ^ 2) • X) +
          (1 / 3 : ℂ) • ((1 + ζ + ζ ^ 2) • X ^ 2) := by
        module
      _ = 1 := by rw [hchar]; simp

/-- The contact vector from the fixed `Y` right ideal to the `i`th `X` right ideal. -/
def contactVector [StarRing A] (X Y : A) (ζ ν : ℂ) (i : Fin 3) : A :=
  star (polarContact X Y (ζ ^ (i : ℕ)) ν)

/-- The right ideal `F A`, expressed as the fixed submodule of left multiplication by `F`.
For idempotent `F`, its elements are exactly the range of that multiplication. -/
def fixedRightIdeal (F : A) : Submodule ℂ A where
  carrier := {a | F * a = a}
  zero_mem' := mul_zero F
  add_mem' := by
    intro a b ha hb
    change F * a = a at ha
    change F * b = b at hb
    change F * (a + b) = a + b
    rw [mul_add, ha, hb]
  smul_mem' := by
    intro c a ha
    change F * a = a at ha
    change F * (c • a) = c • a
    rw [mul_smul_comm, ha]

/-- The three contacts form a complete algebraic frame over the fixed right ideal.
The diagonal equations consume `contact`; the off-diagonal equations use the
actual orthogonal character projections. No positivity of the star is assumed. -/
theorem contact_frame [StarRing A] [StarModule ℂ A] (X Y : A) (ζ ν : ℂ)
    (hX : X ^ 3 = 1) (hY : Y ^ 3 = 1)
    (uX : X ∈ unitary A) (uY : Y ∈ unitary A) (hζ : IsPrimitiveRoot ζ 3)
    (hXY : X * Y = ζ • (Y * X)) (hν : ν ^ 3 = 1) :
    let E := fun i : Fin 3 => spectralProjection X (ζ ^ (i : ℕ))
    let F := spectralProjection Y ν
    let V := contactVector X Y ζ ν
    (∀ i, star (V i) * V i = F) ∧
    (∀ i, V i * star (V i) = E i) ∧
    (∀ i, E i * V i = V i) ∧
    (∀ i, V i * F = V i) ∧
    (∀ i j, star (V i) * V j = if i = j then F else 0) ∧
    (∑ i, V i * star (V i)) = 1 := by
  dsimp only
  let E := fun i : Fin 3 => spectralProjection X (ζ ^ (i : ℕ))
  let F := spectralProjection Y ν
  let V := contactVector X Y ζ ν
  have hc (i : Fin 3) := contact X Y ζ (ζ ^ (i : ℕ)) ν hX hY uX uY hζ hXY (mark_cube ζ hζ i) hν
  have hp i : IsStarProjection (E i) := (hc i).1
  have hf : IsStarProjection F := (hc 0).2.1
  have hv i : V i = (Real.sqrt 3 : ℂ) • (E i * F) := by
    change star ((Real.sqrt 3 : ℂ) • (F * E i)) = _
    simp only [star_smul, star_mul, (hp i).isSelfAdjoint.star_eq,
      hf.isSelfAdjoint.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hd i : star (V i) * V i = F := by
    simpa only [V, contactVector, star_star] using (hc i).2.2.2.2.2.2.2
  have hr i : V i * star (V i) = E i := by
    simpa only [V, contactVector, star_star] using (hc i).2.2.2.2.2.2.1
  have he i : E i * V i = V i := by
    rw [hv, mul_smul_comm, ← mul_assoc, (hp i).isIdempotentElem.eq]
  have hvf i : V i * F = V i := by
    rw [hv, smul_mul_assoc, mul_assoc, hf.isIdempotentElem.eq]
  have hinner (i j : Fin 3) : star (V i) * V j = if i = j then F else 0 := by
    split_ifs with hij
    · subst j; exact hd i
    · have hs : star (V i) * E i = star (V i) := by
        simpa only [star_mul, (hp i).isSelfAdjoint.star_eq] using congrArg star (he i)
      calc
        star (V i) * V j = (star (V i) * E i) * (E j * V j) := by rw [hs, he]
        _ = star (V i) * (E i * E j) * V j := by simp only [mul_assoc]
        _ = 0 := by rw [(spectral_resolution X ζ hX uX hζ).1 i j hij, mul_zero, zero_mul]
  refine ⟨hd, hr, he, hvf, hinner, ?_⟩
  change (∑ i, V i * star (V i)) = 1
  simp_rw [hr]
  exact (spectral_resolution X ζ hX uX hζ).2

/-- Actual matrix units in `A`, rather than formal single-entry matrices. -/
def matrixUnit [StarRing A] (X Y : A) (ζ ν : ℂ) (i j : Fin 3) : A :=
  contactVector X Y ζ ν i * star (contactVector X Y ζ ν j)

/-- Complete star matrix units constructed from cubic Weyl contact. -/
theorem matrix_unit_spec [StarRing A] [StarModule ℂ A] (X Y : A) (ζ ν : ℂ)
    (hX : X ^ 3 = 1) (hY : Y ^ 3 = 1)
    (uX : X ∈ unitary A) (uY : Y ∈ unitary A) (hζ : IsPrimitiveRoot ζ 3)
    (hXY : X * Y = ζ • (Y * X)) (hν : ν ^ 3 = 1) :
    let M := matrixUnit X Y ζ ν
    (∀ i j k l, M i j * M k l = if j = k then M i l else 0) ∧
    (∀ i j, star (M i j) = M j i) ∧
    (∑ i, M i i) = 1 := by
  let V := contactVector X Y ζ ν
  let F := spectralProjection Y ν
  obtain ⟨_, _, _, hvf, hinner, hsum⟩ := contact_frame X Y ζ ν hX hY uX uY hζ hXY hν
  change (∀ i, V i * F = V i) at hvf
  change (∀ i j, star (V i) * V j = if i = j then F else 0) at hinner
  refine ⟨?_, ?_, hsum⟩
  · intro i j k l
    change (V i * star (V j)) * (V k * star (V l)) =
      if j = k then V i * star (V l) else 0
    rw [show (V i * star (V j)) * (V k * star (V l)) =
      V i * (star (V j) * V k) * star (V l) by simp only [mul_assoc], hinner]
    split_ifs <;> simp only [hvf, mul_zero, zero_mul]
  · intro i j
    change star (V i * star (V j)) = V j * star (V i)
    rw [star_mul, star_star]

/-- Exact coefficients of left multiplication in the contact coordinates. -/
def operatorCoordinates [StarRing A] (X Y : A) (ζ ν : ℂ) (a : A) (i j : Fin 3) : A :=
  star (contactVector X Y ζ ν i) * a * contactVector X Y ζ ν j

/-- Corner-valued operator coefficients reconstruct every element and multiply
by matrix multiplication. This supplies the operator, rather than only vector,
form of the cubic Weyl decomposition. -/
theorem operator_coordinates [StarRing A] [StarModule ℂ A] (X Y : A) (ζ ν : ℂ)
    (hX : X ^ 3 = 1) (hY : Y ^ 3 = 1)
    (uX : X ∈ unitary A) (uY : Y ∈ unitary A) (hζ : IsPrimitiveRoot ζ 3)
    (hXY : X * Y = ζ • (Y * X)) (hν : ν ^ 3 = 1) :
    let V := contactVector X Y ζ ν
    let F := spectralProjection Y ν
    let C := operatorCoordinates X Y ζ ν
    (∀ a i j, F * C a i j = C a i j ∧ C a i j * F = C a i j) ∧
    (∀ a, (∑ i, ∑ j, V i * C a i j * star (V j)) = a) ∧
    (∀ a b i j, C (a * b) i j = ∑ k, C a i k * C b k j) ∧
    (∀ a i j, C (star a) i j = star (C a j i)) := by
  let V := contactVector X Y ζ ν
  let F := spectralProjection Y ν
  let C := operatorCoordinates X Y ζ ν
  obtain ⟨_, _, _, hvf, _, hsum⟩ := contact_frame X Y ζ ν hX hY uX uY hζ hXY hν
  change (∀ i, V i * F = V i) at hvf
  change (∑ i, V i * star (V i)) = 1 at hsum
  have hf : star F = F := (spectralProjection_spec Y ν hY uY hν).1.isSelfAdjoint.star_eq
  have hfs i : F * star (V i) = star (V i) := by
    simpa only [star_mul, hf] using congrArg star (hvf i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a i j
    change F * (star (V i) * a * V j) = star (V i) * a * V j ∧
      (star (V i) * a * V j) * F = star (V i) * a * V j
    constructor
    · rw [← mul_assoc, ← mul_assoc, hfs]
    · rw [mul_assoc, hvf]
  · intro a
    change (∑ i, ∑ j, V i * (star (V i) * a * V j) * star (V j)) = a
    calc
      _ = (∑ i, V i * star (V i)) * a * (∑ j, V j * star (V j)) := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = a := by rw [hsum, one_mul, mul_one]
  · intro a b i j
    change star (V i) * (a * b) * V j =
      ∑ k, (star (V i) * a * V k) * (star (V k) * b * V j)
    calc
      _ = star (V i) * a * (∑ k, V k * star (V k)) * b * V j := by
        rw [hsum]; simp only [mul_one, mul_assoc]
      _ = _ := by simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  · intro a i j
    change star (V i) * star a * V j = star (star (V j) * a * V i)
    simp only [star_mul, star_star, mul_assoc]

/-- Explicit decomposition into three copies of the fixed right ideal `F A`.
The forward map is `a ↦ (star (V i) * a)`, and the inverse is `x ↦ ∑ i, V i * x i`. -/
def weylLinearEquiv [StarRing A] [StarModule ℂ A] (X Y : A) (ζ ν : ℂ)
    (hX : X ^ 3 = 1) (hY : Y ^ 3 = 1)
    (uX : X ∈ unitary A) (uY : Y ∈ unitary A) (hζ : IsPrimitiveRoot ζ 3)
    (hXY : X * Y = ζ • (Y * X)) (hν : ν ^ 3 = 1) :
    A ≃ₗ[ℂ] (Fin 3 → fixedRightIdeal (spectralProjection Y ν)) := by
  let V := contactVector X Y ζ ν
  let F := spectralProjection Y ν
  obtain ⟨_, _, _, hvf, hinner, _⟩ := contact_frame X Y ζ ν hX hY uX uY hζ hXY hν
  have hsum := (matrix_unit_spec X Y ζ ν hX hY uX uY hζ hXY hν).2.2
  change (∀ i, V i * F = V i) at hvf
  change (∀ i j, star (V i) * V j = if i = j then F else 0) at hinner
  change (∑ i, V i * star (V i)) = 1 at hsum
  have hf : star F = F := (spectralProjection_spec Y ν hY uY hν).1.isSelfAdjoint.star_eq
  have hfs i : F * star (V i) = star (V i) := by
    simpa only [star_mul, hf] using congrArg star (hvf i)
  exact
    { toFun := fun a i => ⟨star (V i) * a, by
        change F * (star (V i) * a) = star (V i) * a
        rw [← mul_assoc, hfs]⟩
      invFun := fun x => ∑ i, V i * (x i : A)
      map_add' := by intro a b; ext i; exact mul_add _ _ _
      map_smul' := by intro c a; ext i; exact mul_smul_comm _ _ _
      left_inv := by
        intro a
        change (∑ i, V i * (star (V i) * a)) = a
        simp only [← mul_assoc, ← Finset.sum_mul, hsum, one_mul]
      right_inv := by
        intro x
        funext i
        apply Subtype.ext
        change star (V i) * (∑ j, V j * (x j : A)) = (x i : A)
        simp only [Finset.mul_sum, ← mul_assoc, hinner]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        exact (x i).property }

/-- Constructive cubic Weyl decomposition with explicit inverse and the induced
operator reconstruction and multiplication laws. -/
theorem weyl_decomposition [StarRing A] [StarModule ℂ A] (X Y : A) (ζ ν : ℂ)
    (hX : X ^ 3 = 1) (hY : Y ^ 3 = 1)
    (uX : X ∈ unitary A) (uY : Y ∈ unitary A) (hζ : IsPrimitiveRoot ζ 3)
    (hXY : X * Y = ζ • (Y * X)) (hν : ν ^ 3 = 1) :
    let V := contactVector X Y ζ ν
    let C := operatorCoordinates X Y ζ ν
    ∃ e : A ≃ₗ[ℂ] (Fin 3 → fixedRightIdeal (spectralProjection Y ν)),
      (∀ a i, (e a i : A) = star (V i) * a) ∧
      (∀ x, e.symm x = ∑ i, V i * (x i : A)) ∧
      (∀ a, (∑ i, ∑ j, V i * C a i j * star (V j)) = a) ∧
      (∀ a b i j, C (a * b) i j = ∑ k, C a i k * C b k j) := by
  refine ⟨weylLinearEquiv X Y ζ ν hX hY uX uY hζ hXY hν, ?_, ?_, ?_, ?_⟩
  · intro a i; rfl
  · intro x; rfl
  · exact (operator_coordinates X Y ζ ν hX hY uX uY hζ hXY hν).2.1
  · exact (operator_coordinates X Y ζ ν hX hY uX uY hζ hXY hν).2.2.1

private theorem cubic_defect [StarRing A] [StarModule ℂ A] (U : A)
    (hU : U ^ 3 = 1) (uU : U ∈ unitary A) :
    star (1 - U) * (1 - U) = (3 : ℂ) • (1 - spectralProjection U 1) := by
  have hs : star U = U ^ 2 := by
    calc
      star U = star U * U ^ 3 := by rw [hU, mul_one]
      _ = (star U * U) * U ^ 2 := by noncomm_ring
      _ = U ^ 2 := by rw [uU.1, one_mul]
  simp only [star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one, uU.1]
  rw [hs]
  simp only [spectralProjection, inv_one, one_smul]
  module

/-- The measured sum of two commuting cubic unitary defects recovers the joint
fixed projection by an exact quadratic polynomial. The three orthogonal sectors
have energies zero, three and six; both complementary gap remainders are single
star squares. Sector eigenvector equations do not assert nonzero sectors. -/
theorem joint_invariant_defect_spec [StarRing A] [StarModule ℂ A] (U V : A)
    (hU : U ^ 3 = 1) (hV : V ^ 3 = 1)
    (uU : U ∈ unitary A) (uV : V ∈ unitary A) (hUV : Commute U V) :
    let E := spectralProjection U 1
    let F := spectralProjection V 1
    let P := E * F
    let Q := (1 - E) * F + E * (1 - F)
    let R := (1 - E) * (1 - F)
    let D := star (1 - U) * (1 - U) + star (1 - V) * (1 - V)
    Commute E F ∧
    IsStarProjection P ∧ IsStarProjection Q ∧ IsStarProjection R ∧
    P * Q = 0 ∧ P * R = 0 ∧ Q * R = 0 ∧ P + Q + R = 1 ∧
    star (1 - U) * (1 - U) = (3 : ℂ) • (1 - E) ∧
    star (1 - V) * (1 - V) = (3 : ℂ) • (1 - F) ∧
    D = (3 : ℂ) • Q + (6 : ℂ) • R ∧
    D ^ 2 = (9 : ℂ) • Q + (36 : ℂ) • R ∧
    P = 1 - (1 / 2 : ℂ) • D + (1 / 18 : ℂ) • D ^ 2 ∧
    D - (3 : ℂ) • (1 - P) = (3 : ℂ) • R ∧
    (6 : ℂ) • (1 - P) - D = (3 : ℂ) • Q ∧
    D - (3 : ℂ) • (1 - P) =
      star ((Real.sqrt 3 : ℂ) • R) * ((Real.sqrt 3 : ℂ) • R) ∧
    (6 : ℂ) • (1 - P) - D =
      star ((Real.sqrt 3 : ℂ) • Q) * ((Real.sqrt 3 : ℂ) • Q) ∧
    D * P = 0 ∧ D * Q = (3 : ℂ) • Q ∧ D * R = (6 : ℂ) • R ∧
    (∀ a : A, P * a = a ↔ U * a = a ∧ V * a = a) ∧
    (∀ a : A, D * a = 0 ↔ P * a = a) ∧
    (∀ a : A, P * a = a → D * a = 0) ∧
    (∀ a : A, Q * a = a → D * a = (3 : ℂ) • a) ∧
    (∀ a : A, R * a = a → D * a = (6 : ℂ) • a) := by
  dsimp only
  let E := spectralProjection U 1
  let F := spectralProjection V 1
  let P := E * F
  let Q := (1 - E) * F + E * (1 - F)
  let R := (1 - E) * (1 - F)
  let D := star (1 - U) * (1 - U) + star (1 - V) * (1 - V)
  have he := spectralProjection_spec U 1 hU uU (by norm_num)
  have hf := spectralProjection_spec V 1 hV uV (by norm_num)
  have hE : IsStarProjection E := he.1
  have hF : IsStarProjection F := hf.1
  have hEF : Commute E F := by
    have hc : Commute (1 + U + U ^ 2) V :=
      ((Commute.one_left V).add_left hUV).add_left (hUV.pow_left 2)
    have hd := ((Commute.one_right (1 + U + U ^ 2)).add_right hc).add_right
      (hc.pow_right 2)
    dsimp [E, F, spectralProjection]
    simp only [inv_one, one_smul, Commute, SemiconjBy, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    rw [hd.eq]
  have hP : IsStarProjection P := hE.mul hF hEF
  have hR : IsStarProjection R := hE.one_sub.mul hF.one_sub
    ((Commute.one_right (1 - E)).sub_right ((Commute.one_left F).sub_left hEF))
  have hidE : E * E = E := hE.isIdempotentElem.eq
  have hidF : F * F = F := hF.isIdempotentElem.eq
  have hFEc : Commute F (1 - E) := (Commute.one_right F).sub_right hEF.symm
  have hFcEc : Commute (1 - F) (1 - E) :=
    (Commute.one_left (1 - E)).sub_left hFEc
  have hcross : ((1 - E) * F) * (E * (1 - F)) = 0 := by
    rw [hEF.symm.mul_mul_mul_comm (1 - E) (1 - F), hE.one_sub_mul_self, zero_mul]
  have hQ : IsStarProjection Q :=
    (hE.one_sub.mul hF ((Commute.one_left F).sub_left hEF)).add
      (hE.mul hF.one_sub ((Commute.one_right E).sub_right hEF)) hcross
  have hpq : P * Q = 0 := by
    dsimp only [P, Q]
    rw [mul_add, hFEc.mul_mul_mul_comm E F, hEF.symm.mul_mul_mul_comm E (1 - F),
      hE.mul_one_sub_self, hF.mul_one_sub_self, zero_mul, mul_zero, add_zero]
  have hpr : P * R = 0 := by
    dsimp only [P, R]
    rw [hFEc.mul_mul_mul_comm E (1 - F), hE.mul_one_sub_self, zero_mul]
  have hqr : Q * R = 0 := by
    dsimp only [Q, R]
    rw [add_mul, hFEc.mul_mul_mul_comm (1 - E) (1 - F),
      hFcEc.mul_mul_mul_comm E (1 - F), hF.mul_one_sub_self, hE.mul_one_sub_self,
      mul_zero, zero_mul, add_zero]
  have hsum : P + Q + R = 1 := by dsimp [P, Q, R]; noncomm_ring
  have hrq : R * Q = 0 := by
    simpa only [star_mul, star_zero, hR.isSelfAdjoint.star_eq,
      hQ.isSelfAdjoint.star_eq] using congrArg star hqr
  have hqp : Q * P = 0 := by
    simpa only [star_mul, star_zero, hP.isSelfAdjoint.star_eq,
      hQ.isSelfAdjoint.star_eq] using congrArg star hpq
  have hrp : R * P = 0 := by
    simpa only [star_mul, star_zero, hP.isSelfAdjoint.star_eq,
      hR.isSelfAdjoint.star_eq] using congrArg star hpr
  have hdU := cubic_defect U hU uU
  have hdV := cubic_defect V hV uV
  have hd : D = (3 : ℂ) • Q + (6 : ℂ) • R := by
    dsimp only [D]
    rw [hdU, hdV]
    change (3 : ℂ) • (1 - E) + (3 : ℂ) • (1 - F) = _
    dsimp only [Q, R]
    simp only [mul_sub, sub_mul, one_mul, mul_one]
    module
  have hd2 : D ^ 2 = (9 : ℂ) • Q + (36 : ℂ) • R := by
    rw [hd, pow_two, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      hQ.isIdempotentElem.eq, hR.isIdempotentElem.eq, hqr, hrq, smul_zero, add_zero]
    norm_num
  have hcomp : 1 - P = Q + R := by rw [← hsum]; abel
  have hpoly : P = 1 - (1 / 2 : ℂ) • D + (1 / 18 : ℂ) • D ^ 2 := by
    rw [hd2, hd, ← hsum]
    module
  have hlo : D - (3 : ℂ) • (1 - P) = (3 : ℂ) • R := by
    rw [hd, hcomp]; module
  have hhi : (6 : ℂ) • (1 - P) - D = (3 : ℂ) • Q := by
    rw [hd, hcomp]; module
  have hsqrt : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsquare (T : A) (hT : IsStarProjection T) :
      star ((Real.sqrt 3 : ℂ) • T) * ((Real.sqrt 3 : ℂ) • T) = (3 : ℂ) • T := by
    simp only [star_smul, hT.isSelfAdjoint.star_eq, Complex.star_def,
      Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul,
      hsqrt, hT.isIdempotentElem.eq]
  have hdp : D * P = 0 := by
    rw [hd, add_mul, smul_mul_assoc, smul_mul_assoc, hqp, hrp]; simp
  have hdq : D * Q = (3 : ℂ) • Q := by
    rw [hd, add_mul, smul_mul_assoc, smul_mul_assoc, hQ.isIdempotentElem.eq, hrq]; simp
  have hdr : D * R = (6 : ℂ) • R := by
    rw [hd, add_mul, smul_mul_assoc, smul_mul_assoc, hqr, hR.isIdempotentElem.eq]; simp
  have hker (a : A) : D * a = 0 ↔ P * a = a := by
    constructor
    · intro ha
      simp only [hpoly, add_mul, sub_mul, one_mul, smul_mul_assoc,
        pow_two, mul_assoc, ha, mul_zero, smul_zero, sub_zero, add_zero]
    · intro ha
      calc
        D * a = D * (P * a) := by rw [ha]
        _ = 0 := by rw [← mul_assoc, hdp, zero_mul]
  refine ⟨hEF, hP, hQ, hR, hpq, hpr, hqr, hsum, hdU, hdV, hd, hd2,
    hpoly, hlo, hhi, hlo.trans (hsquare R hR).symm,
    hhi.trans (hsquare Q hQ).symm, hdp, hdq, hdr,
    ?_, hker, fun a ha => (hker a).2 ha, ?_, ?_⟩
  · intro a
    have hEP : E * P = P := by dsimp [P]; rw [← mul_assoc, hidE]
    have hFP : F * P = P := by
      dsimp [P]; rw [← mul_assoc, ← hEF.eq, mul_assoc, hidF]
    constructor
    · intro ha
      have hea : E * a = a := by
        calc
          E * a = E * (P * a) := by rw [ha]
          _ = a := by rw [← mul_assoc, hEP, ha]
      have hfa : F * a = a := by
        calc
          F * a = F * (P * a) := by rw [ha]
          _ = a := by rw [← mul_assoc, hFP, ha]
      exact ⟨by simpa only [one_smul] using (he.2.2.2 a).1 hea,
        by simpa only [one_smul] using (hf.2.2.2 a).1 hfa⟩
    · rintro ⟨hua, hva⟩
      have hea : E * a = a := (he.2.2.2 a).2 (by simpa only [one_smul] using hua)
      have hfa : F * a = a := (hf.2.2.2 a).2 (by simpa only [one_smul] using hva)
      change (E * F) * a = a
      rw [mul_assoc, hfa, hea]
  · intro a ha
    calc
      D * a = D * (Q * a) := by rw [ha]
      _ = (3 : ℂ) • a := by rw [← mul_assoc, hdq, smul_mul_assoc, ha]
  · intro a ha
    calc
      D * a = D * (R * a) := by rw [ha]
      _ = (6 : ℂ) • a := by rw [← mul_assoc, hdr, smul_mul_assoc, ha]

end D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact
