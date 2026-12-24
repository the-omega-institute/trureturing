/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The unit groups and reset-layer division of the encoded affine action. -/

import D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension
import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision
import D5.S3.Quantum.Algebra.AffineWalsh.AxisAlternating
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.LinearAlgebra.Pi
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace D5.S3.Quantum.Algebra.AffineWalsh
private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev Scalar := QuadraticAlgebra (ZMod 2) 1 1

private instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) :=
  ⟨by decide +kernel⟩

private def fromDigit (d : Fin 4) : Scalar := ⟨(d.val % 2 : ℕ), (d.val / 2 : ℕ)⟩

private def fromField (z : Scalar) : Fin 4 :=
  ⟨z.re.val + 2 * z.im.val, by
    have hr := z.re.val_lt
    have hi := z.im.val_lt
    omega⟩

/-- The chapter labels are (0,1,omega,1+omega) in the standard quadratic field. -/
def fieldDigit : Fin 4 ≃ Scalar where
  toFun := fromDigit
  invFun := fromField
  left_inv := by decide +kernel
  right_inv := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl

private instance : DecidableEq Scalar := fun x y =>
  decidable_of_iff (fieldDigit.symm x = fieldDigit.symm y) fieldDigit.symm.injective.eq_iff

private theorem fieldDigit_add : ∀ a b : Fin 4, fieldDigit (fieldAdd a b) = fieldDigit a + fieldDigit b := by
  decide +kernel

private theorem fieldDigit_mul : ∀ a b : Fin 4, fieldDigit (fieldMul a b) = fieldDigit a * fieldDigit b := by
  decide +kernel

private theorem fieldDigit_affine (a b x : Fin 4) :
    fieldDigit (fieldAdd (fieldMul a x) b) = fieldDigit a * fieldDigit x + fieldDigit b := by
  rw [fieldDigit_add, fieldDigit_mul]

private def scalarAffine (a b : Scalar) : Scalar →ᵃ[Scalar] Scalar where
  toFun x := a * x + b
  linear :=
    { toFun := (a * ·)
      map_add' := mul_add a
      map_smul' := fun c x => by
        change a * (c * x) = c * (a * x)
        ring }
  map_vadd' p v := by
    change a * (v + p) + b = a * v + (a * p + b)
    ring

private theorem scalarAffine_coordinates (f : Scalar →ᵃ[Scalar] Scalar) (x : Scalar) :
    f x = f.linear 1 * x + f 0 := by
  have h := f.map_vadd (0 : Scalar) x
  change f (x + 0) = f.linear x + f 0 at h
  rw [add_zero] at h
  rw [h]
  congr 1
  have hlin := f.linear.map_smul x (1 : Scalar)
  simpa [smul_eq_mul, mul_comm] using hlin

/-- The source digit update is the encoded scalar affine map. -/
private noncomputable def scalarAffineCode : Fin 4 × Fin 4 ≃ (Scalar →ᵃ[Scalar] Scalar) where
  toFun p := scalarAffine (fieldDigit p.1) (fieldDigit p.2)
  invFun f := (fieldDigit.symm (f.linear 1), fieldDigit.symm (f 0))
  left_inv p := by
    change (fieldDigit.symm (fieldDigit p.1 * 1), fieldDigit.symm (fieldDigit p.1 * 0 + fieldDigit p.2)) = p
    simp
  right_inv f := by
    apply AffineMap.ext
    intro x
    change fieldDigit (fieldDigit.symm (f.linear 1)) * x +
      fieldDigit (fieldDigit.symm (f 0)) = f x
    rw [fieldDigit.apply_symm_apply, fieldDigit.apply_symm_apply]
    simpa only [mul_zero, zero_add] using (scalarAffine_coordinates f x).symm

private theorem scalarAffineCode_apply (a b x : Fin 4) :
    scalarAffineCode (a,b) (fieldDigit x) = fieldDigit (fieldAdd (fieldMul a x) b) :=
  (fieldDigit_affine a b x).symm

private theorem scalarAffine_nonstabilizing :
    ∃ f : Scalar →ᵃ[Scalar] Scalar, ∀ n : ℕ, f ^ n ≠ f ^ (n + 1) := by
  let g : Scalar ≃ᵃ[Scalar] Scalar := AffineEquiv.constVAdd Scalar Scalar (1 : Scalar)
  let h : (Scalar ≃ᵃ[Scalar] Scalar) →* (Scalar →ᵃ[Scalar] Scalar) :=
    { toFun := AffineEquiv.toAffineMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨h g, fun n he => ?_⟩
  rw [← map_pow, ← map_pow] at he
  have hp : g ^ n = g ^ (n + 1) := AffineEquiv.toAffineMap_injective he
  rw [pow_succ, ← mul_one (g ^ n)] at hp
  have hg : g = 1 := by
    have hg' : 1 = g := mul_left_cancel hp
    exact hg'.symm
  have hh := congrArg (fun e : Scalar ≃ᵃ[Scalar] Scalar => e 0) hg
  change (1 : Scalar) + 0 = 0 at hh
  exact one_ne_zero (by simpa only [add_zero] using hh)

/-- The literal three-axis affine endomorphism monoid has an element whose powers never stabilize. -/
private theorem tripleAffine_nonstabilizing :
    ∃ f : (Fin 3 → (Scalar →ᵃ[Scalar] Scalar)), ∀ n : ℕ, f ^ n ≠ f ^ (n + 1) := by
  obtain ⟨f, hf⟩ := scalarAffine_nonstabilizing
  refine ⟨fun _ => f, fun n he => hf n ?_⟩
  exact congrFun he 0



/-- One aperiodic wreath layer and one group layer suffice for the three-axis product. -/
private theorem tripleAffine_divides_regularResetWreath :
    ∃ (S : Submonoid (Function.End (Scalar × (Scalar ≃ᵃ[Scalar] Scalar)))),
      (∃ j : (Fin 3 → S) →* (Fin 3 → AffineReset.regularResetWreath (K := Scalar)),
        Function.Injective j) ∧
      (∃ q : (Fin 3 → S) →* (Fin 3 → (Scalar →ᵃ[Scalar] Scalar)),
        Function.Surjective q) := by
  obtain ⟨S, ⟨j, hj⟩, ⟨q, hq⟩⟩ :=
    AffineReset.scalarAffine_divides_regularResetWreath (K := Scalar)
  let J : (Fin 3 → S) →* (Fin 3 → AffineReset.regularResetWreath (K := Scalar)) :=
    { toFun := fun f z => j (f z)
      map_one' := funext (fun _ => map_one j)
      map_mul' := fun f g => funext (fun z => map_mul j (f z) (g z)) }
  let Q : (Fin 3 → S) →* (Fin 3 → (Scalar →ᵃ[Scalar] Scalar)) :=
    { toFun := fun f z => q (f z)
      map_one' := funext (fun _ => map_one q)
      map_mul' := fun f g => funext (fun z => map_mul q (f z) (g z)) }
  refine ⟨S, ⟨J, ?_⟩, ⟨Q, ?_⟩⟩
  · intro f g h
    exact funext fun z => hj (congrFun h z)
  · intro f
    exact ⟨fun z => (hq (f z)).choose, funext fun z => (hq (f z)).choose_spec⟩



private def axes : Cell ≃ (Fin 3 → Fin 4) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun p := (p 0, p 1, p 2)
  left_inv _ := rfl
  right_inv p := by funext i; fin_cases i <;> rfl

private noncomputable def affineCoordinates : FiniteAffine.Affine ≃ (Fin 3 → (Scalar →ᵃ[Scalar] Scalar)) where
  toFun f i := scalarAffineCode (axes f.scale i, axes f.shift i)
  invFun f := ⟨axes.symm (fun i => (scalarAffineCode.symm (f i)).1),
    axes.symm (fun i => (scalarAffineCode.symm (f i)).2)⟩
  left_inv f := by
    cases f with
    | mk a b =>
      change FiniteAffine.Affine.mk
        (axes.symm (fun i => (scalarAffineCode.symm
          (scalarAffineCode (axes a i, axes b i))).1))
        (axes.symm (fun i => (scalarAffineCode.symm
          (scalarAffineCode (axes a i, axes b i))).2)) = _
      simp
  right_inv f := by
    funext i
    change scalarAffineCode
      (axes (axes.symm (fun i => (scalarAffineCode.symm (f i)).1)) i,
       axes (axes.symm (fun i => (scalarAffineCode.symm (f i)).2)) i) = f i
    simp

private theorem affineCoordinates_eval (f : FiniteAffine.Affine) (x : Cell) (i : Fin 3) :
    (affineCoordinates f i) (fieldDigit (axes x i)) = fieldDigit (axes (FiniteAffine.eval f x) i) := by
  fin_cases i <;> exact scalarAffineCode_apply _ _ _

private theorem constant_axes_eval (t : Fin 4) (i : Fin 3) : axes (t,t,t) i = t := by
  fin_cases i <;> rfl

/-- The encoded chapter monoid is the threefold product of the scalar affine monoid. -/
noncomputable def chapterAffineCoordinates :
    FiniteAffine.Affine ≃* (Fin 3 → (Scalar →ᵃ[Scalar] Scalar)) :=
  { affineCoordinates with
    map_mul' := by
      intro g f
      funext i
      apply AffineMap.ext
      intro y
      obtain ⟨t, rfl⟩ := fieldDigit.surjective y
      let x : Cell := (t,t,t)
      have hx : axes x i = t := constant_axes_eval t i
      change (affineCoordinates (FiniteAffine.comp g f) i) (fieldDigit t) =
        (affineCoordinates g i) ((affineCoordinates f i) (fieldDigit t))
      rw [← hx, affineCoordinates_eval, FiniteAffine.eval_comp,
        affineCoordinates_eval, affineCoordinates_eval] }

/-- The chapter's encoded 4096-element product cannot divide an aperiodic monoid. -/
private theorem chapterAffine_nonstabilizing :
    ∃ f : FiniteAffine.Affine, ∀ n : ℕ, f ^ n ≠ f ^ (n + 1) := by
  obtain ⟨f, hf⟩ := tripleAffine_nonstabilizing
  obtain ⟨g, hg⟩ := chapterAffineCoordinates.surjective f
  refine ⟨g, fun n he => hf n ?_⟩
  rw [← hg, ← map_pow, ← map_pow, he]



private abbrev ResetWreathSubmonoid :=
  Submonoid (Function.End (Scalar × (Scalar ≃ᵃ[Scalar] Scalar)))

private abbrev ResetWreathInclusion (S : ResetWreathSubmonoid) :=
  (Fin 3 → S) →* (Fin 3 → AffineReset.regularResetWreath (K := Scalar))

private abbrev ResetWreathQuotient (S : ResetWreathSubmonoid) :=
  (Fin 3 → S) →* FiniteAffine.Affine

/-- A single reset wreath layer gives a divisor with the encoded chapter monoid as its quotient. -/
theorem chapterAffine_divides_regularResetWreath :
    ∃ (S : ResetWreathSubmonoid),
      (∃ j : ResetWreathInclusion S,
        Function.Injective j) ∧
      (∃ q : ResetWreathQuotient S, Function.Surjective q) := by
  obtain ⟨S, e, ⟨q, hq⟩⟩ := tripleAffine_divides_regularResetWreath
  exact ⟨S, e, ⟨chapterAffineCoordinates.symm.toMonoidHom.comp q,
    chapterAffineCoordinates.symm.surjective.comp hq⟩⟩

/-- Any quotient of a submonoid of an aperiodic monoid has eventual stabilization. -/
private theorem stabilization_of_surjection {P Q : Type*} [Monoid P] [Monoid Q]
    (q : P →* Q) (hq : Function.Surjective q)
    (hP : ∀ p : P, ∃ k : ℕ, p^k = p^(k+1)) :
    ∀ v : Q, ∃ k : ℕ, v^k = v^(k+1) := by
  intro v
  obtain ⟨p, rfl⟩ := hq v
  obtain ⟨k, hk⟩ := hP p
  exact ⟨k, by rw [← map_pow, ← map_pow, hk]⟩

/-- No monoid with eventual stabilization can map onto the chapter action by division. -/
theorem chapterAffine_not_aperiodic_divisor
    {M : Type*} [Monoid M] (hM : ∀ x : M, ∃ k : ℕ, x^k = x^(k+1))
    (S : Submonoid M) (q : S →* FiniteAffine.Affine) : ¬ Function.Surjective q := by
  intro hq
  obtain ⟨f, hf⟩ := chapterAffine_nonstabilizing
  have hS (s : S) : ∃ k : ℕ, s^k = s^(k+1) := by
    obtain ⟨k, hk⟩ := hM s.val
    exact ⟨k, Subtype.ext hk⟩
  obtain ⟨k, hk⟩ := stabilization_of_surjection q hq hS f
  exact hf k hk



-- The strict hierarchy of unit groups in the same encoded quadratic field.
private abbrev Bit := ZMod 2
private abbrev Axis := Fin 2 → Bit
private abbrev Axes := Fin 3 → Axis
private abbrev SixBits := Fin 6 → Bit
private abbrev AxisUnits := Fin 3 → (Axis ≃ᵃ[Bit] Axis)

noncomputable def chapterAffineUnitCoordinates :=
  (Units.mapEquiv chapterAffineCoordinates).trans <|
    MulEquiv.piUnits.trans <|
      MulEquiv.piCongrRight fun _ => AffineEquiv.equivUnitsAffineMap.symm

/-- The pure F4 scaling action, viewed as a one-dimensional affine unit. -/
private def pureScalarUnits : Scalarˣ →* (Scalar ≃ᵃ[Scalar] Scalar) where
  toFun u := (LinearEquiv.smulOfUnit u (M := Scalar)).toAffineEquiv
  map_one' := by
    apply AffineEquiv.ext
    intro x
    change (1 : Scalar) * x = x
    exact one_mul x
  map_mul' u v := by
    apply AffineEquiv.ext
    intro x
    change ((u : Scalar) * (v : Scalar)) * x = (u : Scalar) * ((v : Scalar) * x)
    exact mul_assoc _ _ _

@[simp] private theorem pureScalarUnits_apply (u : Scalarˣ) (x : Scalar) :
    pureScalarUnits u x = u.val * x := rfl

private theorem pureScalarUnits_injective : Function.Injective pureScalarUnits := by
  intro u v h
  apply Units.ext
  simpa using congrArg (fun f : Scalar ≃ᵃ[Scalar] Scalar => f 1) h

def pureUnitsIntoScalars : (Fin 3 → Scalarˣ) →* (Fin 3 → (Scalar ≃ᵃ[Scalar] Scalar)) where
  toFun u i := pureScalarUnits (u i)
  map_one' := funext fun _ => map_one pureScalarUnits
  map_mul' u v := funext fun i => map_mul pureScalarUnits (u i) (v i)

private theorem pureUnitsIntoScalars_injective : Function.Injective pureUnitsIntoScalars :=
  fun _ _ h => funext fun i => pureScalarUnits_injective (congrFun h i)

private theorem pureUnitsIntoScalars_not_surjective : ¬ Function.Surjective pureUnitsIntoScalars := by
  intro hs
  obtain ⟨f, hf⟩ := hs (fun _ => AffineEquiv.constVAdd Scalar Scalar 1)
  have ep := congrArg (fun a : Fin 3 → (Scalar ≃ᵃ[Scalar] Scalar) => a 0 0) hf
  simp [pureUnitsIntoScalars] at ep

/-- Invertible scalar affine maps have one nonzero multiplier and an arbitrary translation. -/
theorem scalarAffineOrder (K : Type*) [Field K] [Finite K] :
    Nat.card (K ≃ᵃ[K] K) = (Nat.card K - 1) * Nat.card K := by
  let e : (K ≃ᵃ[K] K) ≃ Kˣ × K :=
    { toFun := fun f =>
        (Units.mk0 (f.linear 1) (fun h => one_ne_zero (f.linear.injective (by simp at h))), f 0)
      invFun := fun p => AffineEquiv.ofLinearEquiv (LinearEquiv.smulOfUnit p.1) 0 p.2
      left_inv := fun f => AffineEquiv.ext (fun x => by
        rw [AffineEquiv.ofLinearEquiv_apply]
        have h := f.map_vadd (0 : K) x
        have lin := f.linear.map_smul x (1 : K)
        simp only [smul_eq_mul, mul_one] at lin
        change f.linear 1 * (x - 0) + f 0 = f x
        simpa [lin, mul_comm] using h.symm)
      right_inv := fun p => by
        apply Prod.ext
        · apply Units.ext
          change (p.1 : K) * 1 = (p.1 : K)
          exact mul_one _
        · simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_units]

/-- The canonical two binary coordinates are the coefficients of 1 and ω. -/
private def quadraticAxis : Scalar ≃ᵃ[Bit] Axis :=
  (QuadraticAlgebra.linearEquivTuple 1 1).toAffineEquiv

private def restrictAxisScalars (f : Scalar ≃ᵃ[Scalar] Scalar) : Scalar ≃ᵃ[Bit] Scalar where
  toEquiv := f.toEquiv
  linear := f.linear.restrictScalars Bit
  map_vadd' := f.map_vadd

@[simp] private theorem restrictAxisScalars_apply (f : Scalar ≃ᵃ[Scalar] Scalar) (x : Scalar) :
    restrictAxisScalars f x = f x := rfl

private def scalarAxisUnitsIntoBinary : (Scalar ≃ᵃ[Scalar] Scalar) →* (Axis ≃ᵃ[Bit] Axis) where
  toFun f := (quadraticAxis.symm.trans (restrictAxisScalars f)).trans quadraticAxis
  map_one' := AffineEquiv.ext quadraticAxis.apply_symm_apply
  map_mul' f g := by
    apply AffineEquiv.ext
    intro x
    simp only [AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.trans_apply,
      AffineEquiv.symm_apply_apply]
    rfl

private theorem scalarAxisUnitsIntoBinary_injective : Function.Injective scalarAxisUnitsIntoBinary := by
  intro f g eq
  apply AffineEquiv.ext
  intro x
  have h := congrArg (fun h : Axis ≃ᵃ[Bit] Axis => quadraticAxis.symm (h (quadraticAxis x))) eq
  simpa only [scalarAxisUnitsIntoBinary, MonoidHom.coe_mk, OneHom.coe_mk, AffineEquiv.trans_apply,
    AffineEquiv.symm_apply_apply, restrictAxisScalars_apply] using h

/-- On 1, ω coefficients, the binary map sends (a,b) to (a+b,b). -/
private def quadraticBinaryShear : Scalar ≃ₗ[Bit] Scalar where
  toFun x := ⟨x.re + x.im, x.im⟩
  invFun x := ⟨x.re - x.im, x.im⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp [add_add_add_comm]
  map_smul' a x := by ext <;> simp [mul_add]

private def binaryAxisTwist : Axis ≃ᵃ[Bit] Axis :=
  (quadraticAxis.symm.trans quadraticBinaryShear.toAffineEquiv).trans quadraticAxis

private theorem binaryAxisTwist_not_in_range : binaryAxisTwist ∉ Set.range scalarAxisUnitsIntoBinary := by
  rintro ⟨f, eq⟩
  have h (x : Scalar) := congrArg
    (fun h : Axis ≃ᵃ[Bit] Axis => quadraticAxis.symm (h (quadraticAxis x))) eq
  have ef (x : Scalar) : f x = quadraticBinaryShear x := by
    simpa only [scalarAxisUnitsIntoBinary, MonoidHom.coe_mk, OneHom.coe_mk, binaryAxisTwist,
      AffineEquiv.trans_apply, AffineEquiv.symm_apply_apply, LinearEquiv.coe_toAffineEquiv, restrictAxisScalars_apply]
      using h x
  have zero : f 0 = 0 := by rw [ef, map_zero]
  have one : f 1 = 1 := by rw [ef]; decide +kernel
  have lyn (x : Scalar) : f x = f.linear x := by
    simpa [zero] using f.map_vadd (0 : Scalar) x
  have fid (x : Scalar) : f x = x := by
    rw [lyn]
    have hOne : f.linear 1 = 1 := (lyn 1).symm.trans one
    simpa [hOne] using f.linear.map_smul x (1 : Scalar)
  let w : Scalar := ⟨0, 1⟩
  have hw := congrArg QuadraticAlgebra.re ((fid w).symm.trans (ef w))
  exact zero_ne_one hw

def scalarsIntoBinaryAxes :
    (Fin 3 → (Scalar ≃ᵃ[Scalar] Scalar)) →* (Fin 3 → (Axis ≃ᵃ[Bit] Axis)) where
  toFun f i := scalarAxisUnitsIntoBinary (f i)
  map_one' := funext fun _ => map_one scalarAxisUnitsIntoBinary
  map_mul' f g := funext fun i => map_mul scalarAxisUnitsIntoBinary (f i) (g i)

private theorem scalarsIntoBinaryAxes_injective : Function.Injective scalarsIntoBinaryAxes :=
  fun _ _ h => funext fun i => scalarAxisUnitsIntoBinary_injective (congrFun h i)

private theorem scalarsIntoBinaryAxes_not_surjective : ¬ Function.Surjective scalarsIntoBinaryAxes := by
  intro hs
  obtain ⟨f, hf⟩ := hs (fun _ => binaryAxisTwist)
  exact binaryAxisTwist_not_in_range ⟨f 0, congrFun hf 0⟩

private def axiswise (g : AxisUnits) : Axes ≃ᵃ[Bit] Axes where
  toEquiv := Equiv.piCongrRight fun i => (g i).toEquiv
  linear := LinearEquiv.piCongrRight fun i => (g i).linear
  map_vadd' := fun p v => funext fun i => (g i).map_vadd (p i) (v i)

@[simp] private theorem axiswise_apply (g : AxisUnits) (x : Axes) (i : Fin 3) :
    axiswise g x i = g i (x i) := rfl

private def flatten : Axes ≃ₗ[Bit] SixBits where
  toFun x j := let ij := (finProdFinEquiv (m := 3) (n := 2)).symm j; x ij.1 ij.2
  invFun x i j := x (finProdFinEquiv (i, j))
  left_inv x := funext fun i => funext fun j => by simp
  right_inv x := funext fun j => by
    change x (finProdFinEquiv ((finProdFinEquiv (m := 3) (n := 2)).symm j)) = x j
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def flattenAffine : Axes ≃ᵃ[Bit] SixBits := flatten.toAffineEquiv

def axisUnitsIntoSix : AxisUnits →* (SixBits ≃ᵃ[Bit] SixBits) where
  toFun g := (flattenAffine.symm.trans (axiswise g)).trans flattenAffine
  map_one' := by
    apply AffineEquiv.ext
    intro x
    exact flattenAffine.apply_symm_apply x
  map_mul' g h := by
    apply AffineEquiv.ext
    intro x
    simp only [AffineEquiv.coe_mul, AffineEquiv.trans_apply, Function.comp_apply,
      AffineEquiv.symm_apply_apply]
    rfl

private theorem axisUnitsIntoSix_injective : Function.Injective axisUnitsIntoSix := by
  intro g h eq
  funext i
  apply AffineEquiv.ext
  intro u
  have e := congrArg (fun f : SixBits ≃ᵃ[Bit] SixBits =>
    (flattenAffine.symm (f (flattenAffine (fun _ => u)))) i) eq
  simpa only [axisUnitsIntoSix, MonoidHom.coe_mk, OneHom.coe_mk, AffineEquiv.trans_apply,
    AffineEquiv.symm_apply_apply, axiswise_apply] using e

private def shear : Axes ≃ₗ[Bit] Axes where
  toFun x i := if i = 0 then x 0 + x 1 else x i
  invFun x i := if i = 0 then x 0 - x 1 else x i
  left_inv x := funext fun i => by
    by_cases h : i = 0
    · subst i
      simp
    · simp [h]
  right_inv x := funext fun i => by
    by_cases h : i = 0
    · subst i
      simp
    · simp [h]
  map_add' x y := funext fun i => by
    by_cases h : i = 0
    · subst i
      simp [add_add_add_comm]
    · simp [h]
  map_smul' c x := funext fun i => by
    by_cases h : i = 0
    · subst i
      simp [smul_add]
    · simp [h]

@[simp] private theorem shear_toAffineEquiv_apply (x : Axes) (i : Fin 3) :
    shear.toAffineEquiv x i = if i = 0 then x 0 + x 1 else x i := rfl

private def crossAxisShear : SixBits ≃ᵃ[Bit] SixBits :=
  (flattenAffine.symm.trans shear.toAffineEquiv).trans flattenAffine

private theorem crossAxisShear_not_in_range : crossAxisShear ∉ Set.range axisUnitsIntoSix := by
  rintro ⟨g, eq⟩
  let w : Axes := fun i _ => if i = 1 then 1 else 0
  have e (x : Axes) := congrArg (fun f : SixBits ≃ᵃ[Bit] SixBits =>
    (flattenAffine.symm (f (flattenAffine x))) 0 0) eq
  have h0 : g 0 (0 : Axis) 0 = 0 := by
    have h := e (0 : Axes)
    simp only [axisUnitsIntoSix, MonoidHom.coe_mk, OneHom.coe_mk, crossAxisShear,
      AffineEquiv.trans_apply, AffineEquiv.symm_apply_apply, axiswise_apply, shear_toAffineEquiv_apply] at h
    simpa [w] using h
  have h1 : g 0 (0 : Axis) 0 = 1 := by
    have h := e w
    simp only [axisUnitsIntoSix, MonoidHom.coe_mk, OneHom.coe_mk, crossAxisShear,
      AffineEquiv.trans_apply, AffineEquiv.symm_apply_apply, axiswise_apply, shear_toAffineEquiv_apply] at h
    simpa [w, Pi.zero_def] using h
  exact zero_ne_one (h0.symm.trans h1)

private theorem axisUnitsIntoSix_not_surjective : ¬ Function.Surjective axisUnitsIntoSix :=
  fun h => crossAxisShear_not_in_range (h crossAxisShear)

section Parameters

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

private def binaryAffineParameters : (V ≃ᵃ[K] V) ≃ (V ≃ₗ[K] V) × V where
  toFun f := (f.linear, f 0)
  invFun p := AffineEquiv.ofLinearEquiv p.1 0 p.2
  left_inv f := AffineEquiv.ext (fun x => by
    rw [AffineEquiv.ofLinearEquiv_apply]
    simpa using (f.map_vadd (0 : V) x).symm)
  right_inv p := by simp

end Parameters

private abbrev Coord (n : ℕ) := Fin n → ZMod 2

/-- A binary affine unit consists of its invertible linear part and its translation. -/
theorem binaryAffineOrder (n : ℕ) :
    Nat.card (Coord n ≃ᵃ[ZMod 2] Coord n) =
      Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) * 2^n := by
  rw [Nat.card_congr (binaryAffineParameters (ZMod 2) (Coord n)), Nat.card_prod]
  rw [← Nat.card_congr ((Matrix.GeneralLinearGroup.toLin
    (n := Fin n) (R := ZMod 2)).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Coord n))).toEquiv]
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card, Nat.card_fin]

private def binaryEndParameters (n : ℕ) :
    (Coord n →ᵃ[ZMod 2] Coord n) ≃ ((Coord n →ₗ[ZMod 2] Coord n) × Coord n) where
  toFun f := (f.linear, f 0)
  invFun p :=
    { toFun := fun x => p.1 x + p.2
      linear := p.1
      map_vadd' := fun x v => by
        change p.1 (v + x) + p.2 = p.1 v + (p.1 x + p.2)
        rw [map_add, add_assoc] }
  left_inv f := AffineMap.ext (fun x => (congrFun f.decomp x).symm)
  right_inv p := by simp

/-- A binary affine endomorphism is specified by an arbitrary square matrix and a translation. -/
theorem binaryAffineEndomorphismOrder (n : ℕ) :
    Nat.card (Coord n →ᵃ[ZMod 2] Coord n) = 2 ^ (n * n + n) := by
  rw [Nat.card_congr (binaryEndParameters n), Nat.card_prod,
    Nat.card_congr (LinearMap.toMatrix' (R := ZMod 2) (n := Fin n) (m := Fin n)).toEquiv]
  change Nat.card (Fin n → Fin n → ZMod 2) * Nat.card (Fin n → ZMod 2) = _
  simp only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card,
    ← pow_mul, ← pow_add]

/-- Each of the three indicated homomorphisms gives a proper inclusion. -/
theorem strict_affine_unit_hierarchy :
    (Function.Injective pureUnitsIntoScalars ∧ ¬ Function.Surjective pureUnitsIntoScalars) ∧
    (Function.Injective scalarsIntoBinaryAxes ∧ ¬ Function.Surjective scalarsIntoBinaryAxes) ∧
    (Function.Injective axisUnitsIntoSix ∧ ¬ Function.Surjective axisUnitsIntoSix) :=
  ⟨⟨pureUnitsIntoScalars_injective, pureUnitsIntoScalars_not_surjective⟩,
    ⟨scalarsIntoBinaryAxes_injective, scalarsIntoBinaryAxes_not_surjective⟩,
    ⟨axisUnitsIntoSix_injective, axisUnitsIntoSix_not_surjective⟩⟩

private def scalarAffinePerm : (Scalar ≃ᵃ[Scalar] Scalar) →* Equiv.Perm (Fin 4) where
  toFun f := fieldDigit.trans (f.toEquiv.trans fieldDigit.symm)
  map_one' := by
    apply Equiv.ext
    intro x
    exact fieldDigit.symm_apply_apply x
  map_mul' f g := by
    apply Equiv.ext
    intro x
    change fieldDigit.symm (f (g (fieldDigit x))) =
      fieldDigit.symm (f (fieldDigit (fieldDigit.symm (g (fieldDigit x)))))
    rw [Equiv.apply_symm_apply]

private theorem scalarAffinePerm_action (f : Scalar ≃ᵃ[Scalar] Scalar) (x : Fin 4) :
    fieldDigit (scalarAffinePerm f x) = f (fieldDigit x) := by
  change fieldDigit (fieldDigit.symm (f (fieldDigit x))) = f (fieldDigit x)
  rw [Equiv.apply_symm_apply]

private theorem axisUnitPerm_action (a : Fin 3) (b x : Fin 4) :
    fieldDigit (axisUnitPerm a b x) = fieldDigit a.succ * fieldDigit x + fieldDigit b :=
  fieldDigit_affine a.succ b x

private theorem scalarAffinePerm_range :
    Set.range scalarAffinePerm =
      (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) := by
  rw [← axisAffineUnits_eq_even]
  ext q
  constructor
  · rintro ⟨f, rfl⟩
    let a := fieldDigit.symm (f.linear 1)
    let b := fieldDigit.symm (f 0)
    have ha : fieldDigit a = f.linear 1 := fieldDigit.apply_symm_apply _
    have hb : fieldDigit b = f 0 := fieldDigit.apply_symm_apply _
    have hz : a ≠ 0 := by
      intro e
      rw [e] at ha
      have hg : f.linear 0 = f.linear 1 := (map_zero f.linear).trans ha
      exact zero_ne_one (f.linear.injective hg)
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hz
    refine ⟨(i, b), Equiv.ext (fun x => fieldDigit.injective ?_)⟩
    rw [axisUnitPerm_action, scalarAffinePerm_action, hi, ha, hb]
    exact (scalarAffine_coordinates f.toAffineMap (fieldDigit x)).symm
  · rintro ⟨⟨i, b⟩, rfl⟩
    have hi : fieldDigit i.succ ≠ 0 := fun h =>
      Fin.succ_ne_zero i (fieldDigit.injective h)
    let f := AffineEquiv.ofLinearEquiv (LinearEquiv.smulOfNeZero Scalar Scalar (fieldDigit i.succ) hi) 0 (fieldDigit b)
    refine ⟨f, Equiv.ext (fun x => fieldDigit.injective ?_)⟩
    rw [scalarAffinePerm_action, axisUnitPerm_action, AffineEquiv.ofLinearEquiv_apply]
    change fieldDigit i.succ * (fieldDigit x - 0) + fieldDigit b = _
    rw [sub_zero]

private def scalarAffineToAlternating :
    (Scalar ≃ᵃ[Scalar] Scalar) →* alternatingGroup (Fin 4) where
  toFun f := ⟨scalarAffinePerm f, by
    change scalarAffinePerm f ∈ (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4)))
    rw [← scalarAffinePerm_range]
    exact Set.mem_range_self f⟩
  map_one' := Subtype.ext (map_one scalarAffinePerm)
  map_mul' f g := Subtype.ext (map_mul scalarAffinePerm f g)

/-- The actual scalar affine action gives an isomorphism to the alternating group on its digits. -/
private noncomputable def scalarAffineEquivAlternating :
    (Scalar ≃ᵃ[Scalar] Scalar) ≃* alternatingGroup (Fin 4) :=
  MulEquiv.ofBijective scalarAffineToAlternating <| by
    constructor
    · intro f g eq
      apply AffineEquiv.ext
      intro y
      obtain ⟨x, rfl⟩ := fieldDigit.surjective y
      have h := congrArg (fun q : alternatingGroup (Fin 4) => fieldDigit (q.val x)) eq
      change fieldDigit (scalarAffinePerm f x) = fieldDigit (scalarAffinePerm g x) at h
      simpa only [scalarAffinePerm_action] using h
    · intro q
      have hq := q.property
      change q.val ∈ (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) at hq
      rw [← scalarAffinePerm_range] at hq
      obtain ⟨f, hf⟩ := hq
      exact ⟨f, Subtype.ext hf⟩

/-- The actual chapter unit group is the threefold product of alternating groups on four digits. -/
noncomputable def chapterAffineUnitAlternating :
    FiniteAffine.Affineˣ ≃* (Fin 3 → alternatingGroup (Fin 4)) :=
  chapterAffineUnitCoordinates.trans (MulEquiv.piCongrRight fun _ => scalarAffineEquivAlternating)

end D5.S3.Quantum.Algebra.AffineWalsh
