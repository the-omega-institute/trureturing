/- GID: D5/S3/FiniteGroups/PowerQuandle/SzymikVik
   generality: E
   mirror-B: D5/B/S3/FiniteGroups/PowerQuandle/SzymikVik
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nonisomorphic groups of order 6561 with isomorphic underlying power quandles. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
An affirmative answer to Question 3.4 of Szymik and Vik, *Groups, conjugation
and powers*, arXiv:2111.08998v2, p. 8, with the operations from Definition 1.1
and Example 1.2. The quotient in the construction is the (p=3) case of
Jezernik and Moravec's group in Theorem 2.13 of arXiv:1307.6533v2.
The coordinate bijection and the obstruction are proved directly.
-/

namespace D5.S3.FiniteGroups.PowerQuandle.SzymikVik

private abbrev K := ZMod 3
private abbrev Coordinates := Fin 4 → K

private def beta (v u : Coordinates) : Coordinates :=
  ![v 0 * u 1 - v 1 * u 0, v 1 * u 2 - v 2 * u 1,
    v 1 * u 3 - v 3 * u 1, v 2 * u 3 - v 3 * u 2]

-- In the split group, the first three coordinates store the quotient and the fourth is free.
private def project (z : Coordinates) : Coordinates := ![z 0 - z 3, z 1, z 2, 0]

private def twist (split : Bool) (v u : Coordinates) : Coordinates :=
  if split then project (beta v u) else beta v u

/-- Elements have four base coordinates and four central coordinates. The choice of
central term gives either the extension or its quotient with an added central factor. -/
@[ext] structure Extension (split : Bool) where
  base : Coordinates
  central : Coordinates

private def coordinateEquiv (split : Bool) : Extension split ≃ Coordinates × Coordinates where
  toFun x := (x.base, x.central)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (split : Bool) : Finite (Extension split) :=
  Finite.of_equiv _ (coordinateEquiv split).symm

instance (split : Bool) : Mul (Extension split) :=
  ⟨fun x y => ⟨x.base + y.base, x.central + y.central + twist split x.base y.base⟩⟩

instance (split : Bool) : One (Extension split) := ⟨⟨0, 0⟩⟩

instance (split : Bool) : Inv (Extension split) := ⟨fun x => ⟨-x.base, -x.central⟩⟩

instance (split : Bool) : Group (Extension split) where
  mul_assoc x y z := by
    apply Extension.ext <;>
      dsimp only [HMul.hMul, Mul.mul, instMulExtension]
    · simp [add_assoc]
    · funext i
      cases split <;> fin_cases i <;>
        simp [twist, project, beta, Matrix.cons_val_zero] <;> ring
  one_mul x := by
    change (⟨0, 0⟩ : Extension split) * x = x
    apply Extension.ext <;> dsimp only [HMul.hMul, Mul.mul, instMulExtension]
    · simp
    · funext i
      cases split <;> fin_cases i <;>
        simp [twist, project, beta, Matrix.cons_val_zero]
  mul_one x := by
    change x * (⟨0, 0⟩ : Extension split) = x
    apply Extension.ext <;> dsimp only [HMul.hMul, Mul.mul, instMulExtension]
    · simp
    · funext i
      cases split <;> fin_cases i <;>
        simp [twist, project, beta, Matrix.cons_val_zero]
  inv_mul_cancel x := by
    change x⁻¹ * x = (⟨0, 0⟩ : Extension split)
    apply Extension.ext <;>
      dsimp only [HMul.hMul, Mul.mul, instMulExtension, Inv.inv, instInvExtension]
    · simp
    · funext i
      cases split <;> fin_cases i <;>
        simp [twist, project, beta, Matrix.cons_val_zero] <;> ring

private theorem card_extension (split : Bool) : Nat.card (Extension split) = 6561 := by
  rw [Nat.card_congr (coordinateEquiv split), Nat.card_prod]
  norm_num [Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card]

private def scale (a : K) (v : Coordinates) : Coordinates := fun i => a * v i

private theorem pow_coords {split : Bool} (x : Extension split) (n : ℕ) :
    x ^ n = ⟨scale (n : K) x.base, scale (n : K) x.central⟩ := by
  induction n with
  | zero =>
    rw [pow_zero]
    change (⟨0, 0⟩ : Extension split) = _
    apply Extension.ext <;> funext i <;> simp [scale]
  | succ n ih =>
    rw [pow_succ, ih]
    apply Extension.ext <;>
      dsimp only [HMul.hMul, Mul.mul, instMulExtension]
    · funext i
      simp [scale, Nat.cast_succ]
      ring
    · funext i
      cases split <;> fin_cases i <;>
        simp [scale, Nat.cast_succ, twist, project, beta] <;> ring

private theorem zpow_coords {split : Bool} (x : Extension split) (n : ℤ) :
    x ^ n = ⟨scale (n : K) x.base, scale (n : K) x.central⟩ := by
  cases n with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using pow_coords x n
  | negSucc n =>
    rw [zpow_negSucc, pow_coords]
    apply Extension.ext <;> dsimp only [Inv.inv, instInvExtension] <;> funext i <;>
      simp [scale, Int.cast_negSucc, Nat.cast_succ] <;> ring

private theorem conj_coords {split : Bool} (x y : Extension split) :
    x * y * x⁻¹ = ⟨y.base, y.central + scale 2 (twist split x.base y.base)⟩ := by
  apply Extension.ext <;>
    dsimp only [HMul.hMul, Mul.mul, instMulExtension, Inv.inv, instInvExtension]
  · simp
  · funext i
    cases split <;> fin_cases i <;>
      simp [scale, twist, project, beta, Matrix.cons_val_zero] <;> ring

private def omega : Coordinates := ![1, 0, 0, 1]

private def lift (x : Coordinates) : Coordinates := ![x 0, x 1, x 2, 0]

private def sectionFunctional (v z : Coordinates) : K :=
  if v 1 ≠ 0 then z 3 + (v 3 * v 1) * z 1 - (v 2 * v 1) * z 2
  else if v 2 ≠ 0 then z 0 + (v 0 * v 2) * z 1
  else if v 3 ≠ 0 then z 0 + (v 0 * v 3) * z 2
  else z 3

private theorem square_one {a : K} (ha : a ≠ 0) : a * a = 1 :=
  (by decide : ∀ a : K, a ≠ 0 → a * a = 1) a ha

private theorem functional_add (v z t : Coordinates) :
    sectionFunctional v (z + t) = sectionFunctional v z + sectionFunctional v t := by
  unfold sectionFunctional
  split_ifs <;> simp only [Pi.add_apply] <;> ring

private theorem functional_scale (a : K) (v z : Coordinates) :
    sectionFunctional v (scale a z) = a * sectionFunctional v z := by
  unfold sectionFunctional
  split_ifs <;> simp only [scale] <;> ring

private theorem functional_omega (v : Coordinates) : sectionFunctional v omega = 1 := by
  unfold sectionFunctional
  split_ifs <;> simp [omega, Matrix.cons_val_zero]

private theorem functional_beta (v u : Coordinates) : sectionFunctional u (beta v u) = 0 := by
  by_cases hb : u 1 ≠ 0
  · have h := square_one hb
    simp [sectionFunctional, hb, beta, Matrix.cons_val_zero]
    linear_combination (u 2 * v 3 - u 3 * v 2) * h
  · have hb' : u 1 = 0 := not_not.mp hb
    by_cases hc : u 2 ≠ 0
    · have h := square_one hc
      simp [sectionFunctional, hb', hc, beta, Matrix.cons_val_zero]
      linear_combination (u 0 * v 1) * h
    · have hc' : u 2 = 0 := not_not.mp hc
      by_cases hd : u 3 ≠ 0
      · have h := square_one hd
        simp [sectionFunctional, hb', hc', hd, beta, Matrix.cons_val_zero]
        linear_combination (u 0 * v 1) * h
      · simp [sectionFunctional, hb', hc', not_not.mp hd, beta]

private theorem functional_scale_base {a : K} (ha : a ≠ 0) (v z : Coordinates) :
    sectionFunctional (scale a v) z = sectionFunctional v z := by
  have hmul (b c : K) : (a * b) * (a * c) = b * c := by
    calc
      (a * b) * (a * c) = (a * a) * (b * c) := by ring
      _ = b * c := by rw [square_one ha, one_mul]
  simp [sectionFunctional, scale, ha, hmul]

private def forward (x : Extension false) : Extension true :=
  ⟨x.base, ![(project x.central) 0, (project x.central) 1, (project x.central) 2,
    sectionFunctional x.base x.central]⟩

private def backward (x : Extension true) : Extension false :=
  ⟨x.base,
    lift x.central + scale (x.central 3 - sectionFunctional x.base (lift x.central)) omega⟩

private theorem decompose (z : Coordinates) : lift (project z) + scale (z 3) omega = z := by
  funext i
  fin_cases i <;>
    simp [lift, project, scale, omega, Matrix.cons_val_zero]

private theorem left_inverse (x : Extension false) : backward (forward x) = x := by
  have h : lift (forward x).central = lift (project x.central) := by
    funext i
    fin_cases i <;> simp [forward, lift, Matrix.cons_val_zero]
  have hf : sectionFunctional x.base x.central =
      sectionFunctional x.base (lift (project x.central)) + x.central 3 := by
    conv_lhs => rw [← decompose x.central]
    rw [functional_add, functional_scale, functional_omega, mul_one]
  refine Extension.ext rfl ?_
  change lift (forward x).central +
    scale (sectionFunctional x.base x.central - sectionFunctional x.base (lift (forward x).central))
      omega = x.central
  rw [h, hf, add_sub_cancel_left]
  exact decompose x.central

private theorem right_inverse (x : Extension true) : forward (backward x) = x := by
  have hf : sectionFunctional x.base (backward x).central = x.central 3 := by
    change sectionFunctional x.base (lift x.central +
      scale (x.central 3 - sectionFunctional x.base (lift x.central)) omega) = x.central 3
    rw [functional_add, functional_scale, functional_omega, mul_one, add_sub_cancel]
  refine Extension.ext rfl ?_
  funext i
  fin_cases i
  · simp [forward, backward, lift, project, scale, omega, Matrix.cons_val_zero]
  · simp [forward, backward, lift, project, scale, omega, Matrix.cons_val_zero]
  · simp [forward, backward, lift, project, scale, omega, Matrix.cons_val_zero]
  · exact hf

/-- The coordinate bijection keeps the base and quotient coordinates and uses the
base-dependent functional for the free central coordinate. -/
def powerQuandleEquiv : Extension false ≃ Extension true :=
  ⟨forward, backward, left_inverse, right_inverse⟩

private theorem equiv_one : powerQuandleEquiv 1 = 1 := by
  change powerQuandleEquiv ⟨0, 0⟩ = ⟨0, 0⟩
  refine Extension.ext rfl ?_
  funext i
  fin_cases i <;>
    simp [powerQuandleEquiv, forward, project, sectionFunctional,
      Matrix.cons_val_zero]

private theorem equiv_conj (x y : Extension false) :
    powerQuandleEquiv (x * y * x⁻¹) =
      powerQuandleEquiv x * powerQuandleEquiv y * (powerQuandleEquiv x)⁻¹ := by
  rw [conj_coords, conj_coords]
  refine Extension.ext rfl ?_
  funext i
  fin_cases i <;>
    simp [powerQuandleEquiv, forward, twist, project, scale,
      Matrix.cons_val_zero, functional_add, functional_scale,
      functional_beta]
  ring

private theorem equiv_zpow (x : Extension false) (n : ℤ) :
    powerQuandleEquiv (x ^ n) = powerQuandleEquiv x ^ n := by
  rw [zpow_coords, zpow_coords]
  refine Extension.ext rfl ?_
  have hf : sectionFunctional (scale (n : K) x.base) (scale (n : K) x.central) =
      (n : K) * sectionFunctional x.base x.central := by
    rw [functional_scale]
    by_cases h : (n : K) = 0
    · simp [h]
    · rw [functional_scale_base h]
  funext i
  fin_cases i <;>
    simp [powerQuandleEquiv, forward, project, hf, scale,
      Matrix.cons_val_zero]
  ring

open scoped commutatorElement

private theorem commutator_coords {split : Bool} (x y : Extension split) :
    ⁅x, y⁆ = ⟨0, scale 2 (twist split x.base y.base)⟩ := by
  rw [commutatorElement_def, conj_coords]
  apply Extension.ext <;>
    dsimp only [HMul.hMul, Mul.mul, instMulExtension, Inv.inv, instInvExtension]
  · simp
  · funext i
    cases split <;> fin_cases i <;>
      simp [scale, twist, project, beta, Matrix.cons_val_zero] <;> ring

private def baseElement (v : Coordinates) : Extension false := ⟨v, 0⟩

private theorem center_base_zero (x : Extension false) (hx : x ∈ Subgroup.center _) :
    x.base = 0 := by
  have h (v : Coordinates) : scale 2 (beta v x.base) = 0 := by
    have hc := commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hx (baseElement v))
    rw [commutator_coords] at hc
    exact congrArg Extension.central hc
  have h0 := congrFun (h ![0, 1, 0, 0]) 0
  have h1 := congrFun (h ![1, 0, 0, 0]) 0
  have h2 := congrFun (h ![0, 1, 0, 0]) 1
  have h3 := congrFun (h ![0, 1, 0, 0]) 2
  have htwo : (2 : K) ≠ 0 := by decide
  simp [scale, beta, Matrix.cons_val_zero, htwo] at h0 h1 h2 h3
  funext i
  fin_cases i <;> assumption

private theorem central_commutators (z : Coordinates) :
    (⟨0, z⟩ : Extension false) =
      ⁅baseElement ![-z 0, 0, 0, 0], baseElement ![0, 1, 0, 0]⁆ *
      ⁅baseElement ![0, -z 1, 0, 0], baseElement ![0, 0, 1, 0]⁆ *
      ⁅baseElement ![0, -z 2, 0, 0], baseElement ![0, 0, 0, 1]⁆ *
      ⁅baseElement ![0, 0, -z 3, 0], baseElement ![0, 0, 0, 1]⁆ := by
  have htwo : -(2 : K) = 1 := by decide
  simp only [commutator_coords]
  apply Extension.ext <;>
    dsimp only [HMul.hMul, Mul.mul, instMulExtension]
  · simp
  · funext i
    fin_cases i <;>
      simp [baseElement, twist, beta, scale, ← neg_mul, htwo,
        Matrix.cons_val_zero]

private def lastCoordinate : Extension true →* Multiplicative K where
  toFun x := Multiplicative.ofAdd (x.central 3)
  map_one' := rfl
  map_mul' x y := by
    change Multiplicative.ofAdd
        ((x.central + y.central + project (beta x.base y.base)) 3) =
      Multiplicative.ofAdd (x.central 3 + y.central 3)
    simp [project]

private theorem no_group_iso : ¬ Nonempty (Extension false ≃* Extension true) := by
  rintro ⟨e⟩
  let c : Subgroup.center (Extension true) :=
    ⟨⟨0, ![0, 0, 0, 1]⟩, Subgroup.mem_center_iff.mpr (fun x => by
      apply Extension.ext <;>
        dsimp only [HMul.hMul, Mul.mul, instMulExtension]
      · simp
      · funext i
        fin_cases i <;>
          simp [twist, project, beta, Matrix.cons_val_zero, add_comm])⟩
  let x := (Subgroup.centerCongr e).symm c
  have hx : e x.val = c.val := congrArg Subtype.val ((Subgroup.centerCongr e).apply_symm_apply c)
  have hcentral : x.val = ⟨0, x.val.central⟩ :=
    Extension.ext (center_base_zero _ x.property) rfl
  let f := lastCoordinate.comp e.toMonoidHom
  have hf : f x.val = 1 := by
    conv_lhs => rw [hcentral, central_commutators]
    have kill (a b : Extension false) : f ⁅a, b⁆ = 1 := by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (f a) (f b))
    simp only [map_mul, kill, mul_one]
  change lastCoordinate (e x.val) = 1 at hf
  rw [hx] at hf
  exact (by decide : (1 : K) ≠ 0) (congrArg Multiplicative.toAdd hf)

/-- Szymik–Vik Question 3.4 has an affirmative answer, with both groups of order 6561. -/
theorem question_3_4 :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Finite H),
      Nat.card G = 6561 ∧ Nat.card H = 6561 ∧ ¬ Nonempty (G ≃* H) ∧
        ∃ f : G ≃ H, f 1 = 1 ∧
          (∀ x y : G, f (x * y * x⁻¹) = f x * f y * (f x)⁻¹) ∧
          (∀ (x : G) (n : ℤ), f (x ^ n) = f x ^ n) :=
  ⟨Extension false, Extension true, inferInstance, inferInstance, inferInstance, inferInstance,
    card_extension false, card_extension true, no_group_iso,
    powerQuandleEquiv, equiv_one, equiv_conj, equiv_zpow⟩

end D5.S3.FiniteGroups.PowerQuandle.SzymikVik
