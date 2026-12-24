/- GID: D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffine
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/FiniteAffine
   mirror-E: none(waiver:exact-finite-affine-action)
   anchors: []
   utility: none
   digest: Faithful probes, constants, rank, and partial arrows on the encoded three-axis cell. -/

import D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! The finite coordinatewise action, with separate code types for affine maps and arrows. -/

namespace D5.S3.Quantum.Algebra.AffineWalsh

namespace FiniteAffine

private abbrev Digit := Fin 4

/-- Little-endian cell encoding: the first axis is the least significant digit. -/
def cellCode : Cell ≃ Fin 64 :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr ((Equiv.prodComm _ _).trans finProdFinEquiv) (Equiv.refl _)).trans
      finProdFinEquiv)

/-- Componentwise multiplication in the existing four-element digit model. -/
def mulCell (a x : Cell) : Cell :=
  (fieldMul a.1 x.1, fieldMul a.2.1 x.2.1, fieldMul a.2.2 x.2.2)

/-- Componentwise addition in the existing four-element digit model. -/
def addCell (a b : Cell) : Cell :=
  (fieldAdd a.1 b.1, fieldAdd a.2.1 b.2.1, fieldAdd a.2.2 b.2.2)

/-- The affine carrier, with the multiplier in the high half of its code. -/
structure Affine where
  scale : Cell
  shift : Cell
  deriving DecidableEq

def affineCode : Affine ≃ Fin 4096 :=
  (show Affine ≃ Cell × Cell from
    { toFun := fun f => (f.scale, f.shift)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }).trans
    ((Equiv.prodCongr cellCode cellCode).trans finProdFinEquiv)

def eval (f : Affine) (x : Cell) : Cell := addCell (mulCell f.scale x) f.shift

def comp (g f : Affine) : Affine :=
  ⟨mulCell g.scale f.scale, addCell (mulCell g.scale f.shift) g.shift⟩

def identity : Affine := ⟨(1, 1, 1), (0, 0, 0)⟩
def constant (x : Cell) : Affine := ⟨(0, 0, 0), x⟩

private theorem digit_zero (a b : Digit) : fieldAdd (fieldMul a 0) b = b := by
  revert a b
  decide +kernel

private theorem digit_constant (x b : Digit) : fieldAdd (fieldMul 0 x) b = b := by
  revert x b
  decide +kernel

private theorem digit_identity (x : Digit) : fieldAdd (fieldMul 1 x) 0 = x := by
  revert x
  decide +kernel

private theorem digit_probe (a b : Digit) : fieldAdd (fieldAdd (fieldMul a 1) b) b = a := by
  revert a b
  decide +kernel

private theorem digit_comp (a b c d x : Digit) :
    fieldAdd (fieldMul (fieldMul a c) x) (fieldAdd (fieldMul a d) b) =
      fieldAdd (fieldMul a (fieldAdd (fieldMul c x) d)) b := by
  revert a b c d x
  decide +kernel

theorem eval_comp (g f : Affine) (x : Cell) : eval (comp g f) x = eval g (eval f x) := by
  simp only [eval, comp, addCell, mulCell, digit_comp]

/-- The forward matrix has a single unit entry in the row of each input's output. -/
private theorem forwardAffine_apply (f : Affine) (x y : Cell) :
    forwardAffine f.scale f.shift y x = if y = eval f x then 1 else 0 := rfl

/-- Matrix multiplication uses the same order as functional composition. -/
theorem forwardAffine_mul (g f : Affine) :
    forwardAffine g.scale g.shift * forwardAffine f.scale f.shift =
      forwardAffine (comp g f).scale (comp g f).shift := by
  classical
  ext y x
  simp [Matrix.mul_apply, forwardAffine_apply, eval_comp, mul_ite]

theorem two_probe_reconstruct (f : Affine) :
    ⟨addCell (eval f (1, 1, 1)) (eval f (0, 0, 0)), eval f (0, 0, 0)⟩ = f := by
  cases f
  simp only [eval, addCell, mulCell, digit_zero, digit_probe]

theorem eq_iff_two_probes (g f : Affine) :
    g = f ↔ eval g (0, 0, 0) = eval f (0, 0, 0) ∧ eval g (1, 1, 1) = eval f (1, 1, 1) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, h₁⟩
    rw [← two_probe_reconstruct g, ← two_probe_reconstruct f, h₀, h₁]

private theorem eval_injective : Function.Injective eval :=
  fun _ _ h => (eq_iff_two_probes _ _).2 ⟨congrFun h _, congrFun h _⟩

theorem comp_assoc (h g f : Affine) : comp (comp h g) f = comp h (comp g f) :=
  eval_injective (funext fun x => by simp only [eval_comp])

theorem eval_identity (x : Cell) : eval identity x = x := by
  rcases x with ⟨x, y, z⟩
  simp only [identity, eval, addCell, mulCell, digit_identity]

theorem forwardAffine_identity : forwardAffine identity.scale identity.shift = 1 := by
  ext y x
  rw [forwardAffine_apply, eval_identity, Matrix.one_apply]

private theorem identity_comp (f : Affine) : comp identity f = f :=
  eval_injective (funext fun x => by rw [eval_comp, eval_identity])

private theorem comp_identity (f : Affine) : comp f identity = f :=
  eval_injective (funext fun x => by rw [eval_comp, eval_identity])

instance : Monoid Affine where
  one := identity
  mul := comp
  mul_assoc := comp_assoc
  one_mul := identity_comp
  mul_one := comp_identity

private theorem eval_constant (x y : Cell) : eval (constant x) y = x := by
  rcases x with ⟨x, y, z⟩
  simp only [constant, eval, addCell, mulCell, digit_constant]

theorem comp_constant (f : Affine) (x : Cell) : comp f (constant x) = constant (eval f x) :=
  eval_injective (funext fun y => by rw [eval_comp, eval_constant, eval_constant])

private theorem constant_comp (x : Cell) (f : Affine) : comp (constant x) f = constant x :=
  eval_injective (funext fun y => by rw [eval_comp, eval_constant, eval_constant])

theorem left_zero_iff (f : Affine) :
    (∀ g, comp f g = f) ↔ ∃ x, f = constant x := by
  constructor
  · intro h
    exact ⟨eval f (0, 0, 0), (h (constant (0, 0, 0))).symm.trans (comp_constant f _)⟩
  · rintro ⟨x, rfl⟩ g
    exact constant_comp x g

/-- The constants absorb products on both sides and lie in every nonempty two-sided ideal. -/
theorem constant_ideal :
    (∀ f x, comp f (constant x) ∈ Set.range constant ∧
      comp (constant x) f ∈ Set.range constant) ∧
    ∀ I : Set Affine, I.Nonempty →
      (∀ f g, g ∈ I → comp f g ∈ I) →
      (∀ f g, f ∈ I → comp f g ∈ I) → Set.range constant ⊆ I := by
  refine ⟨fun f x => ⟨⟨eval f x, (comp_constant f x).symm⟩, ⟨x, (constant_comp x f).symm⟩⟩, ?_⟩
  rintro I ⟨f, hf⟩ left _ _ ⟨x, rfl⟩
  simpa only [constant_comp] using left (constant x) f hf

private def digitAt (x : Cell) (i : Fin 3) : Digit := ![x.1, x.2.1, x.2.2] i

def support (f : Affine) : Finset (Fin 3) := Finset.univ.filter fun i => digitAt f.scale i ≠ 0
def rank (f : Affine) : ℕ := (support f).card

private theorem digit_mul_nonzero (a b : Digit) :
    fieldMul a b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem support_comp (g f : Affine) : support (comp g f) = support g ∩ support f := by
  ext i
  simp only [support, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i <;> exact digit_mul_nonzero _ _

private theorem rank_comp (g f : Affine) : rank (comp g f) = (support g ∩ support f).card := by
  rw [rank, support_comp]
private theorem rank_le_three (f : Affine) : rank f ≤ 3 := by
  simpa [rank, support] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin 3)) (fun i => digitAt f.scale i ≠ 0))

theorem rank_comp_le (g f : Affine) : rank (comp g f) ≤ min (rank g) (rank f) := by
  rw [rank_comp]
  exact le_min (Finset.card_le_card Finset.inter_subset_left)
    (Finset.card_le_card Finset.inter_subset_right)

private theorem rank_eq_flags (f : Affine) :
    rank f = (if f.scale.1 ≠ 0 then 1 else 0) +
      (if f.scale.2.1 ≠ 0 then 1 else 0) + (if f.scale.2.2 ≠ 0 then 1 else 0) := by
  simp only [rank, support, Finset.card_filter, Fin.sum_univ_three]
  rfl

private abbrev DigitFiber (a b y : Digit) :=
  {x : Digit // fieldAdd (fieldMul a x) b = y}

private theorem digit_fiber_card (a b x : Digit) :
    Fintype.card (DigitFiber a b (fieldAdd (fieldMul a x) b)) =
      if a = 0 then 4 else 1 := by
  revert a b x
  decide +kernel

private def fiberEquiv (f : Affine) (y : Cell) :
    {x : Cell // eval f x = y} ≃
      DigitFiber f.scale.1 f.shift.1 y.1 ×
        DigitFiber f.scale.2.1 f.shift.2.1 y.2.1 × DigitFiber f.scale.2.2 f.shift.2.2 y.2.2 where
  toFun x := (⟨x.1.1, congrArg Prod.fst x.2⟩,
    ⟨x.1.2.1, congrArg (fun p : Cell => p.2.1) x.2⟩,
    ⟨x.1.2.2, congrArg (fun p : Cell => p.2.2) x.2⟩)
  invFun x := ⟨(x.1.1, x.2.1.1, x.2.2.1), Prod.ext x.1.2 (Prod.ext x.2.1.2 x.2.2.2)⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext; rfl
    · apply Prod.ext <;> (apply Subtype.ext; rfl)

theorem fiber_card (f : Affine) {y : Cell} (hy : y ∈ Set.range (eval f)) :
    Fintype.card {x : Cell // eval f x = y} = 4 ^ (3 - rank f) := by
  obtain ⟨x, rfl⟩ := hy
  refine (Fintype.card_congr (fiberEquiv f (eval f x))).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, rank_eq_flags]
  change Fintype.card (DigitFiber f.scale.1 f.shift.1
      (fieldAdd (fieldMul f.scale.1 x.1) f.shift.1)) *
    (Fintype.card (DigitFiber f.scale.2.1 f.shift.2.1
      (fieldAdd (fieldMul f.scale.2.1 x.2.1) f.shift.2.1)) *
     Fintype.card (DigitFiber f.scale.2.2 f.shift.2.2
      (fieldAdd (fieldMul f.scale.2.2 x.2.2) f.shift.2.2))) = _
  rw [digit_fiber_card, digit_fiber_card, digit_fiber_card]
  by_cases h₁ : f.scale.1 = 0 <;> by_cases h₂ : f.scale.2.1 = 0 <;>
    by_cases h₃ : f.scale.2.2 = 0 <;> simp [h₁, h₂, h₃]

/-- Summing the common fiber size over the image gives the size of the cell. -/
theorem image_card (f : Affine) :
    (Finset.univ.image (eval f)).card = 4 ^ rank f := by
  let image := Finset.univ.image (eval f)
  have hc : Fintype.card Cell = 64 := (Fintype.card_congr cellCode).trans (by decide)
  have hfilter : (Finset.univ.filter fun x => eval f x ∈ image) = Finset.univ := by
    ext x
    simp [image]
  have hcard (y : Cell) (hy : y ∈ image) :
      (Finset.univ.filter fun x => eval f x = y).card = 4 ^ (3 - rank f) := by
    apply (Fintype.card_subtype _).symm.trans
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hy
    exact fiber_card f ⟨x, hx⟩
  have hsum := Finset.sum_card_fiberwise_eq_card_filter Finset.univ image (eval f)
  rw [Finset.sum_const_nat hcard, hfilter, Finset.card_univ, hc] at hsum
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 4))
  calc
    image.card * 4 ^ (3 - rank f) = 64 := hsum
    _ = 4 ^ rank f * 4 ^ (3 - rank f) := by
      rw [← pow_add, Nat.add_sub_of_le (rank_le_three f)]
      decide

instance : Fintype Affine := Fintype.ofEquiv (Fin 4096) affineCode.symm

private def cellDigits : Cell ≃ (Fin 3 → Digit) where
  toFun := digitAt
  invFun := fun x => (x 0, x 1, x 2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

private def fixedSupportEquiv (axes : Finset (Fin 3)) :
    {f : Affine // support f = axes} ≃
      ((i : Fin 3) → {a : Digit // a ≠ 0 ↔ i ∈ axes}) × Cell where
  toFun f := (fun i => ⟨digitAt f.val.scale i, by
    have h : i ∈ support f.val ↔ i ∈ axes := by rw [f.property]
    simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and] using h⟩, f.val.shift)
  invFun x := ⟨⟨cellDigits.symm fun i => (x.1 i).val, x.2⟩, by
    ext i
    change i ∈ support ⟨cellDigits.symm (fun j => (x.1 j).val), x.2⟩ ↔ i ∈ axes
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
    change cellDigits (cellDigits.symm (fun j => (x.1 j).val)) i ≠ 0 ↔ i ∈ axes
    rw [Equiv.apply_symm_apply]
    exact (x.1 i).property⟩
  left_inv := fun ⟨⟨a, b⟩, _⟩ =>
    Subtype.ext (congrArg (fun z => Affine.mk z b) (cellDigits.symm_apply_apply a))
  right_inv x := by
    refine Prod.ext ?_ rfl
    funext i
    exact Subtype.ext (congrFun (cellDigits.apply_symm_apply fun j => (x.1 j).val) i)

private theorem digitSupportCard (active : Prop) [Decidable active] :
    Fintype.card {a : Digit // a ≠ 0 ↔ active} = if active then 3 else 1 := by
  by_cases h : active
  · let e : {a : Digit // a ≠ 0 ↔ active} ≃ {a : Digit // a ≠ 0} :=
      Equiv.subtypeEquivRight fun a => by simp [h]
    rw [Fintype.card_congr e, ite_eq_left h, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fin]
  · let e : {a : Digit // a ≠ 0 ↔ active} ≃ {a : Digit // a = 0} :=
      Equiv.subtypeEquivRight fun a => by simp [h]
    rw [Fintype.card_congr e, ite_eq_right h, Fintype.card_subtype_eq]

private theorem support_stratum_card (axes : Finset (Fin 3)) :
    Fintype.card {f : Affine // support f = axes} = 3 ^ axes.card * 64 := by
  rw [Fintype.card_congr (fixedSupportEquiv axes), Fintype.card_prod, Fintype.card_pi]
  simp only [digitSupportCard, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [Fintype.card_congr cellCode, Fintype.card_fin]

private theorem card_by_support_size {X : Type} [Fintype X]
    (select : X → Finset (Fin 3)) (r width : ℕ)
    (fiberCard : ∀ axes : Finset (Fin 3), axes.card = r →
      Fintype.card {x : X // select x = axes} = width) :
    Fintype.card {x : X // (select x).card = r} = Nat.choose 3 r * width := by
  let e : {x : X // (select x).card = r} ≃
      Σ s : {axes : Finset (Fin 3) // axes.card = r}, {x : X // select x = s.val} :=
    { toFun := fun x => ⟨⟨select x.val, x.property⟩, x.val, rfl⟩
      invFun := fun p => ⟨p.2.val, (congrArg Finset.card p.2.property).trans p.1.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := by
        rintro ⟨⟨s, hs⟩, ⟨x, hx⟩⟩
        change select x = s at hx
        subst s
        rfl }
  have haxes : Fintype.card {axes : Finset (Fin 3) // axes.card = r} = Nat.choose 3 r := by
    calc
      _ = ((Finset.univ : Finset (Fin 3)).powersetCard r).card :=
        Fintype.card_of_finset' (p := {axes : Finset (Fin 3) | axes.card = r}) _ (by intro s; simp)
      _ = _ := by simp
  rw [Fintype.card_congr e, Fintype.card_sigma,
    Finset.sum_const_nat (fun s _ => fiberCard s.val s.property), Finset.card_univ, haxes]

/-- Choose the active axes, then independently choose their nonzero digits and the shift. -/
theorem rank_stratum_card (r : ℕ) :
    Fintype.card {f : Affine // rank f = r} = Nat.choose 3 r * 3 ^ r * 64 := by
  rw [mul_assoc]
  exact card_by_support_size support r (3 ^ r * 64) (fun axes h => by
    rw [support_stratum_card, h])

private theorem eval_not_injective_of_rank_lt_three (f : Affine) (hr : rank f < 3) :
    ¬ Function.Injective (eval f) := by
  intro hf
  let y := eval f (0, 0, 0)
  have he : y ∈ Set.range (eval f) := ⟨(0, 0, 0), rfl⟩
  have hle : Fintype.card {x : Cell // eval f x = y} ≤ Fintype.card Unit :=
    Fintype.card_le_of_injective (fun _ => ()) (by
      intro x z _
      exact Subtype.ext (hf (x.2.trans z.2.symm)))
  rw [fiber_card f he, Fintype.card_unit] at hle
  exact (Nat.not_lt_of_ge hle) (Nat.one_lt_pow (by omega) (by decide))

theorem rank_drop_noninjective (g f : Affine) (h : rank (comp g f) < rank f) :
    ¬ Function.Injective (eval (comp g f)) :=
  eval_not_injective_of_rank_lt_three _ (lt_of_lt_of_le h (rank_le_three f))
private theorem digit_inj_of_nonzero (a b : Digit) (ha : a ≠ 0) :
    Function.Injective (fun x => fieldAdd (fieldMul a x) b) := by
  intro x y h
  revert a b x y
  decide +kernel

private theorem rank_eq_three_iff (f : Affine) :
    rank f = 3 ↔ f.scale.1 ≠ 0 ∧ f.scale.2.1 ≠ 0 ∧ f.scale.2.2 ≠ 0 := by
  rw [rank_eq_flags]
  by_cases h₁ : f.scale.1 = 0 <;> by_cases h₂ : f.scale.2.1 = 0 <;>
    by_cases h₃ : f.scale.2.2 = 0 <;> simp [h₁, h₂, h₃]

theorem eval_bijective_iff_rank_three (f : Affine) :
    Function.Bijective (eval f) ↔ rank f = 3 := by
  constructor
  · intro hf
    by_contra h
    exact eval_not_injective_of_rank_lt_three f
      (lt_of_le_of_ne (rank_le_three f) h) hf.1
  · intro hr
    obtain ⟨h₁, h₂, h₃⟩ := (rank_eq_three_iff f).1 hr
    have hi : Function.Injective (eval f) := by
      intro x z he
      exact Prod.ext
        (digit_inj_of_nonzero _ _ h₁ (congrArg Prod.fst he))
        (Prod.ext (digit_inj_of_nonzero _ _ h₂ (congrArg (fun p : Cell => p.2.1) he))
          (digit_inj_of_nonzero _ _ h₃ (congrArg (fun p : Cell => p.2.2) he)))
    exact ⟨hi, Finite.surjective_of_injective hi⟩

private def inverseDigit (a : Digit) : Digit := ![0, 1, 3, 2] a

private theorem digit_inverse (a b : Digit) (ha : a ≠ 0) :
    (fieldMul a (inverseDigit a) = 1 ∧
      fieldAdd (fieldMul a (fieldMul (inverseDigit a) b)) b = 0) ∧
    (fieldMul (inverseDigit a) a = 1 ∧
      fieldAdd (fieldMul (inverseDigit a) b) (fieldMul (inverseDigit a) b) = 0) := by
  revert a b
  decide +kernel

theorem isUnit_iff_rank_three (f : Affine) : IsUnit f ↔ rank f = 3 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : comp (↑u⁻¹ : Affine) ↑u = identity := u.inv_mul
    have hi : Function.Injective (eval (↑u : Affine)) := by
      intro x y he
      simpa only [← eval_comp, h, eval_identity] using congrArg (eval (↑u⁻¹ : Affine)) he
    exact (eval_bijective_iff_rank_three _).1 ⟨hi, Finite.surjective_of_injective hi⟩
  · intro hr
    obtain ⟨hx, hy, hz⟩ := (rank_eq_three_iff f).1 hr
    let scale : Cell := (inverseDigit f.scale.1, inverseDigit f.scale.2.1,
      inverseDigit f.scale.2.2)
    let inv : Affine := ⟨scale, mulCell scale f.shift⟩
    have h₁ := digit_inverse f.scale.1 f.shift.1 hx
    have h₂ := digit_inverse f.scale.2.1 f.shift.2.1 hy
    have h₃ := digit_inverse f.scale.2.2 f.shift.2.2 hz
    refine ⟨⟨f, inv, ?_, ?_⟩, rfl⟩
    · exact congrArg₂ Affine.mk (Prod.ext h₁.1.1 (Prod.ext h₂.1.1 h₃.1.1))
        (Prod.ext h₁.1.2 (Prod.ext h₂.1.2 h₃.1.2))
    · exact congrArg₂ Affine.mk (Prod.ext h₁.2.1 (Prod.ext h₂.2.1 h₃.2.1))
        (Prod.ext h₁.2.2 (Prod.ext h₂.2.2 h₃.2.2))

private theorem digit_idempotent (a b : Digit) :
    (fieldMul a a = a ∧ fieldAdd (fieldMul a b) b = b) ↔ a = 0 ∨ (a = 1 ∧ b = 0) := by
  revert a b
  decide +kernel

theorem idempotent_iff (f : Affine) :
    comp f f = f ↔
      ∀ i : Fin 3, digitAt f.scale i = 0 ∨ (digitAt f.scale i = 1 ∧ digitAt f.shift i = 0) := by
  constructor
  · intro h i
    have ha := congrArg (fun f : Affine => digitAt f.scale i) h
    have hb := congrArg (fun f : Affine => digitAt f.shift i) h
    fin_cases i <;> exact (digit_idempotent _ _).1 ⟨ha, hb⟩
  · intro h
    have h₁ := (digit_idempotent _ _).2 (h 0)
    have h₂ := (digit_idempotent _ _).2 (h 1)
    have h₃ := (digit_idempotent _ _).2 (h 2)
    obtain ⟨a, b⟩ := f
    have ha : mulCell a a = a := Prod.ext h₁.1 (Prod.ext h₂.1 h₃.1)
    have hb : addCell (mulCell a b) b = b := Prod.ext h₁.2 (Prod.ext h₂.2 h₃.2)
    simp only [comp, ha, hb]




private abbrev IdemDigit := {p : Digit × Digit // p.1 = 0 ∨ (p.1 = 1 ∧ p.2 = 0)}

private def idemDigitEquiv : IdemDigit ≃ Option Digit where
  toFun p := if p.val.1 = 0 then some p.val.2 else none
  invFun
    | none => ⟨(1, 0), Or.inr ⟨rfl, rfl⟩⟩
    | some b => ⟨(0, b), Or.inl rfl⟩
  left_inv p := by
    by_cases h : p.val.1 = 0
    · simp only [ite_eq_left h]
      exact Subtype.ext (Prod.ext h.symm rfl)
    · have hp := p.property.resolve_left h
      simp only [ite_eq_right h]
      exact Subtype.ext (Prod.ext hp.1.symm hp.2.symm)
  right_inv := by
    intro p
    cases p <;> rfl

private def idemCoordinates : {f : Affine // comp f f = f} ≃ (Fin 3 → IdemDigit) where
  toFun f i := ⟨(digitAt f.val.scale i, digitAt f.val.shift i),
    (idempotent_iff f.val).mp f.property i⟩
  invFun digits := ⟨⟨cellDigits.symm (fun i => (digits i).val.1),
    cellDigits.symm (fun i => (digits i).val.2)⟩, by
      apply (idempotent_iff _).mpr
      intro i
      change cellDigits (cellDigits.symm _) i = 0 ∨
        (cellDigits (cellDigits.symm _) i = 1 ∧ cellDigits (cellDigits.symm _) i = 0)
      simpa only [Equiv.apply_symm_apply] using (digits i).property⟩
  left_inv f := Subtype.ext (congrArg₂ Affine.mk
    (cellDigits.symm_apply_apply f.val.scale) (cellDigits.symm_apply_apply f.val.shift))
  right_inv digits := by
    funext i
    apply Subtype.ext
    exact Prod.ext
      (congrFun (cellDigits.apply_symm_apply fun j => (digits j).val.1) i)
      (congrFun (cellDigits.apply_symm_apply fun j => (digits j).val.2) i)

/-- On each axis, an idempotent has four constant choices and one identity choice. -/
theorem idempotents_card : Fintype.card {f : Affine // comp f f = f} = 125 := by
  rw [Fintype.card_congr idemCoordinates, Fintype.card_fun, Fintype.card_congr idemDigitEquiv,
    Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
  rfl

private def fixedIdemSupportEquiv (axes : Finset (Fin 3)) :
    {f : {f : Affine // comp f f = f} // support f.val = axes} ≃
      ((i : Fin 3) → {p : IdemDigit // p.val.1 ≠ 0 ↔ i ∈ axes}) where
  toFun f i := ⟨idemCoordinates f.val i, by
    have h : i ∈ support f.val.val ↔ i ∈ axes := by rw [f.property]
    change digitAt f.val.val.scale i ≠ 0 ↔ i ∈ axes
    simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and] using h⟩
  invFun p := ⟨idemCoordinates.symm fun i => (p i).val, by
    ext i
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
    change (idemCoordinates (idemCoordinates.symm (fun j => (p j).val)) i).val.1 ≠ 0 ↔ i ∈ axes
    rw [Equiv.apply_symm_apply]
    exact (p i).property⟩
  left_inv := fun f => Subtype.ext (idemCoordinates.symm_apply_apply f.val)
  right_inv p := by
    funext i
    exact Subtype.ext (congrFun (idemCoordinates.apply_symm_apply fun j => (p j).val) i)

private theorem idemDigitSupportCard (active : Prop) [Decidable active] :
    Fintype.card {p : IdemDigit // p.val.1 ≠ 0 ↔ active} = if active then 1 else 4 := by
  by_cases h : active
  · let e : {p : IdemDigit // p.val.1 ≠ 0 ↔ active} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨(1, 0), Or.inr ⟨rfl, rfl⟩⟩, by simp [h]⟩
        left_inv := fun p => by
          have hp := p.val.property.resolve_left (p.property.mpr h)
          exact Subtype.ext (Subtype.ext (Prod.ext hp.1.symm hp.2.symm))
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, ite_eq_left h, Fintype.card_unit]
  · let e : {p : IdemDigit // p.val.1 ≠ 0 ↔ active} ≃ Digit :=
      { toFun := fun p => p.val.val.2
        invFun := fun b => ⟨⟨(0, b), Or.inl rfl⟩, by simp [h]⟩
        left_inv := fun p => by
          have hp : p.val.val.1 = 0 := by simpa [h] using p.property
          exact Subtype.ext (Subtype.ext (Prod.ext hp.symm rfl))
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, ite_eq_right h, Fintype.card_fin]

private theorem idemSupportCard (axes : Finset (Fin 3)) :
    Fintype.card {f : {f : Affine // comp f f = f} // support f.val = axes} =
      4 ^ (3 - axes.card) := by
  rw [Fintype.card_congr (fixedIdemSupportEquiv axes), Fintype.card_pi]
  simp only [idemDigitSupportCard, Finset.prod_ite, Finset.prod_const, one_pow, one_mul,
    Finset.filter_notMem_eq_sdiff]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ axes), Finset.card_univ, Fintype.card_fin]

/-- Choose the preserved axes, then choose a constant digit for each remaining axis. -/
theorem idempotents_by_rank (r : Fin 4) :
    Fintype.card {f : {f : Affine // comp f f = f} // rank f.val = r.val} =
      Nat.choose 3 r.val * 4 ^ (3 - r.val) := by
  refine card_by_support_size (fun f : {f : Affine // comp f f = f} => support f.val)
    r.val (4 ^ (3 - r.val)) ?_
  intro axes h
  rw [idemSupportCard, h]

/-- A local arrow uses the same 12 bits with the target above the source. -/
structure Arrow where
  source : Cell
  target : Cell
  deriving DecidableEq

def arrowCode : Arrow ≃ Fin 4096 :=
  (show Arrow ≃ Cell × Cell from
    { toFun := fun p => (p.target, p.source)
      invFun := fun p => ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }).trans
    ((Equiv.prodCongr cellCode cellCode).trans finProdFinEquiv)

namespace Arrow

def comp (g f : Arrow) : Option Arrow :=
  if f.target = g.source then some ⟨f.source, g.target⟩ else none

def id (x : Cell) : Arrow := ⟨x, x⟩
def inv (f : Arrow) : Arrow := ⟨f.target, f.source⟩

theorem comp_assoc (h g f : Arrow) :
    (comp h g).bind (fun j => comp j f) = (comp g f).bind (comp h) := by
  by_cases h₁ : f.target = g.source <;> by_cases h₂ : g.target = h.source <;>
    simp [comp, h₁, h₂]

theorem identities_and_inverses (f : Arrow) :
    comp (id f.target) f = some f ∧ comp f (id f.source) = some f ∧
    comp (inv f) f = some (id f.source) ∧ comp f (inv f) = some (id f.target) := by
  cases f
  simp [comp, id, inv]

end Arrow

end FiniteAffine
end D5.S3.Quantum.Algebra.AffineWalsh
