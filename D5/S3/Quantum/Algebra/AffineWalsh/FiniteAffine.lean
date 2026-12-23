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

theorem cellCode_val (x : Cell) :
    (cellCode x).val = x.1.val + 4 * (x.2.1.val + 4 * x.2.2.val) := rfl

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

theorem affineCode_val (f : Affine) :
    (affineCode f).val = (cellCode f.shift).val + 64 * (cellCode f.scale).val := rfl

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
theorem forwardAffine_apply (f : Affine) (x y : Cell) :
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

theorem eval_injective : Function.Injective eval :=
  fun _ _ h => (eq_iff_two_probes _ _).2 ⟨congrFun h _, congrFun h _⟩

theorem comp_assoc (h g f : Affine) : comp (comp h g) f = comp h (comp g f) :=
  eval_injective (funext fun x => by simp only [eval_comp])

theorem eval_identity (x : Cell) : eval identity x = x := by
  rcases x with ⟨x, y, z⟩
  simp only [identity, eval, addCell, mulCell, digit_identity]

theorem forwardAffine_identity : forwardAffine identity.scale identity.shift = 1 := by
  ext y x
  rw [forwardAffine_apply, eval_identity, Matrix.one_apply]

theorem identity_comp (f : Affine) : comp identity f = f :=
  eval_injective (funext fun x => by rw [eval_comp, eval_identity])

theorem comp_identity (f : Affine) : comp f identity = f :=
  eval_injective (funext fun x => by rw [eval_comp, eval_identity])

instance : Monoid Affine where
  one := identity
  mul := comp
  mul_assoc := comp_assoc
  one_mul := identity_comp
  mul_one := comp_identity

theorem eval_constant (x y : Cell) : eval (constant x) y = x := by
  rcases x with ⟨x, y, z⟩
  simp only [constant, eval, addCell, mulCell, digit_constant]

theorem comp_constant (f : Affine) (x : Cell) : comp f (constant x) = constant (eval f x) :=
  eval_injective (funext fun y => by rw [eval_comp, eval_constant, eval_constant])

theorem constant_comp (x : Cell) (f : Affine) : comp (constant x) f = constant x :=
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

def digitAt (x : Cell) (i : Fin 3) : Digit := ![x.1, x.2.1, x.2.2] i

def support (f : Affine) : Finset (Fin 3) := Finset.univ.filter fun i => digitAt f.scale i ≠ 0
def rank (f : Affine) : ℕ := (support f).card

private theorem digit_mul_nonzero (a b : Digit) :
    fieldMul a b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem support_comp (g f : Affine) : support (comp g f) = support g ∩ support f := by
  ext i
  simp only [support, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i <;> exact digit_mul_nonzero _ _

theorem rank_comp (g f : Affine) : rank (comp g f) = (support g ∩ support f).card := by
  rw [rank, support_comp]
theorem rank_le_three (f : Affine) : rank f ≤ 3 := by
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

private def rankMultiplier (a : Cell) : ℕ := rank ⟨a, (0, 0, 0)⟩

/-- The multiplier controls the stratum. Each multiplier admits 64 shifts. -/
theorem rank_stratum_card (r : Fin 4) :
    Fintype.card {f : Affine // rank f = r.val} = ![64, 576, 1728, 1728] r := by
  let e : {f : Affine // rank f = r.val} ≃ {a : Cell // rankMultiplier a = r.val} × Cell :=
    { toFun := fun f => (⟨f.1.scale, f.2⟩, f.1.shift)
      invFun := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]
  fin_cases r <;> decide +kernel

theorem eval_not_injective_of_rank_lt_three (f : Affine) (hr : rank f < 3) :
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

theorem rank_eq_three_iff (f : Affine) :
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

theorem arrowCode_val (f : Arrow) :
    (arrowCode f).val = (cellCode f.source).val + 64 * (cellCode f.target).val := rfl

namespace Arrow

def comp (g f : Arrow) : Option Arrow :=
  if f.target = g.source then some ⟨f.source, g.target⟩ else none

def id (x : Cell) : Arrow := ⟨x, x⟩
def inv (f : Arrow) : Arrow := ⟨f.target, f.source⟩

theorem id_code (x : Cell) : (arrowCode (id x)).val = 65 * (cellCode x).val := by
  rw [arrowCode_val]
  simp only [id]
  omega

theorem id_injective : Function.Injective id := fun _ _ h => congrArg Arrow.source h

theorem comp_eq_some_iff (g f j : Arrow) :
    comp g f = some j ↔ f.target = g.source ∧ j = ⟨f.source, g.target⟩ := by
  by_cases h : f.target = g.source <;> simp [comp, h, eq_comm]

theorem comp_eq_none_iff (g f : Arrow) :
    comp g f = none ↔ f.target ≠ g.source := by
  by_cases h : f.target = g.source <;> simp [comp, h]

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

/- Code-level checks keep the two interpretations of a word distinct. -/
example : cellCode (1, 1, 1) = 21 ∧ affineCode identity = 1344 := by decide +kernel

example : (∀ a b : Fin 4, fieldAdd a b = a ^^^ b) ∧ fieldMul 2 2 = 3 ∧ fieldMul 2 3 = 1 := by
  constructor
  · intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · decide +kernel

example :
    (∀ x : Cell, eval (affineCode.symm 2730) x = x ↔ x = cellCode.symm 63) ∧
    (∀ x : Cell, eval (affineCode.symm 2709) x = x ↔ x = cellCode.symm 42) := by
  decide +kernel

example :
    (Arrow.comp (arrowCode.symm 4074) (arrowCode.symm 2709)).map arrowCode = some 4053 ∧
    Arrow.comp (arrowCode.symm 2709) (arrowCode.symm 4074) = none ∧
    (Arrow.comp (arrowCode.symm 2730) (arrowCode.symm 2730)).map arrowCode = some 2730 := by
  decide +kernel

example :
    affineCode (comp (affineCode.symm 2730) (affineCode.symm 2730)) = 4053 ∧
    affineCode (comp (affineCode.symm 2730) (affineCode.symm 4053)) = 1344 ∧
    affineCode (comp (affineCode.symm 2730) (affineCode.symm 42)) = 21 ∧
    affineCode (comp (affineCode.symm 42) (affineCode.symm 2730)) = 42 ∧
    affineCode (comp (affineCode.symm 104) (affineCode.symm 1282)) = 42 ∧
    affineCode (comp (affineCode.symm 1282) (affineCode.symm 104)) = 42 := by
  decide +kernel

example :
    rank (affineCode.symm 1282) = 2 ∧ rank (affineCode.symm 104) = 1 ∧
    rank (affineCode.symm 42) = 0 ∧ rank (affineCode.symm 2730) = 3 := by
  decide +kernel

/-- One zero multiplier suffices for failure of cancellation at rank two. -/
theorem planar_cancellation_counterexample :
    affineCode.symm 1344 ≠ affineCode.symm 1345 ∧
      comp (affineCode.symm 1282) (affineCode.symm 1344) =
        comp (affineCode.symm 1282) (affineCode.symm 1345) := by
  decide +kernel

/-- Two probes distinguish affine maps only. This axis-separable map agrees with zero
on both probes and returns one on the first axis at input digit two. -/
theorem axis_separable_nonaffine :
    ¬ ∃ f : Affine, ∀ x : Cell, eval f x = (if x.1 = 2 then 1 else 0, 0, 0) := by
  rintro ⟨f, hf⟩
  have he : f = constant (0, 0, 0) :=
    (eq_iff_two_probes f _).2 ⟨by simpa [eval_constant] using hf (0, 0, 0),
      by simpa [eval_constant] using hf (1, 1, 1)⟩
  have h := hf (2, 0, 0)
  rw [he, eval_constant] at h
  exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.fst h)

end FiniteAffine
end D5.S3.Quantum.Algebra.AffineWalsh
