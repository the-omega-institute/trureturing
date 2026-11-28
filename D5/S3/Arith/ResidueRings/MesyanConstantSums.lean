/- GID: D5/S3/Arith/ResidueRings/MesyanConstantSums
   generality: I
   mirror-B: D5/B/S3/Arith/ResidueRings/MesyanConstantSums
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The categorical classification of constant-nonzero-sum semirings with a product unit. -/

import D5.S3.Arith.ResidueRings.MesyanCancellative
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import OmegaBuild.Commands

/-!
# Constant sums in Mesyan's Question 36

For a possibly nonunital associative semiring, use the ordered additive-submonoid
product of Definition 4 in Zachary Mesyan, *Quantales Arising From Rings*,
[arXiv:2611.31109v1](https://arxiv.org/html/2611.31109v1#Thmtheorem4).
The subclass in [Question 36](https://arxiv.org/html/2611.31109v1#Thmtheorem36)
considered here has a fixed nonzero sum of any two nonzero elements.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical Pointwise
open CategoryTheory CategoryTheory.Limits

namespace D5.S3.Arith.ResidueRings.MesyanConstantSums

open MesyanCancellative (cyclicPreservingMultipliers
  product_unit_iff_eq_cyclicPreservingMultipliers)

universe u

section Reconstruction

variable {R : Type u} [NonUnitalSemiring R] {t : R}

/-- The potential objects are the cyclic-preserving multipliers other than zero and the common sum. -/
private def Objects (t : R) := {e : R // e ∈ cyclicPreservingMultipliers R ∧ e ≠ 0 ∧ e ≠ t}

private theorem addHom_behavior
    (ht : t ≠ 0) (hs : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x + y = t)
    (f : R →+ R) {a : R} (ha : a ≠ 0) (hfa : f a ≠ 0) :
    f t = t ∧ ∀ {x : R}, x ≠ 0 → f x ≠ 0 := by
  have hft : f t = t := calc
    f t = f (a + a) := congrArg f (hs ha ha).symm
    _ = t := (map_add f a a).trans (hs hfa hfa)
  refine ⟨hft, fun {x} hx hfx => ht ?_⟩
  rw [← hft, ← hs hx hx, map_add, hfx, zero_add]

private theorem multiples_iff
    (hs : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x + y = t)
    (ht : t ≠ 0) {x y : R} (hx : x ≠ 0) :
    y ∈ AddSubmonoid.multiples x ↔ y = 0 ∨ y = x ∨ y = t := by
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only
    induction n with
    | zero => exact Or.inl (zero_nsmul _)
    | succ n ih =>
      rw [AddMonoid.nsmul_succ]
      rcases ih with h | h | h
      · exact Or.inr (Or.inl (by rw [h, zero_add]))
      · exact Or.inr (Or.inr (by rw [h, hs hx hx]))
      · exact Or.inr (Or.inr (by rw [h, hs ht hx]))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, zero_nsmul _⟩
    · exact ⟨1, one_nsmul _⟩
    · exact ⟨2, (two_nsmul _).trans (hs hx hx)⟩

private structure LocalData (t : R) : Prop where
  nonzero_mul : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x * y ≠ 0
  top_mul : ∀ {x : R}, x ≠ 0 → t * x = t
  mul_top : ∀ {x : R}, x ≠ 0 → x * t = t
  orthogonal : ∀ {e f : Objects t}, e ≠ f → e.val * f.val = t
  idem : ∀ e : Objects t, e.val * e.val = e.val
  left : ∀ {x : R}, x ≠ 0 → x ≠ t → ∃! e : Objects t, e.val * x = x
  right : ∀ {x : R}, x ≠ 0 → x ≠ t → ∃! e : Objects t, x * e.val = x

private theorem localData
    (ht : t ≠ 0) (hs : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x + y = t)
    {E : AddSubmonoid R} (hE : ∀ M : AddSubmonoid R, E * M = M ∧ M * E = M) :
    LocalData t := by
  obtain ⟨_, hfix⟩ := (product_unit_iff_eq_cyclicPreservingMultipliers E).1 hE
  obtain ⟨a, _, hat⟩ := (hfix t).1
  have ha : a ≠ 0 := fun h => ht (by simpa [h] using hat.symm)
  have hne (x y : R) (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
    have hay : a * y ≠ 0 :=
      (addHom_behavior ht hs (AddMonoidHom.mulLeft a) ht (fun h => ht (hat.symm.trans h))).2 hy
    exact (addHom_behavior ht hs (AddMonoidHom.mulRight y) ha hay).2 hx
  have htopL (x : R) (hx : x ≠ 0) : t * x = t :=
    (addHom_behavior ht hs (AddMonoidHom.mulRight x) ht (hne t x ht hx)).1
  have htopR (x : R) (hx : x ≠ 0) : x * t = t :=
    (addHom_behavior ht hs (AddMonoidHom.mulLeft x) ht (hne x t hx ht)).1
  have hort (e f : Objects t) (hef : e ≠ f) : e.val * f.val = t := by
    have he := (multiples_iff hs ht f.property.2.1).1 (e.property.1 f.val).1
    have hf := (multiples_iff hs ht e.property.2.1).1 (f.property.1 e.val).2
    rcases he with h | h | h
    · exact (hne _ _ e.property.2.1 f.property.2.1 h).elim
    · rcases hf with k | k | k
      · exact (f.property.2.1 (h.symm.trans k)).elim
      · exact (hef (Subtype.ext (k.symm.trans h))).elim
      · exact k
    · exact h
  have left (x : R) (hx : x ≠ 0) (hxt : x ≠ t) :
      ∃! e : Objects t, e.val * x = x := by
    obtain ⟨e, he, hex⟩ := (hfix x).1
    have he0 : e ≠ 0 := fun h => hx (by simpa [h] using hex.symm)
    have het : e ≠ t := fun h => hxt (hex.symm.trans (h ▸ htopL x hx))
    refine ⟨⟨e, he, he0, het⟩, hex, fun f hfx => ?_⟩
    by_contra h
    have hfe := hort f ⟨e, he, he0, het⟩ h
    exact hxt (calc
      x = (f.val * e) * x := by rw [mul_assoc, hex, hfx]
      _ = t := by rw [hfe, htopL x hx])
  have right (x : R) (hx : x ≠ 0) (hxt : x ≠ t) :
      ∃! e : Objects t, x * e.val = x := by
    obtain ⟨e, he, hxe⟩ := (hfix x).2
    have he0 : e ≠ 0 := fun h => hx (by simpa [h] using hxe.symm)
    have het : e ≠ t := fun h => hxt (hxe.symm.trans (h ▸ htopR x hx))
    refine ⟨⟨e, he, he0, het⟩, hxe, fun f hxf => ?_⟩
    by_contra h
    have hef := hort ⟨e, he, he0, het⟩ f (Ne.symm h)
    exact hxt (calc
      x = x * (e * f.val) := by rw [← mul_assoc, hxe, hxf]
      _ = t := by rw [hef, htopR x hx])
  refine ⟨hne _ _, htopL _, htopR _, hort _ _, ?_, left _, right _⟩
  intro e
  obtain ⟨f, hf, _⟩ := left e.val e.property.2.1 e.property.2.2
  have hfe : f = e := by
    by_contra h
    exact e.property.2.2 (hf.symm.trans (hort f e h))
  simpa only [hfe] using hf

end Reconstruction

/-- Adjoin semiring zero and the common nonzero sum to the nonzero arrows of a category. -/
inductive CategoryModel (J : Type u) [Category.{u} J] [HasZeroMorphisms J] : Type u
  | zero
  | top
  | arrow (i j : J) (f : i ⟶ j) (nonzero : f ≠ 0)

namespace CategoryModel

variable {J : Type u} [Category.{u} J] [HasZeroMorphisms J]

private noncomputable def ofHom {i j : J} (f : i ⟶ j) : CategoryModel J :=
  if h : f = 0 then .top else .arrow i j f h

private theorem ofHom_of_ne {i j : J} {f : i ⟶ j} (h : f ≠ 0) :
    ofHom f = .arrow i j f h := dite_eq_right h

@[simp] private theorem ofHom_zero (i j : J) : ofHom (0 : i ⟶ j) = .top :=
  dite_eq_left rfl

private theorem ofHom_ne_zero {i j : J} (f : i ⟶ j) :
    ofHom f ≠ .zero := by
  by_cases h : f = 0 <;> simp [ofHom, h]

private def modelAdd : CategoryModel J → CategoryModel J → CategoryModel J
  | .zero, b => b
  | a, .zero => a
  | _, _ => .top

private noncomputable def modelMul : CategoryModel J → CategoryModel J → CategoryModel J
  | .zero, _ => .zero
  | _, .zero => .zero
  | .arrow _ j f _, .arrow k l g _ =>
    if h : j = k then ofHom (f ≫ (h.symm ▸ g : j ⟶ l)) else .top
  | _, _ => .top

private theorem modelMul_ne_zero {a b : CategoryModel J}
    (ha : a ≠ .zero) (hb : b ≠ .zero) : modelMul a b ≠ .zero := by
  cases a <;> cases b <;> simp_all [modelMul]
  split
  · exact ofHom_ne_zero _
  · simp

private theorem modelMul_ofHom {i j k l : J} (f : i ⟶ j) (g : k ⟶ l) :
    modelMul (ofHom f) (ofHom g) =
      if h : j = k then ofHom (f ≫ (h.symm ▸ g : j ⟶ l)) else .top := by
  by_cases h : j = k
  · subst k
    by_cases hf : f = 0 <;> by_cases hg : g = 0 <;>
      simp [ofHom, modelMul, hf, hg]
  · by_cases hf : f = 0 <;> by_cases hg : g = 0 <;>
      simp [ofHom, modelMul, h, hf, hg]

private theorem modelMul_top {a : CategoryModel J} (h : a ≠ .zero) :
    modelMul a .top = .top := by
  cases a <;> simp_all [modelMul]

private theorem top_modelMul {a : CategoryModel J} (h : a ≠ .zero) :
    modelMul .top a = .top := by
  cases a <;> simp_all [modelMul]

private theorem modelMul_zero (a : CategoryModel J) : modelMul a .zero = .zero := by
  cases a <;> rfl

private theorem modelAdd_zero (a : CategoryModel J) : modelAdd a .zero = a := by
  cases a <;> rfl

private theorem modelMul_assoc (a b c : CategoryModel J) :
    modelMul (modelMul a b) c = modelMul a (modelMul b c) := by
  cases a with
  | zero => rfl
  | top =>
    by_cases hb : b = .zero
    · subst b
      rfl
    by_cases hc : c = .zero
    · subst c
      cases b <;> rfl
    rw [top_modelMul hb, top_modelMul hc, top_modelMul (modelMul_ne_zero hb hc)]
  | arrow i j f hf =>
    cases b with
    | zero => rfl
    | top =>
      cases c <;> rfl
    | arrow k l g hg =>
      cases c with
      | zero =>
        rw [modelMul_zero, modelMul_zero, modelMul_zero]
      | top =>
        exact (modelMul_top (modelMul_ne_zero (by simp) (by simp))).trans rfl
      | arrow m n p hp =>
        rw [← ofHom_of_ne hf, ← ofHom_of_ne hg, ← ofHom_of_ne hp]
        by_cases h : j = k
        · subst k
          by_cases hlm : l = m
          · subst m
            rw [modelMul_ofHom f g, dite_eq_left rfl, modelMul_ofHom g p, dite_eq_left rfl]
            rw [modelMul_ofHom, dite_eq_left rfl, modelMul_ofHom, dite_eq_left rfl]
            exact congrArg ofHom (Category.assoc f g p)
          · rw [modelMul_ofHom g p, dite_eq_right hlm, modelMul_top (ofHom_ne_zero f)]
            rw [modelMul_ofHom f g, dite_eq_left rfl, modelMul_ofHom, dite_eq_right hlm]
        · rw [modelMul_ofHom f g, dite_eq_right h, top_modelMul (ofHom_ne_zero p)]
          by_cases hlm : l = m
          · subst m
            rw [modelMul_ofHom g p, dite_eq_left rfl, modelMul_ofHom, dite_eq_right h]
          · rw [modelMul_ofHom g p, dite_eq_right hlm, modelMul_top (ofHom_ne_zero f)]

private theorem modelAdd_of_ne_zero {a b : CategoryModel J}
    (ha : a ≠ .zero) (hb : b ≠ .zero) : modelAdd a b = .top := by
  cases a <;> cases b <;> simp_all [modelAdd]

noncomputable instance : NonUnitalSemiring (CategoryModel J) where
  zero := .zero
  add := modelAdd
  mul := modelMul
  zero_add _ := rfl
  add_zero := modelAdd_zero
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  nsmul := @nsmulRec _ ⟨.zero⟩ ⟨modelAdd⟩
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zero_mul _ := rfl
  mul_zero := modelMul_zero
  mul_assoc := modelMul_assoc
  left_distrib a b c := by
    change modelMul a (modelAdd b c) = modelAdd (modelMul a b) (modelMul a c)
    by_cases ha : a = .zero
    · subst a
      rfl
    by_cases hb : b = .zero
    · subst b
      cases a <;> rfl
    by_cases hc : c = .zero
    · subst c
      rw [modelAdd_zero, modelMul_zero, modelAdd_zero]
    rw [modelAdd_of_ne_zero hb hc, modelMul_top ha,
      modelAdd_of_ne_zero (modelMul_ne_zero ha hb) (modelMul_ne_zero ha hc)]
  right_distrib a b c := by
    change modelMul (modelAdd a b) c = modelAdd (modelMul a c) (modelMul b c)
    by_cases ha : a = .zero
    · subst a
      rfl
    by_cases hb : b = .zero
    · subst b
      rw [modelAdd_zero]
      exact (modelAdd_zero _).symm
    by_cases hc : c = .zero
    · subst c
      cases a <;> cases b <;> rfl
    rw [modelAdd_of_ne_zero ha hb, top_modelMul hc,
      modelAdd_of_ne_zero (modelMul_ne_zero ha hc) (modelMul_ne_zero hb hc)]

private theorem top_ne_zero : (.top : CategoryModel J) ≠ 0 := by
  intro h
  cases h

private theorem const_sum {a b : CategoryModel J} (ha : a ≠ 0) (hb : b ≠ 0) :
    a + b = .top := modelAdd_of_ne_zero ha hb

private theorem mul_ofHom {i j k l : J} (f : i ⟶ j) (g : k ⟶ l) :
    ofHom f * ofHom g =
      if h : j = k then ofHom (f ≫ (h.symm ▸ g : j ⟶ l)) else .top :=
  modelMul_ofHom f g

private theorem top_mul {a : CategoryModel J} (ha : a ≠ 0) : .top * a = .top :=
  top_modelMul ha

private theorem mul_top {a : CategoryModel J} (ha : a ≠ 0) : a * .top = .top :=
  modelMul_top ha

private theorem id_mul_arrow {i j k : J} (f : j ⟶ k) (hf : f ≠ 0) :
    ofHom (𝟙 i) * .arrow j k f hf = if i = j then .arrow j k f hf else .top := by
  rw [← ofHom_of_ne hf]
  by_cases h : i = j
  · subst j
    rw [mul_ofHom, dite_eq_left rfl, ite_eq_left rfl]
    exact congrArg ofHom (Category.id_comp f)
  · rw [mul_ofHom, dite_eq_right h, ite_eq_right h]

private theorem arrow_mul_id {i j k : J} (f : j ⟶ k) (hf : f ≠ 0) :
    .arrow j k f hf * ofHom (𝟙 i) = if k = i then .arrow j k f hf else .top := by
  rw [← ofHom_of_ne hf]
  by_cases h : k = i
  · subst i
    rw [mul_ofHom, dite_eq_left rfl, ite_eq_left rfl]
    exact congrArg ofHom (Category.comp_id f)
  · rw [mul_ofHom, dite_eq_right h, ite_eq_right h]

end CategoryModel

namespace CategoryModel

variable {J : Type u} [Category.{u} J] [HasZeroMorphisms J]

private theorem cyclic_iff (a : CategoryModel J) :
    a ∈ cyclicPreservingMultipliers (CategoryModel J) ↔
      a = 0 ∨ a = .top ∨ ∃ j : J, a = ofHom (𝟙 j) := by
  constructor
  · intro ha
    cases a with
    | zero => exact Or.inl rfl
    | top => exact Or.inr (Or.inl rfl)
    | arrow i j f hf =>
      have h := (multiples_iff const_sum top_ne_zero (ofHom_ne_zero (𝟙 i))).1
        (ha (ofHom (𝟙 i))).2
      rw [id_mul_arrow, ite_eq_left rfl] at h
      rcases h with h | h | h
      · cases h
      · exact Or.inr (Or.inr ⟨i, h⟩)
      · cases h
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · exact (cyclicPreservingMultipliers _).zero_mem
    · intro x
      by_cases hx : x = 0
      · subst x
        simp only [mul_zero, zero_mul]
        exact ⟨(AddSubmonoid.multiples _).zero_mem, (AddSubmonoid.multiples _).zero_mem⟩
      · rw [top_mul hx, mul_top hx]
        have htop := (multiples_iff const_sum top_ne_zero hx).2 (Or.inr (Or.inr rfl))
        exact ⟨htop, htop⟩
    · intro x
      cases x with
      | zero =>
        change ofHom (𝟙 i) * (0 : CategoryModel J) ∈ _ ∧ 0 * ofHom (𝟙 i) ∈ _
        rw [mul_zero, zero_mul]
        exact ⟨(AddSubmonoid.multiples _).zero_mem, (AddSubmonoid.multiples _).zero_mem⟩
      | top =>
        rw [mul_top (ofHom_ne_zero _), top_mul (ofHom_ne_zero _)]
        exact ⟨⟨1, one_nsmul _⟩, ⟨1, one_nsmul _⟩⟩
      | arrow j k f hf =>
        rw [id_mul_arrow, arrow_mul_id]
        have hm (y : CategoryModel J) := (multiples_iff const_sum top_ne_zero (y := y)
          (show (.arrow j k f hf : CategoryModel J) ≠ 0 by simp)).2
        refine ⟨hm _ ?_, hm _ ?_⟩
        · split
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · split
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)

private theorem model_fixers (a : CategoryModel J) :
    (∃ l ∈ cyclicPreservingMultipliers (CategoryModel J), l * a = a) ∧
    (∃ r ∈ cyclicPreservingMultipliers (CategoryModel J), a * r = a) := by
  cases a with
  | zero =>
    exact ⟨⟨0, (cyclicPreservingMultipliers _).zero_mem, rfl⟩,
      ⟨0, (cyclicPreservingMultipliers _).zero_mem, rfl⟩⟩
  | top =>
    have h := (cyclic_iff (.top : CategoryModel J)).2 (Or.inr (Or.inl rfl))
    exact ⟨⟨.top, h, rfl⟩, ⟨.top, h, rfl⟩⟩
  | arrow i j f hf =>
    exact ⟨⟨ofHom (𝟙 i), (cyclic_iff _).2 (Or.inr (Or.inr ⟨i, rfl⟩)),
      (id_mul_arrow f hf).trans (ite_eq_left rfl)⟩,
      ⟨ofHom (𝟙 j), (cyclic_iff _).2 (Or.inr (Or.inr ⟨j, rfl⟩)),
      (arrow_mul_id f hf).trans (ite_eq_left rfl)⟩⟩

private theorem empty_identity (h : IsEmpty J) (a : CategoryModel J) :
    .top * a = a ∧ a * .top = a := by
  cases a with
  | zero => exact ⟨rfl, rfl⟩
  | top => exact ⟨rfl, rfl⟩
  | arrow i _ _ _ => exact (h.false i).elim

private theorem model_identity (hid : ∀ j : J, (𝟙 j : j ⟶ j) ≠ 0) :
    (∃ e : CategoryModel J, ∀ a : CategoryModel J, e * a = a ∧ a * e = a) ↔
      Subsingleton J := by
  constructor
  · rintro ⟨e, he⟩
    have heC : e ∈ cyclicPreservingMultipliers (CategoryModel J) := fun x =>
      ⟨⟨1, (one_nsmul x).trans (he x).1.symm⟩, ⟨1, (one_nsmul x).trans (he x).2.symm⟩⟩
    have hit (j : J) : ofHom (𝟙 j) ≠ (.top : CategoryModel J) := by
      rw [ofHom_of_ne (hid j)]
      simp
    rcases (cyclic_iff e).1 heC with h | h | ⟨i, h⟩
    · exact (top_ne_zero ((he .top).1.symm.trans (by rw [h, zero_mul]))).elim
    · exact ⟨fun j _ => (hit j ((he (ofHom (𝟙 j))).1.symm.trans
        (by rw [h, top_mul (ofHom_ne_zero _)]))).elim⟩
    · have hj (j : J) : i = j := by
        by_contra hn
        have hj := (he (ofHom (𝟙 j))).1
        rw [h, ofHom_of_ne (hid j), id_mul_arrow, ite_eq_right hn] at hj
        exact hit j ((ofHom_of_ne (hid j)).trans hj.symm)
      exact ⟨fun j k => (hj j).symm.trans (hj k)⟩
  · intro h
    by_cases hj : Nonempty J
    · obtain ⟨i⟩ := hj
      refine ⟨ofHom (𝟙 i), fun a => ?_⟩
      cases a with
      | zero => exact ⟨mul_zero _, zero_mul _⟩
      | top => exact ⟨mul_top (ofHom_ne_zero _), top_mul (ofHom_ne_zero _)⟩
      | arrow j k f hf => exact
        ⟨(id_mul_arrow f hf).trans (ite_eq_left (h.elim i j)),
          (arrow_mul_id f hf).trans (ite_eq_left (h.elim k i))⟩
    · exact ⟨.top, empty_identity ⟨fun j => hj ⟨j⟩⟩⟩

end CategoryModel

/-- Every category with zero morphisms and nonzero identities gives a model in
the constant-sum class, with exactly the indicated product unit and identity criterion. -/
theorem category_model_spec (J : Type u) [Category.{u} J] [HasZeroMorphisms J]
    (hid : ∀ j : J, (𝟙 j : j ⟶ j) ≠ 0) :
    (.top : CategoryModel J) ≠ 0 ∧
    (∀ a b : CategoryModel J, a ≠ 0 → b ≠ 0 → a + b = .top) ∧
    (∃ E : AddSubmonoid (CategoryModel J),
      ∀ M : AddSubmonoid (CategoryModel J), E * M = M ∧ M * E = M) ∧
    (∀ E : AddSubmonoid (CategoryModel J),
      (∀ M : AddSubmonoid (CategoryModel J), E * M = M ∧ M * E = M) ↔
        ∀ a : CategoryModel J, a ∈ E ↔
          a = 0 ∨ a = .top ∨ ∃ j : J, a = .arrow j j (𝟙 j) (hid j)) ∧
    ((∃ e : CategoryModel J, ∀ a : CategoryModel J, e * a = a ∧ a * e = a) ↔
      Subsingleton J) ∧
    (IsEmpty J → ∀ a : CategoryModel J, .top * a = a ∧ a * .top = a) := by
  have hunit : ∃ E : AddSubmonoid (CategoryModel J),
      ∀ M : AddSubmonoid (CategoryModel J), E * M = M ∧ M * E = M :=
    ⟨_, (product_unit_iff_eq_cyclicPreservingMultipliers _).2
      ⟨rfl, CategoryModel.model_fixers⟩⟩
  refine ⟨CategoryModel.top_ne_zero, fun _ _ => CategoryModel.const_sum, hunit, ?_,
    CategoryModel.model_identity hid, CategoryModel.empty_identity⟩
  intro E
  rw [product_unit_iff_eq_cyclicPreservingMultipliers E]
  simp only [CategoryModel.model_fixers, forall_const, and_true]
  have hmem (a : CategoryModel J) := CategoryModel.cyclic_iff a
  constructor
  · rintro rfl a
    simpa only [CategoryModel.ofHom_of_ne (hid _)] using hmem a
  · intro h
    ext a
    rw [h, hmem]
    simp only [CategoryModel.ofHom_of_ne (hid _)]

section Reconstruction

variable {R : Type u} [NonUnitalSemiring R] {t : R}

private def FixedHom (i j : Objects t) :=
  {x : R // x ≠ 0 ∧ i.val * x = x ∧ x * j.val = x}

@[instance_reducible]
private def reconstructedCategory (L : LocalData t) : Category.{u} (Objects t) where
  Hom := FixedHom
  id i := ⟨i.val, i.property.2.1, L.idem i, L.idem i⟩
  comp f g := ⟨f.val * g.val, L.nonzero_mul f.property.1 g.property.1,
    by rw [← mul_assoc, f.property.2.1], by rw [mul_assoc, g.property.2.2]⟩
  id_comp f := Subtype.ext f.property.2.1
  comp_id f := Subtype.ext f.property.2.2
  assoc f g h := Subtype.ext (mul_assoc f.val g.val h.val)

@[instance_reducible]
private def reconstructedZeros (ht : t ≠ 0) (L : LocalData t) :
    letI := reconstructedCategory L
    HasZeroMorphisms (Objects t) := by
  letI := reconstructedCategory L
  exact
    { zero := fun i j => ⟨⟨t, ht, L.mul_top i.property.2.1, L.top_mul j.property.2.1⟩⟩
      comp_zero := fun f _ => Subtype.ext (L.mul_top f.property.1)
      zero_comp := fun _ {_ _} f => Subtype.ext (L.top_mul f.property.1) }

private theorem reconstructed_id_nonzero (ht : t ≠ 0) (L : LocalData t) :
    letI := reconstructedCategory L
    letI := reconstructedZeros ht L
    ∀ i : Objects t, (𝟙 i : i ⟶ i) ≠ 0 :=
  fun i h => i.property.2.2 (congrArg Subtype.val h)

private def reconstructValue (ht : t ≠ 0) (L : LocalData t) :
    letI := reconstructedCategory L
    letI := reconstructedZeros ht L
    CategoryModel (Objects t) → R := by
  letI := reconstructedCategory L
  letI := reconstructedZeros ht L
  exact fun
    | .zero => 0
    | .top => t
    | .arrow _ _ f _ => f.val

private theorem reconstruct_ofHom (ht : t ≠ 0) (L : LocalData t) :
    letI := reconstructedCategory L
    letI := reconstructedZeros ht L
    ∀ {i j : Objects t} (f : i ⟶ j),
      reconstructValue ht L (CategoryModel.ofHom f) = (show FixedHom i j from f).val := by
  let _ : Category.{u} (Objects t) := reconstructedCategory L
  let _ : HasZeroMorphisms (Objects t) := reconstructedZeros ht L
  intro i j f
  by_cases h : f = 0
  · subst f
    rw [CategoryModel.ofHom_zero]
    rfl
  · rw [CategoryModel.ofHom_of_ne h]
    rfl

private theorem reconstruct_arrow_ne_top (ht : t ≠ 0) (L : LocalData t) :
    letI := reconstructedCategory L
    letI := reconstructedZeros ht L
    ∀ {i j : Objects t} {f : i ⟶ j}, f ≠ 0 → (show FixedHom i j from f).val ≠ t :=
  fun hf h => hf (Subtype.ext h)

private theorem reconstruct_bijective (ht : t ≠ 0) (L : LocalData t) :
    Function.Bijective (reconstructValue ht L) := by
  let _ : Category.{u} (Objects t) := reconstructedCategory L
  let _ : HasZeroMorphisms (Objects t) := reconstructedZeros ht L
  constructor
  · intro a b hab
    cases a <;> cases b
    case zero.zero | top.top => rfl
    case zero.top => exact (ht hab.symm).elim
    case top.zero => exact (ht hab).elim
    case zero.arrow i j f hf => exact (f.property.1 hab.symm).elim
    case arrow.zero i j f hf => exact (f.property.1 hab).elim
    case top.arrow i j f hf => exact (reconstruct_arrow_ne_top ht L hf hab.symm).elim
    case arrow.top i j f hf => exact (reconstruct_arrow_ne_top ht L hf hab).elim
    rename_i i j f hf k l g hg
    change (show FixedHom i j from f).val = (show FixedHom k l from g).val at hab
    have hft := reconstruct_arrow_ne_top ht L hf
    obtain ⟨_, _, hi⟩ := L.left f.property.1 hft
    obtain ⟨_, _, hj⟩ := L.right f.property.1 hft
    have hik : i = k :=
      (hi i f.property.2.1).trans (hi k (hab.symm ▸ g.property.2.1)).symm
    have hjl : j = l :=
      (hj j f.property.2.2).trans (hj l (hab.symm ▸ g.property.2.2)).symm
    subst k
    subst l
    have hfg : f = g := Subtype.ext hab
    subst g
    rfl
  · intro x
    by_cases hx : x = 0
    · exact ⟨.zero, hx.symm⟩
    by_cases hxt : x = t
    · exact ⟨.top, hxt.symm⟩
    obtain ⟨i, hi, _⟩ := L.left hx hxt
    obtain ⟨j, hj, _⟩ := L.right hx hxt
    let f : i ⟶ j := ⟨x, hx, hi, hj⟩
    have hf : f ≠ 0 := fun h => hxt (congrArg Subtype.val h)
    exact ⟨.arrow i j f hf, rfl⟩

private theorem incompatible (L : LocalData t) {i j k l : Objects t}
    (f : FixedHom i j) (g : FixedHom k l) (h : j ≠ k) :
    f.val * g.val = t := calc
  f.val * g.val = (f.val * j.val) * (k.val * g.val) := by rw [f.property.2.2, g.property.2.1]
  _ = f.val * ((j.val * k.val) * g.val) := by simp only [mul_assoc]
  _ = t := by
    rw [L.orthogonal h, L.top_mul g.property.1, L.mul_top f.property.1]

private theorem reconstruct_add (ht : t ≠ 0)
    (hs : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x + y = t) (L : LocalData t) :
    letI := reconstructedCategory L
    letI := reconstructedZeros ht L
    ∀ a b : CategoryModel (Objects t),
      reconstructValue ht L (a + b) = reconstructValue ht L a + reconstructValue ht L b := by
  let _ : Category.{u} (Objects t) := reconstructedCategory L
  let _ : HasZeroMorphisms (Objects t) := reconstructedZeros ht L
  intro a b
  by_cases ha : a = 0
  · subst a
    rw [zero_add]
    exact (zero_add _).symm
  by_cases hb : b = 0
  · subst b
    rw [add_zero]
    exact (add_zero _).symm
  have hne (x : CategoryModel (Objects t)) (hx : x ≠ 0) :
      reconstructValue ht L x ≠ 0 :=
    fun h => hx ((reconstruct_bijective ht L).1 (show _ = reconstructValue ht L 0 from h))
  rw [CategoryModel.const_sum ha hb, hs (hne a ha) (hne b hb)]
  rfl

private theorem reconstruct_mul (ht : t ≠ 0) (L : LocalData t) :
    letI := reconstructedCategory L
    letI := reconstructedZeros ht L
    ∀ a b : CategoryModel (Objects t),
      reconstructValue ht L (a * b) = reconstructValue ht L a * reconstructValue ht L b := by
  let _ : Category.{u} (Objects t) := reconstructedCategory L
  let _ : HasZeroMorphisms (Objects t) := reconstructedZeros ht L
  intro a b
  cases a with
  | zero => exact (zero_mul _).symm
  | top =>
    cases b with
    | zero => exact (mul_zero _).symm
    | top => exact (L.top_mul ht).symm
    | arrow _ _ g _ => exact (L.top_mul g.property.1).symm
  | arrow i j f hf =>
    cases b with
    | zero => exact (mul_zero _).symm
    | top => exact (L.mul_top f.property.1).symm
    | arrow k l g hg =>
      rw [← CategoryModel.ofHom_of_ne hf, ← CategoryModel.ofHom_of_ne hg,
        CategoryModel.mul_ofHom, reconstruct_ofHom, reconstruct_ofHom]
      by_cases h : j = k
      · subst k
        rw [dite_eq_left rfl, reconstruct_ofHom]
        rfl
      · rw [dite_eq_right h]
        exact (incompatible L f g h).symm

private noncomputable def reconstruction (ht : t ≠ 0)
    (hs : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x + y = t) (L : LocalData t) :
    letI := reconstructedCategory L
    letI := reconstructedZeros ht L
    CategoryModel (Objects t) ≃+* R := by
  letI := reconstructedCategory L
  letI := reconstructedZeros ht L
  exact { Equiv.ofBijective _ (reconstruct_bijective ht L) with
    map_add' := reconstruct_add ht hs L
    map_mul' := reconstruct_mul ht L }

end Reconstruction

private theorem cyclic_equiv {R S : Type u} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (p : R ≃+* S) (c : R) :
    c ∈ cyclicPreservingMultipliers R ↔ p c ∈ cyclicPreservingMultipliers S := by
  have forward {A B : Type u} [NonUnitalSemiring A] [NonUnitalSemiring B]
      (q : A ≃+* B) {a : A} (ha : a ∈ cyclicPreservingMultipliers A) :
      q a ∈ cyclicPreservingMultipliers B := by
    intro y
    obtain ⟨x, rfl⟩ := q.surjective y
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := ha x
    refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩
    · simpa only [map_nsmul, map_mul] using congrArg q hm
    · simpa only [map_nsmul, map_mul] using congrArg q hn
  exact ⟨forward p, fun h => by simpa only [RingEquiv.symm_apply_apply] using forward p.symm h⟩

private theorem identity_equiv {R S : Type u} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (p : R ≃+* S) :
    (∃ e : R, ∀ x : R, e * x = x ∧ x * e = x) ↔
      (∃ e : S, ∀ x : S, e * x = x ∧ x * e = x) := by
  have forward {A B : Type u} [NonUnitalSemiring A] [NonUnitalSemiring B]
      (q : A ≃+* B) (h : ∃ e : A, ∀ x : A, e * x = x ∧ x * e = x) :
      ∃ e : B, ∀ x : B, e * x = x ∧ x * e = x := by
    obtain ⟨e, he⟩ := h
    refine ⟨q e, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := q.surjective y
    exact ⟨by rw [← map_mul, (he x).1], by rw [← map_mul, (he x).2]⟩
  exact ⟨forward p, forward p.symm⟩

/-- In the constant-nonzero-sum class, the submonoid product has unit E exactly
when the semiring is a category model whose zero, common sum and identity
arrows are the image of E. The semiring has an identity iff the category has at
most one object. -/
theorem product_unit_iff_category {R : Type u} [NonUnitalSemiring R] {t : R}
    (ht : t ≠ 0) (hs : ∀ x y : R, x ≠ 0 → y ≠ 0 → x + y = t) (E : AddSubmonoid R) :
    (∀ M : AddSubmonoid R, E * M = M ∧ M * E = M) ↔
      ∃ (J : Type u) (cat : Category.{u} J),
        letI := cat
        ∃ zeros : HasZeroMorphisms J,
          letI := zeros
          ∃ (p : R ≃+* CategoryModel J) (hid : ∀ j : J, (𝟙 j : j ⟶ j) ≠ 0),
            p t = .top ∧
            (∀ x : R, x ∈ E ↔ p x = 0 ∨ p x = .top ∨
              ∃ j : J, p x = .arrow j j (𝟙 j) (hid j)) ∧
            ((∃ e : R, ∀ x : R, e * x = x ∧ x * e = x) ↔ Subsingleton J) := by
  constructor
  · intro hE
    have L := localData ht (fun {_ _} => hs _ _) hE
    let cat := reconstructedCategory L
    let zeros := reconstructedZeros ht L
    let p := (reconstruction ht (fun {_ _} => hs _ _) L).symm
    have hid := reconstructed_id_nonzero ht L
    have hE' := ((product_unit_iff_eq_cyclicPreservingMultipliers E).1 hE).1
    refine ⟨Objects t, cat, zeros, p, hid, ?_, ?_, ?_⟩
    · exact p.apply_symm_apply .top
    · intro x
      rw [hE', cyclic_equiv p, CategoryModel.cyclic_iff]
      simp only [CategoryModel.ofHom_of_ne (hid _)]
    · exact (identity_equiv p).trans (CategoryModel.model_identity hid)
  · rintro ⟨J, cat, zeros, p, hid, _, hmem, _⟩
    let _ : Category.{u} J := cat
    let _ : HasZeroMorphisms J := zeros
    refine (product_unit_iff_eq_cyclicPreservingMultipliers E).2 ⟨?_, ?_⟩
    · ext x
      rw [hmem, cyclic_equiv p, CategoryModel.cyclic_iff]
      simp only [CategoryModel.ofHom_of_ne (hid _)]
    · intro x
      obtain ⟨⟨l, hl, hlx⟩, ⟨r, hr, hxr⟩⟩ := CategoryModel.model_fixers (p x)
      obtain ⟨l, rfl⟩ := p.surjective l
      obtain ⟨r, rfl⟩ := p.surjective r
      exact ⟨⟨l, (cyclic_equiv p l).2 hl, p.injective (by rw [map_mul, hlx])⟩,
        ⟨r, (cyclic_equiv p r).2 hr, p.injective (by rw [map_mul, hxr])⟩⟩

end D5.S3.Arith.ResidueRings.MesyanConstantSums
