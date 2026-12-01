/- GID: D5/S0/Certificates/Algebra/ReesBrandtInversePresentation
   generality: G
   mirror-B: D5/B/S0/Certificates/Algebra/ReesBrandtInversePresentation
   mirror-E: none(waiver:noncomputational)
   anchors: [D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness]
   utility: none
   digest: Finite equations in the inverse signature and their projection to Brandt labels. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape: content for inn_inverse_fp_iff.
escape_witness: a nonzero equality in the inverse term congruence projects to an equality
in a finitely presented group. The proof uses zero absorption and preservation of zero
under inversion, then lifts group words to one Brandt block.
-/

import D5.S0.Certificates.Algebra.ReesPartialInnerFiniteness

/-! # Inverse presentations of Brandt monoids -/

namespace D5.S0.Certificates.Algebra.ReesPartialInner

open scoped Classical
noncomputable section

/-- The equational laws for an inverse monoid with its specified inverse. -/
class InverseMonoidLaws (M : Type*) [Monoid M] [Inv M] : Prop where
  inv_one : (1 : M)⁻¹ = 1
  involution (x : M) : x⁻¹⁻¹ = x
  reversal (x y : M) : (x * y)⁻¹ = y⁻¹ * x⁻¹
  regular (x : M) : x * x⁻¹ * x = x
  commute (x y : M) : (x * x⁻¹) * (y * y⁻¹) = (y * y⁻¹) * (x * x⁻¹)

private theorem inv_of_idempotent {M : Type*} [Monoid M] [Inv M] [InverseMonoidLaws M]
    {x : M} (hx : x * x = x) : x⁻¹ = x := by
  have hi : x⁻¹ * x⁻¹ = x⁻¹ := by rw [← InverseMonoidLaws.reversal, hx]
  have h := InverseMonoidLaws.commute x x⁻¹
  rw [InverseMonoidLaws.involution] at h
  have left : (x * x⁻¹) * (x⁻¹ * x) = x := calc
    _ = x * (x⁻¹ * x⁻¹) * x := by simp only [mul_assoc]
    _ = x := by rw [hi, InverseMonoidLaws.regular]
  have right : (x⁻¹ * x) * (x * x⁻¹) = x⁻¹ := calc
    _ = x⁻¹ * (x * x) * x⁻¹ := by simp only [mul_assoc]
    _ = x⁻¹ := by rw [hx]; simpa only [InverseMonoidLaws.involution] using
      InverseMonoidLaws.regular x⁻¹
  exact right.symm.trans (h.symm.trans left)

private theorem unique_inverse {M : Type*} [Monoid M] [Inv M] [InverseMonoidLaws M]
    {a b : M} (ha : a * b * a = a) (hb : b * a * b = b) : b = a⁻¹ := by
  let c := a⁻¹
  have hc : a * c * a = a := InverseMonoidLaws.regular a
  have hd : c * a * c = c := by
    simpa only [c, InverseMonoidLaws.involution] using InverseMonoidLaws.regular a⁻¹
  have idem_comm {x y : M} (hx : x * x = x) (hy : y * y = y) : x * y = y * x := by
    simpa only [inv_of_idempotent hx, inv_of_idempotent hy, hx, hy] using
      InverseMonoidLaws.commute x y
  have hl : (b * a) * (c * a) = (c * a) * (b * a) :=
    idem_comm (by rw [← mul_assoc, hb]) (by rw [← mul_assoc, hd])
  have hr : (a * b) * (a * c) = (a * c) * (a * b) :=
    idem_comm (by rw [← mul_assoc, ha]) (by rw [← mul_assoc, hc])
  calc
    b = b * (a * c * a) * b := by rw [hc, hb]
    _ = ((b * a) * (c * a)) * b := by simp only [mul_assoc]
    _ = c * a * b := by rw [hl, mul_assoc (c * a), hb]
    _ = (c * a * c) * a * b := by rw [hd]
    _ = c * ((a * c) * (a * b)) := by simp only [mul_assoc]
    _ = c := by rw [← hr, ← mul_assoc (a * b), ha]; simpa only [mul_assoc] using hd

private theorem hom_inv {M N : Type*} [Monoid M] [Inv M] [InverseMonoidLaws M]
    [Monoid N] [Inv N] [InverseMonoidLaws N] (f : M →* N) (x : M) :
    f x⁻¹ = (f x)⁻¹ := by
  apply unique_inverse
  · simp only [← map_mul, InverseMonoidLaws.regular]
  · simp only [← map_mul]
    simpa only [InverseMonoidLaws.involution] using
      congrArg f (InverseMonoidLaws.regular x⁻¹)

/-- Terms in multiplication, identity and inverse on an alphabet. -/
inductive InverseTerm (A : Type*) where
  | gen (a : A)
  | unit
  | prod (x y : InverseTerm A)
  | reverse (x : InverseTerm A)

namespace InverseTerm

variable {A : Type*}

private inductive Law : InverseTerm A → InverseTerm A → Prop
  | unit_left (x) : Law (.prod .unit x) x
  | unit_right (x) : Law (.prod x .unit) x
  | assoc (x y z) : Law (.prod (.prod x y) z) (.prod x (.prod y z))
  | inv_unit : Law (.reverse .unit) .unit
  | inv_inv (x) : Law (.reverse (.reverse x)) x
  | inv_mul (x y) : Law (.reverse (.prod x y)) (.prod (.reverse y) (.reverse x))
  | regular (x) : Law (.prod (.prod x (.reverse x)) x) x
  | commute (x y) : Law (.prod (.prod x (.reverse x)) (.prod y (.reverse y)))
      (.prod (.prod y (.reverse y)) (.prod x (.reverse x)))

private inductive Rel (R : Set (InverseTerm A × InverseTerm A)) :
    InverseTerm A → InverseTerm A → Prop
  | equation {x y} : (x, y) ∈ R → Rel R x y
  | law {x y} : Law x y → Rel R x y
  | refl (x) : Rel R x x
  | symm {x y} : Rel R x y → Rel R y x
  | trans {x y z} : Rel R x y → Rel R y z → Rel R x z
  | prod {x y z w} : Rel R x y → Rel R z w → Rel R (.prod x z) (.prod y w)
  | reverse {x y} : Rel R x y → Rel R (.reverse x) (.reverse y)

private def eval {M : Type*} [Monoid M] [Inv M] (f : A → M) : InverseTerm A → M
  | .gen a => f a
  | .unit => 1
  | .prod x y => eval f x * eval f y
  | .reverse x => (eval f x)⁻¹

private theorem Law.sound {M : Type*} [Monoid M] [Inv M] [InverseMonoidLaws M]
    (f : A → M) {x y : InverseTerm A} (h : Law x y) : eval f x = eval f y := by
  cases h with
  | unit_left => exact one_mul _
  | unit_right => exact mul_one _
  | assoc => exact mul_assoc _ _ _
  | inv_unit => exact InverseMonoidLaws.inv_one
  | inv_inv => exact InverseMonoidLaws.involution _
  | inv_mul => exact InverseMonoidLaws.reversal _ _
  | regular => exact InverseMonoidLaws.regular _
  | commute => exact InverseMonoidLaws.commute _ _

private theorem Rel.sound {M : Type*} [Monoid M] [Inv M] [InverseMonoidLaws M]
    {R : Set (InverseTerm A × InverseTerm A)} (f : A → M)
    (hf : ∀ ⦃x y⦄, (x, y) ∈ R → eval f x = eval f y)
    {x y : InverseTerm A} (h : Rel R x y) : eval f x = eval f y := by
  induction h with
  | equation h => exact hf h
  | law h => exact h.sound f
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | prod _ _ ih ih' => exact congrArg₂ (· * ·) ih ih'
  | reverse _ ih => exact congrArg Inv.inv ih

private def setoid (R : Set (InverseTerm A × InverseTerm A)) : Setoid (InverseTerm A) :=
  ⟨Rel R, ⟨Rel.refl, Rel.symm, Rel.trans⟩⟩

/-- The inverse monoid presented by the specified term equations. -/
def Presentation (R : Set (InverseTerm A × InverseTerm A)) := Quotient (setoid R)

variable {R : Set (InverseTerm A × InverseTerm A)}

private def mk (x : InverseTerm A) : Presentation R := Quotient.mk _ x

instance : Monoid (Presentation R) where
  one := mk .unit
  mul := Quotient.map₂ (fun x y => .prod x y) (fun _ _ hx _ _ hy => Rel.prod hx hy)
  one_mul x := Quotient.inductionOn x fun t => Quotient.sound (Rel.law (Law.unit_left t))
  mul_one x := Quotient.inductionOn x fun t => Quotient.sound (Rel.law (Law.unit_right t))
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c =>
    Quotient.sound (Rel.law (Law.assoc a b c))

instance : Inv (Presentation R) where
  inv := Quotient.map (fun x => .reverse x) (fun _ _ hx => Rel.reverse hx)

instance : InverseMonoidLaws (Presentation R) where
  inv_one := Quotient.sound (Rel.law Law.inv_unit)
  involution x := Quotient.inductionOn x fun t => Quotient.sound (Rel.law (Law.inv_inv t))
  reversal x y := Quotient.inductionOn₂ x y fun a b => Quotient.sound (Rel.law (Law.inv_mul a b))
  regular x := Quotient.inductionOn x fun t => Quotient.sound (Rel.law (Law.regular t))
  commute x y := Quotient.inductionOn₂ x y fun a b => Quotient.sound (Rel.law (Law.commute a b))

private def lift {M : Type*} [Monoid M] [Inv M] [InverseMonoidLaws M] (f : A → M)
    (hf : ∀ ⦃x y⦄, (x, y) ∈ R → eval f x = eval f y) : Presentation R →* M where
  toFun := Quotient.lift (eval f) fun _ _ h => Rel.sound f hf h
  map_one' := rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun _ _ => rfl

private theorem lift_unique {M : Type*} [Monoid M] [Inv M] [InverseMonoidLaws M]
    (f : A → M) (hf : ∀ ⦃x y⦄, (x, y) ∈ R → eval f x = eval f y)
    (g : Presentation R →* M) (hg : ∀ a, g (mk (.gen a)) = f a) : g = lift f hf := by
  ext q
  obtain ⟨t, rfl⟩ := Quotient.exists_rep q
  change g (mk t) = eval f t
  induction t with
  | gen a => exact hg a
  | unit => exact map_one g
  | prod x y hx hy =>
    change g (mk x * mk y) = eval f x * eval f y
    rw [map_mul, hx, hy]
  | reverse x hx =>
    change g (mk x)⁻¹ = (eval f x)⁻¹
    rw [hom_inv, hx]

private def ofWord : List A → InverseTerm A
  | [] => .unit
  | a :: w => .prod (.gen a) (ofWord w)

private theorem eval_ofWord {M : Type*} [Monoid M] [Inv M] (f : A → M)
    (w : List A) : eval f (ofWord w) = FreeMonoid.lift f (FreeMonoid.ofList w) := by
  induction w with
  | nil => simp [eval, ofWord]
  | cons a w ih => simp [eval, ofWord, FreeMonoid.ofList_cons, ih]

private theorem eval_mk (t : InverseTerm A) : eval (fun a => mk (R := R) (.gen a)) t = mk t := by
  induction t with
  | gen | unit => rfl
  | prod x y hx hy =>
    change eval _ x * eval _ y = _
    rw [hx, hy]
    rfl
  | reverse x hx =>
    change (eval _ x)⁻¹ = _
    rw [hx]
    rfl

private theorem lift_word (w : List A) :
    FreeMonoid.lift (fun a : A => mk (R := R) (.gen a)) (FreeMonoid.ofList w) =
      mk (ofWord w) := (eval_ofWord _ _).symm.trans (eval_mk _)

end InverseTerm

open InverseTerm

/-- A finite inverse presentation is a quotient of inverse terms on finitely many generators
by finitely many equations, in the variety of inverse monoids. Multiplicative isomorphisms
between inverse monoids automatically preserve inverse. -/
def InverseMonoidFinitePresentation (M : Type*) [Monoid M] [Inv M] [InverseMonoidLaws M] :
    Prop :=
  ∃ (A : Type) (_ : Finite A) (R : Set (InverseTerm A × InverseTerm A)),
    R.Finite ∧ Nonempty (Presentation R ≃* M)

private theorem inverse_presentation_of_monoid {M : Type*} [Monoid M] [Inv M]
    [InverseMonoidLaws M] (h : MonoidFinitePresentation M) : InverseMonoidFinitePresentation M := by
  obtain ⟨A, hA, R, hR, ⟨e⟩⟩ := h
  let W (w : FreeMonoid A) := InverseTerm.ofWord (FreeMonoid.toList w)
  let S := (fun ab : FreeMonoid A × FreeMonoid A => (W ab.1, W ab.2)) '' R
  let q := PresentedMonoid.of (fun x y => (x, y) ∈ R)
  let f : A → M := e ∘ q
  have hword : FreeMonoid.lift f =
      e.toMonoidHom.comp (PresentedMonoid.mk (fun x y => (x, y) ∈ R)) :=
    FreeMonoid.hom_eq fun _ => rfl
  have hf {x y} (hxy : (x, y) ∈ S) : eval f x = eval f y := by
    obtain ⟨⟨a, b⟩, hab, heq⟩ := hxy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [W, eval_ofWord, FreeMonoid.ofList_toList, hword, MonoidHom.comp_apply]
    exact congrArg e (PresentedMonoid.mk_eq_mk_of_rel hab)
  let F := lift (R := S) f (fun {_ _} h => hf h)
  let g : PresentedMonoid (fun x y => (x, y) ∈ R) →* Presentation S :=
    PresentedMonoid.lift (fun a => mk (.gen a)) fun a b hab => by
      rw [← FreeMonoid.ofList_toList a, ← FreeMonoid.ofList_toList b, lift_word, lift_word]
      exact Quotient.sound (Rel.equation ⟨(a, b), hab, rfl⟩)
  let G := g.comp e.symm.toMonoidHom
  have hG (a : A) : G (f a) = mk (R := S) (.gen a) := by
    change g (e.symm (e (q a))) = _
    rw [e.symm_apply_apply]
    rfl
  have hS {x y} (h : (x, y) ∈ S) :
      eval (fun a => mk (R := S) (.gen a)) x = eval (fun a => mk (R := S) (.gen a)) y := by
    rw [eval_mk, eval_mk]
    exact Quotient.sound (Rel.equation h)
  have hGF : G.comp F = MonoidHom.id (Presentation S) :=
    (lift_unique _ (fun {_ _} h => hS h) (G.comp F) hG).trans
      (lift_unique _ (fun {_ _} h => hS h) (MonoidHom.id _) fun _ => rfl).symm
  refine ⟨A, hA, S, hR.image _, ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩⟩⟩
  · intro x y hxy
    exact (DFunLike.congr_fun hGF x).symm.trans
      ((congrArg G hxy).trans (DFunLike.congr_fun hGF y))
  · intro m
    obtain ⟨w, hw⟩ := PresentedMonoid.surjective_mk (e.symm m)
    refine ⟨mk (W w), ?_⟩
    change eval f (W w) = m
    rw [eval_ofWord, FreeMonoid.ofList_toList, hword, MonoidHom.comp_apply,
      hw]
    exact e.apply_symm_apply m

private theorem inverse_presentation_isMulFG {M : Type*} [Monoid M] [Inv M]
    [InverseMonoidLaws M] (h : InverseMonoidFinitePresentation M) : IsMulFG M := by
  obtain ⟨A, hA, R, _, ⟨e⟩⟩ := h
  let f (a : A) := e (mk (R := R) (.gen a))
  let B := Set.range f ∪ Set.range (fun a => (f a)⁻¹)
  refine Monoid.isMulFG_iff_finite.mpr ⟨B, (Set.finite_range _).union (Set.finite_range _),
    top_unique fun x _ => ?_⟩
  obtain ⟨t, ht⟩ := Quotient.exists_rep (e.symm x)
  have hw : e (mk t) = x := (congrArg e ht).trans (e.apply_symm_apply x)
  rw [← hw]
  have hmem (t : InverseTerm A) :
      e (mk t) ∈ Submonoid.closure B ∧ (e (mk t))⁻¹ ∈ Submonoid.closure B := by
    induction t with
    | gen a =>
      exact ⟨Submonoid.subset_closure (Or.inl ⟨a, rfl⟩),
        Submonoid.subset_closure (Or.inr ⟨a, rfl⟩)⟩
    | unit =>
      change e 1 ∈ _ ∧ (e 1)⁻¹ ∈ _
      rw [map_one, InverseMonoidLaws.inv_one]
      exact ⟨one_mem _, one_mem _⟩
    | prod u v hu hv =>
      change e (mk u * mk v) ∈ _ ∧ (e (mk u * mk v))⁻¹ ∈ _
      rw [map_mul, InverseMonoidLaws.reversal]
      exact ⟨mul_mem hu.1 hv.1, mul_mem hv.2 hu.2⟩
    | reverse u hu =>
      change e (mk u)⁻¹ ∈ _ ∧ (e (mk u)⁻¹)⁻¹ ∈ _
      rw [show e (mk u)⁻¹ = (e (mk u))⁻¹ from hom_inv e.toMonoidHom _,
        InverseMonoidLaws.involution]
      exact ⟨hu.2, hu.1⟩
  exact (hmem t).1

namespace Brandt

variable {K H : Type*} [Group H] [Nonempty K]

instance brandtInv : Inv (Brandt K H) where
  inv
    | .zero => .zero
    | .global h => .global h
    | .edge i a j => .edge j a⁻¹ i

private theorem product_inv (x y : Brandt K H) :
    (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  change (x.product y)⁻¹ = (y⁻¹).product (x⁻¹)
  cases x <;> cases y <;> try rfl
  case edge.edge i a j k b l =>
    by_cases h : j = k <;> simp [Brandt.product, Inv.inv, h, eq_comm, mul_inv_rev]

instance brandtInverseMonoidLaws : InverseMonoidLaws (Brandt K H) where
  inv_one := by
    change (Brandt.unit : Brandt K H)⁻¹ = Brandt.unit
    unfold Brandt.unit
    split
    · rfl
    · change Brandt.edge _ (1 : H)⁻¹ _ = Brandt.edge _ 1 _
      rw [inv_one]
  involution x := by
    cases x <;> try rfl
    case edge i a j =>
      change Brandt.edge i a⁻¹⁻¹ j = Brandt.edge i a j
      rw [inv_inv]
  reversal := product_inv
  regular x := by
    cases x <;> try rfl
    case edge i a j =>
      change ((Brandt.edge i a j).product (.edge j a⁻¹ i)).product (.edge i a j) = _
      simp [Brandt.product]
  commute x y := by
    have h (z : Brandt K H) : z * z⁻¹ = match z with
        | .edge i _ _ => .edge i 1 i
        | _ => z := by
      cases z with
      | zero | global => rfl
      | edge i a j =>
        change (Brandt.edge i a j).product (.edge j a⁻¹ i) = _
        simp [Brandt.product]
    rw [h x, h y]
    cases x <;> cases y <;> try rfl
    case edge.edge i a j k b l =>
      change (Brandt.edge i (1 : H) i).product (.edge k 1 k) =
        (Brandt.edge k 1 k).product (.edge i 1 i)
      by_cases h : i = k
      · subst k
        rfl
      · simp [Brandt.product, h, Ne.symm h]

private instance groupInverseMonoidLaws : InverseMonoidLaws H where
  inv_one := inv_one
  involution := inv_inv
  reversal := mul_inv_rev
  regular x := by simp
  commute x y := by simp

private theorem inv_ne_zero {x : Brandt K H} : x⁻¹ ≠ 0 ↔ x ≠ 0 := by
  constructor
  · rintro h rfl
    exact h rfl
  · intro h hzero
    apply h
    exact (InverseMonoidLaws.involution x).symm.trans (congrArg Inv.inv hzero)

omit [Nonempty K] in
private theorem value_inv (x : Brandt K H) : value x⁻¹ = (value x)⁻¹ := by
  cases x <;> simp [value]

private theorem group_presentation_of_inverse (h : InverseMonoidFinitePresentation (Brandt K H)) :
    Group.IsFinitelyPresented H := by
  obtain ⟨A, hA, R, hR, ⟨e⟩⟩ := h
  let f (a : A) := e (mk (R := R) (.gen a))
  let E := eval f
  have hE (t : InverseTerm A) : E t = e (mk t) := by
    induction t with
    | gen => rfl
    | unit => exact (map_one e).symm
    | prod x y hx hy =>
      change E x * E y = e (mk x * mk y)
      rw [map_mul, hx, hy]
    | reverse x hx =>
      change (E x)⁻¹ = e (mk x)⁻¹
      rw [hx]
      exact (hom_inv e.toMonoidHom _).symm
  have he (x y : InverseTerm A) : E x = E y ↔ Rel R x y := by
    rw [hE, hE, e.injective.eq_iff]
    exact Quotient.eq
  let v (a : A) := value (f a)
  let F := FreeGroup.lift v
  let L := eval (fun a : A => FreeGroup.of a)
  have hv (x : InverseTerm A) (hn : E x ≠ 0) : F (L x) = value (E x) := by
    induction x with
    | gen a => exact FreeGroup.lift_apply_of
    | unit => exact (map_one F).trans value_one.symm
    | prod x y ih ih' =>
      have hx : E x ≠ 0 := fun h => hn (by change E x * E y = 0; rw [h, zero_mul])
      have hy : E y ≠ 0 := fun h => hn (by change E x * E y = 0; rw [h, mul_zero])
      change F (L x * L y) = value (E x * E y)
      rw [map_mul, ih hx, ih' hy, value_mul hn]
    | reverse x ih =>
      change F (L x)⁻¹ = value (E x)⁻¹
      rw [map_inv, ih (inv_ne_zero.mp hn), value_inv]
  let o := Classical.choice ‹Nonempty K›
  have hsurj (m : Brandt K H) : ∃ t, E t = m := by
    obtain ⟨t, ht⟩ := Quotient.exists_rep (e.symm m)
    exact ⟨t, (hE t).trans ((congrArg e ht).trans (e.apply_symm_apply m))⟩
  let W (g : H) := Classical.choose (hsurj (.edge o g o))
  have hW (g : H) : E (W g) = .edge o g o := Classical.choose_spec (hsurj _)
  have hW' (g : H) : F (L (W g)) = g := by
    rw [hv _ (by rw [hW]; intro h; cases h), hW]
    rfl
  let Rnz := (fun ab : InverseTerm A × InverseTerm A => L ab.1 * (L ab.2)⁻¹) ''
    {ab ∈ R | E ab.1 ≠ 0}
  let Pos := Set.range (fun a => L (W (v a)) * (FreeGroup.of a)⁻¹)
  let S := insert (L (W 1)) (Rnz ∪ Pos)
  have hS : S.Finite := (((hR.subset (fun _ h => h.1)).image _).union
    (Set.finite_range _)).insert _
  have hker : Subgroup.normalClosure S = F.ker := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      rintro r (hr | hr)
      · subst r
        exact MonoidHom.mem_ker.mpr (hW' 1)
      rcases hr with ⟨⟨x, y⟩, ⟨hxy, hx⟩, rfl⟩ | ⟨a, rfl⟩
      · have hxy' := (he x y).mpr (.equation hxy)
        change F (L x * (L y)⁻¹) = 1
        rw [map_mul, map_inv, hv x hx, hv y (hxy' ▸ hx), hxy', mul_inv_cancel]
      · change F (L (W (v a)) * (FreeGroup.of a)⁻¹) = 1
        rw [map_mul, map_inv, hW', FreeGroup.lift_apply_of, mul_inv_cancel]
    · let q := PresentedGroup.mk S
      let Q := eval (fun a : A => q (FreeGroup.of a))
      have hQ (t : InverseTerm A) : Q t = q (L t) := by
        induction t with
        | gen => rfl
        | unit => exact (map_one q).symm
        | prod x y hx hy =>
          change Q x * Q y = q (L x * L y)
          rw [hx, hy, map_mul]
        | reverse x hx =>
          change (Q x)⁻¹ = q (L x)⁻¹
          rw [hx, map_inv]
      have step {x y : InverseTerm A} (hr : Rel R x y) : E x ≠ 0 → Q x = Q y := by
        induction hr with
        | @equation a b h =>
          intro hn
          rw [hQ, hQ]
          exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr (Or.inl
            ⟨(a, b), ⟨h, hn⟩, rfl⟩))
        | law h => exact fun _ => h.sound _
        | refl _ => exact fun _ => rfl
        | @symm x y hr ih =>
          have eqv : E x = E y := (he x y).mpr hr
          exact fun hn => (ih (eqv.symm ▸ hn)).symm
        | @trans x y _ hr _ ih ih' =>
          have eqv : E x = E y := (he x y).mpr hr
          exact fun hn => (ih hn).trans (ih' (eqv ▸ hn))
        | @prod a b c d _ _ ih ih' =>
          intro hn
          have ha : E a ≠ 0 := fun z => hn (by change E a * E c = 0; rw [z, zero_mul])
          have hc : E c ≠ 0 := fun z => hn (by change E a * E c = 0; rw [z, mul_zero])
          exact congrArg₂ (· * ·) (ih ha) (ih' hc)
        | reverse _ ih => exact fun hn => congrArg Inv.inv (ih (inv_ne_zero.mp hn))
      have lift_word (g : FreeGroup A) :
          ∃ w : InverseTerm A, E w = .edge o (F g) o ∧ Q w = q g := by
        have gens (a : A) : Q (W (v a)) = q (FreeGroup.of a) := by
          rw [hQ]
          exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr (Or.inr ⟨a, rfl⟩))
        induction g using FreeGroup.induction_on with
        | one =>
          refine ⟨W 1, by rw [map_one, hW], ?_⟩
          rw [map_one q, hQ]
          exact PresentedGroup.one_of_mem (Or.inl rfl)
        | of a => exact ⟨W (v a), by simp [F, hW], gens a⟩
        | inv_of a _ =>
          refine ⟨.reverse (W (v a)), ?_, ?_⟩
          · change (E (W (v a)))⁻¹ = _
            rw [hW, map_inv, FreeGroup.lift_apply_of]
            rfl
          · change (Q (W (v a)))⁻¹ = _
            rw [gens, map_inv]
        | mul a b ha hb =>
          obtain ⟨x, hx, hx'⟩ := ha
          obtain ⟨y, hy, hy'⟩ := hb
          refine ⟨.prod x y, ?_, ?_⟩
          · change E x * E y = _
            rw [hx, hy, edge_mul_edge, map_mul]
          · change Q x * Q y = _
            rw [hx', hy', map_mul]
      intro g hg
      obtain ⟨w, hw, hw'⟩ := lift_word g
      have hg' : F g = 1 := hg
      rw [hg'] at hw
      apply PresentedGroup.mk_eq_one_iff.mp
      rw [← hw', step ((he w (W 1)).mp (hw.trans (hW 1).symm))
        (by rw [hw]; intro h; cases h), hQ]
      exact PresentedGroup.one_of_mem (Or.inl rfl)
  have hFP : Group.IsFinitelyPresented (PresentedGroup S) := by
    let : Finite S := hS
    infer_instance
  exact hFP.equiv ((QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective F fun g => ⟨L (W g), hW' g⟩))

end Brandt

variable {I Λ G : Type*} [Group G] [Nonempty I] [Nonempty Λ]

instance innInverseMonoidLaws (P : Λ → I → G) : InverseMonoidLaws (Inn P) where
  inv_one := rfl
  involution := inv_inv
  reversal _ _ := rfl
  regular f := by
    apply Subtype.ext
    apply congrArg PartialMaps.mk
    change (f.val.map.trans f.val.map.symm).trans f.val.map = f.val.map
    rw [PEquiv.self_trans_symm]
    apply PEquiv.ext
    intro x
    change (if (f.val.map x).isSome then some x else none).bind f.val.map = _
    cases h : f.val.map x <;> simp [h]
  commute f g := by
    apply Subtype.ext
    apply congrArg PartialMaps.mk
    change (f.val.map.trans f.val.map.symm).trans (g.val.map.trans g.val.map.symm) =
      (g.val.map.trans g.val.map.symm).trans (f.val.map.trans f.val.map.symm)
    rw [PEquiv.self_trans_symm, PEquiv.self_trans_symm]
    apply PEquiv.ext
    intro x
    change (if (f.val.map x).isSome then some x else none).bind
        (fun y => if (g.val.map y).isSome then some y else none) =
      (if (g.val.map x).isSome then some x else none).bind
        (fun y => if (f.val.map y).isSome then some y else none)
    split <;> split <;> simp_all

/-- The literal partial inner monoid has a finite presentation in the inverse-monoid
signature exactly when both index types are finite and the central quotient is a
finitely presented group. -/
theorem inn_inverse_fp_iff (P : Λ → I → G) :
    InverseMonoidFinitePresentation (Inn P) ↔
      Finite I ∧ Finite Λ ∧ Group.IsFinitelyPresented (CentralQuotient G) := by
  refine ⟨fun h => ?_, fun h => inverse_presentation_of_monoid ((inn_fp_iff P).mpr h)⟩
  rcases subsingleton_or_nontrivial (Rees P) with hs | hn
  · let : Subsingleton (Inn P) := inn_subsingleton
    exact (inn_fp_iff P).mp (MonoidFinitePresentation.of_subsingleton _)
  · obtain ⟨hi, hj, _⟩ := (inn_fg_iff P).mp (inverse_presentation_isMulFG h)
    obtain ⟨A, hA, R, hR, ⟨e⟩⟩ := h
    exact ⟨hi, hj, Brandt.group_presentation_of_inverse
      ⟨A, hA, R, hR, ⟨e.trans (brandtEquiv (P := P)).symm⟩⟩⟩

end

end D5.S0.Certificates.Algebra.ReesPartialInner
