/- GID: D5/S0/Certificates/Algebra/ReesBrandtPresentation
   generality: G
   mirror-B: D5/B/S0/Certificates/Algebra/ReesBrandtPresentation
   mirror-E: none(waiver:noncomputational)
   anchors: [D5/S0/Certificates/Algebra/ReesPartialInner, mathlib/module/Mathlib.Algebra.PresentedMonoid.Basic, mathlib/module/Mathlib.GroupTheory.FinitelyPresentedGroup]
   utility: none
   digest: Finite Brandt presentations give and use finite presentations of the label group. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape: bind-only for congr, isMulFG and of_subsingleton.
proof_shape: content for presentation_iff.
escape_witness and consumers:
Brandt.presentation_iff uses the local units and nonzero congruence proof.
The label laws value_one and edge_mul_edge are bind-only normalizations.
The nonzero label law value_mul uses the Brandt zero and endpoint cases.
All three are consumed in the ordinary and inverse proofs of finite presentation.
MonoidFinitePresentation.congr transports a witness and is used by inn_fp_iff.
MonoidFinitePresentation.isMulFG reads the finite alphabet and is used by inn_fp_iff.
MonoidFinitePresentation.of_subsingleton uses the empty-word evaluation and is used by inn_fp_iff.
-/

import D5.S0.Certificates.Algebra.ReesPartialInner
import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-! # Ordinary finite presentations of Brandt monoids

This is the Brandt case of the finiteness theory of Rees matrix semigroups with zero
of Ayık and Ruškuc, with the identity convention for nonempty block types.
-/

namespace D5.S0.Certificates.Algebra.ReesPartialInner

open scoped Classical
noncomputable section

/-- Ordinary monoid presentations use a finite alphabet and finitely many equations of words.
The empty word denotes the monoid identity. -/
def MonoidFinitePresentation (M : Type*) [Monoid M] : Prop :=
  ∃ (A : Type) (_ : Finite A) (R : Set (FreeMonoid A × FreeMonoid A)),
    R.Finite ∧ Nonempty (PresentedMonoid (fun a b => (a, b) ∈ R) ≃* M)

private theorem presentation_of_evaluation {M A : Type*} [Monoid M] [Finite A]
    (R : Set (FreeMonoid A × FreeMonoid A)) (hR : R.Finite) (E : FreeMonoid A →* M)
    (hs : Function.Surjective E)
    (he : ∀ x y, E x = E y ↔ conGen (fun a b => (a, b) ∈ R) x y) :
    MonoidFinitePresentation M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  let words := FreeMonoid.freeMonoidCongr e
  let f := words.toMonoidHom
  let g := words.symm.toMonoidHom
  have hgf (x : FreeMonoid A) : g (f x) = x := words.symm_apply_apply x
  have hfg (x : FreeMonoid (Fin n)) : f (g x) = x := words.apply_symm_apply x
  let R' := (fun ab : FreeMonoid A × FreeMonoid A => (f ab.1, f ab.2)) '' R
  let E' := E.comp g
  have hv (x y : FreeMonoid (Fin n)) (h : (x, y) ∈ R') : E' x = E' y := by
    obtain ⟨⟨a, b⟩, hab, heq⟩ := h
    change (f a, f b) = (x, y) at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simpa [E', hgf] using (he a b).mpr (.of a b hab)
  have hL : FreeMonoid.lift (E' ∘ FreeMonoid.of) = E' :=
    FreeMonoid.hom_eq fun _ => rfl
  let F := PresentedMonoid.lift (rels := fun a b => (a, b) ∈ R') (E' ∘ FreeMonoid.of)
    (fun x y h => by simpa only [hL] using hv x y h)
  have hF (x : FreeMonoid (Fin n)) :
      F (PresentedMonoid.mk (fun a b => (a, b) ∈ R') x) = E' x := by
    change FreeMonoid.lift (E' ∘ FreeMonoid.of) x = _
    rw [hL]
  have hmove (x y : FreeMonoid A) (h : conGen (fun a b => (a, b) ∈ R) x y) :
      conGen (fun a b => (a, b) ∈ R') (f x) (f y) := by
    change ConGen.Rel _ x y at h
    induction h with
    | of a b h => exact .of _ _ ⟨(a, b), h, rfl⟩
    | refl a => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
    | @mul a b c d _ _ ih ih' =>
      change ConGen.Rel _ (f (a * c)) (f (b * d))
      rw [map_mul f, map_mul f]
      exact ConGen.Rel.mul ih ih'
  refine ⟨Fin n, inferInstance, R', hR.image _, ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩⟩⟩
  · intro x y h
    obtain ⟨a, rfl⟩ := PresentedMonoid.surjective_mk x
    obtain ⟨b, rfl⟩ := PresentedMonoid.surjective_mk y
    rw [hF, hF] at h
    apply PresentedMonoid.mk_eq_mk_iff.mpr
    simpa only [hfg] using hmove (g a) (g b) ((he _ _).mp h)
  · intro m
    obtain ⟨a, rfl⟩ := hs m
    exact ⟨PresentedMonoid.mk _ (f a), by rw [hF]; exact congrArg E (hgf a)⟩

theorem MonoidFinitePresentation.congr {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) : MonoidFinitePresentation M ↔ MonoidFinitePresentation N := by
  constructor
  · rintro ⟨A, hf, R, hr, ⟨f⟩⟩
    exact ⟨A, hf, R, hr, ⟨f.trans e⟩⟩
  · rintro ⟨A, hf, R, hr, ⟨f⟩⟩
    exact ⟨A, hf, R, hr, ⟨f.trans e.symm⟩⟩

theorem MonoidFinitePresentation.isMulFG {M : Type*} [Monoid M]
    (h : MonoidFinitePresentation M) : IsMulFG M := by
  obtain ⟨A, _, R, _, ⟨f⟩⟩ := h
  apply (isMulFG_congr f).mp
  exact Monoid.isMulFG_iff_finite.mpr ⟨_, Set.finite_range _, PresentedMonoid.closure_range_of _⟩

theorem MonoidFinitePresentation.of_subsingleton (M : Type*) [Monoid M] [Subsingleton M] :
    MonoidFinitePresentation M := by
  let R : Set (FreeMonoid Empty × FreeMonoid Empty) := ∅
  let E : FreeMonoid Empty →* M := FreeMonoid.lift Empty.elim
  have hone (x : FreeMonoid Empty) : x = 1 := by
    induction x with
    | one => rfl
    | of a => exact a.elim
    | mul x y hx hy => simp [hx, hy]
  exact presentation_of_evaluation R Set.finite_empty E (fun x => ⟨1, Subsingleton.elim _ _⟩)
    (fun x y => ⟨fun _ => by rw [hone x, hone y]; exact ConGen.Rel.refl _,
      fun _ => Subsingleton.elim _ _⟩)

namespace Brandt

variable {K H : Type*} [Group H] [Nonempty K]

/-- The group label of an edge, extended by the group unit at zero and the global unit. -/
def value : Brandt K H → H
  | .edge _ a _ => a
  | _ => 1

theorem value_one : value (1 : Brandt K H) = 1 := by
  change value (Brandt.unit : Brandt K H) = _
  unfold Brandt.unit
  split <;> rfl

theorem value_mul {x y : Brandt K H} (h : x * y ≠ 0) :
    value (x * y) = value x * value y := by
  change value (x.product y) = _
  cases x <;> cases y <;> simp [Brandt.product, value]
  case zero.edge => exact (h (zero_mul _)).elim
  case edge.zero => exact (h (mul_zero _)).elim
  case edge.edge i a j k b l =>
    change (if j = k then Brandt.edge i (a * b) l else Brandt.zero) ≠ .zero at h
    by_cases he : j = k
    · simp [he]
    · exact (h (ite_eq_right he)).elim

theorem edge_mul_edge (i j k : K) (a b : H) :
    (Brandt.edge i a j : Brandt K H) * .edge j b k = .edge i (a * b) k := by
  change (Brandt.edge i a j).product (Brandt.edge j b k) = _
  simp [Brandt.product]

/-- A word equality at a nonzero value only uses defining relations with nonzero value.
A second evaluation respecting those defining relations therefore respects the equality. -/
private theorem nonzero_congruence {A M L : Type*} [MonoidWithZero M] [Monoid L]
    {r : FreeMonoid A → FreeMonoid A → Prop} (E : FreeMonoid A →* M)
    (p : FreeMonoid A →* L) (he : ∀ x y, r x y → E x = E y)
    (hp : ∀ x y, r x y → E x ≠ 0 → p x = p y) {x y : FreeMonoid A}
    (h : ConGen.Rel r x y) : E x = E y ∧ (E x ≠ 0 → p x = p y) := by
  induction h with
  | of x y hr => exact ⟨he x y hr, hp x y hr⟩
  | refl _ => exact ⟨rfl, fun _ => rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, fun hn => (ih.2 (ih.1.symm ▸ hn)).symm⟩
  | trans _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hn => (ih.2 hn).trans (ih'.2 (ih.1 ▸ hn))⟩
  | @mul a b c d _ _ ih ih' =>
    refine ⟨by simp only [map_mul, ih.1, ih'.1], fun hn => ?_⟩
    have ha : E a ≠ 0 := fun h => hn (by rw [map_mul, h, zero_mul])
    have hc : E c ≠ 0 := fun h => hn (by rw [map_mul, h, mul_zero])
    simp only [map_mul, ih.2 ha, ih'.2 hc]

private theorem group_presentation_of_brandt (h : MonoidFinitePresentation (Brandt K H)) :
    Group.IsFinitelyPresented H := by
  obtain ⟨A, hA, R, hR, ⟨e⟩⟩ := h
  let E := e.toMonoidHom.comp (PresentedMonoid.mk (fun a b => (a, b) ∈ R))
  have hE : Function.Surjective E := e.surjective.comp PresentedMonoid.surjective_mk
  have he (x y : FreeMonoid A) :
      E x = E y ↔ conGen (fun a b => (a, b) ∈ R) x y :=
    e.injective.eq_iff.trans PresentedMonoid.mk_eq_mk_iff
  let v : A → H := fun a => value (E (FreeMonoid.of a))
  let F := FreeGroup.lift v
  let L : FreeMonoid A →* FreeGroup A := FreeMonoid.lift FreeGroup.of
  have hv (x : FreeMonoid A) (hn : E x ≠ 0) : F (L x) = value (E x) := by
    induction x with
    | one => simp [F, L, value_one]
    | of a => simp [F, L, v]
    | mul x y ih ih' =>
      have hx : E x ≠ 0 := fun h => hn (by rw [map_mul, h, zero_mul])
      have hy : E y ≠ 0 := fun h => hn (by rw [map_mul, h, mul_zero])
      rw [map_mul L, map_mul F, ih hx, ih' hy, map_mul E, value_mul (by rwa [← map_mul])]
  let o := Classical.choice ‹Nonempty K›
  let W (g : H) : FreeMonoid A := Classical.choose (hE (.edge o g o))
  have hW (g : H) : E (W g) = .edge o g o := Classical.choose_spec (hE _)
  have hW' (g : H) : F (L (W g)) = g := by rw [hv _ (by rw [hW]; intro h; cases h), hW]; rfl
  have hF : Function.Surjective F := fun g => ⟨L (W g), hW' g⟩
  let Rnz := (fun ab : FreeMonoid A × FreeMonoid A => L ab.1 * (L ab.2)⁻¹) ''
    {ab ∈ R | E ab.1 ≠ 0}
  let Pos := Set.range (fun a => L (W (v a)) * (FreeGroup.of a)⁻¹)
  let Neg := Set.range (fun a => L (W ((v a)⁻¹)) * FreeGroup.of a)
  let Rel := insert (L (W 1)) (Rnz ∪ Pos ∪ Neg)
  have hRel : Rel.Finite := (((hR.subset (fun _ h => h.1)).image _).union
    (Set.finite_range _)).union (Set.finite_range _) |>.insert _
  have hker : Subgroup.normalClosure Rel = F.ker := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      rintro r (hr | hr)
      · subst r
        exact MonoidHom.mem_ker.mpr (hW' 1)
      rcases hr with (⟨⟨x, y⟩, ⟨hxy, hx⟩, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
      · have hxy' := (he x y).mpr (.of _ _ hxy)
        change F (L x * (L y)⁻¹) = 1
        rw [map_mul, map_inv, hv x hx, hv y (hxy' ▸ hx), hxy', mul_inv_cancel]
      · change F (L (W (v a)) * (FreeGroup.of a)⁻¹) = 1
        simp [F, show FreeGroup.lift v (L (W (v a))) = v a from hW' _]
      · change F (L (W ((v a)⁻¹)) * FreeGroup.of a) = 1
        simp [F, show FreeGroup.lift v (L (W ((v a)⁻¹))) = (v a)⁻¹ from hW' _]
    · let q := PresentedGroup.mk Rel
      have step (x y : FreeMonoid A) (hxy : E x = E y) (hx : E x ≠ 0) :
          q (L x) = q (L y) := by
        apply (nonzero_congruence E (q.comp L) (fun a b hr => (he a b).mpr (.of a b hr))
          ?_ ((he x y).mp hxy)).2 hx
        intro a b hr hn
        exact PresentedGroup.mk_eq_mk_of_mul_inv_mem
          (Or.inr (Or.inl (Or.inl ⟨(a, b), ⟨hr, hn⟩, rfl⟩)))
      have lift_word (g : FreeGroup A) :
          ∃ w : FreeMonoid A, E w = .edge o (F g) o ∧ q (L w) = q g := by
        induction g using FreeGroup.induction_on with
        | one =>
          refine ⟨W 1, by rw [map_one, hW], ?_⟩
          rw [map_one q]
          exact PresentedGroup.one_of_mem (Or.inl rfl)
        | of a =>
          refine ⟨W (v a), by simp [F, hW], ?_⟩
          exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr (Or.inl (Or.inr ⟨a, rfl⟩)))
        | inv_of a _ =>
          refine ⟨W ((v a)⁻¹), by simp [F, hW], ?_⟩
          apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
          rw [inv_inv]
          exact Or.inr (Or.inr ⟨a, rfl⟩)
        | mul a b ha hb =>
          obtain ⟨x, hx, hx'⟩ := ha
          obtain ⟨y, hy, hy'⟩ := hb
          exact ⟨x * y, by rw [map_mul, hx, hy, edge_mul_edge, map_mul],
            by rw [map_mul L, map_mul q, hx', hy', map_mul]⟩
      intro g hg
      obtain ⟨w, hw, hw'⟩ := lift_word g
      have hg' : F g = 1 := hg
      rw [hg'] at hw
      apply PresentedGroup.mk_eq_one_iff.mp
      rw [← hw', step w (W 1) (hw.trans (hW 1).symm) (by rw [hw]; intro h; cases h)]
      exact PresentedGroup.one_of_mem (Or.inl rfl)
  have hFP : Group.IsFinitelyPresented (PresentedGroup Rel) := by
    let : Finite Rel := hRel
    infer_instance
  exact hFP.equiv ((QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective F hF))

/-- The corner at an idempotent has that idempotent as its own identity. -/
private abbrev Corner {M : Type*} [Monoid M] (e : M) :=
  {x : M // e * x = x ∧ x * e = x}

@[instance_reducible] private def cornerMonoid {M : Type*} [Monoid M] {e : M} (he : e * e = e) :
    Monoid (Corner e) where
  one := ⟨e, he, he⟩
  mul x y := ⟨x.val * y.val,
    by rw [← mul_assoc, x.property.1],
    by rw [mul_assoc, y.property.2]⟩
  one_mul x := Subtype.ext x.property.1
  mul_one x := Subtype.ext x.property.2
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)

private inductive Letter (K A : Type*) where
  | zero
  | fromBlock (i : K)
  | toBlock (j : K)
  | signed (a : A) (positive : Bool)


private instance {K A : Type*} [Finite K] [Finite A] : Finite (Letter K A) :=
  Finite.of_surjective
    (fun x : Unit ⊕ K ⊕ K ⊕ (A × Bool) => match x with
      | .inl _ => .zero
      | .inr (.inl i) => .fromBlock i
      | .inr (.inr (.inl j)) => .toBlock j
      | .inr (.inr (.inr (a, b))) => .signed a b)
    (fun x => match x with
      | .zero => ⟨.inl (), rfl⟩
      | .fromBlock i => ⟨.inr (.inl i), rfl⟩
      | .toBlock j => ⟨.inr (.inr (.inl j)), rfl⟩
      | .signed a b => ⟨.inr (.inr (.inr (a, b))), rfl⟩)

section
variable {A : Type*}

private def fromWord (i : K) : FreeMonoid (Letter K A) := .of (.fromBlock i)
private def toWord (i : K) : FreeMonoid (Letter K A) := .of (.toBlock i)
private def zeroWord : FreeMonoid (Letter K A) := .of .zero
private def signedWord (a : A) (b : Bool) : FreeMonoid (Letter K A) := .of (.signed a b)

private def evaluation (o : K) (f : FreeGroup A →* H) :
    FreeMonoid (Letter K A) →* Brandt K H :=
  FreeMonoid.lift fun
    | .zero => 0
    | .fromBlock i => .edge i 1 o
    | .toBlock j => .edge o 1 j
    | .signed a b => .edge o (if b then f (FreeGroup.of a) else (f (FreeGroup.of a))⁻¹) o

private def groupWord (o : K) (xs : List (A × Bool)) : FreeMonoid (Letter K A) :=
  FreeMonoid.ofList (xs.map fun x => .signed x.1 x.2) * fromWord o

private theorem eval_groupWord (o : K) (f : FreeGroup A →* H) (xs : List (A × Bool)) :
    evaluation o f (groupWord o xs) = .edge o (f (FreeGroup.mk xs)) o := by
  induction xs with
  | nil =>
    change .edge o 1 o = Brandt.edge o (f 1) o
    rw [map_one]
  | cons x xs ih =>
    have hw : groupWord o (x :: xs) = signedWord x.1 x.2 * groupWord o xs := by rfl
    rw [hw, map_mul, ih]
    change Brandt.edge o (if x.2 then f (FreeGroup.of x.1) else (f (FreeGroup.of x.1))⁻¹) o *
      Brandt.edge o (f (FreeGroup.mk xs)) o = _
    rw [edge_mul_edge]
    change Brandt.edge o (_ * f (FreeGroup.mk xs)) o =
      Brandt.edge o (f (FreeGroup.mk ([x] ++ xs))) o
    rw [← FreeGroup.mul_mk, map_mul]
    congr 2
    obtain ⟨a, b⟩ := x
    cases b
    · change (f (FreeGroup.of a))⁻¹ = f ((FreeGroup.of a)⁻¹)
      exact (map_inv f _).symm
    · rfl

private def representative (g : FreeGroup A) : List (A × Bool) :=
  Classical.choose (Quot.exists_rep g)

private theorem representative_spec (g : FreeGroup A) :
    FreeGroup.mk (representative g) = g := Classical.choose_spec (Quot.exists_rep g)

/-- The finite families of word relations for the zero, connectors, and local group. -/
private def equations (o : K) (R : Set (FreeGroup A)) :
    Set (FreeMonoid (Letter K A) × FreeMonoid (Letter K A)) :=
  let e := fromWord o
  ({(e * e, e), (toWord o, e)} ∪
    (if Nontrivial K then ∅ else {(1, e)})) ∪
  (Set.range (fun i : K => (fromWord i * e, fromWord i)) ∪
    Set.range (fun i : K => (e * toWord i, toWord i))) ∪
  Set.range (fun ij : K × K =>
    (toWord ij.1 * fromWord ij.2, if ij.1 = ij.2 then e else zeroWord)) ∪
  (Set.range (fun a : Letter K A => (FreeMonoid.of a * zeroWord, zeroWord)) ∪
    Set.range (fun a : Letter K A => (zeroWord * FreeMonoid.of a, zeroWord))) ∪
  (Set.range (fun x : A × Bool => (e * signedWord x.1 x.2, signedWord x.1 x.2)) ∪
    Set.range (fun x : A × Bool => (signedWord x.1 x.2 * e, signedWord x.1 x.2))) ∪
  Set.range (fun x : A × Bool => (signedWord x.1 x.2 * signedWord x.1 (!x.2), e)) ∪
  ((fun g => (groupWord o (representative g), e)) '' R)

omit [Nonempty K] in
private theorem equations_finite [Finite K] [Finite A] (o : K) {R : Set (FreeGroup A)}
    (hR : R.Finite) : (equations o R).Finite := by
  have he : (if Nontrivial K then ∅ else
    ({(1, fromWord o)} : Set (FreeMonoid (Letter K A) × FreeMonoid (Letter K A)))).Finite := by
    split <;> simp
  unfold equations
  apply Set.Finite.union _ (hR.image _)
  repeat' first | apply Set.Finite.union | exact Set.finite_range _ | exact he |
    exact Set.finite_singleton _

private theorem eval_equations (o : K) (f : FreeGroup A →* H) (R : Set (FreeGroup A))
    (hf : Subgroup.normalClosure R = f.ker) {a b : FreeMonoid (Letter K A)}
    (h : (a, b) ∈ equations o R) : evaluation o f a = evaluation o f b := by
  unfold equations at h
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
    Set.mem_image] at h
  rcases h with (((((((h | h) | (⟨i, h⟩ | ⟨i, h⟩)) | ⟨⟨i, j⟩, h⟩) |
    (⟨l, h⟩ | ⟨l, h⟩)) | (⟨⟨x, s⟩, h⟩ | ⟨⟨x, s⟩, h⟩)) | ⟨⟨x, s⟩, h⟩) |
    ⟨g, hg, h⟩)
  · rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [evaluation, fromWord, edge_mul_edge]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
  · split at h
    · exact h.elim
    next hn =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [map_one]
      let : Subsingleton K := not_nontrivial_iff_subsingleton.mp hn
      change (Brandt.unit : Brandt K H) = .edge o 1 o
      simp [Brandt.unit, hn, Subsingleton.elim (Classical.choice ‹Nonempty K›) o]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [evaluation, fromWord, edge_mul_edge]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [evaluation, fromWord, toWord, edge_mul_edge]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [map_mul]
    change (Brandt.edge o (1 : H) i).product (.edge j 1 o) = _
    by_cases h : i = j
    · simp [Brandt.product, h, fromWord, evaluation]
    · simp [Brandt.product, h, zeroWord, evaluation]
      rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [map_mul]
    exact mul_zero _
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [map_mul]
    exact zero_mul _
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [evaluation, fromWord, signedWord, edge_mul_edge]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [evaluation, fromWord, signedWord, edge_mul_edge]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    cases s <;> simp [evaluation, fromWord, signedWord, edge_mul_edge]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [eval_groupWord, representative_spec]
    have hg' : f g = 1 := MonoidHom.mem_ker.mp (hf ▸ Subgroup.subset_normalClosure hg)
    rw [hg']
    rfl

private theorem brandt_presentation_of_group [Finite K] (h : Group.IsFinitelyPresented H) :
    MonoidFinitePresentation (Brandt K H) := by
  obtain ⟨n, f, hs, R, hR, hf⟩ := h.out
  let o := Classical.choice ‹Nonempty K›
  let S := equations o R
  let r := fun a b => (a, b) ∈ S
  let Q := PresentedMonoid r
  let E := evaluation o f
  let q := PresentedMonoid.mk r
  have eval_rel (a b : FreeMonoid (Letter K (Fin n))) (hab : r a b) : E a = E b :=
    eval_equations o f R hf hab
  have eval_lift : FreeMonoid.lift (E ∘ FreeMonoid.of) = E :=
    FreeMonoid.hom_eq fun _ => rfl
  let ev : Q →* Brandt K H := PresentedMonoid.lift (E ∘ FreeMonoid.of)
    (fun a b hab => by simpa only [eval_lift] using eval_rel a b hab)
  have ev_q (a : FreeMonoid (Letter K (Fin n))) : ev (q a) = E a := by
    change FreeMonoid.lift (E ∘ FreeMonoid.of) a = _
    rw [eval_lift]
  have rel {a b : FreeMonoid (Letter K (Fin n))} (hab : (a, b) ∈ S) : q a = q b :=
    PresentedMonoid.mk_eq_mk_of_rel hab
  let e : Q := q (fromWord o)
  let z : Q := q zeroWord
  let p (i : K) : Q := q (fromWord i)
  let t (j : K) : Q := q (toWord j)
  let s (a : Fin n) (b : Bool) : Q := q (signedWord a b)
  have he : e * e = e := by
    rw [← map_mul q]
    exact rel (by simp [S, equations])
  have ht : t o = e := rel (by simp [S, equations])
  have hunit (h : ¬ Nontrivial K) : (1 : Q) = e := by
    rw [← map_one q]
    exact rel (by simp [S, equations, h])
  have hpe (i : K) : p i * e = p i := by
    rw [← map_mul q]
    exact rel (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨i, rfl⟩)))))))
  have het (i : K) : e * t i = t i := by
    rw [← map_mul q]
    exact rel (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨i, rfl⟩)))))))
  have htp (i j : K) : t i * p j = if i = j then e else z := by
    rw [← map_mul q]
    change q (toWord i * fromWord j) = _
    have hrel : q (toWord i * fromWord j) =
        q (if i = j then fromWord o else zeroWord) :=
      rel (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)))))
    rw [hrel]
    split <;> rfl
  have hzs (l : Letter K (Fin n)) : z * q (FreeMonoid.of l) = z := by
    rw [← map_mul q]
    exact rel (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨l, rfl⟩)))))
  have hsz (l : Letter K (Fin n)) : q (FreeMonoid.of l) * z = z := by
    rw [← map_mul q]
    exact rel (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨l, rfl⟩)))))
  have hzright (x : Q) : z * x = z := by
    obtain ⟨u, rfl⟩ := PresentedMonoid.surjective_mk x
    induction u with
    | one => simp
    | of l => exact hzs l
    | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, hb]
  have hzleft (x : Q) : x * z = z := by
    obtain ⟨u, rfl⟩ := PresentedMonoid.surjective_mk x
    induction u with
    | one => simp
    | of l => exact hsz l
    | mul a b ha hb => rw [map_mul, mul_assoc, hb, ha]
  have hes (a : Fin n) (b : Bool) : e * s a b = s a b := by
    rw [← map_mul q]
    exact rel (Or.inl (Or.inl (Or.inr (Or.inl ⟨(a, b), rfl⟩))))
  have hse (a : Fin n) (b : Bool) : s a b * e = s a b := by
    rw [← map_mul q]
    exact rel (Or.inl (Or.inl (Or.inr (Or.inr ⟨(a, b), rfl⟩))))
  have hss (a : Fin n) (b : Bool) : s a b * s a (!b) = e := by
    rw [← map_mul q]
    exact rel (Or.inl (Or.inr ⟨(a, b), rfl⟩))
  let : Monoid (Corner e) := cornerMonoid he
  let signed (a : Fin n) (b : Bool) : Corner e := ⟨s a b, hes a b, hse a b⟩
  let unit (a : Fin n) : (Corner e)ˣ :=
    ⟨signed a true, signed a false, Subtype.ext (hss a true), Subtype.ext (hss a false)⟩
  let L := (Units.coeHom (Corner e)).comp (FreeGroup.lift unit)
  have loop_one : (L 1).val = e := by rw [map_one]; rfl
  have loop_mul (a b : FreeGroup (Fin n)) : (L (a * b)).val = (L a).val * (L b).val := by
    rw [map_mul]; rfl
  have loop_signed (a : Fin n) (b : Bool) :
      (L (FreeGroup.mk [(a, b)])).val = s a b := by
    cases b
    · change ((FreeGroup.lift unit ((FreeGroup.of a)⁻¹)).val : Corner e).val = _
      rw [map_inv, FreeGroup.lift_apply_of]
      rfl
    · change ((FreeGroup.lift unit (FreeGroup.of a)).val : Corner e).val = _
      rw [FreeGroup.lift_apply_of]
  have loop_word (xs : List (Fin n × Bool)) :
      (L (FreeGroup.mk xs)).val = q (groupWord o xs) := by
    induction xs with
    | nil => exact loop_one
    | cons x xs ih =>
      change (L (FreeGroup.mk ([x] ++ xs))).val =
        q (signedWord x.1 x.2 * groupWord o xs)
      rw [← FreeGroup.mul_mk, loop_mul, loop_signed, ih, map_mul]
  have kills : Subgroup.normalClosure R ≤ L.ker := by
    apply Subgroup.normalClosure_le_normal
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    rw [← representative_spec g, loop_word]
    exact rel (Or.inr ⟨g, hg, rfl⟩)
  let corner : H →* Corner e :=
    (QuotientGroup.lift (Subgroup.normalClosure R) L kills).comp
      (((QuotientGroup.quotientMulEquivOfEq hf).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hs)).symm.toMonoidHom)
  have corner_lift (g : FreeGroup (Fin n)) : corner (f g) = L g := by
    change (QuotientGroup.lift _ L kills)
      (((QuotientGroup.quotientMulEquivOfEq hf).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hs)).symm (f g)) = _
    have hq : ((QuotientGroup.quotientMulEquivOfEq hf).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hs)) (QuotientGroup.mk g) = f g := by
      simp [QuotientGroup.quotientMulEquivOfEq_mk]
      rfl
    rw [← hq, MulEquiv.symm_apply_apply, QuotientGroup.lift_mk']
  let P : Brandt K H → Q
    | .zero => z
    | .global _ => 1
    | .edge i a j => p i * (corner a).val * t j
  have hP1 : P 1 = 1 := by
    change P (Brandt.unit : Brandt K H) = 1
    unfold Brandt.unit
    split
    · rfl
    next hn =>
      change p o * (corner 1).val * t o = 1
      rw [map_one, ht]
      change e * e * e = 1
      rw [he, he, ← hunit hn]
  have hPmul (x y : Brandt K H) : P (x * y) = P x * P y := by
    change P (x.product y) = P x * P y
    cases x <;> cases y <;>
      simp only [Brandt.product, P, hzleft, hzright, one_mul, mul_one]
    case edge.edge i a j k b l =>
      have hmul : (corner (a * b)).val = (corner a).val * (corner b).val := by
        rw [map_mul]; rfl
      have hright : (corner a).val * e = (corner a).val := (corner a).property.2
      have hassoc : p i * (corner a).val * t j * (p k * (corner b).val * t l) =
          p i * ((corner a).val * ((t j * p k) * (corner b).val)) * t l := by
        simp only [mul_assoc]
      rw [hassoc, htp]
      by_cases h : j = k
      · rw [ite_eq_left h, ite_eq_left h]
        change p i * (corner (a * b)).val * t l = _
        rw [← mul_assoc (corner a).val, hright, hmul]
      · rw [ite_eq_right h, ite_eq_right h]
        change z = _
        rw [hzright, hzleft, hzleft, hzright]
  let backward : Brandt K H →* Q := ⟨⟨P, hP1⟩, hPmul⟩
  have hcancel : backward.comp ev = MonoidHom.id Q := by
    apply PresentedMonoid.ext r
    intro l
    change P (ev (q (FreeMonoid.of l))) = q (FreeMonoid.of l)
    rw [ev_q]
    cases l with
    | zero => rfl
    | fromBlock i =>
      change p i * (corner 1).val * t o = p i
      rw [map_one, ht]
      change p i * e * e = p i
      rw [hpe, hpe]
    | toBlock j =>
      change p o * (corner 1).val * t j = t j
      rw [map_one]
      change e * e * t j = t j
      rw [he, het]
    | signed a b =>
      change e * (corner (if b then f (FreeGroup.of a) else (f (FreeGroup.of a))⁻¹)).val *
        t o = s a b
      have hw : (if b then f (FreeGroup.of a) else (f (FreeGroup.of a))⁻¹) =
          f (FreeGroup.mk [(a, b)]) := by
        cases b
        · exact (map_inv f (FreeGroup.of a)).symm
        · rfl
      rw [hw, corner_lift, ht, loop_signed, hes, hse]
  have hsurj : Function.Surjective E := by
    intro x
    cases x with
    | zero => exact ⟨zeroWord, rfl⟩
    | global hn => exact ⟨1, (map_one E).trans (dite_eq_left hn)⟩
    | edge i a j =>
      obtain ⟨g, rfl⟩ := hs a
      refine ⟨fromWord i * groupWord o (representative g) * toWord j, ?_⟩
      rw [map_mul E, map_mul E, eval_groupWord, representative_spec]
      change Brandt.edge i (1 : H) o * Brandt.edge o (f g) o *
        Brandt.edge o (1 : H) j = _
      rw [edge_mul_edge, edge_mul_edge, one_mul, mul_one]
  apply presentation_of_evaluation S (equations_finite o hR) E hsurj
  intro a b
  rw [← ev_q a, ← ev_q b, ← PresentedMonoid.mk_eq_mk_iff]
  exact ⟨fun hab => (congrArg (fun k : Q →* Q => k (q a)) hcancel).symm.trans
    ((congrArg backward hab).trans (congrArg (fun k : Q →* Q => k (q b)) hcancel)),
    congrArg ev⟩

end

/-- A Brandt monoid over finitely many blocks is finitely presented if the label group is
finitely presented. Every finite ordinary monoid presentation gives a finite group
presentation of the label group. -/
theorem presentation_iff [Finite K] :
    MonoidFinitePresentation (Brandt K H) ↔ Group.IsFinitelyPresented H :=
  ⟨group_presentation_of_brandt, brandt_presentation_of_group⟩

end Brandt
end
end D5.S0.Certificates.Algebra.ReesPartialInner
