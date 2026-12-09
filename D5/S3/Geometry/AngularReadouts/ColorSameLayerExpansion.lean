/- GID: D5/S3/Geometry/AngularReadouts/ColorSameLayerExpansion
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ColorSameLayerExpansion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Replace each cross-color edge by four same-color edges on two private ternary vertices. The bijection preserves denominator grids and Boolean weighted sums with neutral private weights. -/
import D5.S3.Geometry.AngularReadouts.ColorSameLayerWire

namespace D5.S3.Geometry.AngularReadouts.ColorSameLayerExpansion
set_option autoImplicit false

open ColorSameLayerWire
variable {V E : Type}
abbrev New (V E : Type) := V ⊕ (E × Bool)
structure Ports (V E : Type) where
  left : E → V
  right : E → V
  colors : E → Equiv.Perm C
  saturated : E → Bool

def edge (saturated : Bool) (x y : A) :=
  if saturated then x+y=1 else good (1-x-y)

def placed (P : Ports V E) (f : V → Row) : New V E → Row :=
  Sum.elim f (fun eb => fill (P.colors eb.1) (f (P.left eb.1) (P.colors eb.1 0)) eb.2)

def old (P : Ports V E) (base : (V → Row) → Prop) (Q : A → Prop) (f : V → Row) :=
  base f ∧ (∀ v, simplex (f v)) ∧ (∀ v k, Q (f v k)) ∧
  ∀ e, edge (P.saturated e) (f (P.left e) (P.colors e 0)) (f (P.right e) (P.colors e 1))

def expanded (P : Ports V E) (base : (V → Row) → Prop) (Q : A → Prop) (f : New V E → Row) :=
  base (f ∘ Sum.inl) ∧ (∀ v, simplex (f (.inl v))) ∧ (∀ v k, Q (f v k)) ∧ ∀ e,
    wire (P.colors e) (f (.inl (P.left e)) (P.colors e 0)) (fun b => f (.inr (e,b))) ∧
    edge (P.saturated e) (f (.inr (e,false)) (P.colors e 1)) (f (.inl (P.right e)) (P.colors e 1))

def bijection (P : Ports V E) (base : (V → Row) → Prop) (Q : A → Prop)
    (zero : Q 0) (comp : ∀ x, Q x → Q (1-x)) :
    {f // expanded P base Q f} ≃ {f // old P base Q f} where
  toFun f := ⟨f.val ∘ Sum.inl,f.property.1,f.property.2.1,fun v => f.property.2.2.1 (.inl v),by
    intro e
    have h := (f.property.2.2.2 e).2
    have eq := congrFun (congrFun (unique (f.property.2.2.2 e).1) false) (P.colors e 1)
    rw [output] at eq
    simpa only [Function.comp_apply,←eq] using h⟩
  invFun f := ⟨placed P f.val,f.property.1,f.property.2.1,by
    rintro (v|⟨e,b⟩) k
    · exact f.property.2.2.1 v k
    · exact inherited _ _ (f.property.2.2.1 _ _) (comp _ (f.property.2.2.1 _ _)) zero b k,by
    intro e
    exact ⟨fill_wire _ ((f.property.2.1 _).1 _) (complement_good (f.property.2.1 _) _),
      by simpa only [placed,Sum.elim_inl,Sum.elim_inr,output] using f.property.2.2.2 e⟩⟩
  left_inv f := by
    apply Subtype.ext; funext v
    cases v with
    | inl v => rfl
    | inr eb => exact (congrFun (unique (f.property.2.2.2 eb.1).1) eb.2).symm
  right_inv _ := rfl

def grid (D : ℕ) (x : A) := ∃ k : ℤ, (D:ℚ)*x.1=k

theorem grid_comp (D : ℕ) (x : A) (hx : grid D x) : grid D (1-x) := by
  obtain ⟨k,hk⟩ := hx
  refine ⟨(D:ℤ)-k,?_⟩
  change (D:ℚ)*(1-x.1)=_
  push_cast; linarith

def binary (x : A) := x=0 ∨ x=1
private theorem binary_comp (x : A) (h : binary x) : binary (1-x) := by
  rcases h with rfl|rfl <;> simp [binary]

private def bits {U : Type} (f : U → Row) (u : U) (c : C) := decide (f u c=1)
private theorem bits_inj {U : Type} {f g : U → Row} (hf : ∀ u c, binary (f u c))
    (hg : ∀ u c, binary (g u c)) (eq : bits f=bits g) : f=g := by
  funext u c
  have h := congrFun (congrFun eq u) c
  rcases hf u c with a|a <;> rcases hg u c with b|b <;> simp [bits,a,b] at h ⊢

noncomputable instance [Finite V] (P : Ports V E) (base : (V → Row) → Prop) :
    Fintype {f // old P base binary f} := by
  have : Finite {f // old P base binary f} := Finite.of_injective (fun f => bits f.val)
    (fun f g h => Subtype.ext (bits_inj f.property.2.2.1 g.property.2.2.1 h))
  exact Fintype.ofFinite _

noncomputable instance [Finite V] (P : Ports V E) (base : (V → Row) → Prop) :
    Fintype {f // expanded P base binary f} :=
  Fintype.ofEquiv _ (bijection P base binary (Or.inl rfl) binary_comp).symm

theorem weighted [Finite V] {R : Type*} [AddCommMonoid R] (P : Ports V E) (base : (V → Row) → Prop)
    (W : (V → Row) → R) :
    (∑ f : {f // expanded P base binary f}, W (f.val ∘ Sum.inl)) =
      ∑ f : {f // old P base binary f}, W f.val :=
  (bijection P base binary (Or.inl rfl) binary_comp).sum_comp (fun f => W f.val)


end D5.S3.Geometry.AngularReadouts.ColorSameLayerExpansion
