/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven
   mirror-E: none(waiver:arbitrary-commutative-ring-carriers)
   anchors: [mathlib/module/Mathlib.SetTheory.Cardinal.Finite]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.smallClaim; result=D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.smallResult; claim=D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.smallClaim
   digest: Two products of fields refute Alvir’s Conjecture 11. -/
import D5.S3.Combinatorics.Graph.ZeroDivisor.RatherProblemOne
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.ULift

/-!
Alvir, Zero-Divisor Graphs of Quotient Rings, arXiv:1508.02432v1, §4, p. 7.
admission_basis: open-problem-resolution (#45157, Conjecture 11)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v

namespace D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven

open Support

/-- All zero-divisors, defined by the existence of a nonzero annihilator. -/
def zeroDivisors (R : Type*) [CommRing R] : Set R :=
  {x | ∃ y : R, y ≠ 0 ∧ x * y = 0}

private def annihilator {R : Type*} [CommRing R] (x : R) : Set R :=
  {y | x * y = 0}

private def annihilatorSetoid (R : Type*) [CommRing R] : Setoid (Vertex R) where
  r x y := annihilator x.val = annihilator y.val
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Classes of actual nonzero zero-divisors with equal annihilators. -/
def Classes (R : Type*) [CommRing R] := Quotient (annihilatorSetoid R)

private theorem mul_zero_congr {R : Type*} [CommRing R] {x x' y y' : Vertex R}
    (hx : annihilator x.val = annihilator x'.val)
    (hy : annihilator y.val = annihilator y'.val) :
    (x.val * y.val = 0) = (x'.val * y'.val = 0) := by
  calc
    (x.val * y.val = 0) = (x'.val * y.val = 0) :=
      congrArg (fun s : Set R => y.val ∈ s) hx
    _ = (y.val * x'.val = 0) := by rw [mul_comm]
    _ = (y'.val * x'.val = 0) :=
      congrArg (fun s : Set R => x'.val ∈ s) hy
    _ = (x'.val * y'.val = 0) := by rw [mul_comm]

private def classMulZero {R : Type*} [CommRing R] (a b : Classes R) : Prop :=
  Quotient.liftOn₂ a b (fun x y => x.val * y.val = 0)
    (fun _ _ _ _ hx hy => mul_zero_congr hx hy)

/-- Distinct annihilator classes are adjacent when their representatives multiply to zero. -/
def compressedGraph (R : Type*) [CommRing R] : SimpleGraph (Classes R) where
  Adj a b := a ≠ b ∧ classMulZero a b
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    simpa only [classMulZero, Quotient.liftOn₂_mk, mul_comm] using h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Alvir's Conjecture 11 for arbitrary commutative rings. -/
def claim : Prop :=
  ∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S],
    Nonempty (graph R ≃g graph S) ↔
      Nonempty (compressedGraph R ≃g compressedGraph S) ∧
        Cardinal.lift.{v} (Cardinal.mk ((zeroDivisors R)ᶜ : Set R)) =
          Cardinal.lift.{u} (Cardinal.mk ((zeroDivisors S)ᶜ : Set S))

/-- Alvir's Conjecture 11 restricted to rings with carriers in Type 0. -/
def smallClaim : Prop := claim.{0,0}

section Product

variable {K L : Type*} [Field K] [Field L]

private theorem prod_mul_zero_iff (x y : K × L) :
    x * y = 0 ↔ (x.1 = 0 ∨ y.1 = 0) ∧ (x.2 = 0 ∨ y.2 = 0) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change (a * c, b * d) = (0, 0) ↔ _
  simp only [Prod.mk.injEq, mul_eq_zero]

private theorem mem_zeroDivisors_prod (x : K × L) :
    x ∈ zeroDivisors (K × L) ↔ x.1 = 0 ∨ x.2 = 0 := by
  change (∃ y : K × L, y ≠ 0 ∧ x * y = 0) ↔ _
  constructor
  · rintro ⟨y, hy, hxy⟩
    by_contra h
    push Not at h
    obtain ⟨h₁, h₂⟩ := (prod_mul_zero_iff x y).mp hxy
    exact hy (Prod.ext (h₁.resolve_left h.1) (h₂.resolve_left h.2))
  · rintro (h | h)
    · exact ⟨(1, 0), by simp, (prod_mul_zero_iff _ _).mpr ⟨Or.inl h, Or.inr rfl⟩⟩
    · exact ⟨(0, 1), by simp, (prod_mul_zero_iff _ _).mpr ⟨Or.inr rfl, Or.inl h⟩⟩

private theorem vertex_sides (x : Vertex (K × L)) :
    (x.val.1 = 0 ∧ x.val.2 ≠ 0) ∨ (x.val.1 ≠ 0 ∧ x.val.2 = 0) := by
  rcases (mem_zeroDivisors_prod x.val).mp x.property.2 with h | h
  · exact Or.inl ⟨h, fun h' => x.property.1 (Prod.ext h h')⟩
  · exact Or.inr ⟨fun h' => x.property.1 (Prod.ext h' h), h⟩

private noncomputable def side (x : Vertex (K × L)) : Bool := by
  classical
  exact if x.val.1 = 0 then false else true

private theorem mul_zero_iff_sides_ne (x y : Vertex (K × L)) :
    x.val * y.val = 0 ↔ side x ≠ side y := by
  rw [prod_mul_zero_iff]
  rcases vertex_sides x with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩ <;>
    rcases vertex_sides y with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩ <;>
    simp [side, hx₁, hx₂, hy₁, hy₂]

private theorem annihilator_eq_iff_sides_eq (x y : Vertex (K × L)) :
    annihilator x.val = annihilator y.val ↔ side x = side y := by
  constructor
  · intro heq
    have h : x.val.1 = 0 ↔ y.val.1 = 0 := by
      have hmem : (1, 0) ∈ annihilator x.val ↔ (1, 0) ∈ annihilator y.val := by
        rw [heq]
      simpa [annihilator, prod_mul_zero_iff] using hmem
    by_cases hx : x.val.1 = 0
    · simp [side, hx, h.mp hx]
    · simp [side, hx, mt h.mpr hx]
  · intro heq
    ext z
    change x.val * z = 0 ↔ y.val * z = 0
    rw [prod_mul_zero_iff, prod_mul_zero_iff]
    rcases vertex_sides x with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩ <;>
      rcases vertex_sides y with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩ <;>
      simp_all [side]

private def axisVertex : Bool → Vertex (K × L)
  | false => ⟨(0, 1), by simp,
      (mem_zeroDivisors_prod _).mpr (Or.inl rfl)⟩
  | true => ⟨(1, 0), by simp,
      (mem_zeroDivisors_prod _).mpr (Or.inr rfl)⟩

private theorem side_axisVertex (b : Bool) : side (axisVertex (K := K) (L := L) b) = b := by
  cases b <;> simp [side, axisVertex]

private noncomputable def classSide : Classes (K × L) ≃ Bool where
  toFun q := Quotient.liftOn q side (fun x y h => (annihilator_eq_iff_sides_eq x y).mp h)
  invFun b := Quotient.mk _ (axisVertex b)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      apply Quotient.sound
      exact (annihilator_eq_iff_sides_eq _ x).mpr (side_axisVertex (side x))
  right_inv := side_axisVertex

/-- Each product of two fields has one compressed edge, joining the two axes. -/
private noncomputable def compressedIsoEdge :
    compressedGraph (K × L) ≃g SimpleGraph.completeGraph Bool where
  toEquiv := classSide
  map_rel_iff' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        change side x ≠ side y ↔
          (Quotient.mk (annihilatorSetoid (K × L)) x ≠ Quotient.mk _ y ∧ x.val * y.val = 0)
        rw [mul_zero_iff_sides_ne]
        exact ⟨fun h => ⟨fun hq => h ((annihilator_eq_iff_sides_eq x y).mp
          (Quotient.exact hq)), h⟩, And.right⟩

private theorem vertexCard :
    Cardinal.mk (Vertex (K × L)) =
      Cardinal.mk {x : K × L // x ≠ 0 ∧ (x.1 = 0 ∨ x.2 = 0)} :=
  Cardinal.mk_congr (Equiv.subtypeEquivProp (funext fun x => propext (
    and_congr_right fun _ => mem_zeroDivisors_prod x)))

private theorem complementCard :
    Cardinal.mk ((zeroDivisors (K × L))ᶜ : Set (K × L)) =
      Cardinal.mk {x : K × L // ¬(x.1 = 0 ∨ x.2 = 0)} :=
  Cardinal.mk_congr (Equiv.subtypeEquivProp (funext fun x => propext (not_congr (mem_zeroDivisors_prod x))))

end Product

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private abbrev FirstRing := ZMod 3 × ZMod 7
private abbrev SecondRing := ZMod 2 × ZMod 13

private theorem firstVertexCard : Cardinal.mk (Vertex (FirstRing)) = (↑(8 : ℕ) : Cardinal) := by
  rw [vertexCard, Cardinal.mk_fintype]
  apply congrArg (fun n : ℕ => (n : Cardinal))
  decide

private theorem secondVertexCard : Cardinal.mk (Vertex (SecondRing)) = (↑(13 : ℕ) : Cardinal) := by
  rw [vertexCard, Cardinal.mk_fintype]
  apply congrArg (fun n : ℕ => (n : Cardinal))
  decide

private theorem firstComplementCard :
    Cardinal.mk ((zeroDivisors (FirstRing))ᶜ : Set (FirstRing)) = (↑(12 : ℕ) : Cardinal) := by
  rw [complementCard, Cardinal.mk_fintype]
  apply congrArg (fun n : ℕ => (n : Cardinal))
  decide

private theorem secondComplementCard :
    Cardinal.mk ((zeroDivisors (SecondRing))ᶜ : Set (SecondRing)) = (↑(12 : ℕ) : Cardinal) := by
  rw [complementCard, Cardinal.mk_fintype]
  apply congrArg (fun n : ℕ => (n : Cardinal))
  decide

/-- The products of fields of sizes 3 and 7, and 2 and 13, refute the reverse implication. -/
theorem smallResult : ¬ smallClaim := by
  intro h
  have hr := h FirstRing SecondRing
  obtain ⟨e⟩ := hr.mpr ⟨⟨RelIso.trans compressedIsoEdge (RelIso.symm compressedIsoEdge)⟩, by
    simp only [firstComplementCard, secondComplementCard, Cardinal.lift_natCast]⟩
  have hc := Cardinal.lift_mk_eq'.mpr ⟨e.toEquiv⟩
  simp only [firstVertexCard, secondVertexCard, Cardinal.lift_natCast] at hc
  norm_num at hc

section Transport

variable {R T : Type*} [CommRing R] [CommRing T] (e : R ≃+* T)

private theorem map_mul_zero_iff (x y : R) : e x * e y = 0 ↔ x * y = 0 := by
  rw [← map_mul, ← e.map_zero]
  exact e.injective.eq_iff

private theorem mem_zeroDivisors_map_iff (x : R) :
    x ∈ zeroDivisors R ↔ e x ∈ zeroDivisors T := by
  change (∃ y : R, y ≠ 0 ∧ x * y = 0) ↔ ∃ z : T, z ≠ 0 ∧ e x * z = 0
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨e y, fun h => hy (e.injective (h.trans e.map_zero.symm)),
      (map_mul_zero_iff e x y).mpr hxy⟩
  · rintro ⟨z, hz, hxz⟩
    obtain ⟨y, rfl⟩ := e.surjective z
    exact ⟨y, fun h => hz (h ▸ e.map_zero), (map_mul_zero_iff e x y).mp hxz⟩

private def vertexEquiv : Vertex R ≃ Vertex T :=
  e.toEquiv.subtypeEquiv fun x =>
    and_congr (not_congr (show x = 0 ↔ e x = 0 by rw [← e.map_zero, e.injective.eq_iff]))
      (mem_zeroDivisors_map_iff e x)

private def graphIso : graph R ≃g graph T where
  toEquiv := vertexEquiv e
  map_rel_iff' := by
    intro x y
    exact and_congr (vertexEquiv e).injective.ne_iff (map_mul_zero_iff e x.val y.val)

private theorem annihilator_eq_map_iff (x y : Vertex R) :
    annihilator x.val = annihilator y.val ↔
      annihilator (vertexEquiv e x).val = annihilator (vertexEquiv e y).val := by
  constructor
  · intro h
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    change e x.val * e w = 0 ↔ e y.val * e w = 0
    rw [map_mul_zero_iff, map_mul_zero_iff]
    change w ∈ annihilator x.val ↔ w ∈ annihilator y.val
    rw [h]
  · intro h
    ext w
    change x.val * w = 0 ↔ y.val * w = 0
    rw [← map_mul_zero_iff e x.val w, ← map_mul_zero_iff e y.val w]
    change e w ∈ annihilator (vertexEquiv e x).val ↔
      e w ∈ annihilator (vertexEquiv e y).val
    rw [h]

private def classEquiv : Classes R ≃ Classes T :=
  Quotient.congr (vertexEquiv e) (annihilator_eq_map_iff e)

private def compressedIso : compressedGraph R ≃g compressedGraph T where
  toEquiv := classEquiv e
  map_rel_iff' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        exact and_congr (classEquiv e).injective.ne_iff (map_mul_zero_iff e x.val y.val)

private def complementEquiv : ((zeroDivisors R)ᶜ : Set R) ≃ ((zeroDivisors T)ᶜ : Set T) :=
  e.toEquiv.subtypeEquiv fun x => not_congr (mem_zeroDivisors_map_iff e x)

end Transport

private theorem claim_imp_smallClaim (h : claim.{u,v}) : smallClaim := by
  intro R S _ _
  let e : R ≃+* ULift.{u} R := ULift.ringEquiv.symm
  let f : S ≃+* ULift.{v} S := ULift.ringEquiv.symm
  have ordinary :
      Nonempty (graph R ≃g graph S) ↔ Nonempty (graph (ULift.{u} R) ≃g graph (ULift.{v} S)) :=
    ⟨fun ⟨g⟩ => ⟨(graphIso e).symm.trans (g.trans (graphIso f))⟩,
      fun ⟨g⟩ => ⟨(graphIso e).trans (g.trans (graphIso f).symm)⟩⟩
  have compressed : Nonempty (compressedGraph R ≃g compressedGraph S) ↔
      Nonempty (compressedGraph (ULift.{u} R) ≃g compressedGraph (ULift.{v} S)) :=
    ⟨fun ⟨g⟩ => ⟨(compressedIso e).symm.trans (g.trans (compressedIso f))⟩,
      fun ⟨g⟩ => ⟨(compressedIso e).trans (g.trans (compressedIso f).symm)⟩⟩
  have complements :
      Cardinal.lift.{0} (Cardinal.mk ((zeroDivisors R)ᶜ : Set R)) =
        Cardinal.lift.{0} (Cardinal.mk ((zeroDivisors S)ᶜ : Set S)) ↔
      Cardinal.lift.{v} (Cardinal.mk ((zeroDivisors (ULift.{u} R))ᶜ : Set (ULift.{u} R))) =
        Cardinal.lift.{u} (Cardinal.mk ((zeroDivisors (ULift.{v} S))ᶜ : Set (ULift.{v} S))) := by
    rw [Cardinal.lift_mk_eq', Cardinal.lift_mk_eq']
    exact ⟨fun ⟨g⟩ => ⟨(complementEquiv e).symm.trans (g.trans (complementEquiv f))⟩,
      fun ⟨g⟩ => ⟨(complementEquiv e).trans (g.trans (complementEquiv f).symm)⟩⟩
  exact ordinary.trans ((h (ULift.{u} R) (ULift.{v} S)).trans
    (and_congr compressed complements).symm)

/-- The Type 0 counterexample refutes the conjecture in every pair of carrier universes. -/
theorem result : ¬ claim.{u,v} :=
  smallResult ∘ claim_imp_smallClaim

end D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven
