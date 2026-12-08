/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/AntipodalFiveMarginals
   generality: G
   mirror-B: none(waiver:research-frontier-252-antipodal-marginal-obstruction)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Powerset]
   utility: none
   digest: A five-cube antipodal occupancy is constrained by its radial marginal sums. -/

module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
The five-axis integer occupancy obstruction in Hong–Wu–Xia Problem 2.

Vertices are sets of true coordinates. A fiber fixes exactly the coordinates
in I; the other coordinates are summed out. All occupancies are integers.
The radial identity only assumes antipodal symmetry, and does not assume
nonnegativity, a total, or any face capacities.

-/

set_option autoImplicit false
public section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.AntipodalFiveMarginals

open scoped BigOperators

abbrev Axis := Fin 5
abbrev Vertex := Finset Axis

def total (f : Vertex → ℤ) : ℤ := ∑ z, f z

/-- Indicator that z and x agree on every coordinate of I. -/
def kernel (I x z : Vertex) : ℤ := if I ∩ z = I ∩ x then 1 else 0

def mass (f g : Vertex → ℤ) : ℤ := ∑ z, g z * f z

/-- Sum of all vertex occupancies agreeing with x on I. -/
def fiberMass (f : Vertex → ℤ) (I x : Vertex) : ℤ := mass f (kernel I x)

def faces (k : ℕ) : Finset Vertex := (Finset.univ : Vertex).powersetCard k

def layerKernel (k : ℕ) (x z : Vertex) : ℤ := ∑ I ∈ faces k, kernel I x z

def layerMass (f : Vertex → ℤ) (k : ℕ) (x : Vertex) : ℤ :=
  ∑ I ∈ faces k, fiberMass f I x

def sameCoords (x z : Vertex) : Vertex :=
  Finset.univ.filter fun i => (i ∈ z ↔ i ∈ x)

private theorem agree_iff_subset (I x z : Vertex) :
    I ∩ z = I ∩ x ↔ I ⊆ sameCoords x z := by
  simp only [Finset.subset_iff, sameCoords, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h i hi
    have he := Finset.ext_iff.mp h i
    simpa only [Finset.mem_inter, hi, true_and] using he
  · intro h
    ext i
    by_cases hi : i ∈ I
    · simpa only [Finset.mem_inter, hi, true_and] using h hi
    · simp [hi]

/-- Count agreeing k-coordinate sets by choosing from all agreeing coordinates. -/
private theorem layerKernel_choose (k : ℕ) (x z : Vertex) :
    layerKernel k x z = ((sameCoords x z).card.choose k : ℤ) := by
  have hs : (faces k).filter (fun I => I ⊆ sameCoords x z) =
      (sameCoords x z).powersetCard k := by
    ext I
    simp [faces, and_comm]
  unfold layerKernel kernel
  simp_rw [agree_iff_subset]
  rw [Finset.sum_boole, hs, Finset.card_powersetCard]

-- These finite certificates concern only the 32 actual cube vertices.
-- `decide` produces kernel-checkable proofs; no native_decide is used.
-- Enumerating the five-coordinate cube uses 32 vertices.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem sameCoords_geometry : ∀ x z : Vertex,
    (sameCoords x z).card ≤ 5 ∧
    (sameCoords x zᶜ).card = 5 - (sameCoords x z).card ∧
    ((sameCoords x z).card = 5 ↔ z = x) ∧
    ((sameCoords x z).card = 0 ↔ zᶜ = x) := by
  decide

private theorem binomial_pair : ∀ r : Fin 6,
    (12 : ℤ) * ((if r.val = 5 then 1 else 0) + (if r.val = 0 then 1 else 0)) =
      2 + 6 * ((r.val.choose 4 : ℤ) + ((5 - r.val).choose 4 : ℤ)) -
        2 * ((r.val.choose 3 : ℤ) + ((5 - r.val).choose 3 : ℤ)) := by
  decide

private theorem radial_coefficient (x z : Vertex) :
    (12 : ℤ) * ((if z = x then 1 else 0) + (if zᶜ = x then 1 else 0)) =
      2 + 6 * (layerKernel 4 x z + layerKernel 4 x zᶜ) -
        2 * (layerKernel 3 x z + layerKernel 3 x zᶜ) := by
  obtain ⟨hle, hc, hfull, hempty⟩ := sameCoords_geometry x z
  simpa only [layerKernel_choose, hc, hfull, hempty] using
    (binomial_pair ⟨(sameCoords x z).card, by omega⟩)

private theorem mass_add (f g h : Vertex → ℤ) :
    mass f (fun z => g z + h z) = mass f g + mass f h := by
  simp [mass, add_mul, Finset.sum_add_distrib]

private theorem mass_sub (f g h : Vertex → ℤ) :
    mass f (fun z => g z - h z) = mass f g - mass f h := by
  simp [mass, sub_mul, Finset.sum_sub_distrib]

private theorem mass_scale (f g : Vertex → ℤ) (c : ℤ) :
    mass f (fun z => c * g z) = c * mass f g := by
  simp [mass, mul_assoc, Finset.mul_sum]

private theorem mass_const (f : Vertex → ℤ) (c : ℤ) :
    mass f (fun _ => c) = c * total f := by
  simp [mass, total, Finset.mul_sum]

private theorem mass_delta (f : Vertex → ℤ) (x : Vertex) :
    mass f (fun z => if z = x then 1 else 0) = f x := by
  simp [mass, ite_mul]

private theorem mass_compl (f : Vertex → ℤ) (ha : ∀ z, f zᶜ = f z)
    (g : Vertex → ℤ) : mass f (fun z => g zᶜ) = mass f g := by
  let e : Vertex ≃ Vertex :=
    { toFun := fun z => zᶜ
      invFun := fun z => zᶜ
      left_inv := fun z => compl_compl z
      right_inv := fun z => compl_compl z }
  calc
    mass f (fun z => g zᶜ) = ∑ z, g zᶜ * f zᶜ := by simp only [mass, ha]
    _ = mass f g := e.sum_comp (fun z => g z * f z)

private theorem mass_sum {α : Type*} (f : Vertex → ℤ) (S : Finset α)
    (g : α → Vertex → ℤ) :
    mass f (fun z => ∑ a ∈ S, g a z) = ∑ a ∈ S, mass f (g a) := by
  simp only [mass, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem layerMass_eq_mass (f : Vertex → ℤ) (k : ℕ) (x : Vertex) :
    layerMass f k x = mass f (layerKernel k x) := by
  exact (mass_sum f (faces k) (fun I => kernel I x)).symm

/-- The antipodal radial identity, for every integer table on the five-cube. -/
theorem antipodal_radial_identity (f : Vertex → ℤ)
    (ha : ∀ z, f zᶜ = f z) (x : Vertex) :
    12 * f x = total f + 6 * layerMass f 4 x - 2 * layerMass f 3 x := by
  have h := congrArg (mass f) (funext (radial_coefficient x))
  simp only [mass_add, mass_sub, mass_scale, mass_const,
    mass_compl f ha (fun z => if z = x then (1 : ℤ) else 0),
    mass_compl f ha (layerKernel 4 x), mass_compl f ha (layerKernel 3 x),
    mass_delta, ← layerMass_eq_mass f 4 x, ← layerMass_eq_mass f 3 x] at h
  omega

/-- The four-coordinate facet omitting j, and its origin occupancy. -/
def facet (j : Axis) : Vertex := ({j} : Vertex)ᶜ

def origin (f : Vertex → ℤ) (j : Axis) : ℤ := fiberMass f (facet j) ∅

/-- The two constant words on I receive 33; every other word receives 31. -/
def TripleProfile (f : Vertex → ℤ) : Prop :=
  ∀ I : Vertex, I.card = 3 → ∀ x : Vertex,
    fiberMass f I x = if I ∩ x = ∅ ∨ I ∩ x = I then 33 else 31

private theorem triple_unit_arithmetic : ∀ j : Axis,
    (∑ I ∈ faces 3,
      (if I ∩ ({j} : Vertex) = ∅ ∨ I ∩ ({j} : Vertex) = I
       then (33 : ℤ) else 31)) = 318 := by
  decide

private theorem triple_unit (f : Vertex → ℤ) (ht : TripleProfile f) (j : Axis) :
    layerMass f 3 {j} = 318 := by
  calc
    layerMass f 3 {j} = ∑ I ∈ faces 3,
        (if I ∩ ({j} : Vertex) = ∅ ∨ I ∩ ({j} : Vertex) = I
         then (33 : ℤ) else 31) := by
      apply Finset.sum_congr rfl
      intro I hI
      exact ht I (Finset.mem_powersetCard.mp hI).2 {j}
    _ = 318 := triple_unit_arithmetic j

-- Enumerating the five-coordinate cube uses 32 vertices.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem four_facet_coefficient : ∀ x z : Vertex,
    layerKernel 4 x z = ∑ a : Axis, kernel (facet a) x z := by
  decide

private theorem four_facet_sum (f : Vertex → ℤ) (x : Vertex) :
    layerMass f 4 x = ∑ a : Axis, fiberMass f (facet a) x := by
  rw [layerMass_eq_mass]
  have h := congrArg (mass f) (funext (four_facet_coefficient x))
  rw [mass_sum] at h
  exact h

-- For a ≠ j, the triple fiber splits into its j=0 and j=1 halves.
-- Enumerating the five-coordinate cube uses 32 vertices.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem unit_facet_coefficient : ∀ a j : Axis, ∀ z : Vertex,
    kernel (facet a) {j} z =
      if a = j then kernel (facet a) ∅ z
      else kernel (facet a ∩ facet j) ∅ z - kernel (facet a) ∅ z := by
  decide

private theorem distinct_facets_triple : ∀ a j : Axis,
    a ≠ j → (facet a ∩ facet j).card = 3 := by
  decide

private theorem unit_facet (f : Vertex → ℤ) (ht : TripleProfile f) (a j : Axis) :
    fiberMass f (facet a) {j} = if a = j then origin f a else 33 - origin f a := by
  have h := congrArg (mass f) (funext (unit_facet_coefficient a j))
  by_cases haj : a = j
  · subst a
    simpa only [if_true, eq_self, fiberMass, origin] using h
  · have htr : fiberMass f (facet a ∩ facet j) ∅ = 33 := by
      simpa using ht (facet a ∩ facet j) (distinct_facets_triple a j haj) ∅
    simp only [haj, if_false, mass_sub] at h
    change fiberMass f (facet a) {j} =
      fiberMass f (facet a ∩ facet j) ∅ - origin f a at h
    simpa only [haj, if_false, htr] using h

private theorem quartic_unit (f : Vertex → ℤ) (ht : TripleProfile f) (j : Axis) :
    layerMass f 4 {j} = 132 + 2 * origin f j - ∑ a : Axis, origin f a := by
  calc
    layerMass f 4 {j} = ∑ a : Axis,
        (if a = j then origin f a else 33 - origin f a) := by
      rw [four_facet_sum]
      exact Finset.sum_congr rfl (fun a _ => unit_facet f ht a j)
    _ = ∑ a : Axis, ((33 - origin f a) +
        (if a = j then 2 * origin f j - 33 else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a = j
      · subst a
        simp only [eq_self, if_true]
        ring
      · simp only [h, if_false, add_zero]
    _ = 132 + 2 * origin f j - ∑ a : Axis, origin f a := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp
      <;> ring

/-- The number of four-coordinate origins with occupancy 16. -/
def sixteenCount (f : Vertex → ℤ) : ℕ :=
  ((Finset.univ : Finset Axis).filter fun a => origin f a = 16).card

private theorem origin_sum (f : Vertex → ℤ)
    (hu : ∀ a, origin f a = 16 ∨ origin f a = 17) :
    (∑ a : Axis, origin f a) = 85 - (sixteenCount f : ℤ) := by
  calc
    (∑ a : Axis, origin f a) =
        ∑ a : Axis, (17 - if origin f a = 16 then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      rcases hu a with h | h <;> simp [h]
    _ = 85 - (sixteenCount f : ℤ) := by
      simp [sixteenCount, Finset.sum_sub_distrib, Finset.sum_boole]

/-- Unit-word equation obtained from the radial identity and the face profile. -/
private theorem unit_equation (f : Vertex → ℤ) (ha : ∀ z, f zᶜ = f z)
    (hN : total f = 252) (ht : TripleProfile f)
    (hu : ∀ a, origin f a = 16 ∨ origin f a = 17) (j : Axis) :
    2 * f {j} = -17 + 2 * origin f j + (sixteenCount f : ℤ) := by
  have h := antipodal_radial_identity f ha {j}
  rw [hN, triple_unit f ht j, quartic_unit f ht j, origin_sum f hu] at h
  omega

/-- Under the stated integer occupancy conditions, exactly one of the five
four-coordinate origins is 16. No lower bound on f is needed. -/
theorem exactly_one_sixteen_origin (f : Vertex → ℤ)
    (ha : ∀ z, f zᶜ = f z) (hN : total f = 252) (ht : TripleProfile f)
    (hu : ∀ a, origin f a = 16 ∨ origin f a = 17)
    (hcap : ∀ x, f x ≤ 9) : sixteenCount f = 1 := by
  have heq := unit_equation f ha hN ht hu
  have hpos : 0 < sixteenCount f := by
    by_contra h
    have hz : sixteenCount f = 0 := by omega
    have hzero := heq (0 : Axis)
    rw [hz] at hzero
    omega
  by_contra hne
  have hge : 2 ≤ sixteenCount f := by omega
  have hall : ∀ a, origin f a = 16 := by
    intro a
    rcases hu a with h | h
    · exact h
    · have he := heq a
      have hb := hcap ({a} : Vertex)
      rw [h] at he
      omega
  have hfive : sixteenCount f = 5 := by simp [sixteenCount, hall]
  have he := heq (0 : Axis)
  have hb := hcap ({0} : Vertex)
  rw [hall, hfive] at he
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.AntipodalFiveMarginals
