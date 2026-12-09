/- GID: D5/S3/Quantum/Contextuality/DoilyOptimalAssignments
   generality: I
   mirror-B: D5/B/S3/Quantum/Contextuality/DoilyOptimalAssignments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The grid parity checks classify all mismatch vectors and all optimal valuations. -/

import D5.S3.Quantum.Contextuality.LinearDoilyNegativeLineParity
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

/-! The labeled Sylvester doily. Finite certificates check incidence and splitting
identities on coordinate vectors. Fiber sizes and the optimality argument use the
resulting splittings and double counting. -/

namespace D5.S3.Quantum.Contextuality.DoilyOptimalAssignments

set_option autoImplicit false

open scoped BigOperators
open Finset

/-- The vertices of an edge, in lexicographic edge order. -/
def edge : Fin 15 → Finset (Fin 6) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5},
    {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3},
    {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}]

/-- The three edges of a perfect matching, in lexicographic matching order. -/
def line : Fin 15 → Finset (Fin 15) :=
  ![{0, 9, 14}, {0, 10, 13}, {0, 11, 12}, {1, 6, 14}, {1, 7, 13},
    {1, 8, 12}, {2, 5, 14}, {2, 7, 11}, {2, 8, 10}, {3, 5, 13},
    {3, 6, 11}, {3, 8, 9}, {4, 5, 12}, {4, 6, 10}, {4, 7, 9}]

/-- The side containing vertex 5, indexed by its other two vertices. -/
def cut (g : Fin 10) : Finset (Fin 6) :=
  insert 5 (edge ((![0, 1, 2, 3, 5, 6, 7, 9, 10, 12] : Fin 10 → Fin 15) g))

/-- The matchings crossing the cut, in the same anchored order. -/
def grid : Fin 10 → Finset (Fin 15) :=
  ![{3, 4, 6, 7, 9, 10}, {0, 1, 6, 8, 9, 11}, {0, 2, 3, 5, 10, 11},
    {1, 2, 4, 5, 7, 8}, {0, 1, 3, 4, 13, 14}, {0, 2, 6, 7, 12, 14},
    {1, 2, 9, 10, 12, 13}, {3, 5, 6, 8, 12, 13}, {4, 5, 9, 11, 12, 14},
    {7, 8, 10, 11, 13, 14}]

private theorem edge_cover : ∀ a b : Fin 6, a ≠ b → ∃ i, edge i = {a, b} := by
  decide

private theorem matching_cover : ∀ i j k : Fin 15,
    edge i ∪ edge j ∪ edge k = univ → ∃ l, line l = {i, j, k} := by
  decide +kernel

/-- These tables give edges, perfect matchings and all cuts with anchored side. -/
def SylvesterGeometry : Prop :=
    Function.Injective edge ∧ (∀ i, (edge i).card = 2) ∧
    (∀ e : Finset (Fin 6), e.card = 2 → ∃ i, edge i = e) ∧
    Function.Injective line ∧
    (∀ l, (line l).card = 3 ∧ (line l).biUnion edge = univ) ∧
    (∀ m : Finset (Fin 15), m.card = 3 → m.biUnion edge = univ → ∃ l, line l = m) ∧
    Function.Injective cut ∧ (∀ g, (cut g).card = 3 ∧ 5 ∈ cut g) ∧
    (∀ c : Finset (Fin 6), c.card = 3 → 5 ∈ c → ∃ g, cut g = c) ∧
    ∀ g l, l ∈ grid g ↔ ∀ e ∈ line l, (edge e ∩ cut g).card = 1

private theorem sylvester : SylvesterGeometry := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_, by decide, by decide,
    by decide, by decide⟩
  · intro e he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he
    exact edge_cover a b hab
  · intro m hm hu
    obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hm
    rw [biUnion_insert, biUnion_insert, singleton_biUnion, ← union_assoc] at hu
    exact matching_cover a b c hu

abbrev Bits (n : ℕ) := Fin n → ZMod 2

private def incidence {n m : ℕ} (rows : Fin m → Finset (Fin n)) :
    Bits n →ₗ[ZMod 2] Bits m where
  toFun x i := ∑ j ∈ rows i, x j
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => (Finset.mul_sum ..).symm

/-- Point-to-line binary incidence. -/
def A : Bits 15 →ₗ[ZMod 2] Bits 15 := incidence line

/-- Line-to-grid binary incidence. -/
def G : Bits 15 →ₗ[ZMod 2] Bits 10 := incidence grid

private def pointSection : Bits 15 →ₗ[ZMod 2] Bits 15 :=
  incidence ![{2}, {5}, {4, 5, 7}, {4, 5, 6, 7, 9}, {4, 5, 6, 7, 12},
    {4, 5, 6, 7}, {3, 5}, {4, 5}, ∅, {0, 2}, {1, 2}, ∅, ∅, ∅, ∅]

private def gridSection : Bits 10 →ₗ[ZMod 2] Bits 15 :=
  incidence ![∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅, {0, 1, 2}, ∅, {0}, {0, 2}, ∅, {4, 5}, {5}]

private def freePoints : Bits 15 →ₗ[ZMod 2] Bits 5 :=
  incidence ![{8}, {11}, {12}, {13}, {14}]

private def kernelPoints : Bits 5 →ₗ[ZMod 2] Bits 15 :=
  incidence ![{1, 2}, {0, 2}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4},
    {0, 1, 2, 3, 4}, {0, 2, 4}, {0, 2, 3}, {0}, {1, 2, 4},
    {1, 2, 3}, {1}, {2}, {3}, {4}]

private theorem coordinate_ext {n m : ℕ} {f g : Bits n →ₗ[ZMod 2] Bits m}
    (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  apply LinearMap.pi_ext
  intro i b
  have hb : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hb b with rfl | rfl
  · have hz : Pi.single (M := fun _ : Fin n => ZMod 2) i 0 = 0 := by
      funext j
      by_cases hij : j = i <;> simp [hij]
    rw [hz, map_zero, map_zero]
  · exact h i

-- Each row of each identity is checked only on the standard basis.
private theorem zero_composition : G.comp A = 0 := by
  apply coordinate_ext
  decide +kernel

private theorem line_split : A.comp pointSection + gridSection.comp G = LinearMap.id := by
  apply coordinate_ext
  decide +kernel

private theorem point_split :
    pointSection.comp A + kernelPoints.comp freePoints = LinearMap.id := by
  apply coordinate_ext
  decide +kernel

private theorem kernel_zero : A.comp kernelPoints = 0 := by
  apply coordinate_ext
  decide +kernel

private theorem kernel_free : freePoints.comp kernelPoints = LinearMap.id := by
  apply coordinate_ext
  decide +kernel

private theorem section_free : freePoints.comp pointSection = 0 := by
  apply coordinate_ext
  decide +kernel

private def pointSplit : Bits 15 ≃ G.ker × Bits 5 where
  toFun x :=
    (⟨A x, LinearMap.mem_ker.mpr (DFunLike.congr_fun zero_composition x)⟩, freePoints x)
  invFun p := pointSection p.1 + kernelPoints p.2
  left_inv x := DFunLike.congr_fun point_split x
  right_inv p := by
    obtain ⟨⟨y, hy⟩, z⟩ := p
    have hg : G y = 0 := LinearMap.mem_ker.mp hy
    have hl : A (pointSection y) + gridSection (G y) = y := DFunLike.congr_fun line_split y
    rw [hg, map_zero, add_zero] at hl
    apply Prod.ext
    · apply Subtype.ext
      change A (pointSection y + kernelPoints z) = y
      have hz : A (kernelPoints z) = 0 := DFunLike.congr_fun kernel_zero z
      rw [map_add, hl, hz, add_zero]
    · change freePoints (pointSection y + kernelPoints z) = z
      have hz : freePoints (kernelPoints z) = z := DFunLike.congr_fun kernel_free z
      have hy₀ : freePoints (pointSection y) = 0 := DFunLike.congr_fun section_free y
      rw [map_add, hy₀, hz, zero_add]

private def pointKernel : A.ker ≃ Bits 5 where
  toFun x := freePoints x
  invFun z := ⟨kernelPoints z, LinearMap.mem_ker.mpr (DFunLike.congr_fun kernel_zero z)⟩
  left_inv x := by
    apply Subtype.ext
    have h : pointSection (A x) + kernelPoints (freePoints x) = x :=
      DFunLike.congr_fun point_split (x : Bits 15)
    simpa [LinearMap.mem_ker.mp x.property] using h
  right_inv z := DFunLike.congr_fun kernel_free z

/-- The affine discrepancy between assigned and canonical line signs. -/
def mismatch (s x : Bits 15) : Bits 15 := s + A x

/-- The ten grid checks all take the value one. -/
def GridOdd (y : Bits 15) : Prop := G y = fun _ => 1

/-- The code defined by the grid checks is the point-incidence code. -/
def IncidenceExact : Prop := G.comp A = 0 ∧ G.ker = A.range ∧ Nat.card A.ker = 32

private theorem incidence_exact : IncidenceExact := by
  refine ⟨zero_composition, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      refine ⟨pointSection y, ?_⟩
      have h : A (pointSection y) + gridSection (G y) = y := DFunLike.congr_fun line_split y
      simpa [LinearMap.mem_ker.mp hy] using h
    · rintro ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun zero_composition x)
  · rw [Nat.card_congr pointKernel]
    simp [Nat.card_eq_fintype_card]

private theorem gridKernel_card : Nat.card G.ker = 1024 := by
  have h := Nat.card_congr pointSplit
  rw [Nat.card_prod] at h
  have bits_card (n : ℕ) : Nat.card (Bits n) = 2 ^ n := by simp [Nat.card_eq_fintype_card]
  rw [bits_card, bits_card] at h
  omega

private theorem mismatch_grid (s x : Bits 15) : G (mismatch s x) = G s := by
  unfold mismatch
  have h : G (A x) = 0 := DFunLike.congr_fun zero_composition x
  rw [map_add, h, add_zero]

private def oddEquiv (s : Bits 15) (hs : GridOdd s) : {y // GridOdd y} ≃ G.ker where
  toFun y := ⟨y - s, LinearMap.mem_ker.mpr (by rw [map_sub, y.property, hs, sub_self])⟩
  invFun y := ⟨y + s, by
    unfold GridOdd
    rw [map_add, LinearMap.mem_ker.mp y.property, zero_add, hs]⟩
  left_inv y := Subtype.ext (sub_add_cancel _ _)
  right_inv y := Subtype.ext (add_sub_cancel_right _ _)

private def fiberEquiv (s y x₀ : Bits 15) (h₀ : mismatch s x₀ = y) :
    {x // mismatch s x = y} ≃ A.ker where
  toFun x := ⟨x - x₀, LinearMap.mem_ker.mpr (by
    have h : A x = A x₀ := add_left_cancel (x.property.trans h₀.symm)
    rw [map_sub, h, sub_self])⟩
  invFun x := ⟨x + x₀, by
    change s + A ((x : Bits 15) + x₀) = y
    rw [map_add, LinearMap.mem_ker.mp x.property, zero_add]
    exact h₀⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv x := Subtype.ext (add_sub_cancel_right _ _)

-- Every grid-odd syndrome occurs, with 32 preimages and 1024 possible syndromes.
private theorem attainable_syndromes (s : Bits 15) (hs : GridOdd s) :
    Nat.card {y // GridOdd y} = 1024 ∧
    (∀ y, (∃ x, mismatch s x = y) ↔ GridOdd y) ∧
    (∀ y, GridOdd y → Nat.card {x // mismatch s x = y} = 32) := by
  have attain (y : Bits 15) : (∃ x, mismatch s x = y) ↔ GridOdd y := by
    constructor
    · rintro ⟨x, rfl⟩
      exact (mismatch_grid s x).trans hs
    · intro hy
      have hz : y - s ∈ G.ker := by
        apply LinearMap.mem_ker.mpr
        rw [map_sub, hy, hs, sub_self]
      rw [show G.ker = A.range from incidence_exact.2.1] at hz
      obtain ⟨x, hx⟩ := hz
      exact ⟨x, by unfold mismatch; rw [hx, add_comm, sub_add_cancel]⟩
  refine ⟨(Nat.card_congr (oddEquiv s hs)).trans gridKernel_card, attain, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := (attain y).2 hy
  exact (Nat.card_congr (fiberEquiv s y x hx)).trans incidence_exact.2.2

/-- Switching the signs of the same representatives in both inputs preserves discrepancies. -/
private theorem sign_gauge (s x t : Bits 15) : mismatch (s + A t) (x + t) = mismatch s x := by
  unfold mismatch
  have ht : t + t = 0 := funext fun j => CharTwo.add_self_eq_zero (t j)
  rw [map_add, add_add_add_comm, ← map_add, ht, map_zero, add_zero]

/-- The violated contexts in a binary syndrome. -/
def support (y : Bits 15) : Finset (Fin 15) := univ.filter fun l => y l = 1

private def indicator (m : Finset (Fin 15)) : Bits 15 :=
  fun l => if l ∈ m then 1 else 0

private theorem support_indicator (m : Finset (Fin 15)) : support (indicator m) = m := by
  ext l
  by_cases h : l ∈ m <;> simp [support, indicator, h]

private theorem indicator_support (y : Bits 15) : indicator (support y) = y := by
  funext l
  unfold indicator support
  simp only [mem_filter, mem_univ, true_and]
  have hb : ∀ c : ZMod 2, (if c = 1 then 1 else 0) = c := by decide
  exact hb (y l)

/-- The two classes of three disjoint matchings in a grid. -/
def ruling (r : Fin 10 × Bool) : Finset (Fin 15) :=
  let first := (![({3, 7, 9} : Finset (Fin 15)), {0, 8, 9}, {0, 5, 10}, {1, 5, 7},
    {0, 4, 13}, {0, 7, 12}, {1, 10, 12}, {3, 8, 12}, {4, 11, 12}, {7, 11, 13}]
      : Fin 10 → Finset (Fin 15)) r.1
  if r.2 then first else grid r.1 \ first

private theorem ruling_facts : ∀ r : Fin 10 × Bool,
    (ruling r).card = 3 ∧ ruling r ⊆ grid r.1 ∧
      (∀ a ∈ ruling r, ∀ b ∈ ruling r, a ≠ b → Disjoint (line a) (line b)) := by
  decide +kernel

private theorem ruling_cover : ∀ g l, l ∈ grid g →
    ∃ b : Bool,
      ruling (g, b) = insert l ((grid g).filter fun j => Disjoint (line l) (line j)) := by
  decide +kernel

private theorem grid_degree :
    ∀ l : Fin 15, (univ.filter fun g : Fin 10 => l ∈ grid g).card = 4 := by
  decide

private theorem pair_grids : ∀ a b : Fin 15, a ≠ b →
    (univ.filter fun g : Fin 10 => a ∈ grid g ∧ b ∈ grid g).card =
      if Disjoint (line a) (line b) then 1 else 2 := by
  decide +kernel

private theorem sum_grid_counts (m : Finset (Fin 15)) :
    ∑ g : Fin 10, (m ∩ grid g).card = 4 * m.card := by
  have hf (g : Fin 10) : m ∩ grid g = m.filter (· ∈ grid g) := by ext l; simp
  simp_rw [hf, card_filter, sum_comm (s := (univ : Finset (Fin 10)))]
  simp_rw [← card_filter, grid_degree]
  simp [Nat.mul_comm]

private theorem parity_count (m : Finset (Fin 15)) (g : Fin 10) :
    G (indicator m) g = ((m ∩ grid g).card : ZMod 2) := by
  change (∑ j ∈ grid g, (if j ∈ m then 1 else 0 : ZMod 2)) = _
  have hf : m ∩ grid g = (grid g).filter (· ∈ m) := by
    ext l
    simp [and_comm]
  rw [Finset.sum_boole, ← hf]

private theorem odd_counts {y : Bits 15} (hy : GridOdd y) (g : Fin 10) :
    (support y ∩ grid g).card % 2 = 1 := by
  have h := congrFun hy g
  rw [← indicator_support y, parity_count] at h
  exact (ZMod.natCast_eq_natCast_iff' _ 1 2).mp h

private theorem lower_bound {y : Bits 15} (hy : GridOdd y) : 3 ≤ (support y).card := by
  have h := sum_grid_counts (support y)
  have hlo : (∑ _g : Fin 10, 1) ≤ ∑ g : Fin 10, (support y ∩ grid g).card := by
    apply sum_le_sum
    intro g _
    have := odd_counts hy g
    omega
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlo
  omega

private theorem triple_is_ruling {y : Bits 15} (hy : GridOdd y) (hw : (support y).card = 3) :
    ∃ r, support y = ruling r := by
  let m := support y
  let heavy := (univ : Finset (Fin 10)).filter fun g => m ⊆ grid g
  have hcount (g : Fin 10) : (m ∩ grid g).card = 1 + 2 * (if g ∈ heavy then 1 else 0) := by
    have hodd := odd_counts hy g
    have hle := card_le_card (inter_subset_left (s₁ := m) (s₂ := grid g))
    have hsub : g ∈ heavy ↔ (m ∩ grid g).card = m.card := by
      rw [show g ∈ heavy ↔ m ⊆ grid g by simp [heavy]]
      constructor
      · intro h
        rw [inter_eq_left.mpr h]
      · intro h
        exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left h.ge)
    by_cases h : g ∈ heavy
    · rw [ite_eq_left h, hsub.mp h, hw]
    · rw [ite_eq_right h]
      have hne : (m ∩ grid g).card ≠ m.card := fun he => h (hsub.mpr he)
      change m.card = 3 at hw
      change (m ∩ grid g).card % 2 = 1 at hodd
      omega
  have hh : heavy.card = 1 := by
    have h := sum_grid_counts m
    simp_rw [hcount] at h
    rw [sum_add_distrib, ← mul_sum, ← card_eq_sum_ite (subset_univ heavy)] at h
    simp [hw, m] at h
    omega
  obtain ⟨g, hg⟩ := card_eq_one.mp hh
  have hm : m ⊆ grid g := (mem_filter.mp (show g ∈ heavy by simp [hg])).2
  have hd (a : Fin 15) (ha : a ∈ m) (b : Fin 15) (hb : b ∈ m) (hab : a ≠ b) :
      Disjoint (line a) (line b) := by
    by_contra hn
    have h := pair_grids a b hab
    rw [ite_eq_right hn] at h
    have hle := card_le_card (s := univ.filter fun g : Fin 10 => a ∈ grid g ∧ b ∈ grid g)
      (t := heavy) (by
        intro j hj
        obtain ⟨haj, hbj⟩ := (mem_filter.mp hj).2
        have hin : {a, b} ⊆ m ∩ grid j := by simp [insert_subset_iff, ha, hb, haj, hbj]
        have htwo := card_le_card hin
        simp [hab] at htwo
        by_contra hnj
        have hc := hcount j
        simp [hnj] at hc
        omega)
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (by change 0 < (support y).card; omega : 0 < m.card)
  obtain ⟨b, hb⟩ := ruling_cover g a (hm ha)
  refine ⟨(g, b), eq_of_subset_of_card_le ?_ ?_⟩
  · rw [hb]
    intro j hj
    by_cases h : a = j
    · simp [← h]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hm hj, hd a ha j hj h⟩)
  · simpa [m, hw] using (ruling_facts (g, b)).1.le

private theorem ruling_counts (r : Fin 10 × Bool) (g : Fin 10) :
    (ruling r ∩ grid g).card = if g = r.1 then 3 else 1 := by
  obtain ⟨hc, hs, hd⟩ := ruling_facts r
  have hsame : (ruling r ∩ grid r.1).card = 3 := by rw [inter_eq_left.mpr hs, hc]
  have hle (j : Fin 10) : (ruling r ∩ grid j).card ≤ if j = r.1 then 3 else 1 := by
    by_cases hj : j = r.1
    · simp [hj, hsame]
    · rw [ite_eq_right hj]
      by_contra! hbad
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hbad
      have hp := pair_grids a b hab
      rw [ite_eq_left (hd a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 hab)] at hp
      have hsub : {j, r.1} ⊆ univ.filter (fun k => a ∈ grid k ∧ b ∈ grid k) := by
        simp [insert_subset_iff, (mem_inter.mp ha).2, (mem_inter.mp hb).2,
          hs (mem_inter.mp ha).1, hs (mem_inter.mp hb).1]
      have htwo := card_le_card hsub
      simp [hj] at htwo
      omega
  have htotal := sum_grid_counts (ruling r)
  rw [hc] at htotal
  have htarget : (∑ j : Fin 10, (if j = r.1 then 3 else 1 : ℕ)) = 12 := by
    have he (j : Fin 10) : (if j = r.1 then 3 else 1 : ℕ) = 1 + if j = r.1 then 2 else 0 := by
      split <;> rfl
    simp [he, sum_add_distrib, sum_ite_eq']
  apply le_antisymm (hle g)
  by_contra! hbad
  have hlt := sum_lt_sum (fun j _ => hle j) ⟨g, mem_univ _, hbad⟩
  rw [htotal, htarget] at hlt
  omega

private theorem ruling_odd (r : Fin 10 × Bool) : GridOdd (indicator (ruling r)) := by
  funext g
  rw [parity_count, ruling_counts]
  split <;> decide

private theorem ruling_injective : Function.Injective ruling := by
  intro r q he
  have hh := ruling_counts q r.1
  rw [← he, ruling_counts, ite_eq_left rfl] at hh
  have h : r.1 = q.1 := by by_contra hn; simp [hn] at hh
  obtain ⟨g, b⟩ := r
  obtain ⟨j, c⟩ := q
  change g = j at h
  subst j
  have hdiff : ∀ g : Fin 10, ruling (g, true) ≠ ruling (g, false) := by decide
  cases b <;> cases c <;> first | rfl | exact (hdiff _ he).elim | exact (hdiff _ he.symm).elim

/-- Optimal assignments attain exactly the grid rulings and occur with uniform multiplicity. -/
private theorem optimal_assignments (s : Bits 15) (hs : GridOdd s) :
    (∀ x, 3 ≤ (support (mismatch s x)).card) ∧
    (∀ x, (support (mismatch s x)).card = 3 ↔ ∃ r, support (mismatch s x) = ruling r) ∧
    Function.Injective ruling ∧
    (∀ r, Nat.card {x // support (mismatch s x) = ruling r} = 32) ∧
    Nat.card {x // (support (mismatch s x)).card = 3} = 640 := by
  have hodd (x : Bits 15) : GridOdd (mismatch s x) := (mismatch_grid s x).trans hs
  have hiff (x : Bits 15) : (support (mismatch s x)).card = 3 ↔
      ∃ r, support (mismatch s x) = ruling r :=
    ⟨triple_is_ruling (hodd x), fun ⟨r, hr⟩ => hr ▸ (ruling_facts r).1⟩
  have hf (x : Bits 15) (r : Fin 10 × Bool) :
      support (mismatch s x) = ruling r ↔ mismatch s x = indicator (ruling r) :=
    ⟨fun h => by rw [← h, indicator_support], fun h => by rw [h, support_indicator]⟩
  have fibers (r : Fin 10 × Bool) : Nat.card {x // support (mismatch s x) = ruling r} = 32 :=
    (Nat.card_congr (Equiv.subtypeEquivRight (fun x => hf x r))).trans
      ((attainable_syndromes s hs).2.2 _ (ruling_odd r))
  refine ⟨fun x => lower_bound (hodd x), hiff, ruling_injective, fibers, ?_⟩
  classical
  let e : {x // (support (mismatch s x)).card = 3} ≃
      Σ r : Fin 10 × Bool, {x // support (mismatch s x) = ruling r} :=
    { toFun := fun x =>
        ⟨Classical.choose ((hiff x).mp x.property),
          x, Classical.choose_spec ((hiff x).mp x.property)⟩
      invFun := fun p => ⟨p.2, (hiff p.2).mpr ⟨p.1, p.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨r, x, hx⟩ => by
        apply Sigma.subtype_ext
        · exact ruling_injective ((Classical.choose_spec
            ((hiff x).mp ((hiff x).mpr ⟨r, hx⟩))).symm.trans hx)
        · rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [fibers]
  decide

section Pauli

open LinearDoilyNegativeLineParity

abbrev PauliLabel := Fin 2 → ZMod 2 × ZMod 2

/-- Labels of the five edges incident to vertex 5. They correspond to XI, YI, ZX, ZY, ZZ. -/
private def starLabel : Fin 6 → PauliLabel :=
  ![![(1, 0), (0, 0)], ![(1, 1), (0, 0)], ![(0, 1), (1, 0)],
    ![(0, 1), (1, 1)], ![(0, 1), (0, 1)], 0]

/-- The label of an edge is the sum of its endpoint labels. -/
def pauliPoint (p : Fin 15) : PauliLabel := ∑ v ∈ edge p, starLabel v

/-- A matching identified with the corresponding set of Pauli labels. -/
def pauliLine (l : Fin 15) : Finset PauliLabel := (line l).image pauliPoint

/-- The indices of the three negative contexts in the canonical two-qubit model. -/
def pauliSign : Bits 15 := indicator {4, 6, 10}

private def firstPoint : Fin 15 → Fin 15 :=
  ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4]

private def secondPoint : Fin 15 → Fin 15 :=
  ![9, 10, 11, 6, 7, 8, 5, 7, 8, 5, 6, 8, 5, 6, 7]

private theorem pauli_triple : ∀ l,
    let u := pauliPoint (firstPoint l)
    let v := pauliPoint (secondPoint l)
    pauliLine l = {u, v, u + v} ∧ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ B u v = 0 := by
  decide +kernel

private theorem pauli_point_cover : ∀ u : PauliLabel, u ≠ 0 ↔ ∃ p, pauliPoint p = u := by
  decide +kernel

private theorem pauli_pair_cover : ∀ a b : Fin 15, a ≠ b →
    B (pauliPoint a) (pauliPoint b) = 0 →
      ∃ l, pauliLine l = {pauliPoint a, pauliPoint b, pauliPoint a + pauliPoint b} := by
  decide +kernel

private theorem pauli_line_orthogonal : ∀ l a b : Fin 15,
    a ∈ line l → b ∈ line l → B (pauliPoint a) (pauliPoint b) = 0 := by
  decide +kernel

private theorem pauli_exponent : ∀ l,
    (∑ q : Fin 2, localExponent (pauliPoint (firstPoint l) q) (pauliPoint (secondPoint l) q)) =
      (2 * (pauliSign l).val : ZMod 4) := by
  decide +kernel

/-- Sylvester incidence and the literal canonical Pauli matrix signs for two qubits. -/
def CanonicalPauli : Prop :=
    Function.Injective pauliPoint ∧
    (∀ u : PauliLabel, u ≠ 0 ↔ ∃ p, pauliPoint p = u) ∧
    (∀ a b, a ≠ b → (B (pauliPoint a) (pauliPoint b) = 0 ↔ Disjoint (edge a) (edge b))) ∧
    (∀ u v : PauliLabel, u ≠ 0 → v ≠ 0 → u ≠ v →
      (B u v = 0 ↔ ∃ l, pauliLine l = {u, v, u + v})) ∧
    (∀ l, lineProduct (pauliLine l) =
      ((-1 : ℂ) ^ (pauliSign l).val) • (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) ∧
    GridOdd pauliSign

private theorem canonical_pauli : CanonicalPauli := by
  refine ⟨by decide +kernel, pauli_point_cover, by decide +kernel,
    ?_, ?_, by unfold GridOdd; decide +kernel⟩
  · intro u v hu hv hne
    constructor
    · obtain ⟨a, rfl⟩ := (pauli_point_cover u).mp hu
      obtain ⟨b, rfl⟩ := (pauli_point_cover v).mp hv
      exact pauli_pair_cover a b (fun h => hne (congrArg pauliPoint h))
    · rintro ⟨l, hl⟩
      have hu' : u ∈ pauliLine l := by simp [hl]
      have hv' : v ∈ pauliLine l := by simp [hl]
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hu'
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hv'
      exact pauli_line_orthogonal l a b ha hb
  · intro l
    let u := pauliPoint (firstPoint l)
    let v := pauliPoint (secondPoint l)
    obtain ⟨hl, hu, hv, hne, hB⟩ := pauli_triple l
    change pauliLine l = {u, v, u + v} at hl
    rw [hl, lineProduct_triple _ _ hu hv hne hB]
    have hp := pauli_exponent l
    rw [Fin.sum_univ_two] at hp
    unfold phase
    rw [Fin.prod_univ_two, ← AddChar.map_add_eq_mul, hp]
    have hz : (2 * (pauliSign l).val : ZMod 4) = ((2 * (pauliSign l).val : ℕ) : ZMod 4) := by
      push_cast
      rfl
    rw [hz, AddChar.zmodChar_apply', pow_mul, Complex.I_sq]

end Pauli

/-- The exact syndrome and optimizer counts for a discrepancy map. -/
structure AssignmentProfile (f : Bits 15 → Bits 15) : Prop where
  syndrome_count : Nat.card {y // GridOdd y} = 1024
  syndrome_iff : ∀ y, (∃ x, f x = y) ↔ GridOdd y
  syndrome_fiber : ∀ y, GridOdd y → Nat.card {x // f x = y} = 32
  minimum_bound : ∀ x, 3 ≤ (support (f x)).card
  optimum_iff : ∀ x, (support (f x)).card = 3 ↔ ∃ r, support (f x) = ruling r
  optimum_fiber : ∀ r, Nat.card {x // support (f x) = ruling r} = 32
  optimum_count : Nat.card {x // (support (f x)).card = 3} = 640

/-- The geometric model, its physical signs and the classification at sign vector `s`. -/
structure Classification (s : Bits 15) (f : Bits 15 → Bits 15) : Prop where
  geometry : SylvesterGeometry
  incidence : IncidenceExact
  pauli : CanonicalPauli
  ruling_geometry : ∀ r : Fin 10 × Bool, (ruling r).card = 3 ∧ ruling r ⊆ grid r.1 ∧
    (∀ a ∈ ruling r, ∀ b ∈ ruling r, a ≠ b → Disjoint (line a) (line b))
  ruling_labels : Function.Injective ruling
  ruling_count : Nat.card (Set.range ruling) = 20
  gauge : ∀ x t, mismatch (s + A t) (x + t) = f x
  assignments : GridOdd s → AssignmentProfile f

/-- Complete classification for the single labeled doily. -/
theorem result (s : Bits 15) : Classification s (mismatch s) where
  geometry := sylvester
  incidence := incidence_exact
  pauli := canonical_pauli
  ruling_geometry := ruling_facts
  ruling_labels := ruling_injective
  ruling_count :=
    (Nat.card_congr (Equiv.ofInjective ruling ruling_injective).symm).trans
      (by simp [Nat.card_eq_fintype_card])
  gauge := sign_gauge s
  assignments hs := by
    obtain ⟨hc, ha, hf⟩ := attainable_syndromes s hs
    obtain ⟨hl, ho, _, hr, ht⟩ := optimal_assignments s hs
    exact ⟨hc, ha, hf, hl, ho, hr, ht⟩

end D5.S3.Quantum.Contextuality.DoilyOptimalAssignments
