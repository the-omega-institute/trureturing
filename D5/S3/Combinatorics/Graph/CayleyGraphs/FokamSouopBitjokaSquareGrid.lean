/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Least order of a finite abelian Cayley host of an induced square grid. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridAffine
import D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridSmallHosts
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Fokam Souop and Bitjoka proved cyclic attainment in Proposition 4.4 and reported the
values at sides three and four. The universal lower bound settles Problem 6 for the
remaining sides at least five (arXiv:2611.38607v1).
-/

namespace CayleyGridUpperBound

open SimpleGraph

private abbrev grid (r : ℕ) : SimpleGraph (Fin r × Fin r) :=
  (pathGraph r).boxProd (pathGraph r)

private abbrev modulus (r : ℕ) : ℕ := r * (r + 2)

/-- The integer labels, before reduction modulo the host order. -/
private def integerLabel (r : ℕ) (p : Fin r × Fin r) : ℤ :=
  p.1.val + ((r : ℤ) + 1) * p.2.val

/-- The authors' labels in the cyclic host. -/
private def label (r : ℕ) (p : Fin r × Fin r) : ZMod (modulus r) :=
  (integerLabel r p : ZMod (modulus r))

/-- The four signed steps. -/
private def connectionSet (r : ℕ) : Finset (ZMod (modulus r)) :=
  {1, -1, (r : ZMod (modulus r)) + 1, -((r : ZMod (modulus r)) + 1)}

variable {r : ℕ}

private theorem eq_zero_of_small_dvd {n x : ℤ}
    (hlo : -n < x) (hhi : x < n) (h : n ∣ x) : x = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
  omega

private theorem bounded_cast_eq {n : ℕ} {a b : ℤ}
    (hlo : -(n : ℤ) < b - a) (hhi : b - a < (n : ℤ))
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hz := eq_zero_of_small_dvd hlo hhi
    ((ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp h)
  omega

/-- Signed differences of the grid digits are smaller than the base.
A prescribed difference with first digit in {-1,0,1} determines both digits. -/
private theorem digits_unique (hr : 3 ≤ r) {x y a b : ℤ}
    (hxlo : -(r : ℤ) < x) (hxhi : x < r)
    (halo : -1 ≤ a) (hahi : a ≤ 1)
    (h : x + ((r : ℤ) + 1) * y = a + ((r : ℤ) + 1) * b) :
    x = a ∧ y = b := by
  have hd : ((r : ℤ) + 1) ∣ x - a := by
    refine ⟨b - y, ?_⟩
    linarith [h]
  have hz := eq_zero_of_small_dvd (n := (r : ℤ) + 1)
    (x := x - a) (by omega) (by omega) hd
  have hxa : x = a := by omega
  have hm : ((r : ℤ) + 1) * (y - b) = 0 := by
    rw [mul_sub]
    linarith
  exact ⟨hxa, by
    rcases mul_eq_zero.mp hm with hbad | hgood
    · omega
    · omega⟩

private theorem difference_bounds (hr : 3 ≤ r) (p q : Fin r × Fin r) :
    -(r : ℤ) * (r + 2) + (r + 1) < integerLabel r q - integerLabel r p ∧
      integerLabel r q - integerLabel r p < (r : ℤ) * (r + 2) - (r + 1) := by
  have hp₁ := p.1.isLt
  have hp₂ := p.2.isLt
  have hq₁ := q.1.isLt
  have hq₂ := q.2.isLt
  have hpos : 0 ≤ (r : ℤ) + 1 := by omega
  have htop : (r : ℤ) + 1 ≥ (q.2.val : ℤ) - p.2.val + 2 := by omega
  have hbot : (r : ℤ) + 1 ≥ (p.2.val : ℤ) - q.2.val + 2 := by omega
  have hup := mul_le_mul_of_nonneg_left htop hpos
  have hdown := mul_le_mul_of_nonneg_left hbot hpos
  unfold integerLabel
  constructor <;> nlinarith

private theorem difference_expansion (p q : Fin r × Fin r) :
    integerLabel r q - integerLabel r p =
      ((q.1.val : ℤ) - p.1.val) + ((r : ℤ) + 1) * ((q.2.val : ℤ) - p.2.val) := by
  unfold integerLabel
  ring

private theorem cast_difference (p q : Fin r × Fin r) :
    ((integerLabel r q - integerLabel r p : ℤ) : ZMod (modulus r)) =
      label r q - label r p := by
  simp [label]

private theorem difference_digits (hr : 3 ≤ r) (p q : Fin r × Fin r)
    {a b : ℤ} (halo : -1 ≤ a) (hahi : a ≤ 1)
    (h : integerLabel r q - integerLabel r p = a + ((r : ℤ) + 1) * b) :
    ((q.1.val : ℤ) - p.1.val) = a ∧ ((q.2.val : ℤ) - p.2.val) = b := by
  have hp := p.1.isLt
  have hq := q.1.isLt
  rw [difference_expansion] at h
  exact digits_unique hr (by omega) (by omega) halo hahi h

private theorem difference_eq_of_cast (hr : 3 ≤ r) (p q : Fin r × Fin r)
    {d : ℤ} (hlo : -((r : ℤ) + 1) ≤ d) (hhi : d ≤ (r : ℤ) + 1)
    (h : label r q - label r p = (d : ZMod (modulus r))) :
    integerLabel r q - integerLabel r p = d := by
  obtain ⟨hl, hu⟩ := difference_bounds hr p q
  apply bounded_cast_eq (n := modulus r) _ _ ((cast_difference p q).trans h)
  · push_cast
    linarith
  · push_cast
    linarith

private theorem label_injective (hr : 3 ≤ r) : Function.Injective (label r) := by
  intro p q he
  have hd := difference_eq_of_cast hr p q (d := 0) (by omega) (by omega)
    (by rw [he, sub_self, Int.cast_zero])
  obtain ⟨hx, hy⟩ := difference_digits hr p q (a := 0) (b := 0)
    (by decide) (by decide) (by simpa using hd)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem connectionSet_neg (a : ZMod (modulus r)) (ha : a ∈ connectionSet r) :
    -a ∈ connectionSet r := by
  simp only [connectionSet, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl <;> simp

private theorem grid_adj_iff (p q : Fin r × Fin r) :
    (grid r).Adj p q ↔
      ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2) ∨
      ((p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) ∧ p.1 = q.1) := by
  simp only [grid, boxProd_adj, pathGraph_adj]

private theorem adj_iff_difference_mem (hr : 3 ≤ r) (p q : Fin r × Fin r) :
    (grid r).Adj p q ↔ label r q - label r p ∈ connectionSet r := by
  rw [grid_adj_iff]
  simp only [connectionSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have go {a b : ℤ} (ha : (q.1.val : ℤ) - p.1.val = a)
        (hb : (q.2.val : ℤ) - p.2.val = b) :
        label r q - label r p =
          ((a + ((r : ℤ) + 1) * b : ℤ) : ZMod (modulus r)) := by
      rw [← cast_difference, difference_expansion, ha, hb]
    rcases h with ⟨h | h, he⟩ | ⟨h | h, he⟩
    · have he' := congrArg Fin.val he
      exact Or.inl (by simpa using go (a := 1) (b := 0) (by omega) (by omega))
    · have he' := congrArg Fin.val he
      exact Or.inr (Or.inl (by simpa using go (a := -1) (b := 0) (by omega) (by omega)))
    · have he' := congrArg Fin.val he
      exact Or.inr (Or.inr (Or.inl (by simpa using go (a := 0) (b := 1) (by omega) (by omega))))
    · have he' := congrArg Fin.val he
      exact Or.inr (Or.inr (Or.inr (by simpa using go (a := 0) (b := -1) (by omega) (by omega))))
  · intro h
    have go {a b : ℤ} (ha : -1 ≤ a) (ha' : a ≤ 1)
        (hd : -((r : ℤ) + 1) ≤ a + ((r : ℤ) + 1) * b)
        (hd' : a + ((r : ℤ) + 1) * b ≤ (r : ℤ) + 1)
        (he : label r q - label r p =
          ((a + ((r : ℤ) + 1) * b : ℤ) : ZMod (modulus r))) :=
      difference_digits hr p q ha ha' (difference_eq_of_cast hr p q hd hd' he)
    rcases h with h | h | h | h
    · obtain ⟨hx, hy⟩ := go (a := 1) (b := 0) (by decide) (by decide)
        (by simp; omega) (by simp) (by simpa using h)
      exact Or.inl ⟨Or.inl (by omega), Fin.ext (by omega)⟩
    · obtain ⟨hx, hy⟩ := go (a := -1) (b := 0) (by decide) (by decide)
        (by simp) (by simp; omega) (by simpa using h)
      exact Or.inl ⟨Or.inr (by omega), Fin.ext (by omega)⟩
    · obtain ⟨hx, hy⟩ := go (a := 0) (b := 1) (by decide) (by decide)
        (by simp; omega) (by simp) (by simpa using h)
      exact Or.inr ⟨Or.inl (by omega), Fin.ext (by omega)⟩
    · obtain ⟨hx, hy⟩ := go (a := 0) (b := -1) (by decide) (by decide)
        (by simp) (by simp; omega) (by simpa using h)
      exact Or.inr ⟨Or.inr (by omega), Fin.ext (by omega)⟩

private theorem connectionSet_zero_not_mem (hr : 3 ≤ r) :
    (0 : ZMod (modulus r)) ∉ connectionSet r := by
  let p : Fin r × Fin r := (⟨0, by omega⟩, ⟨0, by omega⟩)
  intro h
  have hh : label r p - label r p ∈ connectionSet r := by simpa using h
  exact (grid r).irrefl ((adj_iff_difference_mem hr p p).mpr hh)

/-- The induced embedding into the cyclic Cayley host of order r(r+2). -/
private def embedding (hr : 3 ≤ r) :
    (grid r).Embedding (addCayley (connectionSet r : Set (ZMod (modulus r)))) where
  toFun := label r
  inj' := label_injective hr
  map_rel_iff' := by
    intro p q
    change (addCayley (connectionSet r : Set (ZMod (modulus r)))).Adj
      (label r p) (label r q) ↔ (grid r).Adj p q
    rw [addCayley_adj, adj_iff_difference_mem hr]
    simp only [add_comm (-(label r p)), add_comm (-(label r q)), ← sub_eq_add_neg,
      Finset.mem_coe]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · have hneg := connectionSet_neg _ h
        rwa [neg_sub] at hneg
    · intro h
      refine ⟨?_, Or.inl h⟩
      intro he
      rw [he, sub_self] at h
      exact connectionSet_zero_not_mem hr h

end CayleyGridUpperBound

namespace CayleyGrid

open SimpleGraph

/-- Every finite abelian Cayley host of an induced square grid of side at least
four has order at least `r * (r + 2)`. The connection set is symmetric and
excludes zero. -/
private theorem natCard_ge_of_grid_embedding {A : Type*} [AddCommGroup A] [Finite A]
    {r : ℕ} (hr : 4 ≤ r) {S : Finset A} (hzero : (0 : A) ∉ S)
    (hneg : ∀ x ∈ S, -x ∈ S)
    (f : (pathGraph r).boxProd (pathGraph r) ↪g SimpleGraph.addCayley (S : Set A)) :
    r * (r + 2) ≤ Nat.card A := by
  classical
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card]
  by_contra! hsmall
  have hregular := CayleyGridDegree.cayley_regular S hzero hneg
  by_cases hfour : r = 4
  · subst r
    have hdegree := (CayleyGridDegree.small_regular_host_four f hregular hsmall).2
    exact hsmall.not_ge (card_ge_of_degree_four hr hzero hneg hdegree f)
  · rcases CayleyGridDegree.small_regular_host (by omega) f hregular hsmall with
      hdegree | ⟨rfl, horder, hdegree⟩
    · exact hsmall.not_ge (card_ge_of_degree_four hr hzero hneg hdegree f)
    · exact CayleyGridSearch.no_grid_embedding_order34 A
        (by rwa [Nat.card_eq_fintype_card]) S hdegree hzero hneg ⟨f⟩

end CayleyGrid

open SimpleGraph

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaSquareGrid

private abbrev grid (r : ℕ) : SimpleGraph (Fin r × Fin r) :=
  (pathGraph r).boxProd (pathGraph r)

/-- The lower bound for every finite abelian host, using a connection set. -/
private theorem universal_lower_set {A : Type*} [AddCommGroup A] [Finite A]
    {r : ℕ} (hr : 3 ≤ r) {S : Set A} (hzero : (0 : A) ∉ S)
    (hneg : ∀ x ∈ S, -x ∈ S)
    (f : grid r ↪g addCayley S) :
    r * (r + 2) ≤ Nat.card A := by
  by_cases hr3 : r = 3
  · subst r
    exact CayleyGridThree.side_three_lower_bound_set S hzero hneg f
  · have hr4 : 4 ≤ r := by omega
    let hFinite := Set.toFinite S
    let T := hFinite.toFinset
    have hMem (x : A) : x ∈ T ↔ x ∈ S := hFinite.mem_toFinset
    have hSet : (T : Set A) = S := Set.ext hMem
    have hzeroT : (0 : A) ∉ T := fun h => hzero ((hMem 0).mp h)
    have hnegT (x : A) (hx : x ∈ T) : -x ∈ T :=
      (hMem (-x)).mpr (hneg x ((hMem x).mp hx))
    exact CayleyGrid.natCard_ge_of_grid_embedding hr4 hzeroT hnegT (hSet.symm ▸ f)

/-- The cyclic construction attains order `r * (r + 2)`. -/
private theorem cyclic_upper_witness {r : ℕ} (hr : 3 ≤ r) :
    ∃ S : Set (ZMod (r * (r + 2))),
      (0 : ZMod (r * (r + 2))) ∉ S ∧
      (∀ x ∈ S, -x ∈ S) ∧
      Nonempty (grid r ↪g addCayley S) ∧
      Nat.card (ZMod (r * (r + 2))) = r * (r + 2) := by
  let : NeZero (r * (r + 2)) := ⟨by positivity⟩
  refine ⟨(CayleyGridUpperBound.connectionSet r : Set (ZMod (r * (r + 2)))),
    CayleyGridUpperBound.connectionSet_zero_not_mem hr, ?_,
    ⟨CayleyGridUpperBound.embedding hr⟩, ?_⟩
  · exact fun x hx => CayleyGridUpperBound.connectionSet_neg x hx
  · rw [Nat.card_eq_fintype_card, ZMod.card]

/-- The order attained by the cyclic square-grid construction. -/
def hostOrder (r : ℕ) : ℕ := r * (r + 2)

/-- Problem 6 as an attained upper bound and a universal lower bound. -/
theorem result (r : ℕ) (hr : 3 ≤ r) :
    (∃ S : Set (ZMod (r * (r + 2))),
      (0 : ZMod (r * (r + 2))) ∉ S ∧
      (∀ x ∈ S, -x ∈ S) ∧
      Nonempty ((pathGraph r).boxProd (pathGraph r) ↪g addCayley S) ∧
      Nat.card (ZMod (r * (r + 2))) = r * (r + 2)) ∧
    (∀ (A : Type*) [AddCommGroup A] [Finite A] (S : Set A),
      (0 : A) ∉ S →
      (∀ x ∈ S, -x ∈ S) →
      Nonempty ((pathGraph r).boxProd (pathGraph r) ↪g addCayley S) →
      hostOrder r ≤ Nat.card A) := by
  refine ⟨cyclic_upper_witness hr, ?_⟩
  rintro A _ _ S hzero hneg ⟨f⟩
  exact universal_lower_set hr hzero hneg f

end D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaSquareGrid
