/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Edge-boundary constraints for regular hosts of induced square grids. -/

import D5.S3.Combinatorics.Graph.Products.CayleyIndependence
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
Counting darts across the boundary of an induced square grid reduces the possible
orders and degrees of smaller regular hosts.
-/

namespace CayleyGridDegree

open SimpleGraph Finset
open scoped BigOperators Classical

/-- The square grid on two copies of the path on `r` vertices. -/
abbrev grid (r : ℕ) : SimpleGraph (Fin r × Fin r) :=
  (pathGraph r).boxProd (pathGraph r)

section Boundary

variable {U V : Type*} [Fintype U] [Fintype V]
variable {G : SimpleGraph U} {H : SimpleGraph V}
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Each crossing edge is represented once, oriented from the chosen set outwards. -/
noncomputable def boundaryDarts (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : Finset V) : Finset H.Dart :=
  univ.filter fun e => e.fst ∈ s ∧ e.snd ∉ s

private theorem card_darts_fst_mem {d : ℕ}
    (hH : H.IsRegularOfDegree d) (s : Finset V) :
    (univ.filter fun e : H.Dart => e.fst ∈ s).card = s.card * d := by
  let darts := univ.filter fun e : H.Dart => e.fst ∈ s
  have hMaps : Set.MapsTo (fun e : H.Dart => e.fst) ↑darts ↑s := by
    intro e he
    exact (mem_filter.mp (mem_coe.mp he)).2
  calc
    _ = ∑ v ∈ s, (darts.filter fun e => e.fst = v).card :=
      card_eq_sum_card_fiberwise hMaps
    _ = ∑ v ∈ s, (univ.filter fun e : H.Dart => e.fst = v).card := by
      apply sum_congr rfl
      intro v hv
      congr 1
      ext e
      simp +contextual [darts, hv]
    _ = s.card * d := by simp [H.dart_fst_fiber_card_eq_degree, hH.degree_eq]

/-- The boundary plus the internal oriented edges accounts for the full degree sum
on the image. Reversal bounds the boundary by the exterior degree sum. -/
private theorem regular_boundary_count (f : G ↪g H) {d : ℕ} (hH : H.IsRegularOfDegree d) :
    let s := (univ : Finset U).map f.toEmbedding
    (boundaryDarts H s).card + Fintype.card G.Dart = Fintype.card U * d ∧
      (boundaryDarts H s).card ≤ (Fintype.card V - Fintype.card U) * d := by
  dsimp only
  let s := (univ : Finset U).map f.toEmbedding
  let tails := univ.filter fun e : H.Dart => e.fst ∈ s
  let heads := univ.filter fun e : H.Dart => e.snd ∈ s
  have hs (v : V) : v ∈ s ↔ ∃ u, f u = v := by
    simp [s]
  have hInternal : Fintype.card G.Dart = (tails ∩ heads).card := by
    rw [← card_univ]
    apply card_bij (fun e _ => f.toHom.mapDart e)
    · intro e _
      simp [tails, heads, Hom.mapDart_apply, hs]
    · intro e _ e' _ he
      apply Dart.ext
      exact Prod.ext (f.injective (congrArg (fun e : H.Dart => e.fst) he))
        (f.injective (congrArg (fun e : H.Dart => e.snd) he))
    · intro e he
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ :
          (∃ u, f u = e.fst) ∧ (∃ v, f v = e.snd) := by
        simpa [tails, heads, hs] using he
      have huv : G.Adj u v := f.map_adj_iff.mp (hu ▸ hv ▸ e.adj)
      refine ⟨⟨(u, v), huv⟩, mem_univ _, Dart.ext _ _ ?_⟩
      exact Prod.ext hu hv
  have hBoundary : boundaryDarts H s = tails \ heads := by
    ext e
    simp [boundaryDarts, tails, heads]
  have hCardS : s.card = Fintype.card U := by simp [s]
  change (boundaryDarts H s).card + Fintype.card G.Dart = Fintype.card U * d ∧ _
  constructor
  · rw [hBoundary, hInternal, card_sdiff_add_card_inter,
      card_darts_fst_mem hH s, hCardS]
  · calc
      _ ≤ (univ.filter fun e : H.Dart => e.fst ∈ sᶜ).card := by
        apply card_le_card_of_injOn Dart.symm _ Dart.symm_involutive.injective.injOn
        intro e he
        simpa [boundaryDarts, Dart.symm] using
          (show e.snd ∉ s from (mem_filter.mp he).2.2)
      _ = (Fintype.card V - Fintype.card U) * d := by
        rw [card_darts_fst_mem hH, card_compl, hCardS]

end Boundary

private def pathNeighbors {r : ℕ} (i : Fin r) : Finset (Fin r) :=
  (if h : 0 < i.val then {⟨i.val - 1, by omega⟩} else ∅) ∪
    (if h : i.val + 1 < r then {⟨i.val + 1, h⟩} else ∅)

private theorem path_degree {r : ℕ} (i : Fin r) :
    (pathGraph r).degree i =
      (if i.val = 0 then 0 else 1) + (if i.val + 1 = r then 0 else 1) := by
  have hNeighbors : (pathGraph r).neighborFinset i = pathNeighbors i := by
    ext j
    rw [mem_neighborFinset, pathGraph_adj, pathNeighbors]
    split_ifs <;> (try simp_all [Fin.ext_iff]) <;> omega
  rw [degree, hNeighbors, pathNeighbors]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

private theorem path_degree_sum (r : ℕ) (hr : 0 < r) :
    (∑ i : Fin r, (pathGraph r).degree i) = 2 * (r - 1) := by
  let first : Fin r := ⟨0, hr⟩
  let last : Fin r := ⟨r - 1, by omega⟩
  have hFirst (i : Fin r) : i.val = 0 ↔ first = i := by
    simp [first, Fin.ext_iff, eq_comm]
  have hLast (i : Fin r) : i.val + 1 = r ↔ last = i := by
    simp only [last, Fin.ext_iff]
    omega
  simp_rw [path_degree, hFirst, hLast]
  have hsum (a : Fin r) : (∑ i : Fin r, if a = i then (0 : ℕ) else 1) = r - 1 := by
    have hfilter : (univ.filter fun i : Fin r => a = i) = {a} := by
      ext i
      simp [eq_comm]
    have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
      (fun i => a = i)
    simp only [hfilter, card_singleton, card_univ, Fintype.card_fin] at hcard
    rw [show (∑ i : Fin r, if a = i then (0 : ℕ) else 1) =
        ∑ i : Fin r, if ¬ a = i then (1 : ℕ) else 0 by
      apply sum_congr rfl
      intro i _
      by_cases h : a = i <;> simp [h]]
    rw [← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    omega
  rw [sum_add_distrib, hsum, hsum]
  omega

/-- The grid has two oriented edges for each of its `2 * r * (r - 1)` edges. -/
private theorem grid_dart_card (r : ℕ) (hr : 0 < r) :
    Fintype.card (grid r).Dart = 4 * r * (r - 1) := by
  rw [dart_card_eq_sum_degrees, Fintype.sum_prod_type]
  simp_rw [grid, degree_boxProd]
  have hRow (i : Fin r) :
      (∑ j : Fin r, ((pathGraph r).degree i + (pathGraph r).degree j)) =
        r * (pathGraph r).degree i + 2 * (r - 1) := by
    rw [sum_add_distrib, path_degree_sum r hr]
    simp
  simp_rw [hRow]
  rw [sum_add_distrib, ← Finset.mul_sum, path_degree_sum r hr]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- A finite regular host of a square grid of side at least three has degree at least
four, by the four neighbors of the vertex at coordinates `(1, 1)`. -/
private theorem four_le_degree {r d : ℕ} (hr : 3 ≤ r)
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (f : grid r ↪g H) (hH : H.IsRegularOfDegree d) : 4 ≤ d := by
  let i : Fin r := ⟨1, by omega⟩
  let v : Fin r × Fin r := (i, i)
  have hv : (grid r).degree v = 4 := by
    have hi : i.val + 1 ≠ r := by dsimp [i]; omega
    simp [grid, v, degree_boxProd, path_degree, hi, i]
  have hle : (grid r).degree v ≤ H.degree (f v) := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective
      (fun w : (grid r).neighborSet v => (⟨f w, f.map_adj_iff.mpr w.property⟩ :
        H.neighborSet (f v)))
      (fun a b h => Subtype.ext (f.injective (congrArg Subtype.val h)))
  rwa [hv, hH.degree_eq] at hle

/-- The exact boundary upper bound, stated without truncated subtraction. -/
private theorem grid_boundary_bound {r d : ℕ} (hr : 0 < r)
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (f : grid r ↪g H) (hH : H.IsRegularOfDegree d) :
    2 * r^2 * d ≤ Fintype.card V * d + 4 * r * (r - 1) := by
  obtain ⟨hCount, hCap⟩ := regular_boundary_count f hH
  have hOrder : r^2 ≤ Fintype.card V := by
    simpa [Fintype.card_prod, pow_two] using Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_prod, Fintype.card_fin, ← pow_two, grid_dart_card r hr] at hCount hCap
  have hSplit : (Fintype.card V - r^2) * d + r^2 * d = Fintype.card V * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hOrder]
  rw [Nat.mul_assoc]
  omega

section Cayley

variable {A : Type*} [AddCommGroup A]

/-- Translation by a vertex bijects its neighbors with the connection set. -/
theorem cayley_regular [Fintype A] (S : Finset A) (hzero : 0 ∉ S)
    (hneg : ∀ a ∈ S, -a ∈ S) :
    (addCayley (S : Set A)).IsRegularOfDegree S.card := by
  intro x
  rw [← card_neighborSet_eq_degree]
  calc
    _ = Fintype.card {y // y ∈ S} :=
      Fintype.card_congr ((Equiv.subRight x).subtypeEquiv
        (p := fun y => (addCayley (S : Set A)).Adj x y)
        (q := fun y => y ∈ S)
        (CayleySquare.cayley_adj_iff (S : Set A) hzero hneg x))
    _ = S.card := Fintype.card_coe S

end Cayley

/-- Above side five, degree at least five forces the target order. At side five the
only smaller order and degree allowed by the boundary bound are 34 and 5. -/
private theorem small_host_of_five_le_degree {r N d : ℕ} (hr : 5 ≤ r) (hd : 5 ≤ d)
    (hN : N < r * (r + 2)) (hBoundary : 2 * r^2 * d ≤ N * d + 4 * r * (r - 1)) :
    r = 5 ∧ N = 34 ∧ d = 5 := by
  have hr5 : r = 5 := by
    by_contra hne
    have hr6 : 6 ≤ r := by omega
    have hScale : 4 * (r - 1) ≤ (r - 2) * d := by
      calc
        _ ≤ (r - 2) * 5 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hd
    have hTarget : r * (r + 2) * d + 4 * r * (r - 1) ≤ 2 * r^2 * d := by
      calc
        _ ≤ r * (r + 2) * d + r * ((r - 2) * d) := by
          rw [show 4 * r * (r - 1) = r * (4 * (r - 1)) by ring]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hScale) _
        _ = ((r + 2) + (r - 2)) * r * d := by ring
        _ = 2 * r^2 * d := by rw [show (r + 2) + (r - 2) = 2 * r by omega]; ring
    have hStrict := Nat.mul_lt_mul_of_pos_right hN (show 0 < d by omega)
    omega
  subst r
  have hMax := Nat.mul_le_mul_right d (show N ≤ 34 by omega)
  have hd5 : d = 5 := by omega
  subst d
  exact ⟨rfl, by omega, rfl⟩

/-- For side four, a smaller order lies in `[20,23]`. The only numerical case
with degree above four is order 23 and degree 5. -/
private theorem small_host_four_range {N d : ℕ} (hd : 4 ≤ d) (hN : N < 24)
    (hBoundary : 2 * 4^2 * d ≤ N * d + 4 * 4 * (4 - 1)) :
    20 ≤ N ∧ (d = 4 ∨ (N = 23 ∧ d = 5)) := by
  constructor
  · by_contra h
    have hMax := Nat.mul_le_mul_right d (show N ≤ 19 by omega)
    omega
  · by_cases hd4 : d = 4
    · exact Or.inl hd4
    · have hMax := Nat.mul_le_mul_right d (show N ≤ 23 by omega)
      have hd5 : d = 5 := by omega
      subst d
      exact Or.inr ⟨by omega, rfl⟩

/-- The full numerical range for a regular host of the side-three grid below order 15. -/
private theorem small_host_three_range {N d : ℕ} (hd : 4 ≤ d) (hN : N < 15)
    (hBoundary : 2 * 3^2 * d ≤ N * d + 4 * 3 * (3 - 1)) :
    (N = 12 ∧ d = 4) ∨ (N = 13 ∧ d = 4) ∨ (N = 14 ∧ 4 ≤ d ∧ d ≤ 6) := by
  have hLower : 12 ≤ N := by
    by_contra h
    have hMax := Nat.mul_le_mul_right d (show N ≤ 11 by omega)
    omega
  interval_cases N <;> omega

section SmallRegularHosts

variable {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
variable {d : ℕ}

/-- Below the proposed bound at side at least five, either use the degree-four
branch or the single order-34, degree-five check at side five. -/
theorem small_regular_host {r : ℕ} (hr : 5 ≤ r) (f : grid r ↪g H)
    (hH : H.IsRegularOfDegree d) (hN : Fintype.card V < r * (r + 2)) :
    d = 4 ∨ (r = 5 ∧ Fintype.card V = 34 ∧ d = 5) := by
  have hd := four_le_degree (by omega) f hH
  by_cases h : d = 4
  · exact Or.inl h
  · exact Or.inr (small_host_of_five_le_degree hr (by omega) hN
      (grid_boundary_bound (by omega) f hH))

/-- At side four, handshaking excludes the odd order and odd degree pair `(23,5)`. -/
theorem small_regular_host_four (f : grid 4 ↪g H) (hH : H.IsRegularOfDegree d)
    (hN : Fintype.card V < 24) :
    20 ≤ Fintype.card V ∧ d = 4 := by
  obtain ⟨hLower, hCases⟩ :=
    small_host_four_range (four_le_degree (by decide) f hH) hN
      (grid_boundary_bound (by decide) f hH)
  refine ⟨hLower, ?_⟩
  rcases hCases with hd | ⟨hOrder, rfl⟩
  · exact hd
  · have hSum := H.sum_degrees_eq_twice_card_edges
    simp [hH.degree_eq, hOrder] at hSum
    omega

/-- At side three, all smaller regular hosts have one of the five listed order and
degree pairs. -/
theorem small_regular_host_three (f : grid 3 ↪g H) (hH : H.IsRegularOfDegree d)
    (hN : Fintype.card V < 15) :
    (Fintype.card V = 12 ∧ d = 4) ∨ (Fintype.card V = 13 ∧ d = 4) ∨
      (Fintype.card V = 14 ∧ 4 ≤ d ∧ d ≤ 6) :=
  small_host_three_range (four_le_degree (by decide) f hH) hN
    (grid_boundary_bound (by decide) f hH)

end SmallRegularHosts

end CayleyGridDegree
