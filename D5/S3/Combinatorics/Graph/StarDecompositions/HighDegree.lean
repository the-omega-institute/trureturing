/- GID: D5/S3/Combinatorics/Graph/StarDecompositions/HighDegree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarDecompositions/HighDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Half-degree rounding and induced-set bounds for high minimum degree. -/

import D5.S3.Combinatorics.Graph.StarDecompositions.Orientations
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Half-degree rounding and induced-set bounds for high minimum degree. -/

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem exists_largest {W : Type*} [DecidableEq W] (f : W → ℚ)
    (S : Finset W) (p : ℕ) (hp : p ≤ S.card) :
    ∃ U ⊆ S, U.card = p ∧ ∀ u ∈ U, ∀ v ∈ S, v ∉ U → f v ≤ f u := by
  induction p generalizing S with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ p ih =>
    obtain ⟨a, ha, hmax⟩ := exists_max_image S f
      (card_pos.mp (Nat.zero_lt_of_lt hp))
    obtain ⟨U, hU, hcard, htop⟩ := ih (S.erase a) (by rw [card_erase_of_mem ha]; omega)
    have haU : a ∉ U := fun h => (mem_erase.mp (hU h)).1 rfl
    refine ⟨insert a U, ?_, by rw [card_insert_of_notMem haU, hcard], ?_⟩
    · exact insert_subset ha fun v hv => mem_of_mem_erase (hU hv)
    · intro u hu v hv hvU
      rcases mem_insert.mp hu with rfl | hu
      · exact hmax v hv
      · have hva : v ≠ a := fun h => hvU (mem_insert.mpr (Or.inl h))
        exact htop u hu v (mem_erase.mpr ⟨hva, hv⟩)
          (fun h => hvU (mem_insert_of_mem h))

private theorem exists_cutoff (f : V → ℚ) {K : ℚ} (hK : 0 ≤ K)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ K) (U : Finset V)
    (htop : ∀ u ∈ U, ∀ v ∉ U, f v ≤ f u) :
    ∃ z : ℚ, 0 ≤ z ∧ z ≤ K ∧ (∀ v ∈ U, z ≤ f v) ∧ (∀ v ∉ U, f v ≤ z) := by
  classical
  by_cases h : Uᶜ.Nonempty
  · obtain ⟨a, ha, hmax⟩ := exists_max_image Uᶜ f h
    exact ⟨f a, (hf a).1, (hf a).2, fun v hv => htop v hv a (mem_compl.mp ha),
      fun v hv => hmax v (mem_compl.mpr hv)⟩
  · exact ⟨0, le_rfl, hK, fun v _ => (hf v).1,
      fun v hv => (h ⟨v, mem_compl.mpr hv⟩).elim⟩

private theorem sum_rounded (l : V → ℕ) (U : Finset V) (k : ℕ) :
    (∑ v, (l v + if v ∈ U then k else 0)) = (∑ v, l v) + k * U.card := by
  rw [sum_add_distrib]
  congr 1
  rw [← sum_filter]
  simp [Nat.mul_comm]

/-- Round the half-degrees on two residue progressions. The common error interval
comes from selecting the largest fractional remainders, allowing ties. -/
private theorem exists_halfDegree_rounding (d : V → ℕ) (k m : ℕ) (hk : 0 < k)
    (hsum : (∑ v, d v) = 2 * m)
    (R : Finset V) (hR : R.card = m % k)
    (hd : ∀ v ∈ R, 2 * (k + 1) ≤ d v) :
    ∃ s : V → ℕ, (∑ v, s v) = m ∧ (∀ v, StarScore k (s v)) ∧
      ∃ z : ℚ, 0 ≤ z ∧ z ≤ k ∧
        ∀ v, -z ≤ (s v : ℚ) - (d v : ℚ) / 2 ∧
          (s v : ℚ) - (d v : ℚ) / 2 ≤ k - z := by
  classical
  let b (v : V) : ℕ := if v ∈ R then k + 1 else 0
  let q (v : V) : ℕ := (d v - 2 * b v) / (2 * k)
  let l (v : V) : ℕ := b v + k * q v
  let f (v : V) : ℚ := (d v : ℚ) / 2 - l v
  have hb (v : V) : 2 * b v ≤ d v := by
    by_cases h : v ∈ R
    · simpa [b, h] using hd v h
    · simp [b, h]
  have hdiv (v : V) :
      2 * l v + (d v - 2 * b v) % (2 * k) = d v := by
    dsimp [l, q]
    rw [Nat.mul_add, ← Nat.mul_assoc, add_assoc,
      add_comm (2 * k * ((d v - 2 * b v) / (2 * k))), Nat.mod_add_div]
    exact Nat.add_sub_of_le (hb v)
  have hf' (v : V) : f v = ((d v - 2 * b v) % (2 * k) : ℕ) / (2 : ℚ) := by
    have h : 2 * (l v : ℚ) + ((d v - 2 * b v) % (2 * k) : ℕ) = (d v : ℚ) := by
      exact_mod_cast hdiv v
    dsimp [f]
    linarith
  have hf (v : V) : 0 ≤ f v ∧ f v < k := by
    rw [hf']
    have h : ((d v - 2 * b v) % (2 * k) : ℕ) < 2 * k :=
      Nat.mod_lt _ (by omega)
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · have h' : (((d v - 2 * b v) % (2 * k) : ℕ) : ℚ) < 2 * (k : ℚ) := by exact_mod_cast h
      linarith
  have hsumf : ∑ v, f v = (m : ℚ) - ((∑ v, l v : ℕ) : ℚ) := by
    have hsum' : (∑ v, (d v : ℚ)) = 2 * (m : ℚ) := by exact_mod_cast hsum
    simp only [f, sum_sub_distrib, ← sum_div, ← Nat.cast_sum, hsum']
    ring
  have hlm : (∑ v, l v) ≤ m := by
    have hnp : 0 ≤ ∑ v, f v := sum_nonneg fun v _ => (hf v).1
    rw [hsumf] at hnp
    exact_mod_cast sub_nonneg.mp hnp
  have hl : (∑ v, l v) = R.card + k * (R.card + ∑ v, q v) := by
    simp only [l, b, sum_add_distrib, ← mul_sum]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
    rw [mul_add]
    ring
  have hq : R.card + ∑ v, q v ≤ m / k := by
    have hm := Nat.mod_add_div m k
    have hle : R.card + k * (R.card + ∑ v, q v) ≤ R.card + k * (m / k) := by
      rw [← hl, hR, hm]
      exact hlm
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hle) hk
  let p := m / k - (R.card + ∑ v, q v)
  have hp : (∑ v, l v) + k * p = m := by
    rw [hl, add_assoc, ← mul_add,
      Nat.add_sub_of_le hq, hR, Nat.mod_add_div]
  have hpV : p ≤ Fintype.card V := by
    have hle : ∑ v, f v ≤ (Fintype.card V : ℚ) * k := by
      calc
        ∑ v, f v ≤ ∑ _v : V, (k : ℚ) := sum_le_sum fun v _ => (hf v).2.le
        _ = _ := by simp
    rw [hsumf] at hle
    have hp' : ((∑ v, l v : ℕ) : ℚ) + (k : ℚ) * p = m := by exact_mod_cast hp
    have hmul : (k : ℚ) * p ≤ (k : ℚ) * Fintype.card V := by linarith [hle]
    have hk' : (0 : ℚ) < k := by exact_mod_cast hk
    exact_mod_cast le_of_mul_le_mul_left hmul hk'
  obtain ⟨U, _, hU, htop⟩ := exists_largest f univ p (by simpa using hpV)
  obtain ⟨z, hz, hzK, hup, hdown⟩ := exists_cutoff f (Nat.cast_nonneg k)
    (fun v => ⟨(hf v).1, (hf v).2.le⟩) U (fun u hu v hv => htop u hu v (mem_univ _) hv)
  let s (v : V) := l v + if v ∈ U then k else 0
  refine ⟨s, by rw [show (∑ v, s v) = _ from sum_rounded l U k, hU, hp], ?_,
    z, hz, hzK, ?_⟩
  · intro v
    let a := q v + if v ∈ U then 1 else 0
    have hs : s v = b v + a * k := by
      by_cases h : v ∈ U <;> simp [s, l, a, h, Nat.mul_add, Nat.mul_comm, Nat.add_assoc]
    by_cases h : v ∈ R
    · exact ⟨a, 1, by rw [hs]; simp [b, h, Nat.add_comm]⟩
    · exact ⟨a, 0, by rw [hs]; simp [b, h]⟩
  · intro v
    by_cases h : v ∈ U
    · have he : (s v : ℚ) - (d v : ℚ) / 2 = k - f v := by
        simp [s, h, f]
        ring
      rw [he]
      constructor <;> linarith [(hf v).2, hup v h]
    · have he : (s v : ℚ) - (d v : ℚ) / 2 = -f v := by
        simp [s, h, f]
      rw [he]
      constructor <;> linarith [(hf v).1, hdown v h]

end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Count crossing edges by their endpoint in the selected vertex set. -/
def cutSize (X : Finset V) : ℕ :=
  ∑ v ∈ X, ((G.neighborFinset v) ∩ Xᶜ).card

private theorem sum_degrees_eq_twice_induced_add_cut (X : Finset V) :
    (∑ v ∈ X, G.degree v) = 2 * (G.induce (X : Set V)).edgeFinset.card + cutSize G X := by
  have hInside :
      (∑ v ∈ X, (G.neighborFinset v ∩ X).card) =
        2 * (G.induce (X : Set V)).edgeFinset.card := by
    rw [← (G.induce (X : Set V)).sum_degrees_eq_twice_card_edges]
    rw [← sum_attach X]
    change (∑ v ∈ X.attach, (G.neighborFinset v.val ∩ X).card) = _
    rw [← Finset.univ_eq_attach]
    apply sum_congr rfl
    intro v _
    have hm := G.map_neighborFinset_induce (s := (X : Set V)) v
    -- The subtype map identifies the ambient neighbors in X.
    have hc := (congrArg Finset.card hm).symm
    simp only [Finset.toFinset_coe, card_map, SimpleGraph.card_neighborFinset_eq_degree] at hc
    refine hc.trans ?_
    simp only [← SimpleGraph.card_neighborSet_eq_degree]
    exact congrArg (@Fintype.card ((G.induce (X : Set V)).neighborSet v)) (Subsingleton.elim _ _)
  rw [← hInside, cutSize, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  have hout : (G.neighborFinset v).filter (fun w => w ∉ X) = G.neighborFinset v ∩ Xᶜ := by
    ext w
    simp
  rw [← G.card_neighborFinset_eq_degree, ← filter_mem_eq_inter, ← hout]
  exact (card_filter_add_card_filter_not (s := G.neighborFinset v) (fun w => w ∈ X)).symm

private theorem sum_part_products_bound {I : Type*} [Fintype I]
    (x y : I → ℚ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {N t u M : ℚ}
    (hN : 0 < N) (ht : (∑ i, x i) = t) (hu : (∑ i, y i) = u)
    (hNu : t + u = N) (hM : ∀ i, x i + y i ≤ M) :
    N * (∑ i, x i * y i) ≤ M * t * u := by
  let p := t / N
  have hp : p * N = t := div_mul_cancel₀ _ hN.ne'
  let A (i : I) := (1 - 2 * p) * x i + p ^ 2 * (x i + y i)
  have hpoint (i : I) : x i * y i ≤ M * A i := by
    have hn : 0 ≤ x i + y i := add_nonneg (hx i) (hy i)
    rcases hn.eq_or_lt with hn | hn
    · have hx0 : x i = 0 := by linarith [hx i, hy i]
      have hy0 : y i = 0 := by linarith [hx i, hy i]
      simp [A, hx0, hy0]
    · have hsquare : x i * y i ≤ (x i + y i) * A i := by
        dsimp [A]
        nlinarith only [sq_nonneg (x i - p * (x i + y i))]
      have hA : 0 ≤ A i := nonneg_of_mul_nonneg_right
        ((mul_nonneg (hx i) (hy i)).trans hsquare) hn
      exact hsquare.trans (mul_le_mul_of_nonneg_right (hM i) hA)
  have hAsum : (∑ i, A i) = t - p * t := by
    simp only [A, sum_add_distrib, ← mul_sum, ht, hu]
    rw [hNu]
    calc
      (1 - 2 * p) * t + p ^ 2 * N = (1 - 2 * p) * t + p * (p * N) := by ring
      _ = _ := by rw [hp]; ring
  calc
    N * (∑ i, x i * y i) ≤ N * (∑ i, M * A i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hpoint i) hN.le
    _ = M * t * u := by
      rw [← mul_sum, hAsum]
      calc
        N * (M * (t - p * t)) = M * t * (N - p * N) := by ring
        _ = _ := by rw [hp]; congr 1; linarith

private theorem card_cut_add_samePart {I : Type*} [Fintype I] [DecidableEq I]
    (part : V → I) (hpart : ∀ v w, G.Adj v w ↔ part v ≠ part w) (X : Finset V) :
    cutSize G X +
      (∑ i, (X.filter fun v => part v = i).card * (Xᶜ.filter fun v => part v = i).card) =
        X.card * Xᶜ.card := by
  let y (i : I) := (Xᶜ.filter fun v => part v = i).card
  have hfib : (∑ i, (X.filter fun v => part v = i).card * y i) = ∑ v ∈ X, y (part v) := by
    simpa only [sum_const, smul_eq_mul] using
      (sum_fiberwise_of_maps_to' (s := X) (t := (univ : Finset I)) (g := part)
        (fun _ _ => mem_univ _) y)
  change cutSize G X + (∑ i, (X.filter fun v => part v = i).card * y i) = _
  rw [hfib, cutSize, ← sum_add_distrib]
  apply sum_const_nat
  intro v _
  have hf : G.neighborFinset v ∩ Xᶜ = Xᶜ.filter fun w => ¬ part w = part v := by
    ext w
    simp [hpart, and_comm, ne_comm]
  rw [hf, add_comm]
  exact card_filter_add_card_filter_not (s := Xᶜ) (fun w => part w = part v)

omit [DecidableEq V] in
private theorem degree_add_partSize {I : Type*} [DecidableEq I] (part : V → I)
    (hpart : ∀ v w, G.Adj v w ↔ part v ≠ part w) (v : V) :
    G.degree v + (univ.filter fun w => part w = part v).card = Fintype.card V := by
  have hf : G.neighborFinset v = univ.filter fun w => ¬ part w = part v := by
    ext w
    simp [hpart, ne_comm]
  rw [← G.card_neighborFinset_eq_degree, hf, add_comm]
  simpa using card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun w => part w = part v)

/-- A weighted sum of squared deviations bounds the number of same-part pairs
across the cut. The degree lower bound then gives a lower bound on cut size. -/
private theorem mul_card_cut_le_order_mul_cutSize_of_parts {I : Type*} [Fintype I] [DecidableEq I]
    (part : V → I) (hpart : ∀ v w, G.Adj v w ↔ part v ≠ part w)
    {δ : ℕ} (hδ : ∀ v, δ ≤ G.degree v) (X : Finset V) :
    δ * X.card * Xᶜ.card ≤ Fintype.card V * cutSize G X := by
  let N := Fintype.card V
  by_cases hN : N = 0
  · have hX := card_le_univ X
    have hzero : X.card = 0 := by omega
    simp [hzero]
  let M := N - δ
  let x (i : I) := (X.filter fun v => part v = i).card
  let y (i : I) := (Xᶜ.filter fun v => part v = i).card
  have hpartTotal (i : I) : x i + y i = (univ.filter fun w => part w = i).card := by
    have h := card_filter_add_card_filter_not
      (s := (univ : Finset V).filter fun w => part w = i) (fun w => w ∈ X)
    have hx : X.filter (fun v => part v = i) =
        (univ.filter (fun v => part v = i)).filter (fun v => v ∈ X) := by
      ext v
      simp [and_comm]
    have hy : Xᶜ.filter (fun v => part v = i) =
        (univ.filter (fun v => part v = i)).filter (fun v => v ∉ X) := by
      ext v
      simp [and_comm]
    simpa only [x, y, hx, hy] using h
  have hM (i : I) : x i + y i ≤ M := by
    rw [hpartTotal]
    by_cases h : ∃ v, part v = i
    · obtain ⟨v, rfl⟩ := h
      have hcard := degree_add_partSize G part hpart v
      have hd := hδ v
      dsimp [M, N]
      omega
    · have he : (univ.filter fun w => part w = i).card = 0 := by
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        exact fun w _ hw => h ⟨w, hw⟩
      rw [he]
      exact Nat.zero_le _
  have hδN : δ ≤ N := by
    obtain ⟨v, _⟩ := card_pos.mp (Nat.pos_of_ne_zero (show (univ : Finset V).card ≠ 0 by
      simpa [N] using hN))
    exact (hδ v).trans (G.degree_lt_card_verts v).le
  have ht : (∑ i, x i) = X.card := by
    simpa [x] using sum_card_fiberwise_eq_card_filter X (univ : Finset I) part
  have hu : (∑ i, y i) = Xᶜ.card := by
    simpa [y] using sum_card_fiberwise_eq_card_filter Xᶜ (univ : Finset I) part
  have hN' : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have ht' : (∑ i, (x i : ℚ)) = X.card := by exact_mod_cast ht
  have hu' : (∑ i, (y i : ℚ)) = Xᶜ.card := by exact_mod_cast hu
  have htu : (X.card : ℚ) + Xᶜ.card = N := by exact_mod_cast X.card_add_card_compl
  have hM' (i : I) : (x i : ℚ) + y i ≤ M := by exact_mod_cast hM i
  have h := sum_part_products_bound (fun i => (x i : ℚ)) (fun i => (y i : ℚ))
    (fun i => Nat.cast_nonneg (x i)) (fun i => Nat.cast_nonneg (y i))
    hN' ht' hu' htu hM'
  have hcut : (cutSize G X : ℚ) + (∑ i, (x i : ℚ) * (y i : ℚ)) =
      (X.card : ℚ) * Xᶜ.card := by
    exact_mod_cast card_cut_add_samePart G part hpart X
  have hsplit : (M : ℚ) + δ = N := by exact_mod_cast Nat.sub_add_cancel hδN
  have hgoal : (δ : ℚ) * X.card * Xᶜ.card ≤ (N : ℚ) * cutSize G X := by
    calc
      (δ : ℚ) * X.card * Xᶜ.card =
          (N : ℚ) * ((X.card : ℚ) * Xᶜ.card) - (M : ℚ) * X.card * Xᶜ.card := by
        rw [← hsplit]
        ring
      _ ≤ (N : ℚ) * cutSize G X := by rw [← hcut]; linarith only [h]
  exact_mod_cast hgoal

/-- The cut lower bound on Mathlib's intrinsic complete multipartite predicate. -/
private theorem mul_card_cut_le_order_mul_cutSize (hG : G.IsCompleteMultipartite)
    {δ : ℕ} (hδ : ∀ v, δ ≤ G.degree v) (X : Finset V) :
    δ * X.card * Xᶜ.card ≤ Fintype.card V * cutSize G X := by
  classical
  let : Fintype (Quotient hG.setoid) := Fintype.ofFinite _
  refine mul_card_cut_le_order_mul_cutSize_of_parts G (Quotient.mk hG.setoid) ?_ hδ X
  intro v w
  simp only [ne_eq, Quotient.eq]
  change G.Adj v w ↔ ¬ ¬ G.Adj v w
  exact not_not.symm

end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem exists_residue_vertices {k : ℕ} (hk : 5 ≤ k) (hmin : ∀ v, 2 * k ≤ G.degree v)
    (hthreshold : ∀ ⦃v w⦄, G.Adj v w → k ^ 2 ≤ G.degree v + G.degree w) :
    ∃ R : Finset V, R.card = G.edgeFinset.card % k ∧
      ∀ v ∈ R, 2 * (k + 1) ≤ G.degree v := by
  let r := G.edgeFinset.card % k
  have hr : r < k := Nat.mod_lt _ (by omega)
  by_cases hall : ∀ v, 2 * (k + 1) ≤ G.degree v
  · have hcard : r ≤ (univ : Finset V).card := by
      by_cases hV : Nonempty V
      · obtain ⟨v⟩ := hV
        have hv := hmin v
        simpa only [card_univ] using
          hr.le.trans ((by omega : k ≤ G.degree v).trans (G.degree_lt_card_verts v).le)
      · have : IsEmpty V := not_nonempty_iff.mp hV
        have he : G.edgeFinset.card = 0 := by
          have hd := G.sum_degrees_eq_twice_card_edges
          rw [show (univ : Finset V) = ∅ by simp, sum_empty] at hd
          omega
        simp [r, he]
    obtain ⟨R, _, hR⟩ := (univ : Finset V).exists_subset_card_eq hcard
    exact ⟨R, hR, fun v _ => hall v⟩
  · push Not at hall
    obtain ⟨w, hw⟩ := hall
    have hcard : r ≤ (G.neighborFinset w).card := by
      rw [G.card_neighborFinset_eq_degree]
      have hm := hmin w
      omega
    obtain ⟨R, hsub, hR⟩ := (G.neighborFinset w).exists_subset_card_eq hcard
    refine ⟨R, hR, fun v hv => ?_⟩
    have hadj : G.Adj w v := G.mem_neighborFinset _ _ |>.mp (hsub hv)
    have hdeg := hthreshold hadj
    have hsq : 4 * k + 3 ≤ k ^ 2 := by
      nlinarith [Nat.zero_le ((k - 5) ^ 2), Nat.sub_add_cancel hk]
    omega

private theorem scaled_rounding_deficit (d s : V → ℕ) (k m : ℕ)
    (hd : (∑ v, d v) = 2 * m) (hs : (∑ v, s v) = m)
    {z : ℚ} (herror : ∀ v, -z ≤ (s v : ℚ) - (d v : ℚ) / 2 ∧
      (s v : ℚ) - (d v : ℚ) / 2 ≤ k - z)
    (X : Finset V) :
    (Fintype.card V : ℚ) * (∑ v ∈ X, ((d v : ℚ) / 2 - (s v : ℚ))) ≤
      (k : ℚ) * X.card * Xᶜ.card := by
  let e (v : V) := (d v : ℚ) / 2 - (s v : ℚ)
  have hd' : (∑ v, (d v : ℚ)) = 2 * (m : ℚ) := by exact_mod_cast hd
  have hs' : (∑ v, (s v : ℚ)) = (m : ℚ) := by exact_mod_cast hs
  have he : (∑ v, e v) = 0 := by
    simp only [e, sum_sub_distrib, ← sum_div, hd', hs']
    ring
  have hsplit : (∑ v ∈ X, e v) + ∑ v ∈ Xᶜ, e v = 0 := by
    rw [sum_add_sum_compl, he]
  have hleft : (∑ v ∈ X, e v) ≤ z * (X.card : ℚ) := by
    calc
      (∑ v ∈ X, e v) ≤ ∑ _v ∈ X, z := sum_le_sum fun v _ => by
        dsimp [e]
        linarith only [(herror v).1]
      _ = _ := by simp [mul_comm]
  have hright : (∑ v ∈ X, e v) ≤ ((k : ℚ) - z) * (Xᶜ.card : ℚ) := by
    have hlower : (z - k) * (Xᶜ.card : ℚ) ≤ ∑ v ∈ Xᶜ, e v := by
      calc
        (z - k) * (Xᶜ.card : ℚ) = ∑ _v ∈ Xᶜ, (z - k) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun v _ => by
          dsimp [e]
          linarith only [(herror v).2]
    linarith only [hsplit, hlower]
  let N : ℚ := Fintype.card V
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hcard : (X.card : ℚ) + (Xᶜ.card : ℚ) = N := by
    dsimp [N]
    exact_mod_cast X.card_add_card_compl
  change N * (∑ v ∈ X, e v) ≤ _
  by_cases h : z * N ≤ (k : ℚ) * Xᶜ.card
  · calc
      N * (∑ v ∈ X, e v) ≤ N * (z * (X.card : ℚ)) := mul_le_mul_of_nonneg_left hleft hN
      _ = (z * N) * X.card := by ring
      _ ≤ ((k : ℚ) * Xᶜ.card) * X.card := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
      _ = _ := by ring
  · have hz : ((k : ℚ) - z) * N ≤ (k : ℚ) * X.card := by
      have htotal := congrArg (fun a : ℚ => (k : ℚ) * a) hcard
      linarith only [le_of_not_ge h, htotal]
    calc
      N * (∑ v ∈ X, e v) ≤ N * (((k : ℚ) - z) * (Xᶜ.card : ℚ)) :=
        mul_le_mul_of_nonneg_left hright hN
      _ = (((k : ℚ) - z) * N) * Xᶜ.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)

/-- Lee's high-minimum-degree branch. The adjacent degree-sum threshold provides
the residue vertices, and the multipartite cut bound pays for all rounding deficits. -/
theorem starDecomposition_of_highMinDegree {k : ℕ} (hk : 5 ≤ k) (hG : G.IsCompleteMultipartite)
    (hmin : ∀ v, 2 * k ≤ G.degree v)
    (hthreshold : ∀ ⦃v w⦄, G.Adj v w → k ^ 2 ≤ G.degree v + G.degree w) :
    Nonempty (StarDecomposition G k) := by
  obtain ⟨R, hR, hRd⟩ := exists_residue_vertices G hk hmin hthreshold
  have hsum := G.sum_degrees_eq_twice_card_edges
  obtain ⟨s, hs, hscore, z, _, _, herr⟩ := exists_halfDegree_rounding (fun v => G.degree v) k
    G.edgeFinset.card (by omega) hsum R hR hRd
  suffices hcap : ∀ X : Finset V, (G.induce (X : Set V)).edgeFinset.card ≤ ∑ v ∈ X, s v by
    obtain ⟨o, ho⟩ := (exists_orientation_outdegree_iff (G := G) s).mpr ⟨hs, hcap⟩
    exact (starDecomposition_iff_orientation (G := G) k).mpr ⟨o, fun v => ho v ▸ hscore v⟩
  intro X
  have hdeg := sum_degrees_eq_twice_induced_add_cut G X
  by_cases hX : X.Nonempty
  · obtain ⟨v, hv⟩ := hX
    have hN : (0 : ℚ) < Fintype.card V := by
      have : Nonempty V := ⟨v⟩
      exact_mod_cast Fintype.card_pos (α := V)
    have hcut : (2 : ℚ) * (k : ℚ) * X.card * Xᶜ.card ≤
        (Fintype.card V : ℚ) * cutSize G X := by
      exact_mod_cast mul_card_cut_le_order_mul_cutSize G hG hmin X
    have hd := scaled_rounding_deficit (fun v => G.degree v) s k G.edgeFinset.card hsum hs herr X
    have hscaled : (Fintype.card V : ℚ) *
        (∑ v ∈ X, ((G.degree v : ℚ) / 2 - (s v : ℚ))) ≤
        (Fintype.card V : ℚ) * ((cutSize G X : ℚ) / 2) := by
      linarith only [hd, hcut]
    have hdef := le_of_mul_le_mul_left hscaled hN
    have hdeg' : (∑ v ∈ X, (G.degree v : ℚ)) =
        2 * ((G.induce (X : Set V)).edgeFinset.card : ℚ) + cutSize G X := by exact_mod_cast hdeg
    simp only [sum_sub_distrib, ← sum_div, hdeg'] at hdef
    have hcap : ((G.induce (X : Set V)).edgeFinset.card : ℚ) ≤ ∑ v ∈ X, (s v : ℚ) := by
      linarith only [hdef]
    exact_mod_cast hcap
  · have h0 : (∑ v ∈ X, G.degree v) = 0 := by simp [not_nonempty_iff_eq_empty.mp hX]
    omega

end D5.S3.Combinatorics.Graph.StarDecompositions

end
