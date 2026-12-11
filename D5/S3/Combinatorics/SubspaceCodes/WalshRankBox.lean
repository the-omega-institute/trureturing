/- GID: D5/S3/Combinatorics/SubspaceCodes/WalshRankBox
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/WalshRankBox
   mirror-E: none(waiver:ordered-rank-box-median-certificate)
   anchors: []
   utility: none
   digest: A tagged median certificate computes and attains the exact ordered rank-width box minimum. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def clamp (l u c : R) : R := max l (min u c)

omit [Field R] [IsStrictOrderedRing R] in
theorem clamp_mem (l u c : R) (h : l ≤ u) :
    l ≤ clamp l u c ∧ clamp l u c ≤ u :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

omit [Field R] [IsStrictOrderedRing R] in
theorem clamp_ordered {l u l' u' c : R} (hl : l ≤ l') (hu : u ≤ u') :
    clamp l u c ≤ clamp l' u' c := by
  unfold clamp
  exact max_le_max hl (min_le_min hu le_rfl)

omit [Field R] [IsStrictOrderedRing R] in
/-- Sorting does not change feasibility: a crossed pair in two increasingly
ordered boxes can be swapped without leaving either box. -/
theorem swap_crossed {l₁ u₁ l₂ u₂ x y : R}
    (hl : l₁ ≤ l₂) (hu : u₁ ≤ u₂)
    (hx : l₁ ≤ x ∧ x ≤ u₁) (hy : l₂ ≤ y ∧ y ≤ u₂) (hxy : y ≤ x) :
    (l₁ ≤ y ∧ y ≤ u₁) ∧ (l₂ ≤ x ∧ x ≤ u₂) :=
  ⟨⟨hl.trans hy.1, hxy.trans hx.2⟩, ⟨hy.1.trans hxy, hx.2.trans hu⟩⟩

def width {ι : Type*} (top bottom : Finset ι) (v : ι → R) : R :=
  (∑ i ∈ top, v i) - ∑ i ∈ bottom, v i

def cost {ι : Type*} (top bottom : Finset ι) (l u : ι → R) (t : R) : R :=
  (∑ i ∈ top, max (l i - t) 0) + ∑ i ∈ bottom, max (t - u i) 0

/-- Every separating trajectory has width at least the corresponding pooled hinge cost. -/
theorem width_ge_cost {ι : Type*} [DecidableEq ι] (top bottom : Finset ι)
    (l u v : ι → R) (t : R) (hcard : top.card = bottom.card)
    (hlo : ∀ i ∈ top, l i ≤ v i) (hhi : ∀ i ∈ bottom, v i ≤ u i)
    (ht : ∀ i ∈ top, t ≤ v i) (hb : ∀ i ∈ bottom, v i ≤ t) :
    cost top bottom l u t ≤ width top bottom v := by
  have h₁ : (∑ i ∈ top, max (l i-t) 0) ≤ ∑ i ∈ top, (v i-t) := by
    apply Finset.sum_le_sum
    intro i hi
    exact max_le (sub_le_sub_right (hlo i hi) _) (sub_nonneg.mpr (ht i hi))
  have h₂ : (∑ i ∈ bottom, max (t-u i) 0) ≤ ∑ i ∈ bottom, (t-v i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact max_le (sub_le_sub_left (hhi i hi) _) (sub_nonneg.mpr (hb i hi))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at h₁
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h₂
  unfold width cost
  linarith

/-- Clamping at a center between the bottom lower and top upper endpoints
attains the corresponding hinge cost exactly. -/
theorem width_clamp_eq_cost {ι : Type*} [DecidableEq ι]
    (top bottom : Finset ι) (l u : ι → R) (c : R)
    (hcard : top.card = bottom.card)
    (ht : ∀ i ∈ top, c ≤ u i) (hb : ∀ i ∈ bottom, l i ≤ c)
    (hbox : ∀ i, l i ≤ u i) :
    width top bottom (fun i => clamp (l i) (u i) c) = cost top bottom l u c := by
  have ht' (i : ι) (hi : i ∈ top) :
      clamp (l i) (u i) c = max (l i-c) 0 + c := by
    unfold clamp
    rw [min_eq_right (ht i hi)]
    by_cases h : c ≤ l i
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · have h' := le_of_not_ge h
      rw [max_eq_right h', max_eq_right (sub_nonpos.mpr h')]
      ring
  have hb' (i : ι) (hi : i ∈ bottom) :
      clamp (l i) (u i) c = c - max (c-u i) 0 := by
    unfold clamp
    rw [max_eq_right (le_min (hbox i) (hb i hi))]
    by_cases h : u i ≤ c
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · have h' := le_of_not_ge h
      rw [min_eq_right h', max_eq_right (sub_nonpos.mpr h')]
      ring
  have H₁ := Finset.sum_congr (s₁ := top) rfl (fun i hi => ht' i hi)
  have H₂ := Finset.sum_congr (s₁ := bottom) rfl (fun i hi => hb' i hi)
  unfold width cost
  rw [H₁, H₂, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
  ring

/-- A certified center minimizing the pooled cost is a constructive global
minimum over ordered feasible vectors, not just a lower bound. -/
theorem clamp_minimizes_rank_width {ι : Type*} [DecidableEq ι]
    (top bottom : Finset ι) (l u v : ι → R) (c t : R)
    (hcard : top.card = bottom.card)
    (hbox : ∀ i, l i ≤ u i) (hv : ∀ i, l i ≤ v i ∧ v i ≤ u i)
    (ht : ∀ i ∈ top, c ≤ u i) (hb : ∀ i ∈ bottom, l i ≤ c)
    (hvt : ∀ i ∈ top, t ≤ v i) (hvb : ∀ i ∈ bottom, v i ≤ t)
    (hmin : cost top bottom l u c ≤ cost top bottom l u t) :
    width top bottom (fun i => clamp (l i) (u i) c) ≤ width top bottom v := by
  rw [width_clamp_eq_cost top bottom l u c hcard ht hb hbox]
  exact hmin.trans (width_ge_cost top bottom l u v t hcard
    (fun i _ => (hv i).1) (fun i _ => (hv i).2) hvt hvb)

def leftTag (ι : Type*) : ι ↪ ι ⊕ ι := ⟨Sum.inl, Sum.inl_injective⟩
def rightTag (ι : Type*) : ι ↪ ι ⊕ ι := ⟨Sum.inr, Sum.inr_injective⟩

def taggedPool {ι : Type*} [DecidableEq ι] (top bottom : Finset ι) :
    Finset (ι ⊕ ι) := top.map (leftTag ι) ∪ bottom.map (rightTag ι)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sum_taggedPool {ι : Type*} [DecidableEq ι] (top bottom : Finset ι)
    (f : ι ⊕ ι → R) :
    (∑ i ∈ taggedPool top bottom, f i) =
      (∑ i ∈ top, f (Sum.inl i)) + ∑ i ∈ bottom, f (Sum.inr i) := by
  unfold taggedPool
  have hh : Disjoint (top.map (leftTag ι)) (bottom.map (rightTag ι)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hy
    change Sum.inl i = x at hi
    change Sum.inr j = x at hj
    cases hi.trans hj.symm
  rw [Finset.sum_union hh, Finset.sum_map, Finset.sum_map]
  rfl

private theorem bottom_flip (u t : R) :
    max (t-u) 0 = max (u-t) 0 + (t-u) := by
  rcases le_total u t with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_add]
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

theorem cost_as_pooled_hinges {ι : Type*} [DecidableEq ι]
    (top bottom : Finset ι) (l u : ι → R) (t : R) :
    cost top bottom l u t =
      (∑ i ∈ taggedPool top bottom, max (Sum.elim l u i - t) 0) +
      (bottom.card:R)*t - ∑ i ∈ bottom, u i := by
  rw [sum_taggedPool]
  simp only [Sum.elim_inl, Sum.elim_inr]
  unfold cost
  have he : (∑ i ∈ bottom, max (t-u i) 0) =
      ∑ i ∈ bottom, (max (u i-t) 0 + (t-u i)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact bottom_flip (u i) t
  rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- A top-half split of the tagged endpoints supplies the optimal numeric
box width. Tags preserve multiplicities even when endpoints coincide. -/
theorem pooled_cost_min {ι : Type*} [DecidableEq ι]
    (top bottom : Finset ι) (l u : ι → R)
    (high low : Finset (ι ⊕ ι)) (c t : R)
    (hdis : Disjoint high low) (hpool : high ∪ low = taggedPool top bottom)
    (hcard : high.card = bottom.card)
    (hh : ∀ i ∈ high, c ≤ Sum.elim l u i)
    (hl : ∀ i ∈ low, Sum.elim l u i ≤ c) :
    cost top bottom l u c =
      (∑ i ∈ high, Sum.elim l u i) - ∑ i ∈ bottom, u i ∧
    cost top bottom l u c ≤ cost top bottom l u t := by
  have hf (z : R) :
      cost top bottom l u z =
        (∑ i ∈ high, max (Sum.elim l u i-z) 0) +
        (∑ i ∈ low, max (Sum.elim l u i-z) 0) +
        (bottom.card:R)*z - ∑ i ∈ bottom, u i := by
    rw [cost_as_pooled_hinges, ← hpool, Finset.sum_union hdis]
  have eqh : (∑ i ∈ high, max (Sum.elim l u i-c) 0) =
      ∑ i ∈ high, (Sum.elim l u i-c) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact max_eq_left (sub_nonneg.mpr (hh i hi))
  have eql : (∑ i ∈ low, max (Sum.elim l u i-c) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact max_eq_right (sub_nonpos.mpr (hl i hi))
  have hce : cost top bottom l u c =
      (∑ i ∈ high, Sum.elim l u i) - ∑ i ∈ bottom, u i := by
    rw [hf c, eqh, eql, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  refine ⟨hce, ?_⟩
  rw [hce, hf t]
  have hta : (∑ i ∈ high, (Sum.elim l u i - t)) ≤
      ∑ i ∈ high, max (Sum.elim l u i-t) 0 := by
    apply Finset.sum_le_sum
    intro i _
    exact le_max_left _ _
  have htb : 0 ≤ ∑ i ∈ low, max (Sum.elim l u i-t) 0 := by
    apply Finset.sum_nonneg
    intro i _
    exact le_max_right _ _
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hta
  linarith

/-- Exact value and minimizing vector for an ordered finite rank-width box.
The proof takes a checkable median split, not an optimization hypothesis. -/
theorem ordered_rank_box_optimum {ι : Type*} [DecidableEq ι]
    (top bottom : Finset ι) (l u v : ι → R)
    (high low : Finset (ι ⊕ ι)) (c t : R)
    (hcard : top.card = bottom.card)
    (hbox : ∀ i, l i ≤ u i) (hv : ∀ i, l i ≤ v i ∧ v i ≤ u i)
    (ht : ∀ i ∈ top, c ≤ u i) (hb : ∀ i ∈ bottom, l i ≤ c)
    (hvt : ∀ i ∈ top, t ≤ v i) (hvb : ∀ i ∈ bottom, v i ≤ t)
    (hdis : Disjoint high low) (hpool : high ∪ low = taggedPool top bottom)
    (hhalf : high.card = bottom.card)
    (hh : ∀ i ∈ high, c ≤ Sum.elim l u i)
    (hl : ∀ i ∈ low, Sum.elim l u i ≤ c) :
    width top bottom (fun i => clamp (l i) (u i) c) =
      (∑ i ∈ high, Sum.elim l u i) - (∑ i ∈ bottom, u i) ∧
    width top bottom (fun i => clamp (l i) (u i) c) ≤ width top bottom v := by
  have h := pooled_cost_min top bottom l u high low c t hdis hpool hhalf hh hl
  exact ⟨(width_clamp_eq_cost top bottom l u c hcard ht hb hbox).trans h.1,
    clamp_minimizes_rank_width top bottom l u v c t hcard hbox hv ht hb hvt hvb h.2⟩

#print axioms cost_as_pooled_hinges
#print axioms ordered_rank_box_optimum
#print axioms swap_crossed
#print axioms width_ge_cost
#print axioms width_clamp_eq_cost
#print axioms clamp_minimizes_rank_width
end D5.S3.Combinatorics.SubspaceCodes.WalshRankBox
