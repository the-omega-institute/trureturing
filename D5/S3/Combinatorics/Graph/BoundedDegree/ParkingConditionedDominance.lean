/- GID: D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BoundedDegree/ParkingConditionedDominance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Expect]
   digest: Conditional rank means control the first-choice lower tail in discrete parking. -/

module

public import D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConjecture52
import all D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConjecture52
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-! Finite first-choice comparison for the sequential and uniform static parking laws. -/

public section

set_option autoImplicit false

open scoped BigOperators

namespace Finset

private theorem lowerTail_le_of_monotoneOn_reweight
    {ι R : Type*} [LinearOrder ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (ranks : Finset ι) (mass density : ι → R)
    (hmass : ∀ i ∈ ranks, 0 ≤ mass i)
    (hbase : 0 < ∑ i ∈ ranks, mass i)
    (htilt : 0 < ∑ i ∈ ranks, mass i * density i)
    (hmono : MonotoneOn density (ranks : Set ι)) (k : ι) :
    (∑ i ∈ ranks.filter (· ≤ k), mass i * density i) /
        (∑ i ∈ ranks, mass i * density i) ≤
      (∑ i ∈ ranks.filter (· ≤ k), mass i) / (∑ i ∈ ranks, mass i) := by
  let lo := ranks.filter (· ≤ k)
  let hi := ranks.filter (fun i => ¬i ≤ k)
  have hcross : (∑ i ∈ lo, mass i * density i) * (∑ j ∈ hi, mass j) ≤
      (∑ i ∈ lo, mass i) * (∑ j ∈ hi, mass j * density j) := by
    simp_rw [sum_mul, mul_sum]
    refine sum_le_sum fun i hi₁ => sum_le_sum fun j hj₁ => ?_
    have hi₂ := mem_filter.mp hi₁
    have hj₂ := mem_filter.mp hj₁
    have hd := hmono hi₂.1 hj₂.1 (hi₂.2.trans (le_of_lt (lt_of_not_ge hj₂.2)))
    calc
      mass i * density i * mass j = (mass i * mass j) * density i := by ac_rfl
      _ ≤ (mass i * mass j) * density j :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg (hmass i hi₂.1) (hmass j hj₂.1))
      _ = mass i * (mass j * density j) := by ac_rfl
  apply (div_le_div_iff₀ htilt hbase).2
  have h₁ := sum_filter_add_sum_filter_not ranks (· ≤ k) mass
  have h₂ := sum_filter_add_sum_filter_not ranks (· ≤ k) (fun i => mass i * density i)
  change (∑ i ∈ lo, mass i) + _ = _ at h₁
  change (∑ i ∈ lo, mass i * density i) + _ = _ at h₂
  rw [← h₁, ← h₂, mul_add, mul_add, mul_comm (∑ i ∈ lo, mass i * density i)
    (∑ i ∈ lo, mass i)]
  exact add_le_add_right hcross _

/-- If the uniform conditional mean of the weight is nondecreasing on the attained ranks,
the normalized weighted sum of every lower tail is bounded by its uniform probability.
A positive total weight suffices for the inequality. Nonnegative weights give a probability law. -/
theorem lowerTail_le_of_monotone_fiber_expect
    {α ι R : Type*} [LinearOrder ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset α) (rank : α → ι) (weight : α → R)
    (hweight : 0 < ∑ x ∈ s, weight x)
    (hmono : MonotoneOn (fun i => (s.filter fun x => rank x = i).expect weight)
      ((s.image rank : Finset ι) : Set ι)) (k : ι) :
    (∑ x ∈ s.filter (fun x => rank x ≤ k), weight x) / (∑ x ∈ s, weight x) ≤
      ((s.filter fun x => rank x ≤ k).card : R) / (s.card : R) := by
  let fiber := fun i => s.filter fun x => rank x = i
  have hsum (keep : ι → Prop) [DecidablePred keep] (f : α → R) :
      (∑ i ∈ (s.image rank).filter keep, ∑ x ∈ fiber i, f x) =
        ∑ x ∈ s.filter (fun x => keep (rank x)), f x := by
    rw [sum_fiberwise_eq_sum_filter]
    congr 1
    ext x
    simp [and_left_comm, and_comm]
    exact fun _ hx => ⟨x, rfl, hx⟩
  have hcard (keep : ι → Prop) [DecidablePred keep] :
      (∑ i ∈ (s.image rank).filter keep, ((fiber i).card : R)) =
        ((s.filter fun x => keep (rank x)).card : R) := by
    simpa using hsum keep (fun _ => (1 : R))
  have hmul (keep : ι → Prop) [DecidablePred keep] :
      (∑ i ∈ (s.image rank).filter keep, ((fiber i).card : R) * (fiber i).expect weight) =
        ∑ x ∈ s.filter (fun x => keep (rank x)), weight x := by
    simpa only [card_mul_expect] using hsum keep weight
  have hcard_all := hcard (fun _ => True)
  have hmul_all := hmul (fun _ => True)
  simp only [filter_true] at hcard_all hmul_all
  have hs : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hweight
    exact (lt_irrefl 0) hweight
  have hbase : (0 : R) < (s.card : R) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have h := lowerTail_le_of_monotoneOn_reweight (s.image rank)
    (fun i => ((fiber i).card : R)) (fun i => (fiber i).expect weight)
    (fun i _ => Nat.cast_nonneg _) (hcard_all ▸ hbase) (hmul_all ▸ hweight) hmono k
  rw [hmul, hcard, hmul_all, hcard_all] at h
  exact h

end Finset

namespace Parking

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite family counted by `Parking.static`. -/
noncomputable def jammedSets (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact (univ : Finset V).powerset.filter (jammed G)

private theorem mem_jammedSets (G : SimpleGraph V) (I : Finset V) :
    I ∈ jammedSets G ↔ jammed G I := by
  classical
  simp [jammedSets]

private theorem static_eq_jammedSets (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    static G k = (((jammedSets G).filter fun I => I.card ≤ k).card : ℚ) /
      ((jammedSets G).card : ℚ) := by
  have hm : (univ : Finset V).powerset.filter (jammed G) = jammedSets G := by
    ext I
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_jammedSets]
  unfold static
  rw [hm]

/-- Maximal independent sets that contain the specified first vertex. -/
noncomputable def jammedThrough (G : SimpleGraph V) (v : V) : Finset (Finset V) :=
  (jammedSets G).filter (v ∈ ·)

private theorem exists_jammed_extending (G : SimpleGraph V) (s : Set V)
    (hs : G.IsIndepSet s) : ∃ I ∈ jammedSets G, s ⊆ (I : Set V) := by
  classical
  obtain ⟨t, hst, ht⟩ := Finite.exists_le_maximal hs
  exact ⟨t.toFinset, (mem_jammedSets G _).2 (by simpa [jammed] using ht),
    by simpa using hst⟩

private theorem jammedSets_nonempty (G : SimpleGraph V) : (jammedSets G).Nonempty := by
  obtain ⟨I, hI, _⟩ := exists_jammed_extending G ∅ (Set.pairwise_empty _)
  exact ⟨I, hI⟩

/-- Every vertex lies in a maximal independent set, so its uniform conditional law is defined. -/
theorem jammedThrough_card_pos (G : SimpleGraph V) (v : V) : 0 < (jammedThrough G v).card := by
  obtain ⟨I, hI, hv⟩ := exists_jammed_extending G {v} (Set.pairwise_singleton _ _)
  exact card_pos.mpr ⟨I, mem_filter.mpr ⟨hI, hv (Set.mem_singleton _)⟩⟩

/-- The unscaled reciprocal-incidence weight of a configuration. -/
noncomputable def firstChoiceWeight (G : SimpleGraph V) (I : Finset V) : ℚ :=
  ∑ v ∈ I, ((jammedThrough G v).card : ℚ)⁻¹

/-- Uniform first vertex, then uniform completion among the jammed sets containing it.
On the empty graph the result is the empty configuration with probability one. -/
noncomputable def firstChoiceMass (G : SimpleGraph V) (I : Finset V) : ℚ :=
  if (univ : Finset V) = ∅ then (if I = ∅ then 1 else 0)
  else (∑ v : V, if I ∈ jammedThrough G v then ((jammedThrough G v).card : ℚ)⁻¹ else 0) /
    (Fintype.card V : ℚ)

private theorem firstChoiceMass_eq_weight (G : SimpleGraph V) [Nonempty V]
    {I : Finset V} (hI : I ∈ jammedSets G) :
    firstChoiceMass G I = firstChoiceWeight G I / (Fintype.card V : ℚ) := by
  classical
  rw [firstChoiceMass, ite_eq_right Finset.univ_nonempty.ne_empty, firstChoiceWeight]
  congr 1
  simp only [jammedThrough, mem_filter, hI, true_and, ← sum_filter, filter_mem_eq_inter,
    univ_inter]

/-- Relative to uniform sampling of jammed sets, the pointwise density multiplies the
reciprocal-incidence weight by the number of jammed sets divided by the number of vertices. -/
theorem firstChoice_density (G : SimpleGraph V) [Nonempty V]
    {I : Finset V} (hI : I ∈ jammedSets G) :
    firstChoiceMass G I / ((1 : ℚ) / ((jammedSets G).card : ℚ)) =
      ((jammedSets G).card : ℚ) / (Fintype.card V : ℚ) * firstChoiceWeight G I := by
  rw [firstChoiceMass_eq_weight G hI, div_div_eq_mul_div, div_one, div_mul_eq_mul_div,
    mul_comm (firstChoiceWeight G I), div_mul_eq_mul_div]

private theorem sum_firstChoiceWeight (G : SimpleGraph V) :
    (∑ I ∈ jammedSets G, firstChoiceWeight G I) = (Fintype.card V : ℚ) := by
  classical
  have filter_univ (I : Finset V) : (univ : Finset V).filter (· ∈ I) = I := by
    ext v
    simp
  simp only [firstChoiceWeight]
  conv_lhs =>
    enter [2, I]
    rw [← filter_univ I]
  simp only [sum_filter]
  rw [sum_comm]
  trans ∑ _v : V, (1 : ℚ)
  · refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter]
    change (∑ _I ∈ jammedThrough G v, ((jammedThrough G v).card : ℚ)⁻¹) = 1
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (jammedThrough_card_pos G v))
  · simp

/-- The lower tail of the uniform-first-choice static completion law. -/
noncomputable def firstChoiceCDF (G : SimpleGraph V) (k : ℕ) : ℚ :=
  ∑ I ∈ (jammedSets G).filter (fun I => I.card ≤ k), firstChoiceMass G I

/-- Conditional mean monotonicity only needs to hold at sizes realized by jammed sets. -/
theorem firstChoiceCDF_le_static (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmono : MonotoneOn
      (fun n => ((jammedSets G).filter fun I => I.card = n).expect (firstChoiceWeight G))
      (((jammedSets G).image Finset.card : Finset ℕ) : Set ℕ)) (k : ℕ) :
    firstChoiceCDF G k ≤ static G k := by
  rw [static_eq_jammedSets]
  by_cases hv : Nonempty V
  · let := hv
    have hn : (0 : ℚ) < (Fintype.card V : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have h := Finset.lowerTail_le_of_monotone_fiber_expect
      (jammedSets G) Finset.card (firstChoiceWeight G) (sum_firstChoiceWeight G ▸ hn) hmono k
    rw [sum_firstChoiceWeight] at h
    unfold firstChoiceCDF
    convert h using 1
    rw [sum_div]
    exact sum_congr rfl fun I hI => firstChoiceMass_eq_weight G (mem_filter.mp hI).1
  · let : IsEmpty V := not_nonempty_iff.mp hv
    have hsets : jammedSets G = {∅} := by
      obtain ⟨I, hI⟩ := jammedSets_nonempty G
      have hall (J : Finset V) : J = ∅ := Subsingleton.elim _ _
      rw [hall I] at hI
      ext J
      rw [hall J]
      simp [hI]
    have hfilter : ({∅} : Finset (Finset V)).filter (fun I => I.card ≤ k) = {∅} := by
      ext I
      simp [Subsingleton.elim I (∅ : Finset V)]
    simp [firstChoiceCDF, firstChoiceMass, hsets, hfilter, Finset.univ_eq_empty]

end Parking
