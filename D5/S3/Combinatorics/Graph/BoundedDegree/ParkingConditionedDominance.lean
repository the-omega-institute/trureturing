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
    simp only [mem_filter]
    exact ⟨fun ⟨hx, _, hk⟩ => ⟨hx, hk⟩,
      fun ⟨hx, hk⟩ => ⟨hx, mem_image_of_mem rank hx, hk⟩⟩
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
@[expose] noncomputable def jammedSets (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact (univ : Finset V).powerset.filter (jammed G)

omit [DecidableEq V] in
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
@[expose] noncomputable def jammedThrough (G : SimpleGraph V) (v : V) : Finset (Finset V) :=
  (jammedSets G).filter (v ∈ ·)

omit [DecidableEq V] in
private theorem exists_jammed_extending (G : SimpleGraph V) (s : Set V)
    (hs : G.IsIndepSet s) : ∃ I ∈ jammedSets G, s ⊆ (I : Set V) := by
  classical
  obtain ⟨t, hst, ht⟩ := Finite.exists_le_maximal hs
  exact ⟨t.toFinset, (mem_jammedSets G _).2 (by simpa [jammed] using ht),
    by simpa using hst⟩

omit [DecidableEq V] in
private theorem jammedSets_nonempty (G : SimpleGraph V) : (jammedSets G).Nonempty := by
  obtain ⟨I, hI, _⟩ := exists_jammed_extending G ∅ (Set.pairwise_empty _)
  exact ⟨I, hI⟩

omit [DecidableEq V] in
private theorem jammedSets_eq_singleton_empty [IsEmpty V] (G : SimpleGraph V) :
    jammedSets G = {∅} := by
  classical
  obtain ⟨I, hI⟩ := jammedSets_nonempty G
  rw [Subsingleton.elim I (∅ : Finset V)] at hI
  ext J
  rw [Subsingleton.elim J (∅ : Finset V)]
  simp [hI]

omit [Fintype V] [DecidableEq V] in
private theorem filter_singleton_empty (k : ℕ) :
    ({∅} : Finset (Finset V)).filter (fun I => I.card ≤ k) = {∅} := by
  simp

/-- Every vertex lies in a maximal independent set, so its uniform conditional law is defined. -/
theorem jammedThrough_card_pos (G : SimpleGraph V) (v : V) : 0 < (jammedThrough G v).card := by
  obtain ⟨I, hI, hv⟩ := exists_jammed_extending G {v} (Set.pairwise_singleton _ _)
  exact card_pos.mpr ⟨I, mem_filter.mpr ⟨hI, hv (Set.mem_singleton _)⟩⟩

/-- The unscaled reciprocal-incidence weight of a configuration. -/
@[expose] noncomputable def firstChoiceWeight (G : SimpleGraph V) (I : Finset V) : ℚ :=
  ∑ v ∈ I, ((jammedThrough G v).card : ℚ)⁻¹

/-- Uniform first vertex, then uniform completion among the jammed sets containing it.
On the empty graph the result is the empty configuration with probability one. -/
@[expose] noncomputable def firstChoiceMass (G : SimpleGraph V) (I : Finset V) : ℚ :=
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

/-- The reciprocal-incidence weight has nondecreasing uniform means on attained sizes. -/
@[expose] noncomputable def FirstChoiceRankMonotone (G : SimpleGraph V) : Prop :=
  MonotoneOn
    (fun n => ((jammedSets G).filter fun I => I.card = n).expect (firstChoiceWeight G))
    (((jammedSets G).image Finset.card : Finset ℕ) : Set ℕ)

/-- The lower tail of the uniform-first-choice static completion law. -/
@[expose] noncomputable def firstChoiceCDF (G : SimpleGraph V) (k : ℕ) : ℚ :=
  ∑ I ∈ (jammedSets G).filter (fun I => I.card ≤ k), firstChoiceMass G I

/-- Conditional mean monotonicity only needs to hold at sizes realized by jammed sets. -/
theorem firstChoiceCDF_le_static (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmono : FirstChoiceRankMonotone G) (k : ℕ) :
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
    simp [firstChoiceCDF, firstChoiceMass, jammedSets_eq_singleton_empty,
      filter_singleton_empty, Finset.univ_eq_empty]

section Residual

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private theorem mem_after_iff (s : Finset V) (v w : V) :
    w ∈ after G s v ↔ w ∈ s ∧ v ≠ w ∧ ¬G.Adj v w := by
  simp [after, closed]

/-- The induced graph on the available vertices after the first choice of `v`. -/
def residualGraph (v : V) : SimpleGraph (after G univ v) :=
  G.induce (after G univ v : Set V)

instance residualGraphDecidableAdj (v : V) : DecidableRel (residualGraph G v).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj i.val j.val))

private abbrev residualEmbedding (v : V) : after G univ v ↪ V :=
  Function.Embedding.subtype _

private theorem mem_residual_map (v : V) {J : Finset (after G univ v)} {x : V}
    (hx : x ∈ J.map (residualEmbedding G v)) : x ∈ after G univ v := by
  obtain ⟨y, _, rfl⟩ := mem_map.mp hx
  exact y.property

private theorem first_notMem_residual_map (v : V) (J : Finset (after G univ v)) :
    v ∉ J.map (residualEmbedding G v) :=
  fun hv => ((mem_after_iff G univ v v).mp (mem_residual_map G v hv)).2.1 rfl

/-- Complete a residual configuration by reinstating the first chosen vertex. -/
def completeFirstChoice (v : V) : Finset (after G univ v) ↪ Finset V where
  toFun J := insert v (J.map (residualEmbedding G v))
  inj' J K h := by
    change insert v (J.map (residualEmbedding G v)) =
      insert v (K.map (residualEmbedding G v)) at h
    have he := congrArg (fun I : Finset V => I.erase v) h
    exact map_injective _ (by
      simpa only [erase_insert (first_notMem_residual_map G v J),
        erase_insert (first_notMem_residual_map G v K)] using he)

private theorem card_completeFirstChoice (v : V) (J : Finset (after G univ v)) :
    (completeFirstChoice G v J).card = J.card + 1 := by
  change (insert v (J.map (residualEmbedding G v))).card = J.card + 1
  rw [card_insert_of_notMem (first_notMem_residual_map G v J), card_map]

private theorem jammed_completeFirstChoice_iff (v : V) (J : Finset (after G univ v)) :
    jammed G (completeFirstChoice G v J) ↔ jammed (residualGraph G v) J := by
  rw [jammed_iff, jammed_iff]
  change ((∀ x ∈ insert v (J.map (residualEmbedding G v)),
      ∀ y ∈ insert v (J.map (residualEmbedding G v)), ¬G.Adj x y) ∧
    (∀ x : V, ∃ y ∈ insert v (J.map (residualEmbedding G v)), y = x ∨ G.Adj y x)) ↔ _
  have indep_v (x : after G univ v) : ¬G.Adj v x.val :=
    ((mem_after_iff G univ v x.val).mp x.property).2.2
  constructor
  · rintro ⟨hi, hc⟩
    refine ⟨fun x hx y hy => hi _ (mem_insert_of_mem (mem_map_of_mem _ hx))
      _ (mem_insert_of_mem (mem_map_of_mem _ hy)), fun x => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hc x.val
    rcases mem_insert.mp hy with h | hy
    · subst y
      exact (hyx.elim (((mem_after_iff G univ v x.val).mp x.property).2.1)
        (indep_v x)).elim
    · obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
      exact ⟨z, hz, hyx.imp Subtype.ext (fun h => h)⟩
  · rintro ⟨hi, hc⟩
    constructor
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact G.irrefl
      · obtain ⟨z, _, rfl⟩ := mem_map.mp hy
        exact indep_v z
      · obtain ⟨z, _, rfl⟩ := mem_map.mp hx
        exact fun h => indep_v z h.symm
      · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        exact hi a ha b hb
    · intro x
      by_cases hx : x ∈ after G univ v
      · obtain ⟨z, hz, he⟩ := hc ⟨x, hx⟩
        exact ⟨z.val, mem_insert_of_mem (mem_map_of_mem (residualEmbedding G v) hz),
          he.imp (congrArg Subtype.val) (fun h => h)⟩
      · refine ⟨v, mem_insert_self _ _, ?_⟩
        by_cases hvx : v = x
        · exact Or.inl hvx
        · exact Or.inr (by simpa [mem_after_iff, hvx] using hx)

/-- Insertion of the first vertex is a bijection from the residual jammed sets
onto the original jammed sets containing that vertex. -/
theorem jammedThrough_eq_map (v : V) :
    jammedThrough G v = (jammedSets (residualGraph G v)).map (completeFirstChoice G v) := by
  ext I
  simp only [jammedThrough, mem_filter, mem_jammedSets, mem_map]
  constructor
  · rintro ⟨hI, hv⟩
    let J := (I.erase v).subtype (· ∈ after G univ v)
    have hsub : ∀ x ∈ I.erase v, x ∈ after G univ v := by
      intro x hx
      have hxi := mem_erase.mp hx
      exact (mem_after_iff G univ v x).2 ⟨mem_univ _, Ne.symm hxi.1,
        ((jammed_iff G I).1 hI).1 v hv x hxi.2⟩
    have he : completeFirstChoice G v J = I := by
      change insert v ((I.erase v).subtype (· ∈ after G univ v) |>.map
        (residualEmbedding G v)) = I
      rw [subtype_map_of_mem hsub, insert_erase hv]
    exact ⟨J, (jammed_completeFirstChoice_iff G v J).1 (he ▸ hI), he⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨(jammed_completeFirstChoice_iff G v J).2 hJ, mem_insert_self _ _⟩

private theorem conditionalCDF_eq_static_residual (v : V) (k : ℕ) :
    (((jammedThrough G v).filter fun I => I.card ≤ k + 1).card : ℚ) /
        ((jammedThrough G v).card : ℚ) = static (residualGraph G v) k := by
  rw [static_eq_jammedSets, jammedThrough_eq_map, filter_map, card_map, card_map]
  simp only [Function.comp_apply, card_completeFirstChoice, Nat.add_le_add_iff_right]

/-- At positive cutoffs on a nonempty graph, the first-choice CDF is the average
residual static CDF with a cutoff lowered by one. The average is over first vertices. -/
theorem firstChoiceCDF_succ (hV : (univ : Finset V).Nonempty) (k : ℕ) :
    firstChoiceCDF G (k + 1) = (∑ v : V, static (residualGraph G v) k) /
      (Fintype.card V : ℚ) := by
  classical
  simp only [firstChoiceCDF, firstChoiceMass, ite_eq_right hV.ne_empty]
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, ← conditionalCDF_eq_static_residual]
  congr 3
  ext I
  simp only [jammedThrough, mem_filter, and_left_comm, and_comm, and_self]

omit [Fintype V] in
private theorem map_after_induce (a : Finset V) (s : Finset a) (v : a) :
    (after (G.induce (a : Set V)) s v).map (Function.Embedding.subtype _) =
      after G (s.map (Function.Embedding.subtype _)) v.val := by
  ext w
  simp only [mem_map, mem_after_iff, Function.Embedding.subtype_apply, SimpleGraph.induce_adj]
  constructor
  · rintro ⟨x, ⟨hx, hvx, ha⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, fun h => hvx (Subtype.ext h), ha⟩
  · rintro ⟨⟨x, hx, rfl⟩, hvx, ha⟩
    exact ⟨x, ⟨hx, fun h => hvx (congrArg Subtype.val h), ha⟩, rfl⟩

omit [Fintype V] in
private theorem seq_induce (a : Finset V) (k : ℕ) (s : Finset a) :
    seq (G.induce (a : Set V)) k s =
      seq G k (s.map (Function.Embedding.subtype _)) := by
  induction k generalizing s with
  | zero => simp [seq]
  | succ k ih =>
    simp only [seq, card_map, map_eq_empty]
    split
    · rfl
    · congr 1
      rw [sum_map]
      exact sum_congr rfl fun v _ => (ih _).trans (congrArg (seq G k) (map_after_induce G a s v))

private theorem seq_after_eq_residual (v : V) (k : ℕ) :
    seq G k (after G univ v) = seq (residualGraph G v) k univ := by
  have hmap : ((univ : Finset (after G univ v)).map (residualEmbedding G v)) =
      after G univ v := by
    ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.subtype_apply,
      Subtype.exists, exists_prop, exists_eq_right]
  exact (congrArg (seq G k) hmap).symm.trans
    (seq_induce G (after G univ v) k univ).symm

/-- The exact one-step induction transfer. Sequential-to-static lower-tail bounds
on the induced residual graphs and conditional rank-mean monotonicity on the original
graph give the sequential-to-static bound at every cutoff. -/
theorem seq_le_static_of_residual
    (hmono : FirstChoiceRankMonotone G)
    (hres : ∀ v : V, ∀ j : ℕ, seq (residualGraph G v) j univ ≤ static (residualGraph G v) j)
    (k : ℕ) : seq G k univ ≤ static G k := by
  by_cases hv : (univ : Finset V).Nonempty
  · cases k with
    | zero =>
      rw [seq, ite_eq_right hv.ne_empty, static_eq_jammedSets]
      positivity
    | succ k =>
      refine le_trans ?_ (firstChoiceCDF_le_static G hmono (k + 1))
      rw [seq, ite_eq_right hv.ne_empty, firstChoiceCDF_succ G hv]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum fun v _ => (seq_after_eq_residual G v k).trans_le (hres v k)
  · have hempty := not_nonempty_iff_eq_empty.mp hv
    let : IsEmpty V := ⟨fun v => by simpa [hempty] using (mem_univ v)⟩
    rw [static_eq_jammedSets, jammedSets_eq_singleton_empty, filter_singleton_empty, hempty]
    cases k <;> simp [seq]

end Residual
end Parking
