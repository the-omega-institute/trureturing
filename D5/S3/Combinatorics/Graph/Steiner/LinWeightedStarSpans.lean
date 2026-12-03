/- GID: D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The law of all weighted subtree spans of a star determines and is determined by the first-pair sum and ordered tail law. -/

import D5.S3.Combinatorics.Graph.Steiner.LinWeightedStarKernel
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Logic.Equiv.Option

/-!
# Subtree spans of finite weighted stars

The graph has the center `none` and labelled leaves `some i`. The span is
the union of the edges on the unique simple paths between selected leaves.
Its length is the sum of the actual edge weights. The resulting observation
is Lin's joint length sequence `(W₂, …, Wₙ)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace LinWeightedStar

/-- The star on one center and `n` labelled leaves. -/
abbrev star (n : ℕ) : SimpleGraph (Option (Fin n)) :=
  SimpleGraph.starGraph none

/-- The edge joining a labelled leaf to the center. -/
def spoke {n : ℕ} (i : Fin n) : Sym2 (Option (Fin n)) :=
  s(none, some i)

private theorem spoke_injective (n : ℕ) : Function.Injective (@spoke n) := by
  intro i j h
  simpa [spoke, Sym2.eq_iff] using h

/-- Assign each spoke its pendant length. Nonedges are assigned zero. -/
def edgeWeight {n : ℕ} (length : Fin n → ℝ) : Sym2 (Option (Fin n)) → ℝ :=
  Sym2.lift ⟨fun u v => match u, v with
    | none, some i | some i, none => length i
    | _, _ => 0,
    by intro u v; cases u <;> cases v <;> rfl⟩

@[simp] private theorem edgeWeight_spoke {n : ℕ} (length : Fin n → ℝ) (i : Fin n) :
    edgeWeight length (spoke i) = length i := rfl

/-- For `n ≥ 2`, the degree-one vertices are precisely the labelled leaves. -/
private theorem degree_one_iff {n : ℕ} (hn : 2 ≤ n) (v : Option (Fin n)) :
    (star n).degree v = 1 ↔ ∃ i, v = some i := by
  cases v with
  | none =>
    have h : (star n).degree none = n := by
      rw [SimpleGraph.degree_starGraph_center]
      simp
    simp [h, show n ≠ 1 by omega]
  | some i =>
    have h := SimpleGraph.degree_starGraph_of_ne_center
      (r := (none : Option (Fin n))) (v := some i) (by simp)
    simp [h]

/-- A graph isomorphism between stars preserves every edge length. -/
def PreservesWeights {n : ℕ} (f : star n ≃g star n) (x y : Fin n → ℝ) : Prop :=
  ∀ u v, (star n).Adj u v → edgeWeight y (s(f u, f v)) = edgeWeight x (s(u, v))

/-- Sorted palette profiles classify these weighted stars up to graph isomorphism. -/
theorem weightedIso_iff_sortProfile_eq {n m : ℕ} (hn : 2 ≤ n)
    {palette : Fin m → ℝ} (hpal : Function.Injective palette) (c d : Fin n → Fin m) :
    (∃ f : star n ≃g star n, PreservesWeights f (palette ∘ c) (palette ∘ d)) ↔
      sortProfile c = sortProfile d := by
  constructor
  · rintro ⟨f, hf⟩
    have hcenter : f none = none := by
      cases h : f none with
      | none => rfl
      | some j =>
        have hdeg := (degree_one_iff hn (some j)).mpr ⟨j, rfl⟩
        have hpres := f.degree_eq none
        rw [h, hdeg] at hpres
        obtain ⟨i, hi⟩ := (degree_one_iff hn none).mp hpres.symm
        cases hi
    let ρ : Equiv.Perm (Fin n) := f.toEquiv.removeNone
    have hleaf (i : Fin n) : f (some i) = some (ρ i) := by
      apply (Equiv.removeNone_some f.toEquiv _).symm
      cases h : f (some i) with
      | some j => exact ⟨j, rfl⟩
      | none => exact False.elim (Option.some_ne_none i (f.injective (h.trans hcenter.symm)))
    have htuple : c = d ∘ ρ := by
      funext i
      apply hpal
      have h := hf none (some i) (SimpleGraph.starGraph_center_adj (by simp))
      rw [hcenter, hleaf] at h
      exact h.symm
    calc
      sortProfile c = sortProfile (d ∘ ρ) := congrArg sortProfile htuple
      _ = sortProfile d := sortProfile_comp_perm d ρ
  · intro h
    let ρ : Equiv.Perm (Fin n) := (Tuple.sort c).symm.trans (Tuple.sort d)
    have htuple (i : Fin n) : d (ρ i) = c i := by
      have hi := congrFun (congrArg Subtype.val h) ((Tuple.sort c).symm i)
      change c (Tuple.sort c ((Tuple.sort c).symm i)) = d (ρ i) at hi
      rwa [Equiv.apply_symm_apply, eq_comm] at hi
    let f : star n ≃g star n :=
      { ρ.optionCongr with
        map_rel_iff' := by
          intro u v
          cases u <;> cases v <;> simp [Equiv.optionCongr] }
    refine ⟨f, ?_⟩
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => simp at huv
      | some j => exact congrArg palette (htuple j)
    | some i =>
      cases v with
      | none => exact congrArg palette (htuple i)
      | some j => simp at huv

private def leafPath {n : ℕ} (i j : Fin n) : (star n).Walk (some i) (some j) :=
  .cons (SimpleGraph.starGraph_center_adj' (by simp))
    (.cons (SimpleGraph.starGraph_center_adj (by simp)) .nil)

private theorem leafPath_isPath {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (leafPath i j).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  simp [leafPath, SimpleGraph.Walk.support_cons, h]

private theorem leafPath_edgeSet {n : ℕ} (i j : Fin n) :
    (leafPath i j).edgeSet = {spoke i, spoke j} := by
  simp [leafPath, SimpleGraph.Walk.edgeSet_cons, SimpleGraph.Walk.edgeSet_nil,
    spoke, (@Sym2.eq_swap _ (some i) none)]

/-- Finite union of the simple-path edge sets between the selected leaves. -/
noncomputable def spanEdges {n : ℕ} (selected : Finset (Fin n)) :
    Finset (Sym2 (Option (Fin n))) := by
  classical
  exact Finset.univ.filter fun e =>
    ∃ i ∈ selected, ∃ j ∈ selected, ∃ p : (star n).Walk (some i) (some j),
      p.IsPath ∧ e ∈ p.edgeSet

/-- With at least two selected leaves, the span contains exactly their spokes. -/
theorem spanEdges_eq_image {n : ℕ} {selected : Finset (Fin n)}
    (hcard : 1 < selected.card) :
    spanEdges selected = selected.image spoke := by
  classical
  have ht := SimpleGraph.isTree_starGraph (none : Option (Fin n))
  ext e
  simp only [spanEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, j, hj, p, hp, he⟩
    by_cases hij : i = j
    · subst j
      have heq := (ht.existsUnique_path (some i) (some i)).unique hp
        (show (SimpleGraph.Walk.nil : (star n).Walk (some i) (some i)).IsPath by simp)
      simp [heq, SimpleGraph.Walk.edgeSet_nil] at he
    · have heq := (ht.existsUnique_path (some i) (some j)).unique hp (leafPath_isPath hij)
      rw [heq, leafPath_edgeSet] at he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      exact he.elim (fun h => ⟨i, hi, h.symm⟩) (fun h => ⟨j, hj, h.symm⟩)
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard
    obtain ⟨j, hj, hij⟩ : ∃ j ∈ selected, i ≠ j := by
      by_cases h : i = a
      · exact ⟨b, hb, h.trans_ne hab⟩
      · exact ⟨a, ha, h⟩
    refine ⟨i, hi, j, hj, leafPath i j, leafPath_isPath hij, ?_⟩
    rw [leafPath_edgeSet]
    exact Set.mem_insert _ _

/-- The length of a span is the sum of its graph edge weights. -/
noncomputable def spanLength {n : ℕ} (length : Fin n → ℝ) (selected : Finset (Fin n)) : ℝ :=
  ∑ e ∈ spanEdges selected, edgeWeight length e

private theorem spanLength_eq_sum {n : ℕ} (length : Fin n → ℝ) {selected : Finset (Fin n)}
    (hcard : 1 < selected.card) :
    spanLength length selected = ∑ i ∈ selected, length i := by
  classical
  rw [spanLength, spanEdges_eq_image hcard, Finset.sum_image (spoke_injective n).injOn]
  simp

/-- The first `k + 2` leaf labels in the permutation. -/
def leafPrefix {r : ℕ} (σ : Equiv.Perm (Fin (r + 2))) (k : Fin (r + 1)) :
    Finset (Fin (r + 2)) :=
  (Finset.univ.filter fun i : Fin (r + 2) => i.val < k.val + 2).image σ

private theorem prefix_card_gt_one {r : ℕ} (σ : Equiv.Perm (Fin (r + 2)))
    (k : Fin (r + 1)) : 1 < (leafPrefix σ k).card := by
  apply Finset.one_lt_card_iff.mpr
  refine ⟨σ 0, σ 1, ?_, ?_, σ.injective.ne (by simp)⟩
  · apply Finset.mem_image_of_mem
    simp
  · apply Finset.mem_image_of_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_one]
    omega

/-- Lin's joint sequence, with coordinate `k` recording `W (k + 2)`. -/
noncomputable def spanSequence {r m : ℕ} (palette : Fin m → ℝ) (c : Fin (r + 2) → Fin m)
    (σ : Equiv.Perm (Fin (r + 2))) (k : Fin (r + 1)) : ℝ :=
  spanLength (palette ∘ c) (leafPrefix σ k)

/-- Reconstruct the length sequence from the first-pair sum and tail increments. -/
noncomputable def cumulative {r : ℕ} (z : Reading r) (k : Fin (r + 1)) : ℝ :=
  z.1 + ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k.val), z.2 i

private theorem cumulative_start {r : ℕ} (z : Reading r) : cumulative z 0 = z.1 := by
  simp [cumulative]

private theorem cumulative_step {r : ℕ} (z : Reading r) (i : Fin r) :
    cumulative z i.succ = cumulative z i.castSucc + z.2 i := by
  have hfilter :
      (Finset.univ.filter fun j : Fin r => j.val < i.succ.val) =
        insert i (Finset.univ.filter fun j : Fin r => j.val < i.castSucc.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, ← Fin.val_inj]
    omega
  rw [cumulative, hfilter, Finset.sum_insert (by simp), cumulative, add_left_comm, add_comm (z.2 i)]

private theorem cumulative_injective (r : ℕ) : Function.Injective (@cumulative r) := by
  intro z w h
  apply Prod.ext
  · simpa only [cumulative_start] using congrFun h 0
  · funext i
    have hbefore := congrFun h i.castSucc
    have hafter := congrFun h i.succ
    rw [cumulative_step, cumulative_step, hbefore] at hafter
    exact add_left_cancel hafter

private theorem cumulative_surjective (r : ℕ) : Function.Surjective (@cumulative r) := by
  intro w
  refine ⟨(w 0, fun i => w i.succ - w i.castSucc), ?_⟩
  funext k
  induction k using Fin.induction with
  | zero => exact cumulative_start _
  | succ i ih =>
    rw [cumulative_step, ih]
    change w i.castSucc + (w i.succ - w i.castSucc) = w i.succ
    rw [← add_sub_assoc, add_sub_cancel_left]

/-- The graph span sequence equals the cumulative reading, for every leaf ordering. -/
theorem spanSequence_eq_cumulative {r m : ℕ} (palette : Fin m → ℝ)
    (c : Fin (r + 2) → Fin m) (σ : Equiv.Perm (Fin (r + 2))) :
    spanSequence palette c σ = cumulative (read palette c σ) := by
  funext k
  classical
  rw [spanSequence, spanLength_eq_sum _ (prefix_card_gt_one σ k), leafPrefix,
    Finset.sum_image σ.injective.injOn]
  simp only [Finset.sum_filter, Function.comp_apply, cumulative, read]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, Nat.succ_lt_succ_iff, ite_eq_left]
  simp only [add_assoc, Fin.succ_zero_eq_one]

/-- Point masses of the joint law of the weighted subtree-span sequence. -/
noncomputable def spanLaw {r m : ℕ} (palette : Fin m → ℝ) (μ : Profile (r + 2) m → ℝ)
    (w : Fin (r + 1) → ℝ) : ℝ :=
  ∑ c, μ c * uniformMass (spanSequence palette c.1) w

private theorem spanLaw_cumulative {r m : ℕ} (palette : Fin m → ℝ)
    (μ : Profile (r + 2) m → ℝ) (z : Reading r) :
    spanLaw palette μ (cumulative z) = law palette μ z := by
  classical
  simp only [spanLaw, law, kernel, uniformMass, spanSequence_eq_cumulative,
    (cumulative_injective r).eq_iff]
  apply Finset.sum_congr rfl
  intro c _
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> simp_all

/-- The two observations give equivalent equality tests for mixtures. -/
theorem spanLaw_eq_iff {r m : ℕ} (palette : Fin m → ℝ)
    (μ ν : Profile (r + 2) m → ℝ) :
    spanLaw palette μ = spanLaw palette ν ↔ law palette μ = law palette ν := by
  constructor
  · intro h
    funext z
    simpa only [spanLaw_cumulative] using congrFun h (cumulative z)
  · intro h
    funext w
    obtain ⟨z, rfl⟩ := cumulative_surjective r w
    simpa only [spanLaw_cumulative] using congrFun h z

/-- The length-sequence law on the actual finite stars is injective below the cutoff. -/
theorem spanLaw_injective {r m : ℕ} {palette : Fin m → ℝ} (hpal : StrictMono palette)
    (bound : m ≤ 2 * (r + 2) - 2) : Function.Injective (spanLaw (r := r) palette) := by
  intro μ ν h
  exact law_injective hpal bound ((spanLaw_eq_iff palette μ ν).mp h)

end LinWeightedStar
