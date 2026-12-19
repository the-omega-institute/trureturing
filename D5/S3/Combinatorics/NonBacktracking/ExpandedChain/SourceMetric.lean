/- GID: D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform first-hit Kemeny averages for subdivided graph dart walks. -/

import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Kemeny
import D5.S3.Combinatorics.NonBacktracking.TailHittingTime

/-! # The edge-space metric of Li, Sun and Yang

The source is arXiv:2612.12817v1, equations (2.3) and (2.4). An identification
of the expanded states with the graph darts is supplied by a subdivision.
The local conditions are the compatibility of nonbacktracking successors
and preservation of endpoint degrees. -/

open Matrix

namespace D5.S3.Combinatorics.NonBacktracking.ExpandedChain

variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

omit [DecidableEq S] [DecidableEq T] in
private theorem sum_relabel (e : S ≃ T) (f : T → ℝ) :
    (∑ b, f (e b)) = ∑ b, f b := Equiv.sum_comp e f

/-- Relabeling preserves the mean, by equality already at every finite horizon. -/
theorem first_hit_relabel (e : S ≃ T) {P : Matrix S S ℝ} {U : Matrix T T ℝ}
    (hrow : P ∈ rowStochastic ℝ S) (he : ∀ a b, U (e a) (e b) = P a b)
    (a b : S) : firstHit U (e b) (e a) = firstHit P b a := by
  have hu : U ∈ rowStochastic ℝ T := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨?_, ?_⟩
    · intro x y
      obtain ⟨c, rfl⟩ := e.surjective x
      obtain ⟨d, rfl⟩ := e.surjective y
      rw [he]
      exact hrow.1 _ _
    · intro x
      obtain ⟨c, rfl⟩ := e.surjective x
      rw [← sum_relabel e (U (e c))]
      simp_rw [he]
      exact sum_row_of_mem_rowStochastic hrow c
  have htrunc (n : ℕ) (c : S) : truncatedFirstHit U (e b) n (e c) =
      truncatedFirstHit P b n c := by
    induction n generalizing c with
    | zero => simp [truncatedFirstHit, firstVisit]
    | succ n ih =>
      rw [truncated_succ hu, truncated_succ hrow]
      by_cases hc : c = b
      · simp [hc]
      · simp only [ite_eq_right hc, ite_eq_right (fun h => hc (e.injective h)),
          Matrix.mulVec, dotProduct]
        congr 1
        rw [← sum_relabel e (fun d => U (e c) d * truncatedFirstHit U (e b) n d)]
        simp_rw [he, ih]
  simp only [firstHit, htrunc]

/-- The uniform double average is invariant under the same relabeling as the means. -/
theorem uniform_kemeny_relabel (e : S ≃ T) {P : Matrix S S ℝ} {U : Matrix T T ℝ}
    (hrow : P ∈ rowStochastic ℝ S) (he : ∀ a b, U (e a) (e b) = P a b) :
    uniformKemeny U = uniformKemeny P := by
  unfold uniformKemeny targetAverage
  rw [← Fintype.card_congr e, ← sum_relabel e]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← sum_relabel e]
  simp_rw [first_hit_relabel e hrow he]

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The directed-edge first-hit Kemeny constant in (2.4), using the kernel in (2.3). -/
noncomputable def dartKemeny (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  uniformKemeny (TailHittingTime.transition G)

/-- A subdivision whose graph darts are identified with expanded states gives the
source metric. The transition equality follows from the local nonbacktracking
successor rules and degrees. -/
theorem dart_kemeny_of_subdivision {E : Type*} [Fintype E] [DecidableEq E] [Nonempty ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (dart : E × Fin 2 ≃ ι) (x : E → ℕ) (hx : ∀ e, 0 < x e)
    {Q : Matrix ι ι ℝ} (hrow : Q ∈ rowStochastic ℝ ι) (hcol : Q ∈ colStochastic ℝ ι)
    (hirr : Irreducible Q)
    (legal : ι → ι → Prop) [DecidableRel legal] (degree : ι → ℕ)
    (hQ : ∀ i j, Q i j = if legal i j then 1 / ((degree i : ℝ) - 1) else 0)
    (label : State (fun i => x (dart.symm i).1) ≃ G.Dart)
    (hinternal : ∀ a b (ha : a.2.val + 1 < x (dart.symm a.1).1),
      G.degree (label a).snd = 2 ∧
      (((label a).snd = (label b).fst ∧ label b ≠ (label a).symm) ↔
        b = ⟨a.1, ⟨a.2.val + 1, ha⟩⟩))
    (hterminal : ∀ a b, ¬ a.2.val + 1 < x (dart.symm a.1).1 →
      G.degree (label a).snd = degree a.1 ∧
      (((label a).snd = (label b).fst ∧ label b ≠ (label a).symm) ↔
        b.2.val = 0 ∧ legal a.1 b.1)) :
    G.edgeFinset.card = ∑ e, x e ∧
    dartKemeny G + 1 / 2 =
      edgeQuadratic Q dart (fun e => x e) / (2 * (G.edgeFinset.card : ℝ)) := by
  have hcard : Fintype.card G.Dart = 2 * ∑ e, x e := by
    rw [← Fintype.card_congr label, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact total_length_of_pairs dart x
  have hm : G.edgeFinset.card = ∑ e, x e := by
    rw [G.dart_card_eq_twice_card_edges] at hcard
    omega
  refine ⟨hm, ?_⟩
  have hℓ (i : ι) : 0 < x (dart.symm i).1 := hx _
  have he (a b : State (fun i => x (dart.symm i).1)) :
      TailHittingTime.transition G (label a) (label b) = transition Q a b := by
    unfold TailHittingTime.transition transition
    by_cases ha : a.2.val + 1 < x (dart.symm a.1).1
    · simp only [(hinternal a b ha).1, (hinternal a b ha).2, dite_eq_left ha]
      norm_num
    · simp only [(hterminal a b ha).1, (hterminal a b ha).2, dite_eq_right ha, hQ]
      by_cases hb : b.2.val = 0 <;> simp [hb]
  rw [dartKemeny, uniform_kemeny_relabel label (expanded_row hrow hℓ) he, hm, Nat.cast_sum]
  exact expanded_edge_quadratic hrow hcol hirr dart x hx

omit [DecidableEq V] in
private theorem unique_next_at_degree_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : G.Dart} (hdeg : G.degree a.snd = 2)
    (hb : a.snd = b.fst ∧ b ≠ a.symm) (hc : a.snd = c.fst ∧ c ≠ a.symm) : b = c := by
  classical
  let outgoing : Finset G.Dart := {d : G.Dart | d.fst = a.snd}
  have hcard : outgoing.card = 2 := (G.dart_fst_fiber_card_eq_degree a.snd).trans hdeg
  have hrev : a.symm ∈ outgoing := by simp [outgoing]
  have hle : (outgoing.erase a.symm).card ≤ 1 := by
    have h := Finset.card_erase_add_one hrev
    omega
  exact Finset.card_le_one_iff.mp hle
    (Finset.mem_erase.mpr ⟨hb.2, by simp [outgoing, hb.1]⟩)
    (Finset.mem_erase.mpr ⟨hc.2, by simp [outgoing, hc.1]⟩)

/-- For a subdivision given by labeled directed strands, degrees, endpoints and
reversal determine the first-hit metric of the graph. The local successor
equivalences follow from these geometric data. -/
theorem dart_kemeny_of_strands {E : Type*} [Fintype E] [DecidableEq E] [Nonempty ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (dart : E × Fin 2 ≃ ι) (x : E → ℕ) (hx : ∀ e, 0 < x e)
    {Q : Matrix ι ι ℝ} (hrow : Q ∈ rowStochastic ℝ ι) (hcol : Q ∈ colStochastic ℝ ι)
    (hirr : Irreducible Q)
    (head tail : ι → V) (rev : ι → ι)
    (hQ : ∀ i j, Q i j = if head i = tail j ∧ j ≠ rev i
      then 1 / ((G.degree (head i) : ℝ) - 1) else 0)
    (label : State (fun i => x (dart.symm i).1) ≃ G.Dart)
    (hstep : ∀ a (ha : a.2.val + 1 < x (dart.symm a.1).1),
      let b : State (fun i => x (dart.symm i).1) := ⟨a.1, ⟨a.2.val + 1, ha⟩⟩
      G.degree (label a).snd = 2 ∧
        (label a).snd = (label b).fst ∧ label b ≠ (label a).symm)
    (hentry : ∀ b, b.2.val = 0 → (label b).fst = tail b.1)
    (hexit : ∀ a, ¬ a.2.val + 1 < x (dart.symm a.1).1 → (label a).snd = head a.1)
    (hdisjoint : ∀ a b : State (fun i => x (dart.symm i).1),
      ¬ a.2.val + 1 < x (dart.symm a.1).1 →
      b.2.val ≠ 0 → head a.1 ≠ (label b).fst)
    (hrev : ∀ a : State (fun i => x (dart.symm i).1),
      ¬ a.2.val + 1 < x (dart.symm a.1).1 →
      (label a).symm = label ⟨rev a.1, ⟨0, hx (dart.symm (rev a.1)).1⟩⟩) :
    G.edgeFinset.card = ∑ e, x e ∧
    dartKemeny G + 1 / 2 =
      edgeQuadratic Q dart (fun e => x e) / (2 * (G.edgeFinset.card : ℝ)) := by
  refine dart_kemeny_of_subdivision G dart x hx hrow hcol hirr
    (fun i j => head i = tail j ∧ j ≠ rev i) (fun i => G.degree (head i)) hQ label ?_ ?_
  · intro a b ha
    obtain ⟨hd, hs⟩ := hstep a ha
    refine ⟨hd, fun hb => label.injective (unique_next_at_degree_two G hd hb hs), ?_⟩
    rintro rfl
    exact hs
  · intro a b ha
    refine ⟨congrArg (fun v => G.degree v) (hexit a ha), ?_⟩
    have hre := hrev a ha
    have hx' := hexit a ha
    by_cases hb : b.2.val = 0
    · have hr :
          label b ≠ (label a).symm ↔ b.1 ≠ rev a.1 := by
        rw [hre]
        constructor
        · intro h he
          apply h
          congr 1
          rcases b with ⟨i, s⟩
          dsimp at he hb
          subst i
          rw [show s = ⟨0, _⟩ from Fin.ext hb]
        · intro h he
          exact h (congrArg Sigma.fst (label.injective he))
      simp only [hx', hentry b hb, hr, hb, true_and]
    · have hne : (label a).snd ≠ (label b).fst := hx' ▸ hdisjoint a b ha hb
      simp [hb, hne]

end D5.S3.Combinatorics.NonBacktracking.ExpandedChain
