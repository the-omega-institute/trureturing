/- GID: D5/S3/Combinatorics/SquareTilings/StageBlockers
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage blockers for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageDegree

/-! Develop stage blockers for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

def star (vertices : Fin n → Finset V) (v : V) : Finset (Fin n) :=
  Finset.univ.filter fun edge => v ∈ vertices edge

def blocksAt (vertices : Fin n → Finset V) (v : V) (edge f : Fin n) : Prop :=
  v ∉ vertices f ∧ ∃ u ∈ vertices edge, u ∈ vertices f

open Classical in
theorem affectedCount_le (vertices : Fin n → Finset V) (v : V)
    (codegree : ℕ) (hsize : ∀ f, (vertices f).card = 4)
    (hcodegree : ∀ u, u ≠ v → ((star vertices v).filter fun edge => u ∈ vertices edge).card
      ≤ codegree) (f : Fin n) :
    affectedCount (star vertices v) (blocksAt vertices v) f ≤ 4 * codegree := by
  unfold affectedCount
  norm_cast
  by_cases hv : v ∈ vertices f
  · simp [blocksAt, hv]
  have hSub : (star vertices v).filter (fun edge => blocksAt vertices v edge f) ⊆
      (vertices f).biUnion (fun u => (star vertices v).filter fun edge => u ∈ vertices edge) := by
    intro edge hedge
    obtain ⟨he, _, u, hue, huf⟩ := Finset.mem_filter.mp hedge
    exact Finset.mem_biUnion.mpr ⟨u, huf, Finset.mem_filter.mpr ⟨he, hue⟩⟩
  apply (Finset.card_le_card hSub).trans
  rw [← hsize f]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun u hu =>
    hcodegree u (fun h => hv (h ▸ hu))

open Classical in
theorem blockers_card_le (vertices : Fin n → Finset V) (v : V)
    (degree : ℕ) (hsize : ∀ f, (vertices f).card = 4)
    (hdegree : ∀ u, (star vertices u).card ≤ degree)
    (edge : Fin n) (he : edge ∈ star vertices v) :
    (Finset.univ.filter (blocksAt vertices v edge)).card ≤ 3 * degree := by
  have hSub : Finset.univ.filter (blocksAt vertices v edge) ⊆
      ((vertices edge).erase v).biUnion (star vertices) := by
    intro f hf
    obtain ⟨_, hv, u, hue, huf⟩ := Finset.mem_filter.mp hf
    have huv : u ≠ v := fun h => hv (h ▸ huf)
    exact Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_erase.mpr ⟨huv, hue⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huf⟩⟩
  have hve : v ∈ vertices edge := (Finset.mem_filter.mp he).2
  have hCard : ((vertices edge).erase v).card = 3 := by
    rw [Finset.card_erase_of_mem hve, hsize]
  apply (Finset.card_le_card hSub).trans
  rw [← hCard]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun u _ => hdegree u

theorem affectedCount_sum_le (vertices : Fin n → Finset V) (v : V)
    (degree : ℕ) (hsize : ∀ f, (vertices f).card = 4)
    (hdegree : ∀ u, (star vertices u).card ≤ degree) :
    ∑ f, affectedCount (star vertices v) (blocksAt vertices v) f ≤
      3 * (degree : ℝ)^2 := by
  classical
  rw [affectedCount_sum]
  calc
    _ ≤ ∑ _ ∈ star vertices v, (3 * (degree : ℝ)) := Finset.sum_le_sum fun edge he => by
      exact_mod_cast blockers_card_le vertices v degree hsize hdegree edge he
    _ = ((star vertices v).card : ℝ) * (3 * (degree : ℝ)) := by simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (show ((star vertices v).card : ℝ) ≤ degree by exact_mod_cast hdegree v)
        (show 0 ≤ 3 * (degree : ℝ) by positivity)
      nlinarith only [h]

theorem stageDegree_concentration {p a : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (ha : 0 < a)
    (vertices : Fin n → Finset V) (v : V)
    (degree codegree : ℕ) (hcodegreePos : 0 < codegree)
    (hsize : ∀ f, (vertices f).card = 4)
    (hdegree : ∀ u, (star vertices u).card ≤ degree)
    (hcodegree : ∀ u, u ≠ v → ((star vertices v).filter fun edge => u ∈ vertices edge).card
      ≤ codegree) :
    gkwBernoulliProb p (fun marks =>
        a ≤ |survivingDegree (star vertices v) (blocksAt vertices v) marks -
          gkwBernoulliMean p (survivingDegree (star vertices v) (blocksAt vertices v))|) ≤
      2 * Real.exp (-(a ^ 2 /
        (4 * (p * ((4 * (codegree : ℝ)) * (3 * (degree : ℝ)^2))) +
          2 * a * (4 * (codegree : ℝ))))) :=
  survivingDegree_concentration hp hp₁ ha (by positivity) (star vertices v)
    (blocksAt vertices v) (affectedCount_le vertices v codegree hsize hcodegree)
    (affectedCount_sum_le vertices v degree hsize hdegree)

open Classical in
theorem survivingDegree_eq_residual (vertices : Fin n → Finset V) (v : V)
    (marks : Fin n → Bool) (hv : ∀ f ∈ star vertices v, marks f = false) :
    survivingDegree (star vertices v) (blocksAt vertices v) marks =
      (((star vertices v).filter
        (fun edge => ∀ f, (∃ u ∈ vertices edge, u ∈ vertices f) → marks f = false)).card : ℝ) := by
  have hEq (edge : Fin n) :
      (∀ f, blocksAt vertices v edge f → marks f = false) ↔
        (∀ f, (∃ u ∈ vertices edge, u ∈ vertices f) → marks f = false) := by
    constructor
    · intro hb f hf
      by_cases hvf : v ∈ vertices f
      · exact hv f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf⟩)
      · exact hb f ⟨hvf, hf⟩
    · exact fun hr f hf => hr f hf.2
  simp [survivingDegree, hEq]

end GKWSquareStage

end GKW
