/- GID: D5/S3/Combinatorics/SquareTilings/StageLocalLemma
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage local lemma for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageBlockers
import D5.S3.Combinatorics.SquareTilings.BernoulliLocalLemma

/-! Develop stage local lemma for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

def degreeUses (vertices : Fin n → Finset V) (v : V) (f : Fin n) : Prop :=
  ∃ edge ∈ star vertices v, blocksAt vertices v edge f

theorem survivingDegree_dependsOn (vertices : Fin n → Finset V) (v : V) :
    gkwDependsOn (degreeUses vertices v)
      (survivingDegree (star vertices v) (blocksAt vertices v)) := by
  classical
  intro x y h
  unfold survivingDegree
  apply Finset.sum_congr rfl
  intro edge he
  have hEq : (∀ f, blocksAt vertices v edge f → x f = false) ↔
      (∀ f, blocksAt vertices v edge f → y f = false) := by
    exact forall_congr' fun f => forall_congr' fun hf => by
      rw [h f ⟨edge, he, hf⟩]
  simp [hEq]

open Classical in
theorem degreeUses_card_le (vertices : Fin n → Finset V) (v : V)
    (degree : ℕ) (hsize : ∀ f, (vertices f).card = 4)
    (hdegree : ∀ u, (star vertices u).card ≤ degree) :
    (Finset.univ.filter (degreeUses vertices v)).card ≤ degree * (3 * degree) := by
  have hSets : Finset.univ.filter (degreeUses vertices v) =
      (star vertices v).biUnion
        (fun edge => Finset.univ.filter (blocksAt vertices v edge)) := by
    ext f
    simp [degreeUses]
  rw [hSets]
  exact (Finset.card_biUnion_le_card_mul _ _ _ (blockers_card_le vertices v degree hsize hdegree)
    ).trans (Nat.mul_le_mul_right _ (hdegree v))

open Classical in
theorem degreeUsers_card_le [Fintype V] (vertices : Fin n → Finset V) (f : Fin n)
    (degree : ℕ) (hsize : ∀ edge, (vertices edge).card = 4)
    (hdegree : ∀ u, (star vertices u).card ≤ degree) :
    (Finset.univ.filter fun v => degreeUses vertices v f).card ≤ 4 * (degree * 4) := by
  have hSub : (Finset.univ.filter fun v => degreeUses vertices v f) ⊆
      (vertices f).biUnion (fun u => (star vertices u).biUnion vertices) := by
    intro v hv
    obtain ⟨edge, he, _, u, hue, huf⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_biUnion.mpr ⟨u, huf, Finset.mem_biUnion.mpr
      ⟨edge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue⟩, (Finset.mem_filter.mp he).2⟩⟩
  apply (Finset.card_le_card hSub).trans
  rw [← hsize f]
  refine Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => ?_)
  exact (Finset.card_biUnion_le_card_mul _ _ _ fun edge _ => (hsize edge).le).trans
    (by simpa [hsize f] using Nat.mul_le_mul_right 4 (hdegree u))

open Classical in
theorem degreeNeighbors_card_le [Fintype V] (vertices : Fin n → Finset V) (v : V)
    (degree : ℕ) (hsize : ∀ f, (vertices f).card = 4)
    (hdegree : ∀ u, (star vertices u).card ≤ degree) :
    (gkwOverlapNeighbors (degreeUses vertices) v).card ≤ 48 * degree ^ 3 := by
  have hSub : gkwOverlapNeighbors (degreeUses vertices) v ⊆
      (Finset.univ.filter (degreeUses vertices v)).biUnion
        (fun f => Finset.univ.filter fun u => degreeUses vertices u f) := by
    intro u hu
    obtain ⟨_, _, f, hvf, huf⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huf⟩⟩
  calc
    _ ≤ (Finset.univ.filter (degreeUses vertices v)).card * (4 * (degree * 4)) :=
      (Finset.card_le_card hSub).trans (Finset.card_biUnion_le_card_mul _ _ _
        (fun f _ => degreeUsers_card_le vertices f degree hsize hdegree))
    _ ≤ (degree * (3 * degree)) * (4 * (degree * 4)) :=
      Nat.mul_le_mul_right _ (degreeUses_card_le vertices v degree hsize hdegree)
    _ = _ := by ring

theorem goodDegrees_prob_lower [Fintype V] {p x a : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hx : 0 ≤ x) (hx₁ : x < 1) (ha : 0 < a)
    (vertices : Fin n → Finset V) (degree codegree : ℕ) (hcodegreePos : 0 < codegree)
    (hsize : ∀ f, (vertices f).card = 4)
    (hdegree : ∀ u, (star vertices u).card ≤ degree)
    (hcodegree : ∀ v u, u ≠ v → ((star vertices v).filter fun edge => u ∈ vertices edge).card
      ≤ codegree)
    (hSmall : 2 * Real.exp (-(a ^ 2 /
        (4 * (p * ((4 * (codegree : ℝ)) * (3 * (degree : ℝ)^2))) +
          2 * a * (4 * (codegree : ℝ))))) ≤ x * (1 - x) ^ (48 * degree ^ 3)) :
    (1 - x) ^ Fintype.card V ≤
      gkwBernoulliProb p (fun marks =>
        ∀ v, |survivingDegree (star vertices v) (blocksAt vertices v) marks -
          gkwBernoulliMean p (survivingDegree (star vertices v) (blocksAt vertices v))| < a) := by
  let event (v : V) : Set (Fin n → Bool) := {marks |
    a ≤ |survivingDegree (star vertices v) (blocksAt vertices v) marks -
      gkwBernoulliMean p (survivingDegree (star vertices v) (blocksAt vertices v))|}
  have hUses (v : V) (m₀ m₁ : Fin n → Bool)
      (hm : ∀ f, degreeUses vertices v f → m₀ f = m₁ f) : (m₀ ∈ event v ↔ m₁ ∈ event v) := by
    have he := survivingDegree_dependsOn vertices v m₀ m₁ hm
    simp [event, he]
  have hEvent (v : V) : gkwBernoulliSetProb p (event v) ≤
      x * (1 - x) ^ (gkwOverlapNeighbors (degreeUses vertices) v).card := by
    apply (stageDegree_concentration hp hp₁ ha vertices v degree codegree hcodegreePos
      hsize hdegree (hcodegree v)).trans
    apply hSmall.trans
    apply mul_le_mul_of_nonneg_left _ hx
    exact pow_le_pow_of_le_one (by linarith) (by linarith)
      (degreeNeighbors_card_le vertices v degree hsize hdegree)
  have hLLL := gkw_bernoulli_local_lemma hp hp₁ hx hx₁ (degreeUses vertices) event hUses hEvent
    Finset.univ
  have hSet : gkwAvoid event Finset.univ =
      {marks | ∀ v, |survivingDegree (star vertices v) (blocksAt vertices v) marks -
          gkwBernoulliMean p (survivingDegree (star vertices v) (blocksAt vertices v))| < a} := by
    ext marks
    simp [gkwAvoid, event]
  rw [hSet, Finset.card_univ] at hLLL
  exact hLLL

end GKWSquareStage

end GKW
