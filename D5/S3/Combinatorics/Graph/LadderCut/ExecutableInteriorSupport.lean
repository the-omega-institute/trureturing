/- GID: D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.supportedFourBool_eq_true_iff; instance=D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.separatedGapsInput; result=D5/S3/Combinatorics/Graph/LadderCut/ExecutableInteriorSupport.supportedFourBool_eq_true_iff
   digest: An executable classifier and enumeration recover literal interior support. -/

import D5.S3.Combinatorics.Graph.LadderCut.EarlierCandidates
import D5.S3.Combinatorics.Graph.LadderCut.FiveDeletionSupportedShelling
import Mathlib.Order.Interval.Finset.Fin

/-! The literal supported four-sets in an interior maximum-label block can be
computed from column starts, incoming boundary loss and the earlier-candidate
filter. -/

set_option autoImplicit false

namespace BipartiteLadder.ExecutableInteriorSupport

variable {n : ℕ}

/-- The vertices with physical label smaller than the distinguished label. -/
def earlierLabels (m : Vertex n) : Finset (Vertex n) :=
  Finset.univ.filter fun w => fourDeletionVertexRank w < fourDeletionVertexRank m

/-- The earlier vertices left after deleting the proposed four-set. -/
def earlierSurvivors (m : Vertex n) (A : Finset (Vertex n)) : Finset (Vertex n) :=
  earlierLabels m \ A

/-- The start and candidate test after selecting a four-set of earlier labels. -/
def supportTest (twisted : Bool) (hn : 3 ≤ n) (m : Vertex n) (A : Finset (Vertex n)) :
    Bool :=
  letI : NeZero n := ⟨by omega⟩
  let hn₂ : 2 ≤ n := by omega
  let starts := startCount twisted hn₂ A
  decide (2 ≤ starts) ||
    (decide (starts = 1) && decide (incomingLoss twisted hn₂ A m = 1) &&
      decide (earlierCandidates twisted hn A (earlierSurvivors m A)).Nonempty)

/-- Test the literal supported family on an arbitrary deletion set. -/
def supportedFourBool (twisted : Bool) (hn : 3 ≤ n) (m : Vertex n)
    (A : Finset (Vertex n)) : Bool :=
  if A.card = 4 then
    if A ⊆ earlierLabels m then supportTest twisted hn m A else false
  else false

private theorem mem_earlierLabels {m w : Vertex n} :
    w ∈ earlierLabels m ↔ fourDeletionVertexRank w < fourDeletionVertexRank m := by
  simp [earlierLabels]

private theorem earlier_of_column_lt {i j : Fin n} {s r : Bool} (h : j < i) :
    fourDeletionVertexRank (j, r) < fourDeletionVertexRank (i, s) := by
  change j.val < i.val at h
  cases r <;> cases s <;> simp [fourDeletionVertexRank] <;> omega

private theorem two_mul_le_card_earlier (i : Fin n) (s : Bool) :
    2 * i.val ≤ (earlierLabels (i, s)).card := by
  let lower : Finset (Vertex n) := Finset.Iio i ×ˢ (Finset.univ : Finset Bool)
  have hsub : lower ⊆ earlierLabels (i, s) := by
    intro w hw
    rcases w with ⟨j, r⟩
    exact mem_earlierLabels.mpr
      (earlier_of_column_lt (Finset.mem_Iio.mp (Finset.mem_product.mp hw).1))
  have hcard : lower.card = 2 * i.val := by
    simp [lower, Finset.card_product, Fin.card_Iio, Nat.mul_comm]
  exact hcard ▸ Finset.card_le_card hsub

private theorem card_earlierSurvivors_ge_two (i : Fin n) (s : Bool) (hi : 3 ≤ i.val)
    {A : Finset (Vertex n)} (hsize : A.card = 4) (hsub : A ⊆ earlierLabels (i, s)) :
    2 ≤ (earlierSurvivors (i, s) A).card := by
  have hcard := two_mul_le_card_earlier i s
  rw [earlierSurvivors, Finset.card_sdiff_of_subset hsub, hsize]
  omega

private theorem mem_supportedFourSets_iff [NeZero n] (twisted : Bool) (hn₂ : 2 ≤ n)
    (m : Vertex n) (A : Finset (Vertex n)) :
    A ∈ supportedFourSets twisted hn₂ m ↔
      (A ⊆ earlierLabels m ∧ A.card = 4) ∧
        ∃ w ∈ earlierSurvivors m A,
          ¬ (rowSurvivorGraph twisted hn₂ (insert m A)).Connected ∧
          ¬ (rowSurvivorGraph twisted hn₂ (insert w A)).Connected := by
  classical
  unfold supportedFourSets
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  change (A ⊆ earlierLabels m ∧ A.card = 4) ∧
      (¬ (rowSurvivorGraph twisted hn₂ (insert m A)).Connected ∧
        ∃ w ∈ earlierLabels m, w ∉ A ∧
          ¬ (rowSurvivorGraph twisted hn₂ (insert w A)).Connected) ↔ _
  simp only [earlierSurvivors, Finset.mem_sdiff]
  constructor
  · rintro ⟨hpre, hm, w, hlt, hwA, hw⟩
    exact ⟨hpre, w, ⟨hlt, hwA⟩, hm, hw⟩
  · rintro ⟨hpre, w, ⟨hlt, hwA⟩, hm, hw⟩
    exact ⟨hpre, hm, w, hlt, hwA, hw⟩

private theorem supportTest_iff (twisted : Bool) (hn : 3 ≤ n)
    (i : Fin n) (s : Bool) (hi : 3 ≤ i.val) (hnext : i.val + 1 < n)
    (A : Finset (Vertex n)) (hsize : A.card = 4) (hsub : A ⊆ earlierLabels (i, s)) :
    letI : NeZero n := ⟨by omega⟩
    let hn₂ : 2 ≤ n := by omega
    supportTest twisted hn (i, s) A = true ↔
      ∃ w ∈ earlierSurvivors (i, s) A,
        ¬ (rowSurvivorGraph twisted hn₂ (insert (i, s) A)).Connected ∧
        ¬ (rowSurvivorGraph twisted hn₂ (insert w A)).Connected := by
  let : NeZero n := ⟨by omega⟩
  let hn₂ : 2 ≤ n := by omega
  let m : Vertex n := (i, s)
  let P := earlierSurvivors m A
  have hm : m ∉ earlierLabels m := fun h => (Nat.lt_irrefl _) (mem_earlierLabels.mp h)
  have hsurv : m ∉ A := fun h => hm (hsub h)
  have hnextVal : (next i).val = i.val + 1 := by
    rcases next_index i with h | ⟨_, h⟩
    · exact h
    · omega
  have hfull (r : Bool) : (next m.1, r) ∉ A := by
    intro hr
    have hrank := mem_earlierLabels.mp (hsub hr)
    have hstep : i < next i := by
      change i.val < (next i).val
      omega
    have hmRank : fourDeletionVertexRank m < fourDeletionVertexRank (next m.1, r) :=
      earlier_of_column_lt hstep
    exact (Nat.not_lt_of_ge hmRank.le) hrank
  have hP : 2 ≤ P.card := card_earlierSurvivors_ge_two i s hi hsize hsub
  have hmP : m ∉ P := fun h => hm (Finset.mem_sdiff.mp h).1
  have hsurvP (w : Vertex n) (hw : w ∈ P) : w ∉ A := (Finset.mem_sdiff.mp hw).2
  have hcandidates :
      (earlierCandidates twisted hn A P).Nonempty ↔
        ∃ w ∈ P, occupancyLoss A w < (lostBoundaries twisted hn₂ A w).card := by
    change (∃ w, w ∈ earlierCandidates twisted hn A P) ↔ _
    simp only [earlierCandidates, Finset.mem_filter]
    exact exists_congr fun w =>
      and_congr_right fun hw => (earlier_candidate_iff twisted hn A w (hsurvP w hw)).symm
  change supportTest twisted hn m A = true ↔ _
  rw [interior_support_iff twisted hn₂ A m P hsurv hfull hP hmP hsurvP]
  simp only [supportTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [hcandidates, and_assoc]

/-- The Boolean decides literal support on every input set at an interior label. -/
theorem supportedFourBool_eq_true_iff (twisted : Bool)
    (i : Fin n) (s : Bool) (hi : 3 ≤ i.val) (hnext : i.val + 1 < n)
    (A : Finset (Vertex n)) :
    letI : NeZero n := ⟨by omega⟩
    supportedFourBool twisted (by omega) (i, s) A = true ↔
      A ∈ supportedFourSets twisted (by omega) (i, s) := by
  let : NeZero n := ⟨by omega⟩
  have hn : 3 ≤ n := by omega
  rw [mem_supportedFourSets_iff]
  unfold supportedFourBool
  by_cases hsize : A.card = 4
  · by_cases hsub : A ⊆ earlierLabels (i, s)
    · simpa [hsize, hsub] using
        supportTest_iff twisted hn i s hi hnext A hsize hsub
    · simp [hsize, hsub]
  · simp [hsize]

/-- Enumerate the four-sets of earlier labels and keep the ones that pass the support test. -/
def executableSupportedFourSets (twisted : Bool) (hn : 3 ≤ n) (m : Vertex n) :
    Finset (Finset (Vertex n)) :=
  ((earlierLabels m).powersetCard 4).filter fun A => supportTest twisted hn m A = true

/-- The executable enumeration gives exactly the literal supported family. -/
theorem executableSupportedFourSets_eq (twisted : Bool)
    (i : Fin n) (s : Bool) (hi : 3 ≤ i.val) (hnext : i.val + 1 < n) :
    letI : NeZero n := ⟨by omega⟩
    executableSupportedFourSets twisted (by omega) (i, s) =
      supportedFourSets twisted (by omega) (i, s) := by
  let : NeZero n := ⟨by omega⟩
  ext A
  rw [← supportedFourBool_eq_true_iff twisted i s hi hnext A]
  simp only [executableSupportedFourSets, Finset.mem_filter, Finset.mem_powersetCard]
  unfold supportedFourBool
  by_cases hsize : A.card = 4 <;> by_cases hsub : A ⊆ earlierLabels (i, s) <;>
    simp [hsize, hsub]

/-- The circular width-five checker input with two separated deleted columns. -/
def separatedGapsInput : Bool × Vertex 5 × Finset (Vertex 5) :=
  (false, (3, false), {(0, false), (0, true), (2, false), (2, true)})

end BipartiteLadder.ExecutableInteriorSupport
