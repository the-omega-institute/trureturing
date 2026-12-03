/- GID: D5/S3/Observer/Conditioning/NoisyLabelledGroupConfusion
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/NoisyLabelledGroupConfusion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two finite labelled group signals admit a common noisy report exactly when the over-threshold groups fit the erasure and two corruption budgets. -/
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.NoisyLabelledGroupConfusion

abbrev Block := ℝ × ℝ
abbrev Signals (n : ℕ) := (Fin n → Block) × (Fin n → Block)

/-- Maximum absolute separation in the two retained labels. -/
def gap (a b : Block) : ℝ := max |a.1-b.1| |a.2-b.2|

/-- Two candidates share the erasure locations and reported values. Their
admissible sets of arbitrarily corrupted groups may differ. -/
def common {n : ℕ} (w : Signals n) (ε : ℝ) (f e : ℕ) : Prop :=
  ∃ (y : Fin n → Block) (E L R : Finset (Fin n)),
    E.card ≤ e ∧ L.card ≤ f ∧ R.card ≤ f ∧
    (∀ i, i∉E → i∉L → gap (w.1 i) (y i) ≤ ε) ∧
    (∀ i, i∉E → i∉R → gap (w.2 i) (y i) ≤ ε)

/-- Number of group separations strictly above twice the normal noise radius. -/
def badCount {n : ℕ} (w : Signals n) (ε : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => 2*ε < gap (w.1 i) (w.2 i)).card

private theorem gap_triangle (a b c : Block) : gap a b ≤ gap a c + gap b c := by
  apply max_le
  · exact (abs_sub_le _ _ _).trans (add_le_add (le_max_left _ _)
      (by rw [abs_sub_comm]; exact le_max_left _ _))
  · exact (abs_sub_le _ _ _).trans (add_le_add (le_max_right _ _)
      (by rw [abs_sub_comm]; exact le_max_right _ _))

private def half (a b : Block) : Block := ((a.1+b.1)/2,(a.2+b.2)/2)

private theorem half_bound (a b : Block) {ε : ℝ} (hg : gap a b≤2*ε) :
    gap a (half a b) ≤ ε ∧ gap b (half a b) ≤ ε := by
  obtain ⟨left,right⟩ := max_le_iff.mp hg
  have midpoint (x y : ℝ) (h : |x-y|≤2*ε) :
      |x-(x+y)/2|≤ε ∧ |y-(x+y)/2|≤ε := by
    rw [abs_le] at h
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  obtain ⟨a₁,b₁⟩ := midpoint _ _ left
  obtain ⟨a₂,b₂⟩ := midpoint _ _ right
  exact ⟨max_le a₁ a₂,max_le b₁ b₂⟩

/-- Existence of a physical common report is equivalent to the sharp sum of
the common erasure budget and the two separate corruption budgets. -/
theorem common_iff_count {n : ℕ} (w : Signals n) (ε : ℝ) (f e : ℕ) (hε : 0≤ε) :
    common w ε f e ↔ badCount w ε≤e+2*f := by
  classical
  let B := Finset.univ.filter fun i => 2*ε < gap (w.1 i) (w.2 i)
  change common w ε f e ↔ B.card≤e+2*f
  constructor
  · rintro ⟨y,E,L,R,hE,hL,hR,hl,hr⟩
    have sub : B ⊆ E ∪ (L∪R) := by
      intro i hi
      by_contra h
      simp only [Finset.mem_union,not_or] at h
      have no := (gap_triangle (w.1 i) (w.2 i) (y i)).trans
        (add_le_add (hl i h.1 h.2.1) (hr i h.1 h.2.2))
      have yes := (Finset.mem_filter.mp hi).2
      linarith
    have first := Finset.card_le_card sub
    have second := Finset.card_union_le E (L∪R)
    have third := Finset.card_union_le L R
    omega
  · intro cap
    obtain ⟨E,hEB,hE⟩ := Finset.exists_subset_card_eq (s:=B) (min_le_right e B.card)
    let T := B \ E
    have hT : T.card = B.card - E.card := Finset.card_sdiff_of_subset hEB
    obtain ⟨L,hLT,hL⟩ := Finset.exists_subset_card_eq (s:=T) (min_le_right f T.card)
    let R := T \ L
    have hR : R.card=T.card-L.card := Finset.card_sdiff_of_subset hLT
    let y := fun i => if i∈L then w.2 i else if i∈R then w.1 i else half (w.1 i) (w.2 i)
    refine ⟨y,E,L,R,by omega,by omega,by omega,?_,?_⟩
    · intro i he hl
      by_cases hr : i∈R
      · simpa [y,hl,hr,gap] using hε
      · have outside : i∉B := by
          intro inB
          exact hr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inB,he⟩,hl⟩)
        have ok : gap (w.1 i) (w.2 i)≤2*ε :=
          le_of_not_gt fun h => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        simpa [y,hl,hr] using (half_bound _ _ ok).1
    · intro i he hr
      by_cases hl : i∈L
      · simpa [y,hl,gap] using hε
      · have outside : i∉B := by
          intro inB
          exact hr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inB,he⟩,hl⟩)
        have ok : gap (w.1 i) (w.2 i)≤2*ε :=
          le_of_not_gt fun h => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        simpa [y,hl,hr] using (half_bound _ _ ok).2

end D5.S3.Observer.Conditioning.NoisyLabelledGroupConfusion
