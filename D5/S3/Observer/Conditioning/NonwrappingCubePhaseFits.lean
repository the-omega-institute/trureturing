/- GID: D5/S3/Observer/Conditioning/NonwrappingCubePhaseFits
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/NonwrappingCubePhaseFits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A nonwrapping two-level phase fit on a Boolean cube has the same optimum as integer affine fits with ternary slopes. -/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits

abbrev Word (n : ℕ) := Finset (Fin n)
abbrev Phase := AddCircle (1 : ℝ)

/-- One trial fits a common real-circle offset and one phase increment per bit to a fixed role table. -/
structure Trial (n : ℕ) where
  role : Word n → Bool
  contrast : Phase
  origin : Phase
  increments : Fin n → Phase

private def value (b : Bool) : ℤ := if b then 1 else 0

private def hits {n} (t : Trial n) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun x => t.origin+(∑ i ∈ x,t.increments i)=value (t.role x) • t.contrast

/-- Count the actual circle-valued predictions equal to their target levels. -/
def phaseScore {n} (t : Trial n) : ℕ := (hits t).card

/-- Count ordinary integer equalities at all Boolean addresses. -/
def integerScore {n} (t : Trial n) (c : ℤ) (e : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun x : Word n => c+(∑ i ∈ x,e i)=value (t.role x)).card

/-- Install the coefficients of an ordinary integer fit as circle increments. -/
def install {n} (t : Trial n) (c : ℤ) (e : Fin n → ℤ) : Trial n :=
  {t with origin:=c • t.contrast,increments:=fun i => e i • t.contrast}

/-- No nonzero multiple in the finite comparison range vanishes on the circle. -/
def nonwrapping (n : ℕ) (z : Phase) : Prop :=
  ∀ k : ℤ, |k|≤(n:ℤ)+1 → k • z=0 → k=0

private def flip {n} (i : Fin n) (x : Word n) : Word n := if i∈x then x.erase i else insert i x

private theorem twice {n} (i : Fin n) : Function.Involutive (flip i) := by
  intro x
  by_cases h : i∈x
  · simp [flip,h,Finset.insert_erase h]
  · simp [flip,h]

private theorem edge {n} (t : Trial n) (i : Fin n) (many : Fintype.card (Word n)<2*phaseScore t) :
    ∃ x, i∉x ∧ x∈hits t ∧ insert i x∈hits t := by
  classical
  by_contra! none
  have dis : Disjoint (hits t) ((hits t).image (flip i)) := by
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    by_cases h : i∈x
    · exact none _ (Finset.notMem_erase i x) (by simpa [flip,h] using hy)
        (by simpa [Finset.insert_erase h] using hx)
    · exact none _ h hx (by simpa [flip,h] using hy)
  have bound := Finset.card_le_univ ((hits t)∪(hits t).image (flip i))
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (twice i).injective] at bound
  change Fintype.card (Word n)<2*(hits t).card at many
  omega

private theorem span_bound {n} (e : Fin n → ℤ) (small : ∀ i, |e i|≤1) (x y : Word n) :
    |(∑ i ∈ x,e i)-(∑ i ∈ y,e i)|≤(n:ℤ) := by
  classical
  let term := fun (A : Word n) (i : Fin n) => if i∈A then e i else 0
  have expand (A : Word n) : (∑ i,term A i)=∑ i ∈ A,e i := by simp [term]
  rw [←expand x,←expand y,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |term x i-term y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n,(1:ℤ) := Finset.sum_le_sum fun i _ => by
      by_cases hx : i∈x <;> by_cases hy : i∈y <;> simp [term,hx,hy,small]
    _ = _ := by simp

private theorem value_span (b c : Bool) : |value b-value c|≤1 := by
  cases b <;> cases c <;> norm_num [value]

private theorem sum_phase {n} (t : Trial n) (e : Fin n→ℤ)
    (h : ∀ i,t.increments i=e i • t.contrast) (x : Word n) :
    (∑ i∈x,t.increments i)=(∑ i∈x,e i) • t.contrast := by
  simp_rw [h,Finset.sum_smul]

private theorem lifted {n} (t : Trial n) (faith : nonwrapping n t.contrast)
    (many : Fintype.card (Word n)<2*phaseScore t) :
    ∃ (c : ℤ) (e : Fin n→ℤ), (∀ i,|e i|≤1) ∧ phaseScore t ≤ integerScore t c e := by
  classical
  have step (i : Fin n) : ∃ k : ℤ, |k|≤1 ∧ t.increments i=k • t.contrast := by
    obtain ⟨x,ix,hx,hy⟩ := edge t i many
    refine ⟨value (t.role (insert i x))-value (t.role x),value_span _ _,?_⟩
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hy).2
    rw [Finset.sum_insert ix] at b
    rw [sub_smul,←a,←b]
    abel
  choose e small installed using step
  have cardBound : Fintype.card (Word n) < 2 * (hits t).card := many
  have someHit : (hits t).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y,hy⟩ := someHit
  let c := value (t.role y)-(∑ i∈y,e i)
  refine ⟨c,e,small,Finset.card_le_card ?_⟩
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  let diff := (∑ i∈x,e i)-(∑ i∈y,e i)
  let k := diff-(value (t.role x)-value (t.role y))
  have size : |k|≤(n:ℤ)+1 := by
    exact (abs_sub _ _).trans (add_le_add (span_bound e small x y) (value_span _ _))
  have annihilated : k • t.contrast=0 := by
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hy).2
    rw [sum_phase t e installed x] at a
    rw [sum_phase t e installed y] at b
    dsimp [k,diff]
    simp only [sub_smul,←a,←b]
    abel
  have zero := faith k size annihilated
  dsimp [k,diff] at zero
  dsimp [c]
  omega

private theorem baseline {n} (t : Trial n) :
    integerScore t 0 (fun _=>0)+integerScore t 1 (fun _=>0)=Fintype.card (Word n) := by
  classical
  unfold integerScore
  simp only [Finset.sum_const_zero,add_zero]
  have partition := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun x => (0:ℤ)=value (t.role x))
  have comp : (Finset.univ.filter fun x => (1:ℤ)=value (t.role x)) =
      (Finset.univ.filter fun x => ¬(0:ℤ)=value (t.role x)) := by
    ext x
    cases h : t.role x <;> simp [value,h]
  rw [comp]
  exact partition

/-- Under the finite no-wrap condition every phase fit is dominated by an ordinary
integer fit with ternary slopes, and installing any such affine fit preserves all its matches. -/
theorem integer_phase_fit_comparison {n : ℕ} (t : Trial n) (faith : nonwrapping n t.contrast) :
    (∃ (c : ℤ) (e : Fin n→ℤ), (∀ i,|e i|≤1) ∧ phaseScore t ≤ integerScore t c e) ∧
    ∀ (c : ℤ) (e : Fin n→ℤ), integerScore t c e≤phaseScore (install t c e) := by
  classical
  constructor
  · by_cases many : Fintype.card (Word n)<2*phaseScore t
    · exact lifted t faith many
    · have total := baseline t
      by_cases c : phaseScore t ≤ integerScore t 0 (fun _=>0)
      · exact ⟨0,fun _=>0,fun _=>by norm_num,c⟩
      · exact ⟨1,fun _=>0,fun _=>by norm_num,by omega⟩
  · intro c e
    apply Finset.card_le_card
    intro x h
    have hit := (Finset.mem_filter.mp h).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change c • t.contrast+(∑ i ∈ x,e i • t.contrast)=value (t.role x) • t.contrast
    rw [←Finset.sum_smul,←add_smul,hit]

end D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits
