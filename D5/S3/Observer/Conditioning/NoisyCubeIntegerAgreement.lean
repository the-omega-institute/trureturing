/- GID: D5/S3/Observer/Conditioning/NoisyCubeIntegerAgreement
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/NoisyCubeIntegerAgreement
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Separated small multiples of a circle contrast force every noisy Boolean cube fit to be dominated by an exact ternary integer fit. -/
import D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Finset.SymmDiff

noncomputable section
namespace D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement
open NonwrappingCubePhaseFits

private def digit (b : Bool) : ℤ := if b then 1 else 0
private def offsetError {n} (t : Trial n) (x : Word n) : Phase :=
  t.origin+(∑ i∈x,t.increments i) - digit (t.role x) • t.contrast

private def retained {n} (t : Trial n) (ε : ℝ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun x => ‖offsetError t x‖≤ε

/-- Number of actual circle residuals inside a closed angular error budget. -/
def noisyScore {n} (t : Trial n) (ε : ℝ) : ℕ := (retained t ε).card

/-- Every nonzero relevant multiple is farther from zero than the accumulated two-sided error. -/
def separated (n : ℕ) (z : Phase) (ε : ℝ) : Prop :=
  ∀ k : ℤ, k≠0 → |k|≤(n:ℤ)+1 → 2*((n:ℝ)+1)*ε < ‖k • z‖

open scoped symmDiff in
private theorem edge {n} (t : Trial n) (ε : ℝ) (i : Fin n)
    (many : Fintype.card (Word n) < 2 * noisyScore t ε) :
    ∃ x, i ∉ x ∧ x ∈ retained t ε ∧ insert i x ∈ retained t ε := by
  classical
  let S := retained t ε
  let toggle := fun x : Word n => x ∆ {i}
  have size : (S.image toggle).card = S.card :=
    Finset.card_image_of_injective _ (symmDiff_left_injective _)
  have enough : (Finset.univ : Finset (Word n)).card < S.card + (S.image toggle).card := by
    rw [size, ← two_mul]
    exact many
  obtain ⟨y, hy⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ S) (Finset.subset_univ (S.image toggle)) enough
  obtain ⟨left, right⟩ := Finset.mem_inter.mp hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp right
  by_cases hi : i ∈ x
  · have erase : toggle x = x.erase i := by
      ext j
      by_cases hj : j = i <;> simp [toggle, Finset.mem_symmDiff, hi, hj]
    exact ⟨x.erase i, Finset.notMem_erase i x, erase ▸ left, by simpa [Finset.insert_erase hi] using hx⟩
  · have add : toggle x = insert i x := by
      ext j
      by_cases hj : j = i <;> simp [toggle, Finset.mem_symmDiff, hi, hj]
    exact ⟨x, hi, hx, add ▸ left⟩

private theorem digit_span (a b : Bool) : |digit a-digit b|≤1 := by
  cases a <;> cases b <;> norm_num [digit]

private theorem steps {n} (t : Trial n) (ε : ℝ) (many : Fintype.card (Word n)<2*noisyScore t ε) :
    ∀ i, ∃ k : ℤ, |k|≤1 ∧ ‖t.increments i-k • t.contrast‖≤2*ε := by
  intro i
  obtain ⟨x,hin,hx,hy⟩ := edge t ε i many
  let k := digit (t.role (insert i x))-digit (t.role x)
  refine ⟨k,digit_span _ _,?_⟩
  have eq : t.increments i-k • t.contrast = offsetError t (insert i x)-offsetError t x := by
    simp only [offsetError,Finset.sum_insert hin,k,sub_smul]
    abel
  rw [eq]
  have low := (Finset.mem_filter.mp hx).2
  have high := (Finset.mem_filter.mp hy).2
  exact (norm_sub_le _ _).trans (by linarith)

private theorem sum_difference_bound {A : Type*} [SeminormedAddCommGroup A]
    {n : ℕ} (f : Fin n → A) {bound : ℝ} (nonneg : 0 ≤ bound)
    (bounded : ∀ i, ‖f i‖ ≤ bound) (x y : Word n) :
    ‖(∑ i ∈ x, f i) - (∑ i ∈ y, f i)‖ ≤ n * bound := by
  classical
  let term := fun (s : Word n) (i : Fin n) => if i ∈ s then f i else 0
  have expand (s : Word n) : (∑ i, term s i) = ∑ i ∈ s, f i := by simp [term]
  rw [← expand x, ← expand y, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖term x i - term y i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, bound := Finset.sum_le_sum fun i _ => by
      by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [term, hx, hy, bounded, nonneg]
    _ = _ := by simp

private theorem lift_majority {n} (t : Trial n) (ε : ℝ) (nonneg : 0≤ε)
    (reserve : separated n t.contrast ε) (many : Fintype.card (Word n)<2*noisyScore t ε) :
    ∃ (c : ℤ) (e : Fin n→ℤ), (∀ i,|e i|≤1) ∧ noisyScore t ε ≤ integerScore t c e := by
  classical
  choose e small close using steps t ε many
  let err := fun i => t.increments i-e i • t.contrast
  have expand (x : Word n) :
      (∑ i∈x,t.increments i) = (∑ i∈x,e i) • t.contrast + ∑ i∈x,err i := by
    simp only [err,Finset.sum_sub_distrib,Finset.sum_smul]
    abel
  have bound : Fintype.card (Word n)<2*(retained t ε).card := many
  have someHit : (retained t ε).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y,hy⟩ := someHit
  let c := digit (t.role y) - ∑ i∈y,e i
  refine ⟨c,e,small,Finset.card_le_card ?_⟩
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  let k := ((∑ i∈x,e i)-(∑ i∈y,e i))-(digit (t.role x)-digit (t.role y))
  have span : |(∑ i ∈ x, e i) - (∑ i ∈ y, e i)| ≤ (n : ℤ) := by
    have bounded (i : Fin n) : ‖e i‖ ≤ (1 : ℝ) := by
      rw [Int.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast small i
    have h := sum_difference_bound e zero_le_one bounded x y
    rw [Int.norm_eq_abs, ← Int.cast_abs, mul_one] at h
    exact_mod_cast h
  have size : |k| ≤ (n:ℤ)+1 :=
    (abs_sub _ _).trans (add_le_add span (digit_span _ _))
  have identity : k • t.contrast = (offsetError t x-offsetError t y)-
      ((∑ i∈x,err i)-(∑ i∈y,err i)) := by
    unfold offsetError
    rw [expand x,expand y]
    simp only [k,sub_smul]
    abel
  have norm : ‖k • t.contrast‖ ≤ 2*((n:ℝ)+1)*ε := by
    rw [identity]
    have hxy := (norm_sub_le (offsetError t x) (offsetError t y)).trans
      (add_le_add (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    have errBound := sum_difference_bound err (by positivity) close x y
    exact (norm_sub_le _ _).trans (by linarith)
  have zero : k=0 := by
    by_contra nk
    exact (not_lt_of_ge norm) (reserve k nk size)
  change c+(∑ i∈x,e i)=digit (t.role x)
  dsimp [k] at zero
  dsimp [c]
  omega

private theorem baseline {n} (t : Trial n) :
    integerScore t 0 (fun _=>0)+integerScore t 1 (fun _=>0)=Fintype.card (Word n) := by
  classical
  change (Finset.univ.filter fun x : Word n => (0:ℤ)+(∑ _i∈x,(0:ℤ))=digit (t.role x)).card+
    (Finset.univ.filter fun x : Word n => (1:ℤ)+(∑ _i∈x,(0:ℤ))=digit (t.role x)).card=_
  simp only [Finset.sum_const_zero,add_zero]
  have partition := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun x => (0:ℤ)=digit (t.role x))
  have comp : (Finset.univ.filter fun x => (1:ℤ)=digit (t.role x)) =
      (Finset.univ.filter fun x => ¬(0:ℤ)=digit (t.role x)) := by
    ext x
    cases h : t.role x <;> simp [digit,h]
  rw [comp]
  exact partition

private theorem exact_to_noisy {n} (t : Trial n) (ε : ℝ) (hle : 0≤ε) :
    phaseScore t ≤ noisyScore t ε := by
  classical
  apply Finset.card_le_card
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have eq : t.origin+(∑ i∈x,t.increments i)=digit (t.role x) • t.contrast := (Finset.mem_filter.mp hx).2
  simpa [offsetError,eq] using hle

/-- A noisy fit cannot beat an exact integer fit with ternary slopes while the finite
contrast gap exceeds the worst accumulated error. Every exact integer fit can be installed. -/
private theorem fit_comparison {n} (t : Trial n) (ε : ℝ) (hle : 0≤ε)
    (gap : separated n t.contrast ε) :
    (∃ (c : ℤ) (e : Fin n→ℤ), (∀ i,|e i|≤1) ∧ noisyScore t ε ≤ integerScore t c e) ∧
    ∀ (c : ℤ) (e : Fin n→ℤ), integerScore t c e ≤ noisyScore (install t c e) ε := by
  classical
  constructor
  · by_cases many : Fintype.card (Word n)<2*noisyScore t ε
    · exact lift_majority t ε hle gap many
    · have total := baseline t
      by_cases yes : noisyScore t ε ≤ integerScore t 0 (fun _=>0)
      · exact ⟨0,fun _=>0,fun _=>by norm_num,yes⟩
      · exact ⟨1,fun _=>0,fun _=>by norm_num,by omega⟩
  · have faith : nonwrapping n t.contrast := by
      intro k hk kill
      by_contra nz
      have strict := gap k nz hk
      rw [kill,norm_zero] at strict
      have pos : 0≤2*((n:ℝ)+1)*ε := by positivity
      linarith
    intro c e
    exact ((integer_phase_fit_comparison t faith).2 c e).trans (exact_to_noisy _ ε hle)

/-- The trial and its actual allowed angular error. -/
structure Window (n : ℕ) where
  trial : Trial n
  radius : ℝ

/-- Number of exact addresses in the cube whose residual fits the supplied angular window. -/
def observed {n} (p : Window n) := noisyScore p.trial p.radius

/-- Under finite separation, a ternary integer fit weakly dominates the measured noisy
agreement, and installation on the circle retains all exact integer matches. -/
theorem stable_agreement_comparison {n} (p : Window n) (nonneg : 0≤p.radius)
    (gap : separated n p.trial.contrast p.radius) :
    (∃ (c : ℤ) (e : Fin n→ℤ), (∀ i,|e i|≤1) ∧ observed p ≤ integerScore p.trial c e) ∧
    ∀ (c : ℤ) (e : Fin n→ℤ), integerScore p.trial c e ≤ noisyScore (install p.trial c e) p.radius :=
  fit_comparison p.trial p.radius nonneg gap

end D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement
