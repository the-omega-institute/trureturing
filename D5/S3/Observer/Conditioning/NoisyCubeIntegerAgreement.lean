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

def offsetError {n} (t : Trial n) (x : Word n) : Phase :=
  t.origin+(∑ i∈x,t.increments i) - value (t.role x) • t.contrast

def retained {n} (t : Trial n) (ε : ℝ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun x => ‖offsetError t x‖≤ε

/-- Number of actual circle residuals inside a closed angular error budget. -/
def noisyScore {n} (t : Trial n) (ε : ℝ) : ℕ := (retained t ε).card

/-- Every nonzero relevant multiple is farther from zero than the accumulated two-sided error. -/
def separated (n : ℕ) (z : Phase) (ε : ℝ) : Prop :=
  2 ≤ n → ∀ k : ℤ, k ≠ 0 → |k| ≤ (((n+1)/2 : ℕ) : ℤ) + 1 →
    2 * ((((n+1)/2 : ℕ) : ℝ) + 1) * ε < ‖k • z‖

open scoped symmDiff in
theorem edge {n} (t : Trial n) (ε : ℝ) (i : Fin n)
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

theorem steps {n} (t : Trial n) (ε : ℝ) (many : Fintype.card (Word n)<2*noisyScore t ε) :
    ∀ i, ∃ k : ℤ, |k|≤1 ∧ ‖t.increments i-k • t.contrast‖≤2*ε := by
  intro i
  obtain ⟨x,hin,hx,hy⟩ := edge t ε i many
  let k := value (t.role (insert i x))-value (t.role x)
  refine ⟨k,value_span _ _,?_⟩
  have eq : t.increments i-k • t.contrast = offsetError t (insert i x)-offsetError t x := by
    simp only [offsetError,Finset.sum_insert hin,k,sub_smul]
    abel
  rw [eq]
  have low := (Finset.mem_filter.mp hx).2
  have high := (Finset.mem_filter.mp hy).2
  exact (norm_sub_le _ _).trans (by linarith)

/-- Coordinates on which two Boolean addresses differ. -/
def different {n} (x y : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun i => decide (i ∈ x) ≠ decide (i ∈ y)

/-- Only differing coordinates contribute to the norm of a difference of subset sums. -/
theorem sum_difference_bound {A : Type*} [SeminormedAddCommGroup A]
    {n : ℕ} (f : Fin n → A) {bound : ℝ}
    (bounded : ∀ i, ‖f i‖ ≤ bound) (x y : Word n) :
    ‖(∑ i ∈ x, f i) - (∑ i ∈ y, f i)‖ ≤ ((different x y).card : ℝ) * bound := by
  classical
  let term := fun (s : Word n) (i : Fin n) => if i ∈ s then f i else 0
  have expand (s : Word n) : (∑ i, term s i) = ∑ i ∈ s, f i := by simp [term]
  rw [← expand x, ← expand y, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖term x i - term y i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, (if i ∈ different x y then bound else 0) := Finset.sum_le_sum fun i _ => by
      by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [term, different, hx, hy, bounded]
    _ = _ := by simp

/-- Installation sends every exact integer hit to a zero circle residual. -/
theorem install_le_noisy {n} (t : Trial n) {ε : ℝ} (nonneg : 0 ≤ ε)
    (c : ℤ) (e : Fin n → ℤ) : integerScore t c e ≤ noisyScore (install t c e) ε := by
  classical
  apply Finset.card_le_card
  intro x hx
  have eq := (Finset.mem_filter.mp hx).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change ‖c • t.contrast + (∑ i ∈ x, e i • t.contrast) -
    value (t.role x) • t.contrast‖ ≤ ε
  simpa only [← Finset.sum_smul, ← add_smul, eq, sub_self, norm_zero] using nonneg

private theorem different_compl_right {n} (x y : Word n) :
    different x yᶜ = (different x y)ᶜ := by
  classical
  ext i
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [different, hx, hy]

private theorem different_compl_left {n} (x y : Word n) :
    different xᶜ y = (different x y)ᶜ := by
  classical
  ext i
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [different, hx, hy]

open scoped symmDiff in
private theorem constant_on_majority {n} (S : Finset (Word n))
    (many : Fintype.card (Word n) < 2 * S.card) (label : Word n → ℤ)
    (local_eq : ∀ x ∈ S, ∀ y ∈ S, (different x y).card ≤ (n+1)/2 → label x = label y) :
    ∀ x ∈ S, ∀ y ∈ S, label x = label y := by
  classical
  obtain ⟨A, _, sizeA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Word n)) (n := n/2) (by simp; omega)
  let V := S.image (fun x : Word n => xᶜ)
  have inV (x : Word n) : x ∈ V ↔ xᶜ ∈ S := by
    constructor
    · rintro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      simpa using ha
    · intro hx
      exact Finset.mem_image.mpr ⟨_, hx, compl_compl _⟩
  let flip := fun x : Word n => x ∆ A
  have flipDistance (x : Word n) : different x (flip x) = A := by
    ext i
    by_cases hx : i ∈ x <;> by_cases hi : i ∈ A <;> simp [different, flip, Finset.mem_symmDiff, hx, hi]
  -- The complete antipodal pairs outnumber the empty ones. Translating the complete
  -- pairs by A must therefore meet an occupied pair.
  have large : ((S ∪ V)ᶜ : Finset (Word n)).card < ((S ∩ V).image flip).card := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ (symmDiff_left_injective _)]
    have count := Finset.card_inter_add_card_union S V
    have same : V.card = S.card := Finset.card_image_of_injective _ compl_injective
    have limit := Finset.card_le_univ (S ∪ V)
    omega
  obtain ⟨b, hb, outside⟩ := Finset.not_subset.mp (fun h => (not_le_of_gt large) (Finset.card_le_card h))
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨ha, hac⟩ := Finset.mem_inter.mp ha
  have ca := (inV a).mp hac
  have corners : flip a ∈ S ∨ (flip a)ᶜ ∈ S := by
    simpa only [Finset.mem_compl, not_not, Finset.mem_union, inV] using outside
  have da : (different a (flip a)).card = n/2 := by rw [flipDistance, sizeA]
  have db : (different aᶜ (flip a)).card = n-n/2 := by simp [different_compl_left, Finset.card_compl, da]
  have joined : label a = label aᶜ := by
    rcases corners with h | h
    · exact (local_eq a ha _ h (by omega)).trans (local_eq _ ca _ h (by omega)).symm
    · have da' : (different a (flip a)ᶜ).card = n-n/2 := by simp [different_compl_right, Finset.card_compl, da]
      have db' : (different aᶜ (flip a)ᶜ).card = n/2 := by
        simp [different_compl_right, different_compl_left, da]
      exact (local_eq a ha _ h (by omega)).trans (local_eq _ ca _ h (by omega)).symm
  have toPair (x) (hx : x ∈ S) : label x = label a := by
    by_cases short : (different x a).card ≤ (n+1)/2
    · exact local_eq x hx _ ha short
    · apply Eq.trans _ joined.symm
      apply local_eq x hx _ ca
      simp only [different_compl_right, Finset.card_compl, Fintype.card_fin]
      omega
  intro x hx y hy
  exact (toPair x hx).trans (toPair y hy).symm

private theorem small_cube {n} (hn : n ≤ 1) (t : Trial n) (ε : ℝ) :
    ∃ (c : ℤ) (e : Fin n → ℤ), (∀ i, |e i| ≤ 1) ∧ noisyScore t ε ≤ integerScore t c e := by
  classical
  let c := value (t.role ∅)
  let e := fun i : Fin n => value (t.role {i}) - c
  refine ⟨c, e, fun i => value_span _ _, Finset.card_le_card ?_⟩
  intro x _
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  by_cases empty : x = ∅
  · simp [empty, c]
  · have one : x.card = 1 := by
      have upper := Finset.card_le_univ x
      simp only [Fintype.card_fin] at upper
      have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      omega
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
    simp [e]

/-- On a retained strict majority, only integer label differences actually admitted by
the chosen slopes and role table must clear the short-distance error budget. -/
theorem majority_integer_offset {n} (t : Trial n) (ε : ℝ) (e : Fin n → ℤ)
    (allowed : ℤ → Prop) (small : ∀ i, |e i| ≤ 1)
    (close : ∀ i, ‖t.increments i-e i • t.contrast‖ ≤ 2*ε)
    (admitted : ∀ x y : Word n, allowed
      (((∑ i∈x,e i)-(∑ i∈y,e i))-(value (t.role x)-value (t.role y))))
    (reserve : ∀ k : ℤ, k ≠ 0 → |k| ≤ (((n+1)/2 : ℕ) : ℤ) + 1 → allowed k →
      2*((((n+1)/2 : ℕ) : ℝ)+1)*ε < ‖k • t.contrast‖)
    (nonneg : 0 ≤ ε) (many : Fintype.card (Word n) < 2*(retained t ε).card) :
    ∃ c : ℤ, noisyScore t ε ≤ integerScore t c e := by
  classical
  let err := fun i => t.increments i-e i • t.contrast
  have expand (x : Word n) :
      (∑ i∈x,t.increments i) = (∑ i∈x,e i) • t.contrast + ∑ i∈x,err i := by
    simp only [err,Finset.sum_sub_distrib,Finset.sum_smul]
    abel
  have bound : Fintype.card (Word n)<2*(retained t ε).card := many
  have someHit : (retained t ε).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y,hy⟩ := someHit
  let label := fun x : Word n => value (t.role x) - ∑ i ∈ x, e i
  have local_eq (x : Word n) (hx : x ∈ retained t ε) (y : Word n) (hy : y ∈ retained t ε)
      (short : (different x y).card ≤ (n+1)/2) : label x = label y := by
    let k := ((∑ i∈x,e i)-(∑ i∈y,e i))-(value (t.role x)-value (t.role y))
    have span : |(∑ i ∈ x, e i) - (∑ i ∈ y, e i)| ≤ ((different x y).card : ℤ) := by
      have bounded (i : Fin n) : ‖e i‖ ≤ (1 : ℝ) := by
        rw [Int.norm_eq_abs, ← Int.cast_abs]
        exact_mod_cast small i
      have h := sum_difference_bound e bounded x y
      rw [Int.norm_eq_abs, ← Int.cast_abs, mul_one] at h
      exact_mod_cast h
    have size : |k| ≤ (((n+1)/2 : ℕ) : ℤ) + 1 := by
      have h := (abs_sub _ _).trans (add_le_add span (value_span (t.role x) (t.role y)))
      change |k| ≤ ((different x y).card : ℤ) + 1 at h
      omega
    have identity : k • t.contrast = (offsetError t x-offsetError t y)-
        ((∑ i∈x,err i)-(∑ i∈y,err i)) := by
      unfold offsetError
      rw [expand x,expand y]
      simp only [k,sub_smul]
      abel
    have norm : ‖k • t.contrast‖ ≤ 2 * ((((n+1)/2 : ℕ) : ℝ) + 1) * ε := by
      rw [identity]
      have hxy := (norm_sub_le (offsetError t x) (offsetError t y)).trans
        (add_le_add (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
      have errBound := sum_difference_bound err close x y
      have count : ((different x y).card : ℝ) + 1 ≤ (((n+1)/2 : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right short 1
      have scale := mul_le_mul_of_nonneg_right count nonneg
      exact (norm_sub_le _ _).trans (by linarith)
    have zero : k=0 := by
      by_contra nk
      exact (not_lt_of_ge norm) (reserve k nk size (admitted x y))
    dsimp [label]
    dsimp [k] at zero
    omega
  have all_eq := constant_on_majority (retained t ε) bound label local_eq
  refine ⟨label y, Finset.card_le_card ?_⟩
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have same := all_eq x hx y hy
  change label y + (∑ i ∈ x, e i) = value (t.role x)
  dsimp [label] at same ⊢
  omega

private theorem lift_majority {n} (hn : 2 ≤ n) (t : Trial n) (ε : ℝ) (nonneg : 0≤ε)
    (reserve : separated n t.contrast ε) (many : Fintype.card (Word n)<2*noisyScore t ε) :
    ∃ (c : ℤ) (e : Fin n→ℤ), (∀ i,|e i|≤1) ∧ noisyScore t ε ≤ integerScore t c e := by
  classical
  choose e small close using steps t ε many
  obtain ⟨c, bound⟩ := majority_integer_offset t ε e (fun _ => True) small close
    (fun _ _ => trivial) (fun k nz cap _ => reserve hn k nz cap) nonneg many
  exact ⟨c, e, small, bound⟩

/-- A noisy fit cannot beat an exact integer fit with ternary slopes while the finite
contrast gap exceeds the worst accumulated error. Every exact integer fit can be installed. -/
private theorem fit_comparison {n} (t : Trial n) (ε : ℝ) (hle : 0≤ε)
    (gap : separated n t.contrast ε) :
    (∃ (c : ℤ) (e : Fin n→ℤ), (∀ i,|e i|≤1) ∧ noisyScore t ε ≤ integerScore t c e) ∧
    ∀ (c : ℤ) (e : Fin n→ℤ), integerScore t c e ≤ noisyScore (install t c e) ε := by
  classical
  constructor
  · by_cases hn : 2 ≤ n
    case neg => exact small_cube (by omega) t ε
    by_cases many : Fintype.card (Word n)<2*noisyScore t ε
    · exact lift_majority hn t ε hle gap many
    · have total := baseline t
      by_cases yes : noisyScore t ε ≤ integerScore t 0 (fun _=>0)
      · exact ⟨0,fun _=>0,fun _=>by norm_num,yes⟩
      · exact ⟨1,fun _=>0,fun _=>by norm_num,by omega⟩
  · exact install_le_noisy t hle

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
