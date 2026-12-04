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
  2 ≤ n → ∀ k : ℤ, k ≠ 0 → |k| ≤ (n : ℤ) → 2 * (n : ℝ) * ε < ‖k • z‖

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

private theorem short_of_ne_compl {n} {x y : Word n} (hne : x ≠ yᶜ) :
    (different x y).card < n := by
  have proper : different x y ≠ Finset.univ := by
    intro full
    apply hne
    ext i
    have hi : i ∈ different x y := by rw [full]; exact Finset.mem_univ i
    have opposite : ¬(i ∈ x ↔ i ∈ y) := by simpa [different] using hi
    simp only [Finset.mem_compl]
    tauto
  simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr proper)

private theorem constant_on_majority {n} (hn : 2 ≤ n) (S : Finset (Word n))
    (many : Fintype.card (Word n) < 2 * S.card) (label : Word n → ℤ)
    (local_eq : ∀ x ∈ S, ∀ y ∈ S, (different x y).card < n → label x = label y) :
    ∀ x ∈ S, ∀ y ∈ S, label x = label y := by
  classical
  intro x hx y hy
  by_cases near : x = yᶜ
  · have four : 4 ≤ Fintype.card (Word n) := by
      simpa [Word] using (show 2 ^ 2 ≤ 2 ^ n from Nat.pow_le_pow_right (by decide) hn)
    have third : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
      by_contra! no
      have sub : S ⊆ {x, y} := by
        intro z hz
        by_cases h : z = x
        · simp [h]
        · simp [no z hz h]
      have card := Finset.card_le_card sub
      have pair := Finset.card_insert_le x ({y} : Finset (Word n))
      simp only [Finset.card_singleton] at pair
      omega
    obtain ⟨z,hz,zx,zy⟩ := third
    have xz : x ≠ zᶜ := by
      rw [near]
      exact fun h => zy (compl_injective h).symm
    have yz : z ≠ yᶜ := by rwa [← near]
    exact (local_eq x hx z hz (short_of_ne_compl xz)).trans
      (local_eq z hz y hy (short_of_ne_compl yz))
  · exact local_eq x hx y hy (short_of_ne_compl near)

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

private theorem lift_majority {n} (hn : 2 ≤ n) (t : Trial n) (ε : ℝ) (nonneg : 0≤ε)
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
  let label := fun x : Word n => value (t.role x) - ∑ i ∈ x, e i
  have local_eq (x : Word n) (hx : x ∈ retained t ε) (y : Word n) (hy : y ∈ retained t ε)
      (short : (different x y).card < n) : label x = label y := by
    let k := ((∑ i∈x,e i)-(∑ i∈y,e i))-(value (t.role x)-value (t.role y))
    have span : |(∑ i ∈ x, e i) - (∑ i ∈ y, e i)| ≤ ((different x y).card : ℤ) := by
      have bounded (i : Fin n) : ‖e i‖ ≤ (1 : ℝ) := by
        rw [Int.norm_eq_abs, ← Int.cast_abs]
        exact_mod_cast small i
      have h := sum_difference_bound e bounded x y
      rw [Int.norm_eq_abs, ← Int.cast_abs, mul_one] at h
      exact_mod_cast h
    have size : |k| ≤ (n : ℤ) := by
      have h := (abs_sub _ _).trans (add_le_add span (value_span (t.role x) (t.role y)))
      change |k| ≤ ((different x y).card : ℤ) + 1 at h
      omega
    have identity : k • t.contrast = (offsetError t x-offsetError t y)-
        ((∑ i∈x,err i)-(∑ i∈y,err i)) := by
      unfold offsetError
      rw [expand x,expand y]
      simp only [k,sub_smul]
      abel
    have norm : ‖k • t.contrast‖ ≤ 2 * (n : ℝ) * ε := by
      rw [identity]
      have hxy := (norm_sub_le (offsetError t x) (offsetError t y)).trans
        (add_le_add (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
      have errBound := sum_difference_bound err close x y
      have count : ((different x y).card : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast short
      have scale := mul_le_mul_of_nonneg_right count nonneg
      exact (norm_sub_le _ _).trans (by linarith)
    have zero : k=0 := by
      by_contra nk
      exact (not_lt_of_ge norm) (reserve hn k nk size)
    dsimp [label]
    dsimp [k] at zero
    omega
  have all_eq := constant_on_majority hn (retained t ε) bound label local_eq
  refine ⟨label y, e, small, Finset.card_le_card ?_⟩
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have same := all_eq x hx y hy
  change label y + (∑ i ∈ x, e i) = value (t.role x)
  dsimp [label] at same ⊢
  omega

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
