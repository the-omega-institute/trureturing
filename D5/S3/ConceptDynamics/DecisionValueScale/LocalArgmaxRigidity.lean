/- GID: D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity
   mirror-E: none(waiver:parameterized-linear-score-rigidity)
   anchors: []
   utility: none
   digest: Classify rectangular linear scores preserving designated coordinate maxima on any open interval. -/

import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local rigidity of linear scores that preserve unique coordinate maxima. -/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter Function

namespace D5.S3.ConceptDynamics.DecisionValueScale.LocalArgmaxRigidity

variable {I J : Type*} [Fintype I]

/-- The score of each label under a coordinate weight vector. -/
def score (A : I → J → ℝ) (w : I → ℝ) (j : J) : ℝ :=
  ∑ i, w i * A i j

/-- A local test whose designated coordinate is the unique maximum. -/
def Winner (e : J → I) (l u : ℝ) (w : I → ℝ) (j : J) : Prop :=
  (∀ i, l < w i ∧ w i < u) ∧ ∀ i, i ≠ e j → w i < w (e j)

/-- Preservation of a strict input winner as a weak output maximum. -/
def Weak (e : J → I) (A : I → J → ℝ) (l u : ℝ) : Prop :=
  ∀ w j, Winner e l u w j → ∀ k, score A w k ≤ score A w j

/-- Preservation as a strict output winner. -/
def Strict (e : J → I) (A : I → J → ℝ) (l u : ℝ) : Prop :=
  ∀ w j, Winner e l u w j → ∀ k, k ≠ j → score A w k < score A w j

/-- Common-offset column form with a shared diagonal increment. -/
def Form (e : J → I) (A : I → J → ℝ) (b : I → ℝ) (scale : ℝ) : Prop := by
  classical
  exact ∀ i j, A i j = b i + (if i = e j then scale else 0)

private theorem score_bump [DecidableEq I] (A : I → J → ℝ) (w : I → ℝ) (k : I) (j : J) (t : ℝ) :
    score A (fun i => w i + if i = k then t else 0) j = score A w j + t * A k j := by
  simp [score, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem weak_at_tie [DecidableEq I] (e : J → I) (A : I → J → ℝ) (l u : ℝ)
    (h : Weak e A l u) (w : I → ℝ) (j : J) (hw : ∀ i, l < w i ∧ w i < u)
    (hmax : ∀ i, w i ≤ w (e j)) (k : J) : score A w k ≤ score A w j := by
  let f (t : ℝ) := score A w k + t * A (e j) k
  let g (t : ℝ) := score A w j + t * A (e j) j
  have hf : Continuous f := continuous_const.add (continuous_id.mul continuous_const)
  have hg : Continuous g := continuous_const.add (continuous_id.mul continuous_const)
  have hle : f 0 ≤ g 0 := by
    apply le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((hg.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < u - w (e j) by linarith [(hw (e j)).2])] with t ht
    have ht₀ : 0 < t := ht.1
    have ht₁ : t < u - w (e j) := ht.2
    let v (i : I) := w i + if i = e j then t else 0
    have hv : Winner e l u v j := by
      refine ⟨?_, ?_⟩
      · intro i
        by_cases he : i = e j
        · subst i
          simp only [v, ite_true]
          constructor <;> linarith [(hw (e j)).1]
        · simpa [v, he] using hw i
      · intro i hi
        simp only [v, hi, ite_false, add_zero, ite_true]
        linarith [hmax i]
    have hs := h v j hv k
    rw [score_bump, score_bump] at hs
    exact hs
  simpa [f, g] using hle

private theorem tied_scores [DecidableEq I] (e : J → I) (A : I → J → ℝ) (l u : ℝ)
    (h : Weak e A l u) (w : I → ℝ) (j k : J) (hw : ∀ i, l < w i ∧ w i < u)
    (hj : ∀ i, w i ≤ w (e j)) (hk : ∀ i, w i ≤ w (e k)) : score A w j = score A w k :=
  le_antisymm (weak_at_tie e A l u h w k hw hk j) (weak_at_tie e A l u h w j hw hj k)

private theorem pair_rigidity [DecidableEq I] (e : J → I) (he : Injective e) (A : I → J → ℝ)
    (l u : ℝ) (hlu : l < u) (h : Weak e A l u) (j k : J) (hjk : j ≠ k) :
    (∀ i, i ≠ e j → i ≠ e k → A i j = A i k) ∧
    A (e j) j - A (e j) k = A (e k) k - A (e k) j ∧
    0 ≤ A (e j) j - A (e j) k := by
  let c := (l + u) / 2
  let t := (u - l) / 4
  let w : I → ℝ := fun _ => c
  have ht : 0 < t := by dsimp [t]; linarith
  have hc : l < c ∧ c < u := by dsimp [c]; constructor <;> linarith
  have hct : l < c - t ∧ c + t < u := by dsimp [c, t]; constructor <;> linarith
  have hjk' : e j ≠ e k := fun eq => hjk (he eq)
  have hbase := tied_scores e A l u h w j k (fun _ => hc) (fun _ => le_rfl) (fun _ => le_rfl)
  have off (i : I) (hij : i ≠ e j) (hik : i ≠ e k) : A i j = A i k := by
    let v (p : I) := w p + if p = i then -t else 0
    have hv : ∀ p, l < v p ∧ v p < u := by
      intro p
      by_cases hp : p = i
      · simp [v, w, hp]; constructor <;> linarith [hct.1, hc.2]
      · simpa [v, w, hp] using hc
    have htop (z : J) (hz : e z ≠ i) : ∀ p, v p ≤ v (e z) := by
      intro p
      by_cases hp : p = i <;> simp [v, w, hp, hz, ht.le]
    have hvote := tied_scores e A l u h v j k hv (htop j hij.symm) (htop k hik.symm)
    dsimp [v] at hvote
    rw [score_bump, score_bump] at hvote
    have hh : t * (A i j - A i k) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht.ne')
  refine ⟨off, ?_, ?_⟩
  · let v (p : I) := w p + if p = e j then t else 0
    let z (p : I) := v p + if p = e k then t else 0
    have hz (p : I) : l < z p ∧ z p < u := by
      by_cases hp : p = e j
      · subst p; simp [z, v, w, hjk']; constructor <;> linarith [hc.1, hct.2]
      by_cases hq : p = e k
      · subst p; simp [z, v, w, hjk'.symm]; constructor <;> linarith [hc.1, hct.2]
      · simpa [z, v, w, hp, hq] using hc
    have htop : ∀ p, z p ≤ c + t := by
      intro p
      by_cases hp : p = e j
      · subst p; simp [z, v, w, hjk']
      by_cases hq : p = e k
      · subst p; simp [z, v, w, hjk'.symm]
      · simp [z, v, w, hp, hq, ht.le]
    have hzj : z (e j) = c + t := by simp [z, v, w, hjk']
    have hzk : z (e k) = c + t := by simp [z, v, w, hjk'.symm]
    have hvote := tied_scores e A l u h z j k hz (fun p => hzj ▸ htop p) (fun p => hzk ▸ htop p)
    dsimp [z] at hvote
    rw [score_bump, score_bump] at hvote
    dsimp [v] at hvote
    rw [score_bump, score_bump] at hvote
    have hh : t * (A (e j) j - A (e j) k - (A (e k) k - A (e k) j)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht.ne')
  · let v (p : I) := w p + if p = e j then t else 0
    have hv : Winner e l u v j := by
      refine ⟨?_, ?_⟩
      · intro p
        by_cases hp : p = e j
        · subst p; simp [v, w]; constructor <;> linarith [hc.1, hct.2]
        · simpa [v, w, hp] using hc
      · intro p hp
        simp [v, w, hp, ht]
    have hs := h v j hv k
    dsimp [v] at hs
    rw [score_bump, score_bump] at hs
    have hh : 0 ≤ t * (A (e j) j - A (e j) k) := by linarith
    exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using hh) ht


/-- Under the common-offset form, every score difference is the same scalar
multiple of the associated coordinate difference, for all real weights. -/
theorem score_difference (e : J → I) (A : I → J → ℝ) (b : I → ℝ) (s : ℝ)
    (h : Form e A b s) (w : I → ℝ) (j k : J) :
    score A w j - score A w k = s * (w (e j) - w (e k)) := by
  classical
  unfold Form at h
  have hs (j : J) : score A w j = (∑ i, w i * b i) + w (e j) * s := by
    simp only [score, h, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hs j, hs k]
  ring

private theorem weak_form [Nontrivial J] (e : J → I) (he : Injective e) (A : I → J → ℝ)
    (l u : ℝ) (hlu : l < u) (h : Weak e A l u) :
    ∃ b s, 0 ≤ s ∧ Form e A b s := by
  classical
  obtain ⟨j₀, k₀, hjk⟩ := exists_pair_ne J
  have off (i : I) (j k : J) (hj : i ≠ e j) (hk : i ≠ e k) : A i j = A i k := by
    by_cases hne : j = k
    · rw [hne]
    · exact (pair_rigidity e he A l u hlu h j k hne).1 i hj hk
  let b (i : I) := if i = e j₀ then A i k₀ else A i j₀
  have hoff (i : I) (j : J) (hi : i ≠ e j) : A i j = b i := by
    by_cases hj : i = e j₀
    · have hk : i ≠ e k₀ := fun eq => hjk (he (hj.symm.trans eq))
      simp only [b, hj, ite_true]
      simpa only [hj] using off i j k₀ hi hk
    · simp only [b, hj, ite_false]
      exact off i j j₀ hi hj
  let gap (j : J) := A (e j) j - b (e j)
  have same_gap (j k : J) (hne : j ≠ k) : gap j = gap k := by
    have he' : e j ≠ e k := fun eq => hne (he eq)
    have hrig := (pair_rigidity e he A l u hlu h j k hne).2.1
    rw [hoff (e j) k he', hoff (e k) j he'.symm] at hrig
    exact hrig
  have hnonneg : 0 ≤ gap j₀ := by
    have hrig := (pair_rigidity e he A l u hlu h j₀ k₀ hjk).2.2
    rw [hoff (e j₀) k₀ (fun eq => hjk (he eq))] at hrig
    exact hrig
  refine ⟨b, gap j₀, hnonneg, ?_⟩
  intro i j
  by_cases hi : i = e j
  · subst i
    have hg : gap j = gap j₀ := by
      by_cases hj : j = j₀
      · rw [hj]
      · exact same_gap j j₀ hj
    simp only [ite_true]
    dsimp [gap] at hg
    dsimp [gap]
    linarith
  · simpa [hi] using hoff i j hi

omit [Fintype I] in
private theorem subsingleton_form [Subsingleton J] (e : J → I) (A : I → J → ℝ) (s : ℝ) :
    ∃ b, Form e A b s := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h =>
    exact ⟨fun _ => 0, fun _ j => isEmptyElim j⟩
  | inr h =>
    let j := Classical.choice h
    refine ⟨fun i => A i j - (if i = e j then s else 0), ?_⟩
    intro i k
    rw [Subsingleton.elim k j]
    ring

/-- Any nonempty open coordinate interval already forces the nonnegative
common-offset form from weak maximum preservation. -/
theorem weak_iff (e : J → I) (he : Injective e) (A : I → J → ℝ)
    (l u : ℝ) (hlu : l < u) :
    Weak e A l u ↔ ∃ b s, 0 ≤ s ∧ Form e A b s := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial J with hs | hn
    · obtain ⟨b, hform⟩ := subsingleton_form e A 0
      exact ⟨b, 0, le_rfl, hform⟩
    · exact weak_form e he A l u hlu h
  · rintro ⟨b, s, hs, hform⟩ w j hw k
    have hh : w (e k) ≤ w (e j) := by
      by_cases heq : e k = e j
      · rw [heq]
      · exact (hw.2 _ heq).le
    have hd := score_difference e A b s hform w j k
    have hn : 0 ≤ s * (w (e j) - w (e k)) := mul_nonneg hs (sub_nonneg.mpr hh)
    linarith

omit [Fintype I] in
private theorem winner_exists (e : J → I) (l u : ℝ) (hlu : l < u) (j : J) :
    ∃ w : I → ℝ, Winner e l u w j := by
  classical
  refine ⟨fun i => if i = e j then (l + 2*u)/3 else (2*l+u)/3, ?_, ?_⟩
  · intro i; dsimp only; split <;> constructor <;> linarith
  · intro i hi; simp [hi]; linarith

/-- Strict preservation holds exactly for a strictly positive shared increment. -/
theorem strict_iff (e : J → I) (he : Injective e) (A : I → J → ℝ)
    (l u : ℝ) (hlu : l < u) :
    Strict e A l u ↔ ∃ b s, 0 < s ∧ Form e A b s := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial J with hs | hn
    · obtain ⟨b, hform⟩ := subsingleton_form e A 1
      exact ⟨b, 1, by norm_num, hform⟩
    have hw : Weak e A l u := by
      intro w j hw k
      by_cases heq : k = j
      · rw [heq]
      · exact (h w j hw k heq).le
    obtain ⟨b, s, hs, hform⟩ := (weak_iff e he A l u hlu).mp hw
    obtain ⟨j, k, hjk⟩ := exists_pair_ne J
    obtain ⟨w, hw⟩ := winner_exists e l u hlu j
    have hpos : 0 < score A w j - score A w k := sub_pos.mpr (h w j hw k hjk.symm)
    rw [score_difference e A b s hform] at hpos
    have hne : s ≠ 0 := by intro heq; simp [heq] at hpos
    exact ⟨b, s, lt_of_le_of_ne hs hne.symm, hform⟩
  · rintro ⟨b, s, hs, hform⟩ w j hw k hkj
    have hd := score_difference e A b s hform w j k
    have hp := mul_pos hs (sub_pos.mpr (hw.2 (e k) (fun eq => hkj (he eq))))
    linarith

/-- Weak preservation plus one pair of unequal columns forces the positive case. -/
theorem weak_nonconstant_iff [Nontrivial J] (e : J → I) (he : Injective e) (A : I → J → ℝ)
    (l u : ℝ) (hlu : l < u) :
    (Weak e A l u ∧ ∃ i j k, A i j ≠ A i k) ↔ ∃ b s, 0 < s ∧ Form e A b s := by
  classical
  constructor
  · rintro ⟨hw, i, j, k, hne⟩
    obtain ⟨b, s, hs, hform⟩ := (weak_iff e he A l u hlu).mp hw
    have hne' : s ≠ 0 := by
      intro hzero
      apply hne
      rw [hform i j, hform i k, hzero]
      simp
    exact ⟨b, s, lt_of_le_of_ne hs hne'.symm, hform⟩
  · rintro ⟨b, s, hs, hform⟩
    refine ⟨(weak_iff e he A l u hlu).mpr ⟨b, s, hs.le, hform⟩, ?_⟩
    obtain ⟨j, k, hjk⟩ := exists_pair_ne J
    refine ⟨e j, j, k, ?_⟩
    rw [hform (e j) j, hform (e j) k]
    have hne : e j ≠ e k := fun eq => hjk (he eq)
    simp [hne, hs.ne']

/-- A least-label tie break agrees on every local strict input winner exactly
for a positive common increment. The pairwise predicate specifies that the
winner is maximal and no smaller label has an equal score. -/
theorem priority_iff [LinearOrder J] (e : J → I) (he : Injective e)
    (A : I → J → ℝ) (l u : ℝ) (hlu : l < u) :
    (∀ w j, Winner e l u w j → ∀ k, score A w k ≤ score A w j ∧
      (score A w k = score A w j → j ≤ k)) ↔ ∃ b s, 0 < s ∧ Form e A b s := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial J with hs | hn
    · obtain ⟨b, hform⟩ := subsingleton_form e A 1
      exact ⟨b, 1, by norm_num, hform⟩
    have hw : Weak e A l u := fun w j hw k => (h w j hw k).1
    apply (weak_nonconstant_iff e he A l u hlu).mp
    refine ⟨hw, ?_⟩
    by_contra! hsame
    obtain ⟨j, k, hjk⟩ := exists_pair_ne J
    obtain ⟨u', hu⟩ := winner_exists e l u hlu j
    obtain ⟨v', hv⟩ := winner_exists e l u hlu k
    have hs (w : I → ℝ) (j k : J) : score A w j = score A w k := by
      unfold score
      apply Finset.sum_congr rfl
      intro i _
      rw [hsame i j k]
    exact hjk (le_antisymm ((h u' j hu k).2 (hs _ k j)) ((h v' k hv j).2 (hs _ j k)))
  · intro h
    have hs := (strict_iff e he A l u hlu).mpr h
    intro w j hw k
    by_cases heq : k = j
    · subst k
      exact ⟨le_rfl, fun _ => le_rfl⟩
    · have hl := hs w j hw k heq
      exact ⟨hl.le, fun h => False.elim (hl.ne h)⟩

end D5.S3.ConceptDynamics.DecisionValueScale.LocalArgmaxRigidity
