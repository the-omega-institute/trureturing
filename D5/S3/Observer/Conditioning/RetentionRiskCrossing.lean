/- GID: D5/S3/Observer/Conditioning/RetentionRiskCrossing
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/RetentionRiskCrossing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compositions of a retained block determine the physical risk polynomial, its odds-coordinate roots and the direction of a bracketed crossing. -/
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

noncomputable section
open Polynomial Set
open scoped BigOperators
namespace D5.S3.Observer.Conditioning.RetentionRiskCrossing

/-- Each refresh resamples the height; pulses inside one block use its joint ambiguity moment. -/
def weight {n : ℕ} (m : ℕ → ℝ) (c : Composition (n+1)) : ℝ := (c.blocks.map m).prod

/-- Difference in the all-ambiguous probabilities on a block of n+1 pulses. -/
def gap (n : ℕ) (m v : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ c : Composition (n+1), (weight m c - weight v c) *
    r^(n+1-c.length) * (1-r)^(c.length-1)

/-- In odds coordinates, each kept boundary contributes a single indeterminate. -/
def oddsPoly (n : ℕ) (m v : ℕ → ℝ) : ℝ[X] :=
  ∑ c : Composition (n+1), monomial (n+1-c.length) (weight m c - weight v c)

private def odds (r : ℝ) := r / (1-r)

private theorem scale (n : ℕ) (m v : ℕ → ℝ) {r : ℝ} (hr : r ≠ 1) :
    gap n m v r = (1-r)^n * (oddsPoly n m v).eval (odds r) := by
  classical
  unfold gap oddsPoly odds
  rw [eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [eval_monomial, div_pow]
  have hc := c.length_le
  have hb := c.length_pos_iff.mpr (Nat.zero_lt_succ n)
  have ex : n = (c.length-1)+(n+1-c.length) := by omega
  conv_rhs => lhs; rw [ex, pow_add]
  field_simp [sub_ne_zero.mpr hr.symm]

private theorem gap_cont (n : ℕ) (m v : ℕ → ℝ) : Continuous (gap n m v) := by
  unfold gap
  fun_prop

private theorem root_eq {p : ℝ[X]} (hp : p ≠ 0) (hvar : p.signVariations ≤ 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (fx : p.eval x = 0) (fy : p.eval y = 0) : x = y := by
  classical
  let live := p.roots.filter (0 < ·)
  have card : live.toFinset.card ≤ 1 := by
    calc
      live.toFinset.card ≤ live.card := Multiset.toFinset_card_le _
      _ = p.roots.countP (0 < ·) := (Multiset.countP_eq_card_filter _ _).symm
      _ ≤ p.signVariations := p.roots_countP_pos_le_signVariations
      _ ≤ 1 := hvar
  apply Finset.card_le_one.mp card
  · simpa [live,Multiset.mem_filter,mem_roots hp,IsRoot] using And.intro fx hx
  · simpa [live,Multiset.mem_filter,mem_roots hp,IsRoot] using And.intro fy hy

/-- The odds transform and its sign-variation certificate locate the only physical
crossing and order the risks on the whole open retention interval. -/
theorem retention_crossing (n : ℕ) (m v : ℕ → ℝ) (r : ℝ) :
    (r ≠ 1 → gap n m v r = (1-r)^n * (oddsPoly n m v).eval (r/(1-r))) ∧
    ∀ l h : ℝ, 0 ≤ l → l < h → h ≤ 1 → (oddsPoly n m v).signVariations ≤ 1 →
      0 < gap n m v l → gap n m v h < 0 →
      ∃ t ∈ Ioo l h, gap n m v t = 0 ∧
        ∀ u ∈ Ioo (0:ℝ) 1, (gap n m v u = 0 ↔ u = t) ∧
          (u < t → 0 < gap n m v u) ∧ (t < u → gap n m v u < 0) := by
  refine ⟨fun hr => scale n m v hr,?_⟩
  intro l h hl lh hh var pos neg
  let f := gap n m v
  have cont : Continuous f := gap_cont n m v
  obtain ⟨t, ht, ft⟩ := intermediate_value_Icc' lh.le cont.continuousOn ⟨neg.le,pos.le⟩
  have lt : l < t := lt_of_le_of_ne ht.1 fun e => by subst t; linarith
  have th : t < h := lt_of_le_of_ne ht.2 fun e => by subst t; linarith
  have hp : oddsPoly n m v ≠ 0 := by
    intro z
    rw [scale n m v (lh.trans_le hh).ne,z] at pos
    simp at pos
  have unique (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (fu : f u = 0) : u=t := by
    have transport (x : ℝ) (hx : x < 1) (zero : f x = 0) :
        (oddsPoly n m v).eval (odds x) = 0 := by
      change gap n m v x = 0 at zero
      rw [scale n m v hx.ne] at zero
      exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (sub_pos.mpr hx).ne')
    have eq := root_eq hp var (div_pos hu.1 (sub_pos.mpr hu.2))
      (div_pos (hl.trans_lt lt) (sub_pos.mpr (th.trans_le hh))) (transport _ hu.2 fu)
      (transport _ (th.trans_le hh) ft)
    change u/(1-u)=t/(1-t) at eq
    field_simp [(sub_pos.mpr hu.2).ne', (sub_pos.mpr (th.trans_le hh)).ne'] at eq
    linarith
  refine ⟨t,⟨lt,th⟩,ft,?_⟩
  intro u hu
  refine ⟨⟨unique u hu,fun e => e ▸ ft⟩,?_,?_⟩
  · intro ut
    by_contra! bad
    obtain ⟨z,hz,fz⟩ := intermediate_value_uIcc (a:=u) (b:=l) cont.continuousOn
      (show (0:ℝ) ∈ uIcc (f u) (f l) from ⟨le_trans (min_le_left _ _) bad,
        le_trans pos.le (le_max_right _ _)⟩)
    have zl : 0 < z := by
      rcases le_total u l with h | h
      · exact hu.1.trans_le (by simpa [min_eq_left h] using hz.1)
      · have e : l ≠ z := by intro eq; subst z; linarith
        have lz : l ≤ z := by simpa [min_eq_right h] using hz.1
        exact hl.trans_lt (lt_of_le_of_ne lz e)
    have zt := lt_of_le_of_lt hz.2 (max_lt ut lt)
    exact zt.ne (unique _ ⟨zl,zt.trans (th.trans_le hh)⟩ fz)
  · intro tu
    by_contra! bad
    obtain ⟨z,hz,fz⟩ := intermediate_value_uIcc (a:=u) (b:=h) cont.continuousOn
      (show (0:ℝ) ∈ uIcc (f u) (f h) from ⟨le_trans (min_le_right _ _) neg.le,
        le_trans bad (le_max_left _ _)⟩)
    have tz := lt_of_lt_of_le (lt_min tu th) hz.1
    have zo : z < 1 := by
      rcases le_total u h with k | k
      · have e : z ≠ h := by intro eq; subst z; linarith
        have zh : z ≤ h := by simpa [max_eq_right k] using hz.2
        exact (lt_of_le_of_ne zh e).trans_le hh
      · exact lt_of_le_of_lt (by simpa [max_eq_left k] using hz.2) hu.2
    exact tz.ne' (unique _ ⟨(hl.trans_lt lt).trans tz,zo⟩ fz)

end D5.S3.Observer.Conditioning.RetentionRiskCrossing
