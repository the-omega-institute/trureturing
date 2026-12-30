/- GID: D5/S3/Algebra/SharedProductObservations
   generality: G
   mirror-B: D5/B/S3/Algebra/SharedProductObservations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Contracted error budgets and signed recovery for ordered perturbed products. -/

import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

namespace D5.S3.Algebra.SharedProductObservations
open scoped NNReal

/-- A binary evaluation with exact inputs and observed outputs. Each stated radius
bounds the local error at its node, measured against the observed child values. -/
inductive Trace (G : Type*) where
  | leaf (input output : G) (radius : ℝ≥0)
  | fork (left right : Trace G) (output : G) (radius : ℝ≥0)

namespace Trace

variable {G : Type*}

/-- The value returned by the evaluation. -/
def value : Trace G → G
  | .leaf _ x _ | .fork _ _ x _ => x

/-- The ordered leaf inputs, independent of bracketing. -/
def inputs : Trace G → List G
  | .leaf x _ _ => [x]
  | .fork l r _ _ => l.inputs ++ r.inputs

/-- Total radius for all nodes present in this tree. -/
def budget : Trace G → ℝ≥0
  | .leaf _ _ e => e
  | .fork l r _ e => l.budget + r.budget + e

/-- Use a previously evaluated value as an exact input to an upper tree. -/
def atom (x : G) : Trace G := .leaf x x 0

/-- Replace any chosen whole subtrees by exact leaves with their observed values. -/
inductive Cut : Trace G → Trace G → Prop where
  | keepLeaf (x y : G) (e : ℝ≥0) : Cut (.leaf x y e) (.leaf x y e)
  | seal (t : Trace G) : Cut t (atom t.value)
  | keepFork {l r l' r' : Trace G} (y : G) (e : ℝ≥0) :
      Cut l l' → Cut r r' → Cut (.fork l r y e) (.fork l' r' y e)

private theorem cut_value {t u : Trace G} (h : Cut t u) : u.value = t.value := by
  cases h <;> rfl

/-- Verify precisely the leaf and operation bounds of the displayed tree. -/
def Valid [Mul G] [PseudoMetricSpace G] : Trace G → Prop
  | .leaf x y e => dist x y ≤ e
  | .fork l r y e => l.Valid ∧ r.Valid ∧ dist (l.value * r.value) y ≤ e

variable [Monoid G] [PseudoMetricSpace G] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]

private theorem mul_distance (a b c d : G) :
    dist (a*b) (c*d) ≤ dist a c + dist b d := by
  simpa only [dist_mul_left, dist_mul_right] using
    dist_triangle (a*b) (c*b) (c*d)

private theorem input_product_bound : ∀ {t : Trace G}, t.Valid →
    dist t.inputs.prod t.value ≤ (t.budget : ℝ)
  | .leaf x y e, h => by simpa only [Valid, inputs, List.prod_singleton, value, budget] using h
  | .fork l r y e, ⟨hl, hr, h⟩ => by
      change dist (l.inputs ++ r.inputs).prod y ≤ ((l.budget + r.budget + e : ℝ≥0) : ℝ)
      rw [List.prod_append, NNReal.coe_add, NNReal.coe_add]
      exact (dist_triangle _ (l.value*r.value) _).trans
        (add_le_add ((mul_distance _ _ _ _).trans
          (add_le_add (input_product_bound hl) (input_product_bound hr))) h)

end Trace

/-- One before-and-after observation, with a proposed pair of upper trees and
the evaluated word appended to their shared prefix. -/
structure Extension (G : Type*) where
  before : Trace G
  after : Trace G
  upperBefore : Trace G
  upperAfter : Trace G
  suffix : Trace G

namespace Extension

variable {G : Type*}

/-- Charge the two upper evaluations and the new word. -/
def budget (h : Extension G) : ℝ≥0 :=
  h.upperBefore.budget + h.upperAfter.budget + h.suffix.budget

/-- The evaluated blocks are shared in order, with the new word evaluated once
as the final input of the second upper tree. -/
def Valid [Mul G] [PseudoMetricSpace G] (h : Extension G) : Prop :=
  Trace.Cut h.before h.upperBefore ∧ Trace.Cut h.after h.upperAfter ∧
  h.upperAfter.inputs = h.upperBefore.inputs ++ [h.suffix.value] ∧
  h.upperBefore.Valid ∧ h.upperAfter.Valid ∧ h.suffix.Valid

end Extension

section ErrorBounds

variable {G : Type*} [Monoid G] [PseudoMetricSpace G]
    [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]

/-- Extending a shared evaluated prefix charges only the two upper trees and
the new suffix, regardless of error inside the shared blocks. -/
theorem append_bound (h : Extension G) (hh : h.Valid) :
    dist (h.before.value * h.suffix.inputs.prod) h.after.value ≤ (h.budget : ℝ) := by
  obtain ⟨hc, hd, hwords, ha, hb, hw⟩ := hh
  have h₁ := Trace.input_product_bound ha
  have h₂ := Trace.input_product_bound hb
  have h₃ := Trace.input_product_bound hw
  rw [Trace.cut_value hc] at h₁
  rw [Trace.cut_value hd, hwords, List.prod_append, List.prod_singleton] at h₂
  have h₁' : dist h.before.value h.upperBefore.inputs.prod ≤ (h.upperBefore.budget : ℝ) := by
    rw [dist_comm]
    exact h₁
  have h₄ := (Trace.mul_distance h.before.value h.suffix.inputs.prod
    h.upperBefore.inputs.prod h.suffix.value).trans (add_le_add h₁' h₃)
  simp only [Extension.budget, NNReal.coe_add]
  have := (dist_triangle (h.before.value * h.suffix.inputs.prod)
    (h.upperBefore.inputs.prod * h.suffix.value) h.after.value).trans (add_le_add h₄ h₂)
  linarith

end ErrorBounds

namespace Trace

variable {G : Type*}

/-- The size of the original leaf sequence. -/
def size (t : Trace G) : ℕ := t.inputs.length

/-- Seal every maximal subtree covered by the first n leaves. -/
def cutPrefix (t : Trace G) (n : ℕ) : Trace G :=
  if t.size ≤ n then atom t.value
  else match t with
  | .leaf x y e => .leaf x y e
  | .fork l r y e => .fork (l.cutPrefix n) (r.cutPrefix (n - l.size)) y e

private theorem size_pos (t : Trace G) : 0 < t.size := by
  induction t with
  | leaf => simp [size, inputs]
  | fork l r _ _ ihl ihr =>
      simp only [size, inputs, List.length_append] at *
      omega

private theorem cutPrefix_zero (t : Trace G) : t.cutPrefix 0 = t := by
  induction t with
  | leaf x y e => simp [cutPrefix, size, inputs]
  | fork l r y e hl hr =>
      rw [cutPrefix, ite_eq_right (not_le.mpr (size_pos _))]
      simp [hl, hr]

private theorem cutPrefix_cut (t : Trace G) (n : ℕ) : Cut t (t.cutPrefix n) := by
  induction t generalizing n with
  | leaf x y e =>
      rw [cutPrefix]
      split
      · exact .seal _
      · exact .keepLeaf _ _ _
  | fork l r y e hl hr =>
      rw [cutPrefix]
      split
      · exact .seal _
      · exact .keepFork _ _ (hl n) (hr (n-l.size))

/-- A common prefix shares observed values of the fully covered subtrees.
The trees have the same splitting pattern above those subtrees. Neither
their internal bracketing nor their internal errors are compared. -/
def SharesPrefix (t u : Trace G) (n : ℕ) : Prop :=
  t.size = u.size ∧
  if t.size ≤ n then t.value = u.value
  else match t, u with
  | .leaf .., .leaf .. => True
  | .fork l r _ _, .fork l' r' _ _ =>
      SharesPrefix l l' n ∧ SharesPrefix r r' (n-l.size)
  | _, _ => False

private theorem shares_size {t u : Trace G} {n : ℕ} (h : t.SharesPrefix u n) :
    t.size = u.size := (SharesPrefix.eq_def t u n ▸ h).1

private theorem cut_inputs (t u : Trace G) (n : ℕ) (h : t.SharesPrefix u n) :
    ∃ p : List G, (t.cutPrefix n).inputs = p ++ t.inputs.drop n ∧
      (u.cutPrefix n).inputs = p ++ u.inputs.drop n := by
  induction t generalizing u n with
  | leaf x y e =>
      by_cases hn : (Trace.leaf x y e).size ≤ n
      · have hsize := shares_size h
        have hvalue : y = u.value := by
          rw [SharesPrefix.eq_def, ite_eq_left hn] at h
          exact h.2
        have hu := hsize ▸ hn
        refine ⟨[y], ?_, ?_⟩
        · rw [cutPrefix, ite_eq_left hn, List.drop_eq_nil_of_le hn]
          rfl
        · rw [cutPrefix.eq_def, ite_eq_left hu, ← hvalue, List.drop_eq_nil_of_le hu]
          rfl
      · cases u with
        | leaf x' y' e' =>
            have hz : n = 0 := by simp [size, inputs] at hn; omega
            exact ⟨[], by simp [hz, cutPrefix_zero]⟩
        | fork l' r' y' e' =>
            rw [SharesPrefix.eq_def, ite_eq_right hn] at h
            exact h.2.elim
  | fork l r y e ihl ihr =>
      by_cases hn : (Trace.fork l r y e).size ≤ n
      · have hsize := shares_size h
        have hvalue : y = u.value := by
          rw [SharesPrefix.eq_def, ite_eq_left hn] at h
          exact h.2
        have hu := hsize ▸ hn
        refine ⟨[y], ?_, ?_⟩
        · rw [cutPrefix, ite_eq_left hn, List.drop_eq_nil_of_le hn]
          rfl
        · rw [cutPrefix.eq_def, ite_eq_left hu, ← hvalue, List.drop_eq_nil_of_le hu]
          rfl
      · cases u with
        | leaf x' y' e' =>
            rw [SharesPrefix.eq_def, ite_eq_right hn] at h
            exact h.2.elim
        | fork l' r' y' e' =>
            have hg := shares_size h
            rw [SharesPrefix.eq_def, ite_eq_right hn] at h
            obtain ⟨hleft, hright⟩ := h.2
            have hl := shares_size hleft
            have hn' : ¬ (Trace.fork l' r' y' e').size ≤ n := hg ▸ hn
            obtain ⟨p, hp, hp'⟩ := ihl l' n hleft
            obtain ⟨q, hq, hq'⟩ := ihr r' (n-l.size) hright
            simp only [cutPrefix, ite_eq_right hn, ite_eq_right hn', inputs, List.drop_append]
            change ∃ v : List G, (l.cutPrefix n).inputs ++ (r.cutPrefix (n-l.size)).inputs =
                v ++ (l.inputs.drop n ++ r.inputs.drop (n-l.size)) ∧
              (l'.cutPrefix n).inputs ++ (r'.cutPrefix (n-l'.size)).inputs =
                v ++ (l'.inputs.drop n ++ r'.inputs.drop (n-l'.size))
            rw [← hl, hp, hp', hq, hq']
            by_cases hsmall : n ≤ l.size
            · have hz : n-l.size = 0 := Nat.sub_eq_zero_of_le hsmall
              have hempty : q = [] := by
                apply List.append_left_injective r.inputs
                simpa only [hz, cutPrefix_zero, List.drop_zero, List.nil_append] using hq.symm
              exact ⟨p, by simp [hempty, List.append_assoc]⟩
            · have hnL := (not_le.mp hsmall).le
              have hnL' := hl ▸ hnL
              exact ⟨p ++ q, by simp [List.drop_eq_nil_of_le hnL,
                List.drop_eq_nil_of_le hnL', List.append_assoc]⟩

end Trace

section Comparison

variable {G : Type*} [Group G] [PseudoMetricSpace G]
    [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]

/-- In two aligned evaluations whose tails may differ, replacing the first ideal
tail by the second incurs only the two budgets after sealing the shared prefix. -/
theorem compare_tails (a b : Trace G) (n : ℕ) (h : a.SharesPrefix b n)
    (ha : (a.cutPrefix n).Valid) (hb : (b.cutPrefix n).Valid) :
    dist (a.value * (a.inputs.drop n).prod⁻¹ * (b.inputs.drop n).prod) b.value ≤
      ((a.cutPrefix n).budget : ℝ) + ((b.cutPrefix n).budget : ℝ) := by
  obtain ⟨p, hp, hq⟩ := Trace.cut_inputs a b n h
  have h₁ := Trace.input_product_bound ha
  have h₂ := Trace.input_product_bound hb
  rw [hp, List.prod_append, Trace.cut_value (Trace.cutPrefix_cut a n)] at h₁
  rw [hq, List.prod_append, Trace.cut_value (Trace.cutPrefix_cut b n)] at h₂
  have k := h₁
  rw [← dist_mul_right _ _ ((a.inputs.drop n).prod⁻¹ * (b.inputs.drop n).prod)] at k
  rw [mul_assoc p.prod _, ← mul_assoc _ _ (b.inputs.drop n).prod, mul_inv_cancel, one_mul,
    ← mul_assoc a.value] at k
  refine (dist_triangle _ (p.prod * (b.inputs.drop n).prod) _).trans (add_le_add ?_ h₂)
  rw [dist_comm]
  exact k

end Comparison

/-- A central involution modulo which the output is read. Only its involutive
action is needed to form the quotient, so the identity is allowed. -/
structure Sign (G : Type*) [Monoid G] where
  elem : G
  square : elem * elem = 1
  central : ∀ g : G, Commute elem g

/-- Quotient relation that retains only the orbit under the sign multiplier. -/
def Sign.readout {G : Type*} [Monoid G] (z : Sign G) : Setoid G where
  r x y := x = y ∨ x = z.elem * y
  iseqv := by
    constructor
    · intro x; exact Or.inl rfl
    · rintro x y (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, ← mul_assoc, z.square, one_mul])
    · rintro x y w (h | h) (k | k)
      · exact Or.inl (h.trans k)
      · exact Or.inr (h.trans k)
      · exact Or.inr (k ▸ h)
      · exact Or.inl (by rw [h, k, ← mul_assoc, z.square, one_mul])

/-- Both possible signs of the second word product are separated. -/
def Sign.separates {G : Type*} [Monoid G] [PseudoMetricSpace G]
    (z : Sign G) (a b : G) (r : ℝ) : Prop :=
  r < dist a b ∧ r < dist a (z.elem*b)

section Recovery

variable {G : Type*} [Monoid G] [PseudoMetricSpace G]
    [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]

/-- Sharing is required within each extension, with no common evaluated blocks
across the two histories. The opposite-sign gap rules out a sign ambiguity,
and both gaps for different labels rule out a word ambiguity. -/
theorem recover {I : Type*} (z : Sign G) (word : I → List G) (i j : I)
    (a b : Extension G) (ha : a.Valid) (hb : b.Valid)
    (hwi : a.suffix.inputs.prod = (word i).prod) (hwj : b.suffix.inputs.prod = (word j).prod)
    (start : a.before.value = b.before.value)
    (same : (z.readout).r a.after.value b.after.value) :
    (((a.budget : ℝ) + b.budget < dist (word i).prod (z.elem * (word j).prod)) →
        a.after.value = b.after.value) ∧
    ((i ≠ j → z.separates (word i).prod (word j).prod ((a.budget : ℝ) + b.budget)) → i = j) := by
  have ha' := append_bound a ha
  have hb' := append_bound b hb
  rw [hwi, start] at ha'
  rw [hwj] at hb'
  have direct (h : a.after.value = b.after.value) :
      dist (word i).prod (word j).prod ≤ (a.budget : ℝ) + b.budget := by
    rw [← dist_mul_left b.before.value]
    rw [h] at ha'
    refine (dist_triangle _ b.after.value _).trans (add_le_add ha' ?_)
    rw [dist_comm]
    exact hb'
  have opposite (h : a.after.value = z.elem * b.after.value) :
      dist (word i).prod (z.elem * (word j).prod) ≤ (a.budget : ℝ) + b.budget := by
    rw [← dist_mul_left b.before.value, ← mul_assoc, ← (z.central b.before.value).eq, mul_assoc]
    rw [h] at ha'
    rw [← dist_mul_left z.elem] at hb'
    refine (dist_triangle _ (z.elem * b.after.value) _).trans (add_le_add ha' ?_)
    rw [dist_comm]
    exact hb'
  constructor
  · intro gap
    rcases same with h | h
    · exact h
    · exact (not_lt_of_ge (opposite h) gap).elim
  · intro gap
    by_contra ne
    rcases same with h | h
    · exact not_lt_of_ge (direct h) (gap ne).1
    · exact not_lt_of_ge (opposite h) (gap ne).2

end Recovery

end D5.S3.Algebra.SharedProductObservations
