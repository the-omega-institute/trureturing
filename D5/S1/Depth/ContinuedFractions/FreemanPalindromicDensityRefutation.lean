/- GID: D5/S1/Depth/ContinuedFractions/FreemanPalindromicDensityRefutation
   generality: G
   mirror-B: D5/B/S1/Depth/ContinuedFractions/FreemanPalindromicDensityRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Freeman's upper-limsup palindromic-density bound is false. -/

/-
result: proof_shape: content; escape_witness: witness_density_one.
admission_basis: open-problem-resolution (#22972; Refuted).
Direct frozen dependencies: E, W, WL, WG (declaration identities below).
The finite evaluator, positive digits and complete prefix enumeration follow #22972.
Freeman's Lemmas 3.1–3.2 and section-7 block substitution supply the matrix method.
The integer MobiusInt interface is I-level and lacks the rational evaluator bridge.
The G-level proof uses Matrix (Fin 2) (Fin 2) ℚ and frozen word powers.
The public refutation theorem is result. Its escape audit is unfinished: https://github.com/the-omega-institute/trureturing/issues/27283.
Utility is none; no basis=refutes exemption is asserted.

Declaration classification (same-delivery helpers are inlined for classification).
Bind-only rows have escape_witness: bind-only and the module basis above.
Content witnesses (each named declaration is on the expanded proof path):
qmatList_nonneg: qmatList_nonneg; qmatList_pos: qmatList_pos.
finiteCF_eq_p_div_u: finiteCF_eq_p_div_u.
finiteCF_reverse_eq,finiteCF_mul_reverse_iff: finiteCF_eq_p_div_u.
stage_length_lower,stage_length_pos: stage_length_lower.
limitA_eq_stage,prefix_limitA,limitA_block,limitA_six,limitA_four: limitA_eq_stage.
stage_pos,limitA_pos: stage_pos; limitA_aperiodic: limitA_aperiodic.
limsup_nth_ratio_one: limsup_nth_ratio_one; stage_matrix_fixed: stage_matrix_fixed.
qualifying_pow,qualifying_infinite: qualifying_pow.
witness_density_one: limsup_nth_ratio_one; result: witness_density_one.
Data definitions below prove no proposition.
name | proof_shape | direct frozen dependencies | consumers
finiteCF | bind-only | none
  consumers: IsFiniteMPalindrome,finiteCF_cons_cons,finiteCF_eq_p_div_u,finiteCF_reverse_eq,finiteCF_mul_reverse_iff
IsFiniteMPalindrome | bind-only | none | PrefixLength
PrefixLength | bind-only | none
  consumers: IsMPalindromic,density,qualifying_pow,qualifying_infinite,witness_density_one
IsMPalindromic | bind-only | none | claim,qualifying_infinite
density | bind-only | none | claim,witness_density_one
claim | bind-only | E | result
finiteCF_cons_cons | bind-only | none | finiteCF_eq_p_div_u
smat | bind-only | none
  consumers: qmatList,qmatList_cons,qmatList_nonneg,qmatList_pos,finiteCF_eq_p_div_u,qmatList_reverse,theta_block,qmatList_pair
qmatList | bind-only | none
  consumers: qmatList_cons,qmatList_append,qmatList_nonneg,qmatList_pos,finiteCF_eq_p_div_u,qmatList_reverse,finiteCF_reverse_eq,finiteCF_mul_reverse_iff,qmat_pow_fixed,qmatList_pair,stage_matrix_fixed
qmatList_cons | bind-only | none | qmatList_nonneg,qmatList_pos,finiteCF_eq_p_div_u,qmatList_pair
qmatList_append | bind-only | none | stage_matrix_fixed
qmatList_nonneg | content | none | qmatList_pos
qmatList_pos | content | none | finiteCF_eq_p_div_u,finiteCF_mul_reverse_iff
finiteCF_eq_p_div_u | content | none | finiteCF_reverse_eq,finiteCF_mul_reverse_iff
qmatList_reverse | bind-only | none | finiteCF_reverse_eq
finiteCF_reverse_eq | content | none | finiteCF_mul_reverse_iff
finiteCF_mul_reverse_iff | content | none | qualifying_pow
theta | bind-only | none | theta_qmul,theta_block,qmat_pow_fixed,stage_matrix_fixed,qualifying_pow
theta_qmul | bind-only | none | qmat_pow_fixed,stage_matrix_fixed
theta_block | bind-only | none | stage_matrix_fixed
powWord_prefix | bind-only | W | stage_prefix_succ,powWord_get_zero
stage | bind-only | W
  consumers: stage_prefix_succ,stage_prefix,stage_length_lower,limitA,limitA_eq_stage,prefix_limitA,stage_get_zero,stage_length_pos,limitA_block,limitA_six,limitA_four,stage_pos,limitA_aperiodic,stage_matrix_fixed,qualifying_pow,qualifying_infinite,witness_density_one
stage_prefix_succ | bind-only | W | stage_prefix
stage_prefix | bind-only | W | limitA_eq_stage,stage_get_zero
stage_length_lower | content | W,WL | limitA,limitA_eq_stage,stage_get_zero,stage_length_pos
limitA | bind-only | W,WL
  consumers: limitA_eq_stage,prefix_limitA,limitA_block,limitA_six,limitA_four,limitA_pos,limitA_aperiodic,qualifying_pow,qualifying_infinite,witness_density_one,result
limitA_eq_stage | content | W,WL | prefix_limitA,limitA_block
prefix_limitA | content | W,WL | qualifying_pow
powWord_mono | bind-only | W | qualifying_pow
powWord_get_zero | bind-only | W,WL | limitA_four
stage_get_zero | bind-only | W,WL | limitA_four
powWord_two_even | bind-only | WG,W,WL | limitA_six
stage_length_pos | content | W,WL
  consumers: limitA_four,qualifying_pow,qualifying_infinite,witness_density_one
limitA_block | content | W,WL | limitA_six,limitA_four
limitA_six | content | WG,W,WL | limitA_aperiodic
limitA_four | content | W,WL | limitA_aperiodic
powWord_pos | bind-only | W | stage_pos,qualifying_pow
stage_pos | content | W | limitA_pos,qualifying_pow
limitA_pos | content | W,WL | result
limitA_aperiodic | content | WG,W,WL | result
limsup_eq_one_of_frequently | bind-only | none | limsup_nth_ratio_one
nth_successor_bound | bind-only | none | limsup_nth_ratio_one
nth_ratio_bounds | bind-only | none | limsup_nth_ratio_one
infinite_of_large_pairs | bind-only | none | limsup_nth_ratio_one,qualifying_infinite
limsup_nth_ratio_one | content | none | witness_density_one
qmat_pow_fixed | bind-only | W | stage_matrix_fixed,qualifying_pow
qmatList_pair | bind-only | none | stage_matrix_fixed
stage_matrix_fixed | content | W | qualifying_pow
qualifying_pow | content | W,WL | qualifying_infinite,witness_density_one
qualifying_infinite | content | W,WL | result
witness_density_one | content | W,WL | result
result | content | E,WG,W,WL | none

Frozen declaration identities (from the existing scoped report; owner source hashes match):
E: D5/S1/Words/Complexity/MorseHedlund.EventuallyPeriodicWord
  sha256:525fc3b0fd4ae2ac90248f2101965c6987e00c7d4ad1801af52ffae20317dab2
W: D5/S1/Words/Powers/WordPower.wordPower
  sha256:a6e228e7ee6ecdc474ee0b218a6a0c370496359d57e770a78cc40f1991acc416
WL: D5/S1/Words/Powers/WordPower.length_wordPower
  sha256:debf5e4132f97f82101c3032c0cf4922d3f005aae64c4067de34e835705ee5bf
WG: D5/S1/Words/Powers/WordPower.wordPower_getElem?
  sha256:d5429ef122a2fd986008c7f5739d051dd117fca9b6c9d1f25ba2e0df06304a50
-/

import Mathlib.Algebra.ContinuedFractions.Basic
import Mathlib.Data.List.Palindrome
import Mathlib.Data.Nat.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import D5.S1.Words.Complexity.MorseHedlund

import D5.S1.Words.Powers.WordPower

/-! A nested positive word has arbitrarily long clusters of 2-palindromic prefixes. -/

namespace D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation

open D5.S1.Words.Powers

/-- Finite regular continued fractions, using Mathlib's existing evaluator.
The empty-list value is a totalization and is excluded from qualifying prefixes. -/
def finiteCF : List ℕ → ℚ
  | [] => 0
  | a :: tail =>
      (⟨(a : ℚ), Stream'.Seq.ofList (tail.map fun b => ⟨1, (b : ℚ)⟩)⟩ :
        GenContFract ℚ).convs' tail.length

/-- The source's reversal is List.reverse; its word lengths are List.length. -/
def IsFiniteMPalindrome (m : ℕ) (U : List ℕ) : Prop :=
  U ≠ [] ∧ (∀ a ∈ U, 0 < a) ∧ finiteCF U = (m : ℚ) * finiteCF U.reverse

def PrefixLength (m : ℕ) (A : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ IsFiniteMPalindrome m (List.ofFn fun i : Fin n => A i)

def IsMPalindromic (m : ℕ) (A : ℕ → ℕ) : Prop :=
  Set.Infinite {n : ℕ | PrefixLength m A n}

/-- Mathlib's canonical increasing enumeration; no auxiliary sequence is assumed. -/
noncomputable def density (m : ℕ) (A : ℕ → ℕ) : ℝ :=
  Filter.limsup (fun k : ℕ =>
    (Nat.nth (PrefixLength m A) k : ℝ) / (Nat.nth (PrefixLength m A) (k + 1) : ℝ)) Filter.atTop

/-- Conjecture 7.1, first sentence only. The Fibonacci equality is a separate assertion. -/
def claim : Prop :=
  ∀ m : ℕ, 0 < m → ∀ A : ℕ → ℕ, (∀ n : ℕ, 0 < A n) →
    IsMPalindromic m A →
    ¬ D5.S1.Words.Complexity.EventuallyPeriodicWord A →
    density m A ≤ 1 / Real.goldenRatio


private lemma finiteCF_cons_cons (a b : ℕ) (tail : List ℕ) :
    finiteCF (a :: b :: tail) = (a : ℚ) + 1 / finiteCF (b :: tail) := by
  exact Rat.ext rfl rfl

private def smat (t : ℕ) : Matrix (Fin 2) (Fin 2) ℚ := !![(t : ℚ), 1; 1, 0]

private def qmatList (w : List ℕ) : Matrix (Fin 2) (Fin 2) ℚ := (w.map smat).prod

private theorem qmatList_cons (a : ℕ) (w : List ℕ) :
    qmatList (a :: w) = smat a * qmatList w := rfl

private theorem qmatList_append (xs ys : List ℕ) :
    qmatList (xs ++ ys) = qmatList xs * qmatList ys := by
  simp only [qmatList, List.map_append, List.prod_append]

private theorem qmatList_nonneg (w : List ℕ) :
    0 ≤ (qmatList w) 0 0 ∧ 0 ≤ (qmatList w) 0 1 ∧
    0 ≤ (qmatList w) 1 0 ∧ 0 ≤ (qmatList w) 1 1 := by
  induction w with
  | nil => norm_num [(show qmatList [] = 1 from rfl)]
  | cons a tail ih =>
      rcases ih with ⟨hp, hq, hu, hv⟩
      rw [qmatList_cons]
      simpa [smat, Matrix.mul_apply, Fin.sum_univ_two] using
        (show 0 ≤ (a : ℚ) * (qmatList tail) 0 0 + (qmatList tail) 1 0 ∧
          0 ≤ (a : ℚ) * (qmatList tail) 0 1 + (qmatList tail) 1 1 ∧
          0 ≤ (qmatList tail) 0 0 ∧ 0 ≤ (qmatList tail) 0 1 from
          ⟨by positivity, by positivity, hp, hq⟩)

private theorem qmatList_pos (w : List ℕ) (hw : w ≠ []) (hpos : ∀ a ∈ w, 0 < a) :
    0 < (qmatList w) 0 0 ∧ 0 < (qmatList w) 0 1 ∧ 0 < (qmatList w) 1 0 := by
  induction w with
  | nil => contradiction
  | cons a tail ih =>
      have ha : 0 < (a : ℚ) := by exact_mod_cast hpos a (by simp)
      cases tail with
      | nil => simpa [qmatList_cons, (show qmatList [] = 1 from rfl), smat, Matrix.mul_apply, Fin.sum_univ_two] using ha
      | cons b tail =>
          have htail : ∀ c ∈ b :: tail, 0 < c := by
            intro c hc
            exact hpos c (List.mem_cons_of_mem a hc)
          rcases ih (by simp) htail with ⟨hp, hq, hu⟩
          have hv := (qmatList_nonneg (b :: tail)).2.2.2
          rw [qmatList_cons]
          simpa [smat, Matrix.mul_apply, Fin.sum_univ_two] using
            (show 0 < (a : ℚ) * (qmatList (b :: tail)) 0 0 + (qmatList (b :: tail)) 1 0 ∧
              0 < (a : ℚ) * (qmatList (b :: tail)) 0 1 + (qmatList (b :: tail)) 1 1 ∧
              0 < (qmatList (b :: tail)) 0 0 from ⟨by positivity, by positivity, hp⟩)

private theorem finiteCF_eq_p_div_u (w : List ℕ) (hw : w ≠ []) (hpos : ∀ a ∈ w, 0 < a) :
    finiteCF w = (qmatList w) 0 0 / (qmatList w) 1 0 := by
  cases w with
  | nil => contradiction
  | cons a tail =>
      induction tail generalizing a with
      | nil =>
          simp [finiteCF, GenContFract.convs', GenContFract.convs'Aux, qmatList_cons, (show qmatList [] = 1 from rfl),
            smat, Matrix.mul_apply, Fin.sum_univ_two]
      | cons b tail ih =>
          have htail : b :: tail ≠ [] := List.cons_ne_nil b tail
          have htailpos : ∀ c ∈ b :: tail, 0 < c := by
            intro c hc; exact hpos c (List.mem_cons_of_mem a hc)
          have hp := qmatList_pos (b :: tail) htail htailpos
          have ihtail := ih b htail htailpos
          rw [finiteCF_cons_cons]
          rw [qmatList_cons]
          simp [smat, Matrix.mul_apply, Fin.sum_univ_two]
          rw [ihtail]
          field_simp [ne_of_gt hp.1]

private theorem qmatList_reverse (w : List ℕ) :
    qmatList w.reverse = (qmatList w).transpose := by
  have hs : (w.map smat).map Matrix.transpose = w.map smat := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [qmatList, Matrix.transpose_list_prod, hs, List.map_reverse]


private theorem finiteCF_reverse_eq (w : List ℕ) (hw : w ≠ []) (hpos : ∀ a ∈ w, 0 < a) :
    finiteCF w.reverse = (qmatList w) 0 0 / (qmatList w) 0 1 := by
  rw [finiteCF_eq_p_div_u w.reverse (by simpa) (by simpa using hpos), qmatList_reverse]
  rfl

private theorem finiteCF_mul_reverse_iff (m : ℕ) (w : List ℕ) (hw : w ≠ [])
    (hpos : ∀ a ∈ w, 0 < a) :
    finiteCF w = (m : ℚ) * finiteCF w.reverse ↔ (qmatList w) 0 1 = (m : ℚ) * (qmatList w) 1 0 := by
  rcases qmatList_pos w hw hpos with ⟨hp, hq, hu⟩
  rw [finiteCF_eq_p_div_u w hw hpos, finiteCF_reverse_eq w hw hpos]
  constructor <;> intro h
  · field_simp [ne_of_gt hq, ne_of_gt hu] at h
    apply (mul_left_cancel₀ (ne_of_gt hp))
    nlinarith [h]
  · field_simp [ne_of_gt hq, ne_of_gt hu]
    nlinarith


private def theta (m : ℕ) (X : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.diagonal ![1, (m : ℚ)⁻¹] * X.transpose * Matrix.diagonal ![1, (m : ℚ)]

private theorem theta_qmul (hm : 0 < m) (X Y : Matrix (Fin 2) (Fin 2) ℚ) :
    theta m (X * Y) = theta m Y * theta m X := by
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [theta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
    field_simp [hmq]

private theorem theta_block (hm : 0 < m) (t : ℕ) :
    theta m (smat (m * t) * smat t) = smat (m * t) * smat t := by
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [theta, smat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
    field_simp [hmq]

private theorem powWord_prefix {α : Type} (w : List α) (n : Nat) :
    w <+: wordPower (n + 1) w := by
  exact List.prefix_append w (wordPower n w)

private def stage : Nat → List Nat
  | 0 => [4, 2]
  | k + 1 =>
      wordPower (k + 2) (stage k) ++
        wordPower (k + 1) [6, 3] ++
        wordPower (k + 2) (stage k)

private theorem stage_prefix_succ (k : Nat) : stage k <+: stage (k + 1) := by
  simp only [stage]
  exact List.IsPrefix.trans (powWord_prefix (stage k) (k + 1))
    ((List.prefix_append _ _).trans (List.prefix_append _ _))

private theorem stage_prefix {k t : Nat} (h : k ≤ t) : stage k <+: stage t := by
  exact @Nat.rel_of_forall_rel_succ_of_le (List ℕ) List.IsPrefix
    ⟨fun _ => List.prefix_rfl⟩ ⟨fun _ _ _ => List.IsPrefix.trans⟩
    stage stage_prefix_succ k t h

private theorem stage_length_lower (k : Nat) : k + 1 ≤ (stage k).length := by
  induction k with
  | zero => simp [stage]
  | succ k ih =>
      simp [stage, length_wordPower]
      omega

private def limitA (n : Nat) : Nat :=
  (stage (n + 1))[n]'(by have h := stage_length_lower (n + 1); omega)

private theorem limitA_eq_stage (k n : Nat) (hn : n < (stage k).length) :
    limitA n = (stage k)[n]'hn := by
  have h₁ := stage_prefix (Nat.le_max_left k (n + 1))
  have h₂ := stage_prefix (Nat.le_max_right k (n + 1))
  exact (h₂.getElem (by have := stage_length_lower (n + 1); omega)).trans
    (h₁.getElem hn).symm

private theorem prefix_limitA (k : Nat) :
    List.ofFn (fun i : Fin (stage k).length => limitA i) = stage k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simpa using limitA_eq_stage k i hj

private theorem powWord_mono {α : Type} (w : List α) {a b : Nat} (h : a ≤ b) :
    wordPower a w <+: wordPower b w := by
  apply List.IsPrefix.flatten
  apply List.prefix_replicate_iff.mpr
  simp [h]

private theorem powWord_get_zero {α : Type} (w : List α) (hw : 0 < w.length) (n : Nat) :
    (wordPower (n + 1) w)[0]'(by
      rw [length_wordPower]
      exact Nat.mul_pos (by omega) hw) = w[0]'hw := by
  exact ((powWord_prefix w n).getElem hw).symm

private theorem stage_get_zero (k : Nat) :
    (stage k)[0]'(by have := stage_length_lower k; omega) = 4 := by
  have h := (stage_prefix (Nat.zero_le k)).getElem (i := 0) (by simp [stage])
  simpa [stage] using h.symm

private theorem powWord_two_even (n j : Nat) (hj : j < n) :
    (wordPower n [6, 3])[2 * j]'(by simp [length_wordPower]; omega) = 6 := by
  have h := wordPower_getElem? n [6, 3] (2 * j) (by simp; omega)
  have hsome : (wordPower n [6, 3])[2 * j]? = some 6 := by
    simpa using h
  exact (List.getElem?_eq_some_iff.mp hsome).choose_spec


private theorem stage_length_pos (k : Nat) : 0 < (stage k).length := by
  have := stage_length_lower k
  omega

private theorem limitA_block (k : Nat) (xs w ys : List Nat)
    (h : stage k = xs ++ (w ++ ys)) (i : Nat) (hi : i < w.length) :
    limitA (xs.length + i) = w[i] := by
  rw [limitA_eq_stage k (xs.length + i) (by rw [h]; simp only [List.length_append]; omega)]
  simp only [h]
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  exact List.getElem_append_left hi

private theorem limitA_six (k j : Nat) (hj : j < k + 1) :
    limitA ((k + 2) * (stage k).length + 2 * j) = 6 := by
  have h := limitA_block (k + 1) (wordPower (k + 2) (stage k))
    (wordPower (k + 1) [6, 3]) (wordPower (k + 2) (stage k))
    (by simp only [stage, List.append_assoc]) (2 * j) (by simp [length_wordPower]; omega)
  simpa only [length_wordPower] using h.trans (powWord_two_even (k + 1) j hj)

private theorem limitA_four (k : Nat) :
    limitA ((k + 2) * (stage k).length + 2 * (k + 1)) = 4 := by
  have h := limitA_block (k + 1)
    (wordPower (k + 2) (stage k) ++ wordPower (k + 1) [6, 3])
    (wordPower (k + 2) (stage k)) [] (by simp [stage]) 0
    (by rw [length_wordPower]; exact Nat.mul_pos (by omega) (stage_length_pos k))
  have hz := powWord_get_zero (stage k) (stage_length_pos k) (k + 1)
  have hh := h.trans (hz.trans (stage_get_zero k))
  simpa [List.length_append, length_wordPower, Nat.mul_comm] using hh

private theorem powWord_pos (w : List Nat) (n : Nat) (hw : ∀ a ∈ w, 0 < a) :
    ∀ a ∈ wordPower n w, 0 < a := by
  intro a ha
  obtain ⟨v, hv, ha⟩ := List.mem_flatten.mp ha
  have hvw : v = w := (List.mem_replicate.mp hv).2
  subst v
  exact hw a ha


private theorem stage_pos (k : Nat) : ∀ a ∈ stage k, 0 < a := by
  induction k with
  | zero => simp [stage]
  | succ k ih =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact powWord_pos _ _ ih a ha
        · exact powWord_pos _ _ (by simp) a ha
      · exact powWord_pos _ _ ih a ha

private theorem limitA_pos (n : Nat) : 0 < limitA n := by
  exact stage_pos (n + 1) _ (List.getElem_mem _)

private theorem limitA_aperiodic :
    ¬ (∃ s p : Nat, 0 < p ∧ ∀ t, limitA (s + t + p) = limitA (s + t)) := by
  rintro ⟨s, p, hp, hper⟩
  let k := s + p
  let b := (k + 2) * (stage k).length
  let q := b + s + 2
  have h6 := limitA_six k (s + 1) (by dsimp [k]; omega)
  have h4 := limitA_four k
  have hper2 : limitA (s + q + 2 * p) = limitA (s + q) := by
    calc
      limitA (s + q + 2 * p) = limitA (s + (q + p) + p) := by congr 1; omega
      _ = limitA (s + (q + p)) := hper (q + p)
      _ = limitA (s + q + p) := by congr 1; omega
      _ = limitA (s + q) := hper q
  have hi : s + q + 2 * p = (k + 2) * (stage k).length + 2 * (k + 1) := by dsimp [k,q,b]; omega
  have hj : s + q = (k + 2) * (stage k).length + 2 * (s + 1) := by dsimp [q,b]; omega
  rw [hi,hj,h4,h6] at hper2
  norm_num at hper2


/-- A generic limsup envelope: frequent values arbitrarily close to one force limsup one. -/
private theorem limsup_eq_one_of_frequently
    (u : ℕ → ℝ)
    (hlo : ∀ n, 0 ≤ u n)
    (hhi : ∀ n, u n ≤ 1)
    (hfreq : ∀ c : ℝ, c < 1 → ∃ᶠ n in Filter.atTop, c ≤ u n) :
    Filter.limsup u Filter.atTop = 1 := by
  have hco := Filter.isCoboundedUnder_le_of_le Filter.atTop hlo
  have hbound : Filter.IsBoundedUnder (fun x y : ℝ => x ≤ y) Filter.atTop u := by
    change ∃ b : ℝ, ∀ᶠ n in Filter.atTop, u n ≤ b
    exact ⟨1, Filter.Eventually.of_forall hhi⟩
  exact le_antisymm
    (Filter.limsup_le_of_le hco (Filter.Eventually.of_forall hhi))
    ((Filter.le_limsup_iff' hco hbound).mpr hfreq)


private lemma nth_successor_bound (P : ℕ → Prop) [DecidablePred P] (hP : Set.Infinite {n | P n})
    (t t' : ℕ) (ht : P t) (ht' : P t') (hlt : t < t') :
    Nat.nth P (Nat.count P t + 1) ≤ t' := by
  classical
  apply (Nat.nth_add_one_le_iff hP ht').mpr
  simpa only [Nat.nth_count ht] using hlt

private lemma nth_ratio_bounds (P : ℕ → Prop) (hP : Set.Infinite {n | P n})
    (hpos : ∀ n, P n → 0 < n) (i : ℕ) :
    0 ≤ (Nat.nth P i : ℝ) / Nat.nth P (i + 1) ∧
    (Nat.nth P i : ℝ) / Nat.nth P (i + 1) ≤ 1 := by
  have hden : 0 < (Nat.nth P (i + 1) : ℝ) := by
    exact_mod_cast hpos _ (Nat.nth_mem_of_infinite hP (i + 1))
  constructor
  · positivity
  · apply (div_le_one hden).mpr
    exact_mod_cast (Nat.nth_strictMono hP).monotone (Nat.le_succ i)

private lemma infinite_of_large_pairs (P : ℕ → Prop) (T : ℕ → ℕ)
    (hmem : ∀ k, P (T k)) (hlarge : ∀ k, k + 1 ≤ T k) :
    Set.Infinite {n | P n} := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  exact ⟨T n, hmem n, hlarge n⟩

private lemma limsup_nth_ratio_one (P : ℕ → Prop) (T T' : ℕ → ℕ)
    (hmem : ∀ k, P (T k)) (hmem' : ∀ k, P (T' k))
    (hlarge : ∀ k, k + 1 ≤ T k) (hlt : ∀ k, T k < T' k)
    (hpos : ∀ n, P n → 0 < n)
    (hratio : ∀ c : ℝ, c < 1 → ∃ K : ℕ, ∀ k, K ≤ k → c ≤ (T k : ℝ) / T' k) :
    Filter.limsup (fun i : ℕ => (Nat.nth P i : ℝ) / Nat.nth P (i + 1)) Filter.atTop = 1 := by
  classical
  have hP := infinite_of_large_pairs P T hmem hlarge
  apply limsup_eq_one_of_frequently
  · intro i; exact (nth_ratio_bounds P hP hpos i).1
  · intro i; exact (nth_ratio_bounds P hP hpos i).2
  · intro c hc
    obtain ⟨K, hK⟩ := hratio c hc
    rw [Filter.frequently_atTop]
    intro N
    let k := max K (Nat.nth P N + 1)
    let i := Nat.count P (T k)
    have hindex : N ≤ i := by
      apply (Nat.nth_le_nth hP).mp
      rw [Nat.nth_count (hmem k)]
      change Nat.nth P N ≤ T k
      have hk0 : Nat.nth P N < k := by
        have := Nat.le_max_right K (Nat.nth P N + 1)
        dsimp [k]
        omega
      exact hk0.le.trans (Nat.le_of_lt (hlarge k))
    refine ⟨i, hindex, ?_⟩
    have hnext := nth_successor_bound P hP (T k) (T' k) (hmem k) (hmem' k) (hlt k)
    have hd : 0 < (Nat.nth P (i + 1) : ℝ) := by
      exact_mod_cast hpos _ (Nat.nth_mem_of_infinite hP (i + 1))
    have hnextR : (Nat.nth P (i + 1) : ℝ) ≤ T' k := Nat.cast_le.mpr hnext
    have hlo := hK k (Nat.le_max_left _ _)
    have hquot : (T k : ℝ) / T' k ≤ (T k : ℝ) / Nat.nth P (i + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd hnextR
    exact hlo.trans (by simpa only [i, Nat.nth_count (hmem k)] using hquot)


private lemma qmat_pow_fixed (m : ℕ) (hm : 0 < m) (w : List ℕ)
    (hw : theta m (qmatList w) = qmatList w) (n : ℕ) :
    theta m (qmatList (wordPower n w)) = qmatList (wordPower n w) := by
  have hprod : qmatList (wordPower n w) = qmatList w ^ n := by
    simp [qmatList, wordPower, List.map_flatten, List.prod_flatten, List.map_replicate]
  rw [hprod]
  clear hprod
  induction n with
  | zero =>
      have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [theta, hmq]
  | succ n ih =>
      rw [pow_succ, theta_qmul hm, ih, hw]
      exact (pow_succ' (qmatList w) n).symm.trans (pow_succ (qmatList w) n)

private lemma qmatList_pair (a b : ℕ) : qmatList [a,b] = (· * ·) (smat a) (smat b) := by
  simp only [qmatList_cons, (show qmatList [] = 1 from rfl), mul_one]

private lemma stage_matrix_fixed (k : ℕ) : theta 2 (qmatList (stage k)) = qmatList (stage k) := by
  induction k with
  | zero => simpa only [stage, qmatList_pair] using theta_block (by decide) 2
  | succ k ih =>
      have hR := qmat_pow_fixed 2 (by decide) (stage k) ih (k + 2)
      have hB := qmat_pow_fixed 2 (by decide) [6, 3]
        (by simpa only [qmatList_pair] using theta_block (by decide) 3) (k + 1)
      simp only [stage, qmatList_append, theta_qmul (by decide : 0 < 2), hR, hB]
      exact (mul_assoc _ _ _).symm

private lemma qualifying_pow (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k + 2) :
    PrefixLength 2 limitA (j * (stage k).length) := by
  let w := wordPower j (stage k)
  have hpre : w <+: stage (k + 1) := by
    change w <+: ((wordPower (k + 2) (stage k) ++ wordPower (k + 1) [6, 3]) ++
      wordPower (k + 2) (stage k))
    exact (powWord_mono (stage k) hjk).trans
      ((List.prefix_append _ _).trans (List.prefix_append _ _))
  have hlen : w.length = j * (stage k).length := length_wordPower _ _
  have hlenpos : 0 < w.length := by rw [hlen]; exact Nat.mul_pos hj (stage_length_pos k)
  have hprefix : List.ofFn (fun i : Fin w.length => limitA i) = w := by
    apply List.ext_getElem
    · simp [List.length_ofFn]
    · intro i hi hj'
      have ht := List.getElem_of_eq (prefix_limitA (k + 1)) (i := i)
        (by simpa using (Nat.lt_of_lt_of_le hj' hpre.length_le))
      have hw := hpre.getElem hj'
      simpa [List.length_ofFn] using ht.trans hw.symm
  rw [← hlen]
  refine ⟨hlenpos, ?_⟩
  rw [hprefix]
  have hne : w ≠ [] := List.ne_nil_of_length_pos hlenpos
  have hpos := powWord_pos (stage k) j (stage_pos k)
  refine ⟨hne, hpos, ?_⟩
  apply (finiteCF_mul_reverse_iff 2 w hne hpos).mpr
  have hfix := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ => X 0 1)
    (qmat_pow_fixed 2 (by decide) (stage k) (stage_matrix_fixed k) j)
  simpa [theta, w, mul_comm] using hfix.symm

private lemma qualifying_infinite : IsMPalindromic 2 limitA := by
  apply infinite_of_large_pairs (PrefixLength 2 limitA) (fun k => (k + 1) * (stage k).length)
  · intro k
    exact qualifying_pow k (k + 1) (by omega) (by omega)
  · intro k
    exact Nat.le_mul_of_pos_right _ (stage_length_pos k)

private lemma witness_density_one : density 2 limitA = 1 := by
  apply limsup_nth_ratio_one (PrefixLength 2 limitA)
    (fun k => (k + 1) * (stage k).length) (fun k => (k + 2) * (stage k).length)
  · intro k; exact qualifying_pow k (k + 1) (by omega) (by omega)
  · intro k; exact qualifying_pow k (k + 2) (by omega) (by omega)
  · intro k; exact Nat.le_mul_of_pos_right _ (stage_length_pos k)
  · intro k
    exact Nat.mul_lt_mul_of_pos_right (by omega) (stage_length_pos k)
  · intro n hn; exact hn.1
  · intro c hc
    obtain ⟨K, hK⟩ := exists_nat_gt (1/(1-c))
    refine ⟨K, ?_⟩
    intro k hk
    have hK' : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
    have hbase : (1:ℝ) < K * (1-c) := (div_lt_iff₀ (by linarith : 0 < 1-c)).mp hK
    have hlinear : c * ((k:ℝ) + 2) ≤ (k:ℝ) + 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hK') (by linarith : 0 ≤ 1-c)]
    have hL : 0 < ((stage k).length : ℝ) := by exact_mod_cast stage_length_pos k
    have hd : 0 < (((k + 2) * (stage k).length : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega : 0 < k + 2) (stage_length_pos k))
    apply (le_div_iff₀ hd).mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hlinear hL.le]


theorem result : ¬ claim := by
  intro hclaim
  have haper : ¬ D5.S1.Words.Complexity.EventuallyPeriodicWord limitA := limitA_aperiodic
  have hu := hclaim 2 (by decide) limitA limitA_pos qualifying_infinite haper
  rw [witness_density_one] at hu
  have hphi : 1 / Real.goldenRatio < 1 := by
    simpa only [one_div] using inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  linarith


private abbrev RatMatrix := Matrix (Fin 2) (Fin 2) ℚ

private def blockMatrix (m t : ℕ) : RatMatrix := smat (m * t) * smat t

private def blockProduct (m : ℕ) (w : List ℕ) : RatMatrix := (w.map (blockMatrix m)).prod

private theorem blockProduct_cons (m t : ℕ) (w : List ℕ) :
    blockProduct m (t :: w) = blockMatrix m t * blockProduct m w := rfl

private theorem blockProduct_append (m : ℕ) (u v : List ℕ) :
    blockProduct m (u ++ v) = blockProduct m u * blockProduct m v := by
  simp only [blockProduct, List.map_append, List.prod_append]

private theorem theta_blockProduct {m : ℕ} (hm : 0 < m) (w : List ℕ) :
    theta m (blockProduct m w) = blockProduct m w.reverse := by
  induction w with
  | nil =>
      have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [blockProduct, theta, hmQ]
  | cons t w ih =>
      rw [blockProduct_cons, theta_qmul hm, ih, List.reverse_cons, blockProduct_append]
      have hsingle : blockProduct m [t] = blockMatrix m t := by simp [blockProduct]
      rw [hsingle]
      exact congrArg (blockProduct m w.reverse * ·) (theta_block hm t)

private theorem theta_fixed_iff {m : ℕ} (hm : 0 < m) (X : RatMatrix) :
    theta m X = X ↔ X 0 1 = (m : ℚ) * X 1 0 := by
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  constructor
  · intro h
    have h01 := congrArg (fun M : RatMatrix => M 0 1) h
    simpa [theta, mul_comm] using h01.symm
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [theta, h, mul_comm, hmQ]

private theorem blockMatrix_eq (m t : ℕ) :
    blockMatrix m t = !![(m : ℚ) * t * t + 1, (m : ℚ) * t; (t : ℚ), 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockMatrix, smat, Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_mul]

private def rowSumZero (X : RatMatrix) : ℚ := X 0 0 + X 0 1
private def rowSumOne (X : RatMatrix) : ℚ := X 1 0 + X 1 1

/-- The projective action of a two-by-two matrix at `1`. -/
private def projectiveAtOne (X : RatMatrix) : ℚ := rowSumZero X / rowSumOne X

private theorem rowSums_blockMatrix_mul (m t : ℕ) (X : RatMatrix) :
    rowSumZero (blockMatrix m t * X) =
      ((m : ℚ) * t * t + 1) * rowSumZero X + (m : ℚ) * t * rowSumOne X ∧
    rowSumOne (blockMatrix m t * X) = (t : ℚ) * rowSumZero X + rowSumOne X := by
  constructor <;>
    simp [rowSumZero, rowSumOne, blockMatrix_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem rowSums_blockProduct_pos (m : ℕ) (w : List ℕ) :
    0 < rowSumZero (blockProduct m w) ∧ 0 < rowSumOne (blockProduct m w) := by
  induction w with
  | nil => norm_num [blockProduct, rowSumZero, rowSumOne, Matrix.one_apply]
  | cons t w ih =>
      obtain ⟨hZero, hOne⟩ := rowSums_blockMatrix_mul m t (blockProduct m w)
      obtain ⟨hTop, hBottom⟩ := ih
      rw [blockProduct_cons, hZero, hOne]
      constructor <;> positivity

set_option maxHeartbeats 800000 in
private theorem projectiveAtOne_blockProduct_range (m : ℕ) {t : ℕ} (ht : 0 < t) (w : List ℕ) :
    (m : ℚ) * t < projectiveAtOne (blockProduct m (t :: w)) ∧
    projectiveAtOne (blockProduct m (t :: w)) < (m : ℚ) * t + 1 / (t : ℚ) := by
  let X := blockProduct m w
  obtain ⟨hTop, hBottom⟩ := rowSums_blockProduct_pos m w
  change 0 < rowSumZero X at hTop
  change 0 < rowSumOne X at hBottom
  have htQ : (0 : ℚ) < t := by exact_mod_cast ht
  have hDen : 0 < (t : ℚ) * rowSumZero X + rowSumOne X := by positivity
  obtain ⟨hZero, hOne⟩ := rowSums_blockMatrix_mul m t X
  have hValue : projectiveAtOne (blockProduct m (t :: w)) =
      (m : ℚ) * t + rowSumZero X / ((t : ℚ) * rowSumZero X + rowSumOne X) := by
    rw [blockProduct_cons]
    change projectiveAtOne (blockMatrix m t * X) = _
    rw [projectiveAtOne, hZero, hOne]
    simp only [add_mul]
    field_simp [ne_of_gt hDen]
    ring
  have hLo := div_pos hTop hDen
  have hHi : rowSumZero X / ((t : ℚ) * rowSumZero X + rowSumOne X) < 1 / (t : ℚ) := by
    apply (div_lt_div_iff₀ hDen htQ).2
    rw [one_mul, mul_comm (rowSumZero X) (t : ℚ)]
    exact lt_add_of_pos_right _ hBottom
  rw [hValue]
  exact ⟨lt_add_of_pos_right _ hLo, add_lt_add_right hHi _⟩

private theorem block_ranges_ordered {m a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hab : a < b) :
    (m : ℚ) * a + 1 / (a : ℚ) ≤ (m : ℚ) * b := by
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have haOne : (1 : ℚ) ≤ a := by exact_mod_cast (show 1 ≤ a from ha)
  have hFrac : (1 : ℚ) / (a : ℚ) ≤ 1 := by
    apply (div_le_iff₀ haQ).2
    simpa only [one_mul] using haOne
  have hStep : m * a + 1 ≤ m * b := Nat.succ_le_of_lt (mul_lt_mul_of_pos_left hab hm)
  have hStepQ : (m : ℚ) * a + 1 ≤ (m : ℚ) * b := by exact_mod_cast hStep
  exact (add_le_add_right hFrac _).trans hStepQ

private theorem projectiveAtOne_nil (m : ℕ) : projectiveAtOne (blockProduct m []) = 1 := by
  norm_num [projectiveAtOne, blockProduct, rowSumZero, rowSumOne, Matrix.one_apply]

private theorem one_lt_projectiveAtOne_cons {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (w : List ℕ) : 1 < projectiveAtOne (blockProduct m (t :: w)) := by
  have hmt : (1 : ℚ) ≤ (m : ℚ) * t := by
    exact_mod_cast (show 1 ≤ m * t from Nat.mul_pos hm ht)
  exact hmt.trans_lt (projectiveAtOne_blockProduct_range m ht w).1

private theorem blockMatrix_left_cancel (m t : ℕ) {X Y : RatMatrix}
    (h : blockMatrix m t * X = blockMatrix m t * Y) : X = Y := by
  let inv : RatMatrix := !![1, -((m : ℚ) * t); -(t : ℚ), (m : ℚ) * t * t + 1]
  have hInv : inv * blockMatrix m t = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [inv, blockMatrix_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h' := congrArg (fun M => inv * M) h
  simpa only [← mul_assoc, hInv, one_mul] using h'

/-- For a positive weight, the block product determines its entire word of positive digits. -/
private theorem blockProduct_injective {m : ℕ} (hm : 0 < m) {u v : List ℕ}
    (hu : ∀ t ∈ u, 0 < t) (hv : ∀ t ∈ v, 0 < t)
    (h : blockProduct m u = blockProduct m v) : u = v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons b v =>
          have hOne := one_lt_projectiveAtOne_cons hm (hv b (by simp)) v
          rw [← h, projectiveAtOne_nil] at hOne
          exact (lt_irrefl _ hOne).elim
  | cons a u ih =>
      have ha := hu a (by simp)
      cases v with
      | nil =>
          have hOne := one_lt_projectiveAtOne_cons hm ha u
          rw [h, projectiveAtOne_nil] at hOne
          exact (lt_irrefl _ hOne).elim
      | cons b v =>
          have hb := hv b (by simp)
          have hA := projectiveAtOne_blockProduct_range m ha u
          have hB := projectiveAtOne_blockProduct_range m hb v
          have hValue := congrArg projectiveAtOne h
          have hHead : a = b := by
            rcases lt_trichotomy a b with hab | hab | hba
            · have hLt := hA.2.trans_le (block_ranges_ordered hm ha hab)
              rw [hValue] at hLt
              exact (not_lt_of_ge hB.1.le hLt).elim
            · exact hab
            · have hLt := hB.2.trans_le (block_ranges_ordered hm hb hba)
              rw [← hValue] at hLt
              exact (not_lt_of_ge hA.1.le hLt).elim
          subst b
          have hTail : blockProduct m u = blockProduct m v :=
            blockMatrix_left_cancel m a (by simpa only [blockProduct_cons] using h)
          exact congrArg (List.cons a) (ih
            (fun t ht => hu t (List.mem_cons_of_mem a ht))
            (fun t ht => hv t (List.mem_cons_of_mem a ht)) hTail)

/-- Encode each block digit `t` as the pair `[m * t, t]`. -/
def encodeBlocks (m : ℕ) (w : List ℕ) : List ℕ := w.flatMap fun t => [m * t, t]

private theorem qmatList_encodeBlocks (m : ℕ) (w : List ℕ) :
    qmatList (encodeBlocks m w) = blockProduct m w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
      change qmatList ([m * t, t] ++ encodeBlocks m w) = blockMatrix m t * blockProduct m w
      simp only [qmatList_append, qmatList_pair, ih, blockMatrix]

/-- A nonempty word of positive block digits encodes a finite `m`-palindrome exactly when
the block word is a palindrome. -/
theorem isFiniteMPalindrome_encodeBlocks_iff {m : ℕ} (hm : 0 < m) {w : List ℕ}
    (hw : w ≠ []) (hpos : ∀ t ∈ w, 0 < t) :
    IsFiniteMPalindrome m (encodeBlocks m w) ↔ List.Palindrome w := by
  have hne : encodeBlocks m w ≠ [] := by
    cases w with
    | nil => contradiction
    | cons t w => simp [encodeBlocks]
  have hEncoded : ∀ a ∈ encodeBlocks m w, 0 < a := by
    intro a ha
    change a ∈ w.flatMap (fun t => [m * t, t]) at ha
    obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp ha
    have ha' : a = m * t ∨ a = t := by simpa using hat
    rcases ha' with h | h
    · exact h.symm ▸ Nat.mul_pos hm (hpos t ht)
    · exact h.symm ▸ hpos t ht
  rw [IsFiniteMPalindrome, finiteCF_mul_reverse_iff m _ hne hEncoded,
    qmatList_encodeBlocks, ← theta_fixed_iff hm, theta_blockProduct hm]
  constructor
  · rintro ⟨_, _, h⟩
    exact List.Palindrome.of_reverse_eq (blockProduct_injective hm (by simpa using hpos) hpos h)
  · intro h
    exact ⟨hne, hEncoded, congrArg (blockProduct m) h.reverse_eq⟩


private def digitCompanion (R : Type*) [Semiring R] (t : ℕ) :
    Matrix (Fin 2) (Fin 2) R := !![(t : R), 1; 1, 0]

private def companionProduct (R : Type*) [Semiring R] (w : List ℕ) :
    Matrix (Fin 2) (Fin 2) R := (w.map (digitCompanion R)).prod

private theorem companionProduct_append (R : Type*) [Semiring R] (w v : List ℕ) :
    companionProduct R (w ++ v) = companionProduct R w * companionProduct R v := by
  simp only [companionProduct, List.map_append, List.prod_append]

private theorem companionProduct_cast (R : Type*) [Semiring R] (w : List ℕ) :
    (companionProduct ℕ w).map (Nat.castRingHom R) = companionProduct R w := by
  have hDigit (a : ℕ) :
      (digitCompanion ℕ a).map (Nat.castRingHom R) = digitCompanion R a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [digitCompanion, Matrix.map_apply]
  induction w with
  | nil =>
      change (1 : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.castRingHom R) = 1
      exact Matrix.map_one _ (map_zero (Nat.castRingHom R)) (map_one (Nat.castRingHom R))
  | cons a tail ih =>
      change (digitCompanion ℕ a * companionProduct ℕ tail).map (Nat.castRingHom R) =
        digitCompanion R a * companionProduct R tail
      rw [Matrix.map_mul (f := Nat.castRingHom R), hDigit, ih]

private theorem blockCompanion_topRow (m t : ℕ) :
    let block := digitCompanion (ZMod m) (m * t) * digitCompanion (ZMod m) t
    block 0 0 = 1 ∧ block 0 1 = 0 := by
  simp [digitCompanion, Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_mul]

private theorem encodedCompanion_topRow (m : ℕ) (w : List ℕ) :
    let product := companionProduct (ZMod m) (encodeBlocks m w)
    product 0 0 = 1 ∧ product 0 1 = 0 := by
  induction w with
  | nil => simp [encodeBlocks, companionProduct]
  | cons t w ih =>
      change (companionProduct (ZMod m) ([m * t, t] ++ encodeBlocks m w)) 0 0 = 1 ∧
        (companionProduct (ZMod m) ([m * t, t] ++ encodeBlocks m w)) 0 1 = 0
      rw [companionProduct_append]
      have hPair : companionProduct (ZMod m) [m * t, t] =
          digitCompanion (ZMod m) (m * t) * digitCompanion (ZMod m) t := by
        simp [companionProduct]
      rw [hPair]
      let block := digitCompanion (ZMod m) (m * t) * digitCompanion (ZMod m) t
      let tail := companionProduct (ZMod m) (encodeBlocks m w)
      have hRow : block 0 0 = 1 ∧ block 0 1 = 0 := blockCompanion_topRow m t
      have hEntry (j : Fin 2) : (block * tail) 0 j = tail 0 j := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, hRow.1, hRow.2, one_mul, zero_mul, add_zero]
      change (block * tail) 0 0 = 1 ∧ (block * tail) 0 1 = 0
      exact ⟨(hEntry 0).trans ih.1, (hEntry 1).trans ih.2⟩

private theorem oddCompanion_topRight (m t : ℕ) (w : List ℕ) :
    companionProduct (ZMod m) (encodeBlocks m w ++ [m * t]) 0 1 = 1 := by
  rw [companionProduct_append]
  have hSingle : companionProduct (ZMod m) [m * t] = digitCompanion (ZMod m) (m * t) := by
    simp [companionProduct]
  rw [hSingle]
  simp [Matrix.mul_apply, Fin.sum_univ_two, digitCompanion, (encodedCompanion_topRow m w).1]

/-- For `m > 1`, appending the first digit of another block prevents qualification. -/
theorem not_isFiniteMPalindrome_encodeBlocks_append {m : ℕ} (hm : 1 < m)
    (blocks : List ℕ) (t : ℕ) :
    ¬ IsFiniteMPalindrome m (encodeBlocks m blocks ++ [m * t]) := by
  rintro ⟨hne, hpos, hcf⟩
  let w := encodeBlocks m blocks ++ [m * t]
  have hq := (finiteCF_mul_reverse_iff m w hne hpos).mp hcf
  have hRat (i j : Fin 2) :
      ((companionProduct ℕ w i j : ℕ) : ℚ) = qmatList w i j :=
    congrArg (fun M : RatMatrix => M i j) (companionProduct_cast ℚ w)
  rw [← hRat 0 1, ← hRat 1 0] at hq
  have hNat : companionProduct ℕ w 0 1 = m * companionProduct ℕ w 1 0 := by
    exact_mod_cast hq
  have hMod (i j : Fin 2) :
      ((companionProduct ℕ w i j : ℕ) : ZMod m) = companionProduct (ZMod m) w i j :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M i j)
      (companionProduct_cast (ZMod m) w)
  have hz : companionProduct (ZMod m) w 0 1 = 0 := by
    rw [← hMod 0 1, hNat, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  let : Fact (1 < m) := ⟨hm⟩
  exact one_ne_zero ((oddCompanion_topRight m t blocks).symm.trans hz)

private theorem projectiveAtOne_qmatList_nil : projectiveAtOne (qmatList []) = 1 := by
  norm_num [projectiveAtOne, qmatList, rowSumZero, rowSumOne, Matrix.one_apply]

private theorem rowSums_qmatList_pos (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a) :
    0 < rowSumZero (qmatList w) ∧ 0 < rowSumOne (qmatList w) := by
  by_cases hw : w = []
  · subst w
    norm_num [qmatList, rowSumZero, rowSumOne, Matrix.one_apply]
  · obtain ⟨hp, hq, hu⟩ := qmatList_pos w hw hpos
    have hv := (qmatList_nonneg w).2.2.2
    exact ⟨add_pos hp hq, add_pos_of_pos_of_nonneg hu hv⟩

private theorem projectiveAtOne_qmatList_cons (a : ℕ) (w : List ℕ)
    (hpos : ∀ b ∈ w, 0 < b) :
    projectiveAtOne (qmatList (a :: w)) = (a : ℚ) + 1 / projectiveAtOne (qmatList w) := by
  have hTop : rowSumZero (smat a * qmatList w) =
      (a : ℚ) * rowSumZero (qmatList w) + rowSumOne (qmatList w) := by
    simp [rowSumZero, rowSumOne, smat, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hBottom : rowSumOne (smat a * qmatList w) = rowSumZero (qmatList w) := by
    simp [rowSumZero, rowSumOne, smat, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hp, hq⟩ := rowSums_qmatList_pos w hpos
  rw [qmatList_cons, projectiveAtOne, hTop, hBottom, projectiveAtOne]
  field_simp [ne_of_gt hp, ne_of_gt hq]

private theorem one_le_projectiveAtOne_qmatList (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a) :
    1 ≤ projectiveAtOne (qmatList w) := by
  cases w with
  | nil => rw [projectiveAtOne_qmatList_nil]
  | cons a w =>
      have hw : ∀ b ∈ w, 0 < b := fun b hb => hpos b (List.mem_cons_of_mem a hb)
      have ha : (1 : ℚ) ≤ a := by exact_mod_cast (show 1 ≤ a from hpos a (by simp))
      obtain ⟨hp, hq⟩ := rowSums_qmatList_pos w hw
      rw [projectiveAtOne_qmatList_cons a w hw]
      exact ha.trans (le_add_of_nonneg_right (by
        unfold projectiveAtOne
        positivity))

private theorem projectiveAtOne_qmatList_range (a : ℕ) (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) :
    (a : ℚ) < projectiveAtOne (qmatList (a :: w)) ∧
      projectiveAtOne (qmatList (a :: w)) ≤ (a : ℚ) + 1 := by
  have hOne := one_le_projectiveAtOne_qmatList w hw
  have hPos := (show (0 : ℚ) < 1 by norm_num).trans_le hOne
  have hUpper : (1 : ℚ) / projectiveAtOne (qmatList w) ≤ 1 := by
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1) hOne
  rw [projectiveAtOne_qmatList_cons a w hw]
  exact ⟨lt_add_of_pos_right _ (one_div_pos.mpr hPos), add_le_add_right hUpper _⟩

/-- Evaluation at one determines a list of positive digits, including a final one. -/
private theorem projectiveAtOne_qmatList_injective {u v : List ℕ}
    (hu : ∀ a ∈ u, 0 < a) (hv : ∀ a ∈ v, 0 < a)
    (h : projectiveAtOne (qmatList u) = projectiveAtOne (qmatList v)) : u = v := by
  have tail_pos {a : ℕ} {w : List ℕ} (hw : ∀ b ∈ a :: w, 0 < b) :
      ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons_of_mem a hb)
  have one_lt_cons {a : ℕ} {w : List ℕ} (hw : ∀ b ∈ a :: w, 0 < b) :
      1 < projectiveAtOne (qmatList (a :: w)) := by
    have ha : (1 : ℚ) ≤ a := by exact_mod_cast (show 1 ≤ a from hw a (by simp))
    exact ha.trans_lt (projectiveAtOne_qmatList_range a w (tail_pos hw)).1
  have heads_le {a b : ℕ} {p : ℚ} (ha : (a : ℚ) < p) (hb : p ≤ (b : ℚ) + 1) : a ≤ b := by
    by_contra! hab
    have hstep : (b : ℚ) + 1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt hab)
    exact (not_lt_of_ge (hb.trans hstep)) ha
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons b v =>
          have hlt := one_lt_cons hv
          rw [← h, projectiveAtOne_qmatList_nil] at hlt
          exact (lt_irrefl _ hlt).elim
  | cons a u ih =>
      cases v with
      | nil =>
          have hlt := one_lt_cons hu
          rw [h, projectiveAtOne_qmatList_nil] at hlt
          exact (lt_irrefl _ hlt).elim
      | cons b v =>
          have hU := tail_pos hu
          have hV := tail_pos hv
          have ha := projectiveAtOne_qmatList_range a u hU
          have hb := projectiveAtOne_qmatList_range b v hV
          have hab : a = b := le_antisymm (heads_le ha.1 (h.trans_le hb.2))
            (heads_le hb.1 (h.symm.trans_le ha.2))
          subst b
          rw [projectiveAtOne_qmatList_cons a u hU, projectiveAtOne_qmatList_cons a v hV] at h
          have hTail := add_left_cancel h
          simp only [one_div, inv_inj] at hTail
          exact congrArg (List.cons a) (ih hU hV hTail)

private theorem qmatList_injective {u v : List ℕ}
    (hu : ∀ a ∈ u, 0 < a) (hv : ∀ a ∈ v, 0 < a)
    (h : qmatList u = qmatList v) : u = v :=
  projectiveAtOne_qmatList_injective hu hv (congrArg projectiveAtOne h)

theorem isFiniteOnePalindrome_iff {w : List ℕ} (hw : w ≠ []) (hpos : ∀ a ∈ w, 0 < a) :
    IsFiniteMPalindrome 1 w ↔ List.Palindrome w := by
  constructor
  · rintro ⟨_, _, h⟩
    have hEntry := (finiteCF_mul_reverse_iff 1 w hw hpos).mp h
    have hOff : (qmatList w) 0 1 = (qmatList w) 1 0 := by simpa using hEntry
    have hSym : qmatList w.reverse = qmatList w := by
      rw [qmatList_reverse]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, hOff]
    exact List.Palindrome.of_reverse_eq (qmatList_injective (by simpa using hpos) hpos hSym)
  · intro h
    exact ⟨hw, hpos, by simp [h.reverse_eq]⟩

end D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation
