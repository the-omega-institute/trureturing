/- GID: D5/S3/Geometry/FrankTiles/DigitWords
   generality: I
   mirror-B: D5/B/S3/Geometry/FrankTiles/DigitWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite digit words, their residues, and the reverse carry absorption estimate. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Finite digit words, their residues, and the reverse carry absorption estimate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace FrankAbsorption

/-- The value of a least-significant-first signed ternary vector. -/
def ternaryValue {T : ℕ} (a : Fin T → ℤ) : ℤ :=
  ∑ i, (3 : ℤ) ^ i.val * a i

/-- Every coordinate is one of `-1`, `0`, and `1`. -/
private def IsBalanced {T : ℕ} (a : Fin T → ℤ) : Prop :=
  ∀ i, -1 ≤ a i ∧ a i ≤ 1

private theorem ternaryValue_succ {T : ℕ} (a : Fin (T + 1) → ℤ) :
    ternaryValue a = a 0 + 3 * ternaryValue (Fin.tail a) := by
  rw [ternaryValue, Fin.sum_univ_succ, ternaryValue, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', Fin.tail,
    mul_assoc]

/-- At a fixed length, balanced ternary evaluation is injective. -/
theorem balanced_ternary_unique {T : ℕ} {a b : Fin T → ℤ}
    (ha : IsBalanced a) (hb : IsBalanced b)
    (h : ternaryValue a = ternaryValue b) : a = b := by
  induction T with
  | zero =>
      ext i
      exact Fin.elim0 i
  | succ T ih =>
      rw [ternaryValue_succ, ternaryValue_succ] at h
      have hhead : a 0 = b 0 := by
        have := ha 0
        have := hb 0
        omega
      have htail : Fin.tail a = Fin.tail b :=
        ih (fun i => ha i.succ) (fun i => hb i.succ) (by omega)
      funext i
      exact Fin.cases hhead (fun j => congrFun htail j) i

/-- Twice a balanced ternary value lies between `1 - 3^T` and `3^T - 1`. -/
private theorem balanced_ternary_range {T : ℕ} {a : Fin T → ℤ} (ha : IsBalanced a) :
    1 - (3 : ℤ) ^ T ≤ 2 * ternaryValue a ∧
      2 * ternaryValue a ≤ (3 : ℤ) ^ T - 1 := by
  induction T with
  | zero => simp [ternaryValue]
  | succ T ih =>
      have htail : 1 - (3 : ℤ) ^ T ≤ 2 * ternaryValue (Fin.tail a) ∧
          2 * ternaryValue (Fin.tail a) ≤ (3 : ℤ) ^ T - 1 :=
        ih (fun i => ha i.succ)
      have hhead := ha 0
      rw [ternaryValue_succ, pow_succ]
      omega

/-- Separation by `M` makes the two balanced ternary vectors jointly unique. -/
private theorem balanced_pair_unique {T : ℕ} {M : ℤ} (hM : (3 : ℤ) ^ T ≤ M)
    {a b a' b' : Fin T → ℤ} (ha : IsBalanced a) (hb : IsBalanced b)
    (ha' : IsBalanced a') (hb' : IsBalanced b')
    (h : M * ternaryValue a + ternaryValue b =
      M * ternaryValue a' + ternaryValue b') : a = a' ∧ b = b' := by
  have hpos : 0 < (3 : ℤ) ^ T := pow_pos (by decide) _
  have hnonneg : 0 ≤ M := by omega
  have hrange := balanced_ternary_range hb
  have hrange' := balanced_ternary_range hb'
  have hlarge : ternaryValue a = ternaryValue a' := by
    rcases lt_trichotomy (ternaryValue a) (ternaryValue a') with hlt | heq | hlt
    · have hgap : ternaryValue a + 1 ≤ ternaryValue a' := by omega
      have hscaled := mul_le_mul_of_nonneg_left hgap hnonneg
      rw [mul_add, mul_one] at hscaled
      omega
    · exact heq
    · have hgap : ternaryValue a' + 1 ≤ ternaryValue a := by omega
      have hscaled := mul_le_mul_of_nonneg_left hgap hnonneg
      rw [mul_add, mul_one] at hscaled
      omega
  refine ⟨balanced_ternary_unique ha ha' hlarge, balanced_ternary_unique hb hb' ?_⟩
  rw [hlarge] at h
  omega

/-- Digits are indexed by their residues modulo three. -/
abbrev Digit := Fin 3

abbrev Word (T : ℕ) := Fin T → Digit

def modulus (k : ℕ) : ℤ := 3 * (k : ℤ) + 1

def largeDigit (d : Digit) : ℤ := if d = 1 then 1 else 0

def smallDigit (d : Digit) : ℤ := if d = 2 then -1 else 0

/-- The residues `0,1,2` encode the digits `0,M,-1`, respectively. -/
def digitValue (k : ℕ) (d : Digit) : ℤ :=
  modulus k * largeDigit d + smallDigit d

theorem digitValue_alphabet (k : ℕ) :
    digitValue k 0 = 0 ∧ digitValue k 1 = modulus k ∧ digitValue k 2 = -1 := by
  simp [digitValue, largeDigit, smallDigit]

private theorem digitValue_mod (k : ℕ) (d : Digit) :
    digitValue k d % 3 = (d.val : ℤ) := by
  fin_cases d <;> simp [digitValue, largeDigit, smallDigit, modulus]

/-- The integral prefix value, with the first transition at the least significant digit. -/
def wordValue (k : ℕ) {T : ℕ} (w : Word T) : ℤ :=
  ternaryValue (fun i => digitValue k (w i))

private theorem wordValue_succ (k : ℕ) {T : ℕ} (w : Word (T + 1)) :
    wordValue k w = digitValue k (w 0) + 3 * wordValue k (Fin.tail w) :=
  ternaryValue_succ (fun i => digitValue k (w i))

/-- Integral prefix values have distinct residues modulo `3^T`. -/
theorem wordValue_mod_injective (k T : ℕ) :
    Function.Injective (fun w : Word T => wordValue k w % (3 : ℤ) ^ T) := by
  induction T with
  | zero =>
      intro a b _
      exact funext fun i => Fin.elim0 i
  | succ T ih =>
      intro a b h
      change wordValue k a ≡ wordValue k b [ZMOD (3 : ℤ) ^ (T + 1)] at h
      rw [wordValue_succ, wordValue_succ, pow_succ'] at h
      have hmod := (h.of_mul_right ((3 : ℤ) ^ T)).eq
      have hhead : a 0 = b 0 := by
        apply Fin.ext
        have hresidues : ((a 0).val : ℤ) % 3 = ((b 0).val : ℤ) % 3 := by
          simpa [Int.add_emod, Int.mul_emod, digitValue_mod] using hmod
        have ha := (a 0).isLt
        have hb := (b 0).isLt
        omega
      rw [hhead] at h
      have htail := (Int.ModEq.refl (digitValue k (b 0))).add_left_cancel h
      have ht := ih (Int.ModEq.mul_left_cancel' (by decide : (3 : ℤ) ≠ 0) htail).eq
      funext i
      exact Fin.cases hhead (fun j => congrFun ht j) i

def outputDigit (k : ℕ) (s : ℤ) (d : Digit) : Digit :=
  ⟨((s + digitValue k d) % 3).toNat, by omega⟩

/-- The transducer chooses exactly the output with the required residue. -/
theorem outputDigit_eq_iff (k : ℕ) (s : ℤ) (d e : Digit) :
    outputDigit k s d = e ↔ (s + digitValue k d - digitValue k e) % 3 = 0 := by
  rw [Int.sub_emod, digitValue_mod]
  have hbound : (e.val : ℤ) < 3 := by exact_mod_cast e.isLt
  constructor
  · intro h
    have hval := congrArg Fin.val h
    change ((s + digitValue k d) % 3).toNat = e.val at hval
    omega
  · intro h
    apply Fin.ext
    change ((s + digitValue k d) % 3).toNat = e.val
    omega

def step (k : ℕ) (s : ℤ) (d : Digit) : ℤ :=
  (s + digitValue k d - digitValue k (outputDigit k s d)) / 3

theorem step_spec (k : ℕ) (s : ℤ) (d : Digit) :
    3 * step k s d = s + digitValue k d - digitValue k (outputDigit k s d) := by
  have hmod := (outputDigit_eq_iff k s d (outputDigit k s d)).mp rfl
  unfold step
  omega

@[simp] theorem step_zero (k : ℕ) (d : Digit) : step k 0 d = 0 := by
  have hout : outputDigit k 0 d = d := (outputDigit_eq_iff k 0 d d).mpr (by simp)
  simp [step, hout]

/-- Swapping input and output negates both the initial and final displacements. -/
theorem step_neg_swap (k : ℕ) (s : ℤ) (d : Digit) :
    let e := outputDigit k s d
    outputDigit k (-s) e = d ∧ step k (-s) e = -step k s d := by
  let e := outputDigit k s d
  have hforward : 3 * step k s d = s + digitValue k d - digitValue k e := step_spec k s d
  have hswap : outputDigit k (-s) e = d := by
    apply (outputDigit_eq_iff k (-s) e d).mpr
    omega
  have hreverse := step_spec k (-s) e
  rw [hswap] at hreverse
  change outputDigit k (-s) e = d ∧ step k (-s) e = -step k s d
  exact ⟨hswap, by omega⟩

private theorem digitValue_range (k : ℕ) (d : Digit) :
    -1 ≤ digitValue k d ∧ digitValue k d ≤ modulus k := by
  fin_cases d <;> simp [digitValue, smallDigit, largeDigit, modulus] <;> omega

/-- The bounded displacement interval used by the contact graph is forward invariant. -/
theorem step_stays_in_range (k : ℕ) {s : ℤ} (d : Digit)
    (hlo : -(modulus k / 2) ≤ s) (hhi : s ≤ modulus k / 2) :
    -(modulus k / 2) ≤ step k s d ∧ step k s d ≤ modulus k / 2 := by
  have hinput := digitValue_range k d
  have houtput := digitValue_range k (outputDigit k s d)
  have heq := step_spec k s d
  omega

/-- Run a word in increasing index order, returning the final state and output word. -/
def run (k : ℕ) : {T : ℕ} → ℤ → Word T → ℤ × Word T
  | 0, s, _ => (s, Fin.elim0)
  | _T + 1, s, w =>
      let result := run k (step k s (w 0)) (Fin.tail w)
      (result.1, Fin.cons (outputDigit k s (w 0)) result.2)

@[simp] theorem run_zero_state (k : ℕ) {T : ℕ} (w : Word T) : (run k 0 w).1 = 0 := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change (run k (step k 0 (w 0)) (Fin.tail w)).1 = 0
      rw [step_zero]
      exact ih (Fin.tail w)

/-- The two vectors used for an ordered output-minus-input digit difference. -/
private def largeDiff {T : ℕ} (input output : Word T) : Fin T → ℤ :=
  fun i => largeDigit (output i) - largeDigit (input i)

private def smallDiff {T : ℕ} (input output : Word T) : Fin T → ℤ :=
  fun i => smallDigit (output i) - smallDigit (input i)

private theorem largeDiff_balanced {T : ℕ} (input output : Word T) :
    IsBalanced (largeDiff input output) := by
  intro i
  unfold largeDiff largeDigit
  split <;> split <;> omega

private theorem smallDiff_balanced {T : ℕ} (input output : Word T) :
    IsBalanced (smallDiff input output) := by
  intro i
  unfold smallDiff smallDigit
  split <;> split <;> omega

private theorem digit_difference_unique :
    ∀ d e d' e' : Digit,
      (largeDigit e - largeDigit d, smallDigit e - smallDigit d) ≠ ((0, 0) : ℤ × ℤ) →
      (largeDigit e - largeDigit d, smallDigit e - smallDigit d) =
        (largeDigit e' - largeDigit d', smallDigit e' - smallDigit d') →
      d = d' ∧ e = e' := by
  decide

/-- The displacement telescopes to the two signed ternary differences and final state. -/
private theorem run_accounting (k : ℕ) {T : ℕ} (s : ℤ) (w : Word T) :
    let result := run k s w
    s = (3 : ℤ) ^ T * result.1 +
      modulus k * ternaryValue (largeDiff w result.2) + ternaryValue (smallDiff w result.2) := by
  induction T generalizing s with
  | zero => simp [run, ternaryValue]
  | succ T ih =>
      let next := step k s (w 0)
      let out := outputDigit k s (w 0)
      let tailResult := run k next (Fin.tail w)
      change s = (3 : ℤ) ^ (T + 1) * tailResult.1 +
        modulus k * ternaryValue (largeDiff w (Fin.cons out tailResult.2)) +
        ternaryValue (smallDiff w (Fin.cons out tailResult.2))
      have hstep : 3 * next = s + digitValue k (w 0) - digitValue k out :=
        step_spec k s (w 0)
      have htail : next = (3 : ℤ) ^ T * tailResult.1 +
          modulus k * ternaryValue (largeDiff (Fin.tail w) tailResult.2) +
          ternaryValue (smallDiff (Fin.tail w) tailResult.2) :=
        ih next (Fin.tail w)
      have hlarge : Fin.tail (largeDiff w (Fin.cons out tailResult.2)) =
          largeDiff (Fin.tail w) tailResult.2 := by
        ext i
        simp [Fin.tail, largeDiff]
      have hsmall : Fin.tail (smallDiff w (Fin.cons out tailResult.2)) =
          smallDiff (Fin.tail w) tailResult.2 := by
        ext i
        simp [Fin.tail, smallDiff]
      rw [ternaryValue_succ, ternaryValue_succ, hlarge, hsmall, pow_succ]
      simp only [largeDiff, smallDiff, Fin.cons_zero]
      calc
        s = 3 * next + (digitValue k out - digitValue k (w 0)) := by omega
        _ = _ := by
          rw [htail]
          unfold digitValue
          ring

/-- The two prefix values and terminal displacement satisfy the same accounting identity. -/
theorem run_wordValue_accounting (k : ℕ) {T : ℕ} (s : ℤ) (w : Word T) :
    let result := run k s w
    s = (3 : ℤ) ^ T * result.1 + (wordValue k result.2 - wordValue k w) := by
  let result := run k s w
  have hdifference :
      wordValue k result.2 - wordValue k w =
        modulus k * ternaryValue (largeDiff w result.2) +
          ternaryValue (smallDiff w result.2) := by
    simp only [wordValue, ternaryValue, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold digitValue largeDiff smallDiff
    ring
  change s = (3 : ℤ) ^ T * result.1 + (wordValue k result.2 - wordValue k w)
  rw [hdifference, ← add_assoc]
  exact run_accounting k s w

private theorem absorbed_accounting (k : ℕ) {T : ℕ} {s : ℤ} {w : Word T}
    (hw : (run k s w).1 = 0) :
    let out := (run k s w).2
    s = modulus k * ternaryValue (largeDiff w out) + ternaryValue (smallDiff w out) := by
  simpa only [hw, mul_zero, zero_add] using run_accounting k s w

/-- Absorbed runs admit exactly one pair of balanced difference vectors at this length. -/
private theorem absorbed_has_unique_balanced_pair (k : ℕ) {T : ℕ} {s : ℤ}
    (hM : (3 : ℤ) ^ T ≤ modulus k) {w : Word T} (hw : (run k s w).1 = 0) :
    ∃! p : (Fin T → ℤ) × (Fin T → ℤ),
      IsBalanced p.1 ∧ IsBalanced p.2 ∧
        s = modulus k * ternaryValue p.1 + ternaryValue p.2 := by
  let out := (run k s w).2
  have h := absorbed_accounting k hw
  refine ⟨(largeDiff w out, smallDiff w out),
    ⟨largeDiff_balanced w out, smallDiff_balanced w out, h⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  exact Prod.ext_iff.mpr
    (balanced_pair_unique hM ha hb (largeDiff_balanced w out) (smallDiff_balanced w out)
      (hab.symm.trans h))

/-- One position is shared by all absorbing words whenever there is an absorbing witness. -/
private theorem absorbing_words_share_digit (k : ℕ) {T : ℕ} {s : ℤ}
    (hM : (3 : ℤ) ^ T ≤ modulus k) (hs : s ≠ 0)
    {w : Word T} (hw : (run k s w).1 = 0) :
    ∃ i : Fin T, ∀ v : Word T, (run k s v).1 = 0 → v i = w i := by
  obtain ⟨p, _, hunique⟩ := absorbed_has_unique_balanced_pair k hM hw
  let wOut := (run k s w).2
  have hwEq : s = modulus k * ternaryValue (largeDiff w wOut) +
      ternaryValue (smallDiff w wOut) := absorbed_accounting k hw
  have hwPair := hunique (largeDiff w wOut, smallDiff w wOut)
    ⟨largeDiff_balanced w wOut, smallDiff_balanced w wOut, hwEq⟩
  have hnonzero : ∃ i : Fin T, (largeDiff w wOut i, smallDiff w wOut i) ≠ (0, 0) := by
    by_contra! hzero
    have hlarge : largeDiff w wOut = 0 := funext fun i => congrArg Prod.fst (hzero i)
    have hsmall : smallDiff w wOut = 0 := funext fun i => congrArg Prod.snd (hzero i)
    exact hs (by simpa [hlarge, hsmall, ternaryValue] using hwEq)
  obtain ⟨i, hi⟩ := hnonzero
  refine ⟨i, fun v hv => ?_⟩
  let vOut := (run k s v).2
  have hvEq : s = modulus k * ternaryValue (largeDiff v vOut) +
      ternaryValue (smallDiff v vOut) := absorbed_accounting k hv
  have hvPair := hunique (largeDiff v vOut, smallDiff v vOut)
    ⟨largeDiff_balanced v vOut, smallDiff_balanced v vOut, hvEq⟩
  have hcoord := congrArg (fun v : (Fin T → ℤ) × (Fin T → ℤ) => (v.1 i, v.2 i))
    (hwPair.trans hvPair.symm)
  exact (digit_difference_unique (w i) (wOut i) (v i) (vOut i) hi hcoord).1.symm

private def absorbingInputs (k : ℕ) (s : ℤ) (T : ℕ) : Finset (Word T) :=
  Finset.univ.filter fun w => (run k s w).1 = 0

@[simp] private theorem mem_absorbingInputs {k : ℕ} {T : ℕ} {s : ℤ} {w : Word T} :
    w ∈ absorbingInputs k s T ↔ (run k s w).1 = 0 := by
  simp [absorbingInputs]

private theorem absorbingInputs_zero_length (k : ℕ) {s : ℤ} (hs : s ≠ 0) :
    absorbingInputs k s 0 = ∅ := by
  ext w
  simp [run, hs]

/-- For every nonzero initial displacement, at most a third of the positive-length words
are absorbed by the specified time when `3^T ≤ M`. At length zero the set is empty. -/
private theorem absorbingInputs_card_le (k T : ℕ) (s : ℤ)
    (hM : (3 : ℤ) ^ T ≤ modulus k) (hs : s ≠ 0) :
    (absorbingInputs k s T).card ≤ 3 ^ (T - 1) := by
  classical
  cases T with
  | zero => simp [absorbingInputs_zero_length k hs]
  | succ T =>
      by_cases h : (absorbingInputs k s (T + 1)).Nonempty
      · obtain ⟨w, hw⟩ := h
        obtain ⟨i, hi⟩ := absorbing_words_share_digit k hM hs (mem_absorbingInputs.mp hw)
        let eraseDigit : (absorbingInputs k s (T + 1)) → Word T :=
          fun v j => v.val (i.succAbove j)
        have hinj : Function.Injective eraseDigit := by
          intro a b hab
          apply Subtype.ext
          funext j
          refine Fin.succAboveCases i ?_ (fun t => congrFun hab t) j
          exact (hi a.val (mem_absorbingInputs.mp a.property)).trans
            (hi b.val (mem_absorbingInputs.mp b.property)).symm
        simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Nat.add_sub_cancel]
          using Fintype.card_le_of_injective eraseDigit hinj
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- At least two thirds of the words of admissible positive length survive. -/
theorem survivingInputs_card_ge (k T : ℕ) (s : ℤ)
    (hT : 0 < T) (hM : (3 : ℤ) ^ T ≤ modulus k) (hs : s ≠ 0) :
    2 * 3 ^ (T - 1) ≤
      (Finset.univ.filter fun w : Word T => (run k s w).1 ≠ 0).card := by
  have hcount := absorbingInputs_card_le k T s hM hs
  have htotal := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Word T))) (fun w => (run k s w).1 = 0)
  change (absorbingInputs k s T).card +
    (Finset.univ.filter fun w : Word T => (run k s w).1 ≠ 0).card = _ at htotal
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at htotal
  have hsplt : T = T - 1 + 1 := by omega
  calc
    2 * 3 ^ (T - 1) = 3 ^ T - 3 ^ (T - 1) := by
      conv_rhs => lhs; rw [hsplt, pow_succ]
      omega
    _ ≤ _ := by omega

end FrankAbsorption
