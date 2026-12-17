/- GID: D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5
   generality: I
   mirror-B: D5/B/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.claim; result=D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.question5_refuted; claim=D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.claim
   digest: Two optimal representations of eleven give different complexity behavior under replacement. -/

/-
admission_basis: open-problem-resolution (#44394, Refuted)
The exact spectra certify the minima used to answer Question 5. The violating
witness supplies the strict refutation. The preserving witness answers the
follow-up at the same integer, so the behavior depends on the representation.
-/

import D5.S3.Arith.Congruence.ZhangLComplexityEventualStability

/-! Pengcheng Zhang, *The 2-complexity of even positive integers*,
arXiv:2411.19364v1, Question 5, p. 11. Preregistration #44394. -/

namespace D5.S3.Arith.Congruence.IntegerComplexity.ZhangQuestion5

open KumarPengTranModularComplexity (Expr)
open ZhangLComplexityEventualStability (complexity value)

private theorem leaves_pos (e : Expr) : 0 < e.leaves := by
  induction e with
  | x => exact Nat.zero_lt_one
  | add e f he _ => exact Nat.add_pos_left he _
  | mul e f he _ => exact Nat.add_pos_left he _

private theorem value_pos {base : ℕ} (hbase : 0 < base) (e : Expr) : 0 < value base e := by
  induction e with
  | x => exact hbase
  | add e f he _ => exact Nat.add_pos_left he _
  | mul e f he hf => exact Nat.mul_pos he hf

/-- Enumerate values at an exact leaf count, discarding values above `cap`.
The first argument after `cap` bounds the recursion depth. -/
private def spectrum (base cap : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | _ + 1, 0 => ∅
  | _ + 1, 1 => ({base} : Finset ℕ).filter (· ≤ cap)
  | fuel + 1, k + 2 =>
    ((Finset.range (k + 1)).biUnion fun i =>
      (spectrum base cap fuel (i + 1)).biUnion fun a =>
        (spectrum base cap fuel (k + 1 - i)).biUnion fun b =>
          ({a + b, a * b} : Finset ℕ)).filter (· ≤ cap)

private theorem mem_spectrum_iff {base cap fuel k n : ℕ} (hbase : 0 < base)
    (hk : k ≤ fuel) :
    n ∈ spectrum base cap fuel k ↔
      n ≤ cap ∧ ∃ e : Expr, e.leaves = k ∧ value base e = n := by
  induction fuel generalizing k n with
  | zero =>
    have hz : k = 0 := by omega
    subst k
    simp only [spectrum, Finset.notMem_empty, false_iff]
    rintro ⟨_, e, he, _⟩
    have hp := leaves_pos e
    omega
  | succ fuel ih =>
    cases k with
    | zero =>
      simp only [spectrum, Finset.notMem_empty, false_iff]
      rintro ⟨_, e, he, _⟩
      have hp := leaves_pos e
      omega
    | succ k =>
      cases k with
      | zero =>
        simp only [spectrum, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, hcap⟩
          exact ⟨hcap, .x, rfl, rfl⟩
        · rintro ⟨hcap, e, hleaves, hvalue⟩
          cases e with
          | x => exact ⟨hvalue.symm, hcap⟩
          | add e f =>
            have he := leaves_pos e
            have hf := leaves_pos f
            change e.leaves + f.leaves = 1 at hleaves
            omega
          | mul e f =>
            have he := leaves_pos e
            have hf := leaves_pos f
            change e.leaves + f.leaves = 1 at hleaves
            omega
      | succ k =>
        simp only [spectrum, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, hi, a, ha, b, hb, hr⟩, hcap⟩
          obtain ⟨_, e, he, hve⟩ := (ih (k := i + 1) (n := a) (by omega)).1 ha
          obtain ⟨_, f, hf, hvf⟩ := (ih (k := k + 1 - i) (n := b) (by omega)).1 hb
          have hleaves : e.leaves + f.leaves = k + 2 := by omega
          rcases hr with hr | hr
          · exact ⟨hcap, .add e f, hleaves, by
              change value base e + value base f = n
              rw [hve, hvf, hr]⟩
          · exact ⟨hcap, .mul e f, hleaves, by
              change value base e * value base f = n
              rw [hve, hvf, hr]⟩
        · rintro ⟨hcap, e, hleaves, hvalue⟩
          have split {left right : Expr} (hcount : left.leaves + right.leaves = k + 2)
              (hleft : value base left ≤ cap) (hright : value base right ≤ cap)
              (hroot : n = value base left + value base right ∨
                n = value base left * value base right) :
              (∃ i < k + 1, ∃ a ∈ spectrum base cap fuel (i + 1),
                ∃ b ∈ spectrum base cap fuel (k + 1 - i), n = a + b ∨ n = a * b) ∧
                n ≤ cap := by
            have hl := leaves_pos left
            have hr := leaves_pos right
            let i := left.leaves - 1
            have hi : i < k + 1 := by dsimp [i]; omega
            have hli : left.leaves = i + 1 := by dsimp [i]; omega
            have hri : right.leaves = k + 1 - i := by dsimp [i]; omega
            exact ⟨⟨i, hi, value base left,
              (ih (k := i + 1) (n := value base left) (by omega)).2 ⟨hleft, left, hli, rfl⟩,
              value base right,
              (ih (k := k + 1 - i) (n := value base right) (by omega)).2
                ⟨hright, right, hri, rfl⟩,
              hroot⟩, hcap⟩
          cases e with
          | x =>
            change 1 = k + 2 at hleaves
            omega
          | add left right =>
            change value base left + value base right = n at hvalue
            exact split (left := left) (right := right)
              hleaves (by omega) (by omega) (Or.inl hvalue.symm)
          | mul left right =>
            change value base left * value base right = n at hvalue
            have hproduct : value base left * value base right ≤ cap := by
              rw [hvalue]
              exact hcap
            exact split (left := left) (right := right) hleaves
              ((Nat.le_mul_of_pos_right _ (value_pos hbase right)).trans hproduct)
              ((Nat.le_mul_of_pos_left _ (value_pos hbase left)).trans hproduct)
              (Or.inr hvalue.symm)

/-- For a positive base, the values attainable with exactly `k` leaves
and bounded above by `cap`. -/
private def exactSpectrum (base cap k : ℕ) : Finset ℕ :=
  spectrum base cap k k

private theorem mem_exactSpectrum_iff {base cap k n : ℕ} (hbase : 0 < base) :
    n ∈ exactSpectrum base cap k ↔ n ≤ cap ∧ ∃ e : Expr, e.leaves = k ∧ value base e = n :=
  mem_spectrum_iff hbase le_rfl

private def shorterValues (base cap k : ℕ) : Finset ℕ :=
  (Finset.range k).biUnion (exactSpectrum base cap)

private theorem complexity_eq_of_spectra {base cap n k : ℕ} (hbase : 0 < base)
    (hit : n ∈ exactSpectrum base cap k) (miss : n ∉ shorterValues base cap k) :
    complexity base n = k := by
  obtain ⟨hn, e, he, hvalue⟩ := (mem_exactSpectrum_iff hbase).1 hit
  have hmem : k ∈ {j | ∃ f : Expr, f.leaves = j ∧ value base f = n} := ⟨e, he, hvalue⟩
  have hle : complexity base n ≤ k := Nat.sInf_le hmem
  apply le_antisymm hle
  apply Nat.le_of_not_gt
  intro hlt
  have hopt : ∃ f : Expr, f.leaves = complexity base n ∧ value base f = n :=
    Nat.sInf_mem (s := {j | ∃ f : Expr, f.leaves = j ∧ value base f = n}) ⟨k, hmem⟩
  apply miss
  change n ∈ (Finset.range k).biUnion (exactSpectrum base cap)
  exact Finset.mem_biUnion.mpr ⟨complexity base n, Finset.mem_range.mpr hlt,
    (mem_exactSpectrum_iff hbase).2 ⟨hn, hopt⟩⟩

section Certificates

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem complexity_one_eleven : complexity 1 11 = 8 :=
  complexity_eq_of_spectra (base := 1) (cap := 74) (n := 11) (k := 8)
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem complexity_two_forty : complexity 2 40 = 6 :=
  complexity_eq_of_spectra (base := 2) (cap := 74) (n := 40) (k := 6)
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem complexity_two_seventy_four : complexity 2 74 = 8 :=
  complexity_eq_of_spectra (base := 2) (cap := 74) (n := 74) (k := 8)
    (by decide) (by decide +kernel) (by decide +kernel)

end Certificates

/-- Count the literal one summands accessible from the root through additions.
A multiplication is a single nonliteral summand in its enclosing addition. -/
def additiveOnes : Expr → ℕ
  | .x => 1
  | .add left right => additiveOnes left + additiveOnes right
  | .mul _ _ => 0

/-- Every additive block has at most three literal ones, including after
reassociation of additions within the block. -/
def respectsAdditiveBlockLimit : Expr → Bool
  | .x => true
  | .add left right =>
    decide (additiveOnes left + additiveOnes right ≤ 3) &&
      respectsAdditiveBlockLimit left && respectsAdditiveBlockLimit right
  | .mul left right => respectsAdditiveBlockLimit left && respectsAdditiveBlockLimit right

/-- An optimal representation of `n` by ones satisfying Zhang's restriction. -/
def Admissible (n : ℕ) (e : Expr) : Prop :=
  value 1 e = n ∧ e.leaves = complexity 1 n ∧ respectsAdditiveBlockLimit e = true

/-- Evaluate the same expression at two to replace every leaf simultaneously. -/
def claim : Prop :=
  ∀ (n : ℕ) (e : Expr), 0 < n → Admissible n e → complexity 2 (value 2 e) = complexity 1 n

private def twoOnes : Expr := .add .x .x
private def threeOnes : Expr := .add twoOnes .x

/-- `(1+1+1)(1+1+1)+(1+1)`. -/
def violatingExpr : Expr := .add (.mul threeOnes threeOnes) twoOnes

/-- `(1+1)((1+1)(1+1)+1)+1`. -/
def preservingExpr : Expr := .add (.mul twoOnes (.add (.mul twoOnes twoOnes) .x)) .x

private theorem violatingExpr_admissible : Admissible 11 violatingExpr := by
  unfold Admissible
  rw [complexity_one_eleven]
  decide

private theorem preservingExpr_admissible : Admissible 11 preservingExpr := by
  unfold Admissible
  rw [complexity_one_eleven]
  decide

private theorem violatingExpr_replacement : value 2 violatingExpr = 40 := by decide

private theorem preservingExpr_replacement : value 2 preservingExpr = 74 := by decide

/-- The two restricted optimal representations of eleven, with their exact
replacement values and minimum leaf counts. -/
theorem both_behaviors_at_eleven :
    Admissible 11 violatingExpr ∧ Admissible 11 preservingExpr ∧
    value 2 violatingExpr = 40 ∧ value 2 preservingExpr = 74 ∧
    complexity 1 11 = 8 ∧
    complexity 2 (value 2 violatingExpr) = 6 ∧
    complexity 2 (value 2 preservingExpr) = 8 := by
  refine ⟨violatingExpr_admissible, preservingExpr_admissible,
    violatingExpr_replacement, preservingExpr_replacement, complexity_one_eleven, ?_, ?_⟩
  · rw [violatingExpr_replacement, complexity_two_forty]
  · rw [preservingExpr_replacement, complexity_two_seventy_four]

/-- Replacing the leaves of the violating expression strictly lowers complexity. -/
theorem question5_refuted : ¬ claim := by
  intro hall
  obtain ⟨hviolating, _, _, _, hone, htwo, _⟩ := both_behaviors_at_eleven
  have hlt : complexity 2 (value 2 violatingExpr) < complexity 1 11 := by
    rw [htwo, hone]
    decide
  exact (Nat.ne_of_lt hlt) (hall 11 violatingExpr (by decide) hviolating)

end D5.S3.Arith.Congruence.IntegerComplexity.ZhangQuestion5
