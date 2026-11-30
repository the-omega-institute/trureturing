/- GID: D5/S3/Arith/Additive/HooshmandProblem214a
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/HooshmandProblem214a
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A right subfactor algorithm run can stop at its first finite cover or run infinitely with a missed point. -/

import D5.S3.Arith.Additive.HooshmandProblem214b
import Mathlib.Data.Fin.Tuple.Basic

/-!
src: Hooshmand, arXiv:2604.08724v1, Problem 2.14(a) and §2.2.
admission_basis: open-problem-resolution (#36394; Refuted)
proof_shape: content
-/

set_option autoImplicit false

namespace D5.S3.Arith.Additive.HooshmandProblem214a

open HooshmandProblem214b (Greedy Covers FiniteRSFA)
open scoped Pointwise

universe u

/-- Every subset of an infinite group admits either a finite covering greedy run or an
injective infinite greedy run whose translates miss a common point. -/
theorem result (G : Type u) [Group G] [Infinite G] (A : Set G) :
    (∃ (N : ℕ) (f : Fin (N + 1) → G), FiniteRSFA A N f) ∨
      ∃ f : ℕ → G, Function.Injective f ∧ Greedy A f ∧ ¬ Covers A f ∧
        ∀ n : ℕ, ∃ x : G, ∀ i ≤ n, x ∉ (A⁻¹ * A) * {f i} := by
  classical
  by_cases hA : A = ∅
  · subst A
    let e := Infinite.natEmbedding G
    refine Or.inr ⟨e, e.injective, ?_, ?_, ?_⟩
    · intro i j _
      simp
    · intro cover
      obtain ⟨i, hi⟩ := cover 1
      simp at hi
    · intro n
      exact ⟨1, fun i _ => by simp⟩
  by_cases finiteRun : ∃ (N : ℕ) (f : Fin (N + 1) → G), FiniteRSFA A N f
  · exact Or.inl finiteRun

  -- The next choice witnesses that each proper prefix of a covering greedy run misses a point.
  have miss (k : ℕ) (p : Fin (k + 1) → G) (legal : Greedy A p) :
      ∃ x : G, ∀ i : Fin (k + 1), x ∉ (A⁻¹ * A) * {p i} := by
    by_contra h
    have cover : Covers A p := by
      intro x
      by_contra hx
      exact h ⟨x, fun i hi => hx ⟨i, hi⟩⟩
    refine finiteRun ⟨k, p, legal, cover, ?_⟩
    intro n hn
    let next : Fin (k + 1) := ⟨n.val + 1, Nat.succ_lt_succ hn⟩
    exact ⟨p next, fun i hi => legal (j := next) (Nat.lt_succ_of_le hi)⟩

  let extend (k : ℕ) (p : {f : Fin (k + 1) → G // Greedy A f}) :
      {f : Fin (k + 2) → G // Greedy A f} := by
    let x := Classical.choose (miss k p.val p.property)
    have hx : ∀ i : Fin (k + 1), x ∉ (A⁻¹ * A) * {p.val i} :=
      Classical.choose_spec (miss k p.val p.property)
    refine ⟨Fin.snoc p.val x, ?_⟩
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro hij
      exact (not_lt_of_ge (Fin.le_last j) hij).elim
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hx i
      · intro hij
        simpa only [Fin.snoc_castSucc] using
          p.property (Fin.castSucc_lt_castSucc_iff.mp hij)

  let history : (k : ℕ) → {f : Fin (k + 1) → G // Greedy A f} :=
    Nat.rec ⟨fun _ => 1, by
      intro i j hij
      exact (Nat.not_lt_zero i.val (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt))).elim⟩
      extend
  have coherent (k : ℕ) (i : Fin (k + 1)) :
      (history (k + 1)).val i.castSucc = (history k).val i := by
    change (extend k (history k)).val i.castSucc = _
    dsimp only [extend]
    rw [Fin.snoc_castSucc]

  let run (k : ℕ) := (history k).val (Fin.last k)
  have agree : ∀ (k : ℕ) (i : Fin (k + 1)), (history k).val i = run i.val := by
    intro k
    induction k with
    | zero =>
      intro i
      have hi : i = Fin.last 0 := Fin.ext (Nat.le_zero.mp (Nat.le_of_lt_succ i.isLt))
      subst i
      rfl
    | succ k ih =>
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rfl
      · exact (coherent k i).trans (ih i)
  have greedy : Greedy A run := by
    intro i j hij
    let first : Fin (j + 1) := ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt hij)⟩
    have h := (history j).property (i := first) (j := Fin.last j) hij
    rw [agree j first, agree j (Fin.last j)] at h
    exact h

  have oneMem : (1 : G) ∈ A⁻¹ * A := by
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hA
    exact Set.mem_mul.mpr ⟨a⁻¹, Set.inv_mem_inv.mpr ha, a, ha, inv_mul_cancel a⟩
  have distinct {i j : ℕ} (hij : i < j) : run j ≠ run i := by
    intro heq
    apply greedy hij
    rw [heq]
    exact Set.mem_mul.mpr ⟨1, oneMem, run i, by simp, one_mul _⟩
  have injective : Function.Injective run := by
    intro i j heq
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (distinct hij heq.symm).elim
    · exact hij
    · exact (distinct hji heq).elim

  let tail (n : ℕ) := run (n + 1)
  have tailGreedy : Greedy A tail := by
    intro i j hij
    exact greedy (Nat.succ_lt_succ hij)
  refine Or.inr ⟨tail, fun _ _ h => Nat.succ.inj (injective h), tailGreedy, ?_, ?_⟩
  · -- A translate containing the original first choice would violate greediness by inversion.
    intro cover
    obtain ⟨n, hn⟩ := cover (run 0)
    obtain ⟨d, hd, y, hy, hdy⟩ := Set.mem_mul.mp hn
    rw [Set.mem_singleton_iff] at hy
    subst y
    have hdInv : d⁻¹ ∈ A⁻¹ * A := by
      have hm := Set.inv_mem_inv.mpr hd
      rwa [mul_inv_rev, inv_inv] at hm
    apply greedy (i := 0) (j := n + 1) (Nat.zero_lt_succ n)
    refine Set.mem_mul.mpr ⟨d⁻¹, hdInv, run 0, by simp, ?_⟩
    rw [← hdy, ← mul_assoc, inv_mul_cancel, one_mul]
  · intro n
    exact ⟨tail (n + 1), fun i hi => tailGreedy (Nat.lt_succ_of_le hi)⟩

end D5.S3.Arith.Additive.HooshmandProblem214a
