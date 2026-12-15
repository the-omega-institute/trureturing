import NativeSlotHopfTriangle
namespace NativeSlotHopfFan
open NativeSlotLocalGap NativeSlotHorizontal NativeSlotHopfLoop NativeSlotHopfDefect
open NativeSlotHopfComplex NativeSlotHopfTriangle
noncomputable section

theorem three (a b c : H) (p : dot a a = 1) (q : dot b b = 1) (r : dot c c = 1) :
    triangle (hopf a) (hopf b) (hopf c) = link b a * link c b * link a c := by
  let x : ℕ → H := fun n => if n = 0 then a else if n = 1 then b else c
  have h (n : ℕ) : dot (x n) (x n) = 1 := by
    unfold x
    split
    · exact p
    split
    · exact q
    exact r
  have v := NativeSlotHopfComplex.recover x h 2
  rw [NativeSlotHopfTriangle.formula] at v
  simpa [x,amp,Finset.prod_range_succ] using v

theorem back (a b : H) (p : dot a a = 1) (q : dot b b = 1) :
    link a b * link b a = (edge (hopf a) (hopf b) : ℂ) := by
  rw [← edgeFormula a b p q,Complex.sq_norm,Complex.normSq_apply]
  apply Complex.ext <;> simp [link,J,dot] <;> ring

def pieces (p : ℕ → Base) (n : ℕ) :=
  ∏ k ∈ Finset.range n, triangle (p 0) (p k) (p (k+1))
def weights (p : ℕ → Base) (n : ℕ) :=
  ∏ k ∈ Finset.range n, (edge (p 0) (p k) : ℂ)


theorem fan (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    pieces (hopf ∘ x) n = recoverC (hopf ∘ x) n * weights (hopf ∘ x) n := by
  rw [NativeSlotHopfComplex.recover x h n]
  induction n with
  | zero =>
    have e : link (x 0) (x 0) = 1 := by
      apply Complex.ext
      · exact h 0
      · simp [link,J,dot]
        ring
    simp [pieces, weights, amp, e]
  | succ n ih =>
    unfold pieces weights amp at ih ⊢
    simp only [Finset.prod_range_succ]
    rw [ih]
    simp only [Function.comp_apply]
    rw [three _ _ _ (h _) (h _) (h _), ← back (x 0) (x n) (h 0) (h n)]
    ring

theorem quotient (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ)
    (u : ∀ k < n, edge (hopf (x 0)) (hopf (x k)) ≠ 0) :
    recoverC (hopf ∘ x) n = pieces (hopf ∘ x) n / weights (hopf ∘ x) n := by
  have nz : weights (hopf ∘ x) n ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact_mod_cast u k (Finset.mem_range.mp hk)
  exact (eq_div_iff nz).mpr (fan x h n).symm

#print axioms fan
#print axioms quotient
end
end NativeSlotHopfFan
