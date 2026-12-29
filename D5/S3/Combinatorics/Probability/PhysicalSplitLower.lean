/- GID: D5/S3/Combinatorics/Probability/PhysicalSplitLower
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/PhysicalSplitLower
   mirror-E: none(waiver:exact-categorical-multichannel-incidence)
   anchors: []
   utility: none
   digest: Actual split-channel incidence preserves the fixed-alphabet two-point lower fibre. -/
import D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
import D5.S3.Combinatorics.Probability.SparseChannelMarginalSplit

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.PhysicalSplitLower
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
open D5.S3.Combinatorics.Probability.SparseChannelMarginalSplit

def pooled {r : ℕ} (i : Fin (r+1)) : Option (Fin r) :=
  if h : i.val < r then some ⟨i.val,h⟩ else none

private theorem pooled_inj {r : ℕ} : Function.Injective (@pooled r) := by
  intro a b h
  by_cases ha : a.val < r <;> by_cases hb : b.val < r
  · simp [pooled,ha,hb,Fin.ext_iff] at h
    exact Fin.ext h
  · simp [pooled,ha,hb] at h
  · simp [pooled,ha,hb] at h
  · apply Fin.ext
    have A := a.isLt
    have B := b.isLt
    omega

private theorem pooled_surj {r : ℕ} : Function.Surjective (@pooled r) := by
  intro p
  cases p with
  | none => exact ⟨Fin.last r, by simp [pooled]⟩
  | some a =>
    have ha := a.isLt
    exact ⟨a.castSucc, by simp [pooled,ha]⟩

private theorem pooled_marginal {r l : ℕ} (x : Cell r l → ℤ) (a : Fin (r+1)) :
    push (pooled ∘ third) x (pooled a) = thirdMarg x a := by
  unfold push thirdMarg
  simp only [Function.comp_apply,pooled_inj.eq_iff]

def SplitFib {r l : ℕ} {C : Type*} [DecidableEq C]
    (owner : Fin r → C) (w z : Cell r l → ℕ) : Prop :=
  (∀ a, marginal first (diff w z) a = 0) ∧
  (∀ a, marginal second (diff w z) a = 0) ∧
  ∀ c a, push (readSlot owner c ∘ (pooled ∘ third)) (diff w z) a = 0

/-- Every split of the nondefault alphabet into arbitrarily many channels preserves
the exact two-table integer fibre, and retains its polynomial degree. -/
theorem split_exact_two_fibre {r l : ℕ} {C : Type*} [DecidableEq C]
    (owner : Fin r → C) (w : Cell r l → ℕ) :
    SplitFib owner w (neg r l) ↔ w = pos r l ∨ w = neg r l := by
  rw [← literal_incidence_exact_two_fibre]
  unfold SplitFib SameLiteral
  constructor
  · rintro ⟨hf,hc,ht⟩
    refine ⟨hf,hc,?_⟩
    let x := diff w (neg r l)
    have hh : (∑ i, x i) = ∑ i : Cell r l, (0 : ℤ) := by
      have H := push_total first x
      change (∑ a, marginal first x a) = ∑ i, x i at H
      simp [hf,x] at H
      simpa using H.symm
    have H := (split_marginal_iff owner (pooled ∘ third) x (fun _ => 0) hh).mp
      (by intro c a; simpa [push,x] using ht c a)
    intro a
    rw [← pooled_marginal]
    simpa [push] using H (pooled a)
  · rintro ⟨hf,hc,ht⟩
    refine ⟨hf,hc,?_⟩
    let x := diff w (neg r l)
    have hh : (∑ i, x i) = ∑ i : Cell r l, (0 : ℤ) := by
      have H := push_total first x
      change (∑ a, marginal first x a) = ∑ i, x i at H
      simp [hf,x] at H
      simpa using H.symm
    have H := (split_marginal_iff owner (pooled ∘ third) x (fun _ => 0) hh).mpr
      (by intro a
          obtain ⟨b,rfl⟩ := pooled_surj a
          rw [pooled_marginal,ht b]
          simp [push])
    intro c a
    simpa [push,x] using H c a

end D5.S3.Combinatorics.Probability.PhysicalSplitLower
