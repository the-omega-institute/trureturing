/- GID: D5/S3/Combinatorics/SquareTilings/BernoulliIndependence
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop bernoulli independence for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.BernoulliDifferences

/-! Develop bernoulli independence for the enumeration of square tilings of the binary cube. -/

namespace GKW

def gkwDependsOn {n : ℕ} (uses : Fin n → Prop) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x y, (∀ i, uses i → x i = y i) → f x = f y

theorem gkwDependsOn_cons {n : ℕ} {uses : Fin (n + 1) → Prop}
    {f : (Fin (n + 1) → Bool) → ℝ} (hf : gkwDependsOn uses f) (b : Bool) :
    gkwDependsOn (fun i : Fin n => uses i.succ) (fun x => f (Fin.cons b x)) := by
  intro x y hxy
  apply hf
  intro j hj
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp
  · simpa using hxy i hj

theorem gkwDependsOn_cons_eq {n : ℕ} {uses : Fin (n + 1) → Prop}
    {f : (Fin (n + 1) → Bool) → ℝ} (hf : gkwDependsOn uses f) (h : ¬ uses 0) :
    (fun x : Fin n → Bool => f (Fin.cons false x)) = fun x => f (Fin.cons true x) := by
  funext x
  apply hf
  intro j hj
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · exact (h hj).elim
  · simp

theorem gkwBernoulliMean_mul_of_disjoint {n : ℕ} (p : ℝ)
    (usesF usesG : Fin n → Prop) (f g : (Fin n → Bool) → ℝ)
    (hf : gkwDependsOn usesF f) (hg : gkwDependsOn usesG g)
    (hdisjoint : ∀ i, usesF i → ¬ usesG i) :
    gkwBernoulliMean p (fun x => f x * g x) =
      gkwBernoulliMean p f * gkwBernoulliMean p g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gkwBernoulliMean]
    have hTail (b : Bool) :
        gkwBernoulliMean p (fun x : Fin n → Bool => f (Fin.cons b x) * g (Fin.cons b x)) =
          gkwBernoulliMean p (fun x : Fin n → Bool => f (Fin.cons b x)) *
            gkwBernoulliMean p (fun x : Fin n → Bool => g (Fin.cons b x)) :=
      ih (fun i => usesF i.succ) (fun i => usesG i.succ) _ _
        (gkwDependsOn_cons hf b) (gkwDependsOn_cons hg b) (fun i => hdisjoint i.succ)
    rw [hTail false, hTail true]
    by_cases h : usesF 0
    · rw [gkwDependsOn_cons_eq hg (hdisjoint 0 h)]
      ring
    · rw [gkwDependsOn_cons_eq hf h]
      ring

open Classical in
theorem gkwBernoulliProb_and_of_disjoint {n : ℕ} (p : ℝ)
    (usesF usesG : Fin n → Prop) (eventF eventG : (Fin n → Bool) → Prop)
    (hf : ∀ x y, (∀ i, usesF i → x i = y i) → (eventF x ↔ eventF y))
    (hg : ∀ x y, (∀ i, usesG i → x i = y i) → (eventG x ↔ eventG y))
    (hdisjoint : ∀ i, usesF i → ¬ usesG i) :
    gkwBernoulliProb p (fun x => eventF x ∧ eventG x) =
      gkwBernoulliProb p eventF * gkwBernoulliProb p eventG := by
  unfold gkwBernoulliProb
  trans gkwBernoulliMean p (fun x =>
    (@ite ℝ (eventF x) (Classical.propDecidable _) 1 0) *
      (@ite ℝ (eventG x) (Classical.propDecidable _) 1 0))
  · congr 1
    funext x
    by_cases hF : eventF x <;> by_cases hG : eventG x <;> simp [hF, hG]
  apply gkwBernoulliMean_mul_of_disjoint p usesF usesG
  · intro x y h
    simp [hf x y h]
  · intro x y h
    simp [hg x y h]
  · exact hdisjoint

end GKW
