/- GID: D5/S3/StatisticalMechanics/OneBitAnswer
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/OneBitAnswer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed finite cascade answers the finite-time memory question affirmatively. -/

import D5.S3.StatisticalMechanics.OneBitImprovement
import D5.S3.StatisticalMechanics.OneBitEngine

/-! A fixed finite cascade answers the finite-time memory question affirmatively.
Part of the finite-time construction for trureturing-research #495 and
trureturing-requests #4432, based on Merhav, arXiv:2611.33984v1, §7.3. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.StatisticalMechanics.OneBitImprovement
open D5.S3.StatisticalMechanics.OneBitEngine

noncomputable section
namespace D5.S3.StatisticalMechanics.OneBitAnswer
open scoped BigOperators Matrix.Norms.Operator

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (alphabetSize p q : ℕ), 2 ≤ alphabetSize → 0 < p → 0 < q →
      let m := q * p
      let Letter := Fin alphabetSize
      let Block := Fin m → Letter
      let PBlock := Fin p → Letter
      let readPBlock (b : Block) (i : Fin q) : PBlock := fun j =>
        b ⟨i.val * p + j.val, by
          calc
            i.val * p + j.val < i.val * p + p := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * p := (Nat.succ_mul i.val p).symm
            _ ≤ q * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt i.isLt)⟩
      let entropy (J : ℕ) (input : Fin J → Block) : ℝ :=
        -(∑ a : PBlock,
          let mass : ℝ := (∑ i : Fin J, ∑ j : Fin q,
            if readPBlock (input i) j = a then (1 : ℝ) else 0) / ((J : ℝ) * (q : ℝ))
          mass * Real.log mass)
      let shtarkovSum : ℝ :=
        ∑ b : Block, Real.exp (-(q : ℝ) * entropy 1 (fun _ => b))
      ∃ (s L : ℕ) (memorySize : Fin L → ℕ),
        0 < s ∧ 0 < L ∧ (∀ r, 0 < memorySize r) ∧
        (∏ r : Fin L, memorySize r) ≤ s ∧
        let Memory := (r : Fin L) → Fin (memorySize r)
        let LocalState (r : Fin L) := Block × Fin (memorySize r)
        let State := Block × Memory
        ∃ (energy : (r : Fin L) → LocalState r → ℝ)
          (rates : (r : Fin L) → Matrix (LocalState r) (LocalState r) ℝ)
          (time : Fin L → ℝ) (initial : Memory → ℝ),
          (∀ (r : Fin L) (z z' : LocalState r), z ≠ z' → 0 ≤ rates r z z') ∧
          (∀ (r : Fin L) (z : LocalState r), (∑ z' : LocalState r, rates r z z') = 0) ∧
          (∀ (r : Fin L) (z z' : LocalState r), rates r z z' * Real.exp (-energy r z) =
            rates r z' z * Real.exp (-energy r z')) ∧
          (∀ r, 0 ≤ time r) ∧ (∀ u, 0 ≤ initial u) ∧ (∑ u : Memory, initial u) = 1 ∧
          let localKernel (r : Fin L) : Matrix (LocalState r) (LocalState r) ℝ :=
            NormedSpace.exp (time r • rates r)
          let activeState (r : Fin L) (z : State) : LocalState r := (z.1, z.2 r)
          let kernel (r : Fin L) (z z' : State) : ℝ :=
            if ∀ t : Fin L, t ≠ r → z.2 t = z'.2 t then
              localKernel r (activeState r z) (activeState r z')
            else 0
          let stageStep (acc : (State → ℝ) × ℝ) (r : Fin L) : (State → ℝ) × ℝ :=
            (fun z' => ∑ z : State, acc.1 z * kernel r z z',
             acc.2 + ∑ z : State, ∑ z' : State, acc.1 z * kernel r z z' *
               (energy r (activeState r z') - energy r (activeState r z)))
          let segmentStep (acc : (Memory → ℝ) × ℝ) (b : Block) : (Memory → ℝ) × ℝ :=
            let loaded : State → ℝ := fun z => if z.1 = b then acc.1 z.2 else 0
            let result := (List.ofFn (fun r : Fin L => r)).foldl stageStep (loaded, acc.2)
            (fun u => ∑ b' : Block, result.1 (b', u), result.2)
          let meanWork (J : ℕ) (input : Fin J → Block) : ℝ :=
            ((List.ofFn input).foldl segmentStep (initial, (0 : ℝ))).2
          ∃ margin : ℝ, 0 < margin ∧
            ∀ (J : ℕ), 0 < J → ∀ input : Fin J → Block,
              Real.log (alphabetSize : ℝ) - entropy J input / (p : ℝ) -
                meanWork J input / ((m : ℝ) * (J : ℝ)) ≤
              Real.log shtarkovSum / (m : ℝ) - margin

theorem positive_answer : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro d p q hd hp hq
  obtain ⟨n,g,time,u,ht,hu,hs,hmargin⟩ := two_states_work d p q hd hp hq
  refine ⟨2,n+1,memorySize n,by decide,Nat.succ_pos n,memorySize_pos n,
    (memorySize_prod n).le, ?_⟩
  exact ⟨fun r => (g r).energy, fun r => (g r).rates, time, u,
    fun r => (g r).offDiagonal_nonneg, fun r => (g r).rowSum_zero,
    fun r => (g r).balance, ht, hu, hs, hmargin⟩

end D5.S3.StatisticalMechanics.OneBitAnswer
end
