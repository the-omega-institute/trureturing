import NativeSlotPhaseAction
namespace NativeSlotCycle
open Real NativeSlotFirst NativeSlotOffset NativeSlotPhaseAction
noncomputable section

def nextSlot (i : Fin 18) : Fin 18 := ⟨(i.val+1)%18, Nat.mod_lt _ (by decide)⟩
def step (v : V) : V := fun i => v (nextSlot i)
def alt : V := fun i => (-1 : ℝ)^i.val

theorem flip : step alt = -alt := by
  funext i
  fin_cases i <;> norm_num [step,alt,nextSlot]

theorem line (v : V) (h : step v = -v) : v = v 0 • alt := by
  funext i
  induction i using Fin.induction with
  | zero => simp [alt]
  | succ i ih =>
    have e : nextSlot i.castSucc = i.succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (by change i.val+1 < 18; omega)
    have a := congrFun h i.castSucc
    change v (nextSlot i.castSucc) = -v i.castSucc at a
    rw [e,ih] at a
    rw [a]
    simp [alt,pow_succ]

theorem noRoot (F : V →ₗ[ℝ] V) (h : ∀ v, F (F v) = step v) : False := by
  have e : step (F alt) = -F alt := by rw [← h,h alt,flip,map_neg]
  have a := line _ e
  have b := h alt
  rw [flip,a,map_smul,a] at b
  have c := congrFun b 0
  simp [alt] at c
  nlinarith [sq_nonneg (F alt 0)]

theorem impossible (U : ℝ → V →ₗ[ℝ] V)
    (law : ∀ s t v, U s (U t v) = U (s+t) v) (x : ℝ) :
    ¬ ∀ v, U x v = step v := by
  intro h
  apply noRoot (U (x/2))
  intro v
  rw [law,add_halves,h]

theorem modeStep (j : Fin 6) (x : ℝ) : R (π/9) (C j x) = step (C j x) := by
  rw [mode]
  funext i
  unfold step C
  by_cases h : i.val+1 < 18
  · rw [show θ (nextSlot i).val + x = θ i.val + (x+π/9) by
          unfold θ nextSlot
          simp only [Nat.mod_eq_of_lt h,Nat.cast_add,Nat.cast_one]
          ring]
  · have a : i.val = 17 := by omega
    have b : (nextSlot i).val = 0 := by simp [nextSlot,a]
    rw [a,b,show θ 17 + (x+π/9) = θ 0 + x + 2*π by norm_num [θ]; ring,
      mul_add, Real.cos_add_nat_mul_two_pi]

def S : V →ₗ[ℝ] V where
  toFun := step
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onSpan (v : V)
    (h : v ∈ Submodule.span ℝ (Set.range (fun p : Fin 6 × ℝ => C p.1 p.2))) :
    R (π/9) v = step v := by
  change L (π/9) v = S v
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨p,rfl⟩ := hv
    exact modeStep p.1 p.2
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,a,b]
  | smul _ _ _ a => rw [map_smul,map_smul,a]

open NativeSlotAllAngles

theorem stepDot (v w : V) : dot (step v) (step w) = dot v w := by
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin 18)) (fun i => v i * w i)

theorem observed (v w : V)
    (h : w ∈ Submodule.span ℝ (Set.range (fun p : Fin 6 × ℝ => C p.1 p.2))) :
    dot (R (π/9) v) (step w) = dot (step v) (step w) := by
  rw [stepDot,← onSpan w h,NativeSlotPhaseAction.invariant]

theorem readout (v : V) (j : Fin 6) (x : ℝ) :
    dot (R (π/9) v) (C j x) = dot (step v) (C j x) := by
  have e : step (C j (x-π/9)) = C j x := by
    rw [← modeStep,mode,sub_add_cancel]
  rw [← e]
  apply observed
  exact Submodule.subset_span ⟨(j,x-π/9),rfl⟩

#print axioms readout
#print axioms onSpan
#print axioms modeStep
#print axioms impossible
end
end NativeSlotCycle
