import NativeSlotRational
open scoped Quaternion
namespace NativeSlotFiber
open NativeSlotRational
noncomputable section

def image (q : ℍ[ℚ]) : ℝ × ℝ × ℝ :=
  (axisQ q,↑(2*(q.imI*q.imJ+q.re*q.imK)),↑(2*(q.imI*q.imK-q.re*q.imJ)))

def arc (t : ℝ) : ℝ × ℝ × ℝ :=
  (1-2*t,0,-2*Real.sqrt (1-t)*Real.sqrt t)

theorem projected (t : ℝ) :
    (∃ w, image (evalQ w) = arc t) ↔ t = 0 ∨ t = 1/2 ∨ t = 1 := by
  constructor
  · rintro ⟨w,h⟩
    exact (endpoint t).mp ⟨w,congrArg Prod.fst h⟩
  · rintro (rfl|rfl|rfl)
    · refine ⟨[],?_⟩
      norm_num [evalQ,image,axisQ,arc]
    · refine ⟨[2],?_⟩
      rw [words,show NativeSlotGate.run ([(2 : Gate)].map pair) = (1,-1,1,1) by decide]
      norm_num [decode,image,axisQ,arc]
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    · refine ⟨[6],?_⟩
      rw [words,show NativeSlotGate.run ([(6 : Gate)].map pair) = (0,0,2,0) by decide]
      norm_num [decode,image,axisQ,arc]

theorem exclusion (w : List Gate) (h : (evalQ w).imI = 0) :
    (evalQ w).re = 0 ∨ (evalQ w).imJ = 0 := by
  have check : ∀ q ∈ NativeSlotGate.units, q.2.1 = 0 → q.1 = 0 ∨ q.2.2.1 = 0 := by decide +kernel
  rw [words] at h ⊢
  have b := check _ (NativeSlotGate.invariant (w.map pair))
  generalize NativeSlotGate.run (w.map pair) = q at h b ⊢
  rcases q with ⟨a,i,j,k⟩
  simp [decode] at h ⊢
  exact b h

def onLift (q : ℍ[ℚ]) (t : ℝ) :=
  (q.re : ℝ) = Real.sqrt (1-t) ∧ q.imI = 0 ∧ (q.imJ : ℝ) = Real.sqrt t ∧ q.imK = 0

theorem lifted (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∃ w, onLift (evalQ w) t) ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨w,a,b,c,_⟩
    rcases exclusion w b with h|h
    · right
      rw [h,Rat.cast_zero] at a
      have p := Real.sq_sqrt (sub_nonneg.mpr ht.2)
      rw [← a] at p
      linarith
    · left
      rw [h,Rat.cast_zero] at c
      have p := Real.sq_sqrt ht.1
      rw [← c] at p
      linarith
  · rintro (rfl|rfl)
    · exact ⟨[],by norm_num [evalQ,onLift]⟩
    · refine ⟨[6],?_⟩
      rw [words,show NativeSlotGate.run ([(6 : Gate)].map pair) = (0,0,2,0) by decide]
      norm_num [decode,onLift]

#print axioms projected
#print axioms exclusion
#print axioms lifted
end
end NativeSlotFiber
