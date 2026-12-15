import NativeSlotTwoAxes
import NativeSlotScalarCode
namespace NativeSlotOneAxis
open Real NativeSlotCycle NativeSlotHeightLaw NativeSlotProjectedCorner
open NativeSlotDirectional NativeSlotIsolatedHit NativeSlotScalarCode
noncomputable section

theorem affine (y h c : ℝ) (hc : c ≤ 0) :
    scan y h c = scan y h 0 - c * projected y h := by
  unfold scan projected
  rw [← mul_div_assoc,← sub_div,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have l : (0:ℝ) ≤ i.val := by positivity
  rw [sub_zero,abs_of_nonneg l,abs_of_nonneg (sub_nonneg.mpr (hc.trans l))]
  ring

def bad (m : Fin 18 → ℕ) :=
  model m 0 / ((∑ i : Fin 18, atom (log (m i))*alt i)/18)

theorem code (y h : ℝ) : scan y h 0 / projected y h ∈ Set.range bad := by
  have r (s : ℝ) : ∃ n : ℕ, atom s = atom (log n) := by
    by_cases e : exp s = (⌊exp s⌋₊ : ℝ)
    · exact ⟨⌊exp s⌋₊,by rw [← e,log_exp]⟩
    refine ⟨1,?_⟩
    simp [atom,mass,e]
  choose n hn using r
  refine ⟨fun i => n (y+i.val*h),?_⟩
  simp only [bad,model,scan,projected,Fin.val_zero,Nat.cast_zero]
  congr 2 <;> apply Finset.sum_congr rfl <;> intro i _ <;> rw [← hn]

theorem axis (rh : RiemannHypothesis) (c : ℝ) (hc : c < 0) (ok : c ∉ Set.range bad)
    (y h : ℝ) (p : 0 < y) (q : 0 < h) :
    DifferentiableAt ℝ (fun t => full (y-c*t) (h+t)) 0 ↔ ∀ i, ¬ Hit y h i := by
  have test (d : ℝ) :
      DifferentiableAt ℝ (fun t => full (y-d*t) (h+t)) 0 ↔ scan y h d = 0 := by
    obtain ⟨l,a,b⟩ := measure rh y h d p q
    constructor
    · intro g
      have e := (a.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
        (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _))
      have f := (b.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
        (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))
      linarith
    intro z
    rw [z,add_zero] at b
    have r := a.union b
    rw [Set.Iic_union_Ici,hasDerivWithinAt_univ] at r
    exact r.differentiableAt
  have zero := test 0
  simp only [zero_mul,sub_zero] at zero
  rw [test,affine y h c hc.le,← NativeSlotTwoAxes.axes rh y h p q,criterion rh y h p q.le,zero]
  constructor
  · intro e
    have z : projected y h = 0 := by
      by_contra ne
      exact ok ((div_eq_iff ne |>.mpr (sub_eq_zero.mp e)) ▸ code y h)
    exact ⟨z,by rw [z,mul_zero,sub_zero] at e; exact e⟩
  rintro ⟨a,b⟩
  rw [a,b,mul_zero,sub_zero]

theorem existsAxis (rh : RiemannHypothesis) :
    ∃ c : ℝ, c < 0 ∧ ∀ y h : ℝ, 0 < y → 0 < h →
      (DifferentiableAt ℝ (fun t => full (y-c*t) (h+t)) 0 ↔ ∀ i, ¬ Hit y h i) := by
  have ex : ∃ t : ℝ, t ∉ Set.range (fun m => log (-bad m)) := by
    by_contra! no
    exact Cardinal.not_countable_real ((Set.countable_range _).mono (fun x _ => no x))
  obtain ⟨t,ht⟩ := ex
  have c := neg_neg_of_pos (exp_pos t)
  refine ⟨_,c,axis rh _ c ?_⟩
  rintro ⟨m,e⟩
  exact ht ⟨m,by change log (-bad m) = t; rw [e,neg_neg,log_exp]⟩

#print axioms axis
#print axioms existsAxis
end
end NativeSlotOneAxis
