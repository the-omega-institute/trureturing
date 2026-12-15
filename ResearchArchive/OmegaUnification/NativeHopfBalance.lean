import NativeHopfIndependent
namespace NativeHopfBalance
open NativeWords NativeHopfMoving NativeHopfIndependent Filter
noncomputable section

theorem sub_arc (x y : ℝ) : circular (x-y) ≤ circular x + circular y := by
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_ciInf
  intro k
  have e := lip (x-y+256*(k:ℝ)) x
  rw [circular_shift,show x-y+256*(k:ℝ)-x = -(y-256*(k:ℝ)) by ring,abs_neg] at e
  linarith

theorem add_arc (x y : ℝ) : circular (x+y) ≤ circular x + circular y := by
  rw [add_comm (circular x), ← sub_le_iff_le_add]
  apply le_ciInf
  intro k
  have e := lip (x+y+256*((-k:ℤ):ℝ)) x
  rw [circular_shift,Int.cast_neg,show x+y+256*(-(k:ℝ))-x = y-256*(k:ℝ) by ring] at e
  linarith

theorem combine (f g u : ℕ → ℝ) (h : ∀ n, circular (u n) ≤ circular (f n)+circular (g n))
    (a : rate f) (b : rate g) : rate u := by
  obtain ⟨C,c,hc⟩ := a
  obtain ⟨D,d,hd⟩ := b
  refine ⟨C+D,add_nonneg c d,?_⟩
  filter_upwards [hc,hd] with n p q
  rw [add_mul]
  exact (h n).trans (add_le_add p q)

theorem balance (S : Finset ℕ) (A B D : ℕ → Finset ℕ)
    (h : ∀ᶠ n in atTop, ok (A n) n ∧ ok (B n) (2*n) ∧ ok (D n) (4*n)) :
    let f := fun n => mixed S (A n) (B n) (D n) n
    let g := fun n => bias S (A n) (B n) (D n)
    (RiemannHypothesis → (rate f ↔ rate g)) ∧
    (rate g → (rate f ↔ RiemannHypothesis)) ∧
    (rate f → (rate g ↔ RiemannHypothesis)) := by
  intro f g
  have eq : rate (fun n => f n + g n) ↔ RiemannHypothesis := corrected S A B D h
  have ab (a : rate f) (b : rate g) : RiemannHypothesis :=
    eq.mp (combine f g _ (fun n => add_arc _ _) a b)
  have rb (r : RiemannHypothesis) (b : rate g) : rate f := by
    apply combine _ _ _ _ (eq.mpr r) b
    intro n
    simpa only [add_sub_cancel_right] using sub_arc (f n+g n) (g n)
  have ra (r : RiemannHypothesis) (a : rate f) : rate g := by
    apply combine _ _ _ _ (eq.mpr r) a
    intro n
    simpa only [add_sub_cancel_left] using sub_arc (f n+g n) (f n)
  exact ⟨fun r => ⟨ra r,rb r⟩,fun b => ⟨fun a => ab a b,fun r => rb r b⟩,
    fun a => ⟨ab a,fun r => ra r a⟩⟩

#print axioms balance
end
end NativeHopfBalance
