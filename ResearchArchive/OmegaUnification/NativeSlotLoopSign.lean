import NativeSlotArcTransport
namespace NativeSlotLoopSign
open Real Filter NativeSlotArcTransport NativeSlotLocalGap NativeSlotSymmetry NativeSlotFrame
open scoped Topology
noncomputable section

theorem shift (t : ℝ) : arc (t+π) = dil (-1) (arc t) := by
  simp [arc,dil,cos_add_pi,sin_add_pi]

theorem closed (t : ℝ) (i j k l : Fin 8) :
    proj (arc (t+π)) i j k l = proj (arc t) i j k l := by
  unfold proj
  rw [unit,unit,shift,dilGate,dilGate]
  simp [dot,dil]

theorem reverseRead (t : ℝ) (z : H) (i j : Fin 8) :
    NativeSlotFrame.read (arc (t+π)) z i j = -NativeSlotFrame.read (arc t) z i j := by
  unfold NativeSlotFrame.read
  rw [shift,dilGate]
  unfold dot dil
  ring

theorem parity (m : ℕ) (z : H) (i j : Fin 8) :
    NativeSlotFrame.read (arc (m*π)) z i j =
    (-1:ℝ)^m*NativeSlotFrame.read (arc 0) z i j := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,reverseRead,ih,pow_succ]
    ring

theorem loopLimit (m : ℕ) (z : H) (i j : Fin 8) :
    Tendsto (fun n : ℕ => walk (m*π/n) z n i j) atTop
      (𝓝 ((-1:ℝ)^m*NativeSlotFrame.read (arc 0) z i j)) := by
  rw [← parity]
  exact arcLimit _ _ _ _

#print axioms closed
#print axioms loopLimit
end
end NativeSlotLoopSign
