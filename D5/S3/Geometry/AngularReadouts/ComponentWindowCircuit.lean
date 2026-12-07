/- GID: D5/S3/Geometry/AngularReadouts/ComponentWindowCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ComponentWindowCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weighted circuit on compressed component states computes the native visible polynomial with gate count determined by touched component counts. -/
import D5.S3.Geometry.AngularReadouts.ComponentWindowSweep
import D5.S3.Geometry.AngularReadouts.ActiveWindowCircuit

namespace D5.S3.Geometry.AngularReadouts.ComponentWindowCircuit
open ComponentWindowSweep IntervalTape LaminarSlotWindows FreeSlotPolynomial MvPolynomial
set_option autoImplicit false
variable {R : Type} [CommSemiring R]

def wires (ws : List Window) (t : ℕ) (u : Packet ws t) : (l : ℕ) → (Fin l → Name → R) → R
  | 0,_ => if u.Nonempty then 1 else 0
  | l+1,v => ∑ x : Name, v 0 x * wires ws (t+1) (advance ws t (some x) u) l (fun i => v i.succ)

private theorem same_prefix (ws : List Window) (a b : ℕ → Option Name) (t : ℕ)
    (eq : ∀ i<t, a i=b i) : reached ws a t=reached ws b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [reached,reached,eq t (Nat.lt_succ_self t),ih (fun i h => eq i (by omega))]

/-- Source states reachable under one prefix remain reachable after fixing the next slot. -/
theorem simulation (ws : List Window) (mask : ℕ → Option Name) (t len : ℕ) (v : Fin len → Name → R) :
    wires ws t (reached ws mask t) len v =
      ActiveWindowCircuit.wires ws t (ActiveWindowStarts.reached ws mask t) len v := by
  induction len generalizing mask t with
  | zero => simp [wires,ActiveWindowCircuit.wires,exact_state]
  | succ l ih =>
    simp only [wires,ActiveWindowCircuit.wires]
    apply Finset.sum_congr rfl
    intro x _
    let next := Function.update mask t (some x)
    have atFrame : next t=some x := by simp [next]
    have same := same_prefix ws next mask t (fun i h => Function.update_of_ne (Nat.ne_of_lt h) ..)
    have original : ActiveWindowStarts.reached ws next t=ActiveWindowStarts.reached ws mask t := by
      have h := congrArg (Finset.image decode) same
      simpa only [exact_state,restored] using h
    have tail := ih next (t+1) (fun i => v i.succ)
    simpa only [reached,ActiveWindowStarts.reached,same,original,atFrame,ActiveWindowCircuit.child]
      using congrArg (v 0 x * ·) tail

def output (n : ℕ) (ws : List Window) (v : Fin n → Name → R) :=
  if inputs n ws then wires ws 0 (reached ws (fun _ => none) 0) n v else 0

theorem polynomial (n : ℕ) (ws : List Window) (fit : ∀ w ∈ ws, Fits n w) :
    output n ws (fun i x => X (i,x)) = unrestricted n ws := by
  rw [←ActiveWindowCircuit.polynomial n ws fit]
  simp only [output,ActiveWindowCircuit.output,simulation,ActiveWindowStarts.reached]

def gateCount (n : ℕ) (ws : List Window) :=
  ∑ t : Fin n, 2 * Fintype.card (Packet ws t.val × Name)

theorem size (n b : ℕ) (ws : List Window) (bound : ∀ i : Fin n, (roots ws i.val).card ≤ b) :
    gateCount n ws ≤ 72*n*2^(9^b) := by
  unfold gateCount
  calc
    _ ≤ ∑ _ : Fin n, 72*2^(9^b) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Fintype.card_prod,card,names]
      have le : 2^(9^(roots ws i.val).card) ≤ 2^(9^b) :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (bound i))
      omega
    _ = _ := by simp; ring

end D5.S3.Geometry.AngularReadouts.ComponentWindowCircuit
