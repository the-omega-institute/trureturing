/- GID: D5/S3/Geometry/AngularReadouts/ActiveWindowCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ActiveWindowCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A layered sum-product circuit indexed by subsets of the active-start residues computes each feasible visible record once with an explicit gate bound. -/
import D5.S3.Geometry.AngularReadouts.ActiveWindowStarts
import D5.S3.Geometry.AngularReadouts.LaminarSlotPolynomial

namespace D5.S3.Geometry.AngularReadouts.ActiveWindowCircuit
open ActiveWindowStarts IntervalTape FreeSlotPolynomial LaminarSlotWindows LaminarSlotPolynomial
open UnrestrictedSlotWindows MvPolynomial
set_option autoImplicit false

/-- Each source and visible name specifies a product gate and its input to the source sum. -/
abbrev Edge (ws : List Window) (t : ℕ) := State ws t × Name
def child (ws : List Window) (t : ℕ) (e : Edge ws t) := advance ws t (some e.2) e.1

def follows (ws : List Window) (t : ℕ) (u : State ws t) :
    (len : ℕ) → (Fin len → Name) → Bool
  | 0,_ => decide u.Nonempty
  | l+1,s => follows ws (t+1) (child ws t (u,s 0)) l (fun i => s i.succ)

private theorem suffix (ws : List Window) (s : ℕ → Name) (t len : ℕ) :
    follows ws t (reached ws (fun j => some (s j)) t) len (fun i => s (t+i.val)) =
      decide (reached ws (fun j => some (s j)) (t+len)).Nonempty := by
  induction len generalizing t with
  | zero => rfl
  | succ l ih =>
    calc
      _ = decide (reached ws (fun j => some (s j)) ((t+1)+l)).Nonempty := by
        simpa only [follows,child,Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.succ_add,Nat.add_succ,reached]
          using ih (t+1)
      _ = _ := congrArg (fun k => decide (reached ws (fun j => some (s j)) k).Nonempty) (by omega)

def test {n : ℕ} (ws : List Window) (s : Fin n → Name) :=
  inputs n ws && follows ws 0 {fun _ => 0} n s

theorem test_correct {n : ℕ} (ws : List Window) (fit : ∀ w ∈ ws, Fits n w) (s : Fin n → Name) :
    test ws s=true ↔ PartialSlotFeasibility.feasible (fun i => some (s i)) ws := by
  let word (i : ℕ) : Name := if h : i<n then s ⟨i,h⟩ else ⟨(0,0),by decide⟩
  have suffixEq := suffix ws word 0 n
  have atFrame : (fun i : Fin n => word (0+i.val))=s := by funext i; simp [word,i.isLt]
  rw [atFrame] at suffixEq
  have terminal := congrArg (fun k => decide (reached ws (fun j => some (word j)) k).Nonempty) (Nat.zero_add n)
  have congrMask (t : ℕ) (ht : t≤n) :
      reached ws (fun i => some (word i)) t = reached ws (fun i => (pinned s).getD i none) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t<n := by omega
      have eq : (pinned s).getD t none=some (word t) := by
        simp [pinned,Array.getD,word,lt]
      simp only [reached,ih (by omega),eq]
  have size : (pinned s).size=n := by simp [pinned]
  have same : test ws s = ActiveWindowStarts.accepts (pinned s) ws := by
    unfold test ActiveWindowStarts.accepts
    rw [size,←congrMask n le_rfl,←suffixEq.trans terminal]
    rfl
  rw [same,ActiveWindowStarts.correct,pinned_feasible]
  exact and_iff_right (by simpa only [size] using fit)

variable {R : Type} [CommSemiring R]

/-- Wires in one layer read only wires of the next layer. Equal child states share a wire. -/
def wires (ws : List Window) (t : ℕ) (u : State ws t) :
    (len : ℕ) → (Fin len → Name → R) → R
  | 0,_ => if u.Nonempty then 1 else 0
  | l+1,v => ∑ x : Name, v 0 x * wires ws (t+1) (child ws t (u,x)) l (fun i => v i.succ)

theorem expansion (ws : List Window) (t : ℕ) (u : State ws t) (len : ℕ) (v : Fin len → Name → R) :
    wires ws t u len v = ∑ s : Fin len → Name, if follows ws t u len s then ∏ i, v i (s i) else 0 := by
  induction len generalizing t with
  | zero => simp [wires,follows]
  | succ l ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (l+1) => Name)).sum_comp,Fintype.sum_prod_type]
    simp only [wires,ih,Finset.mul_sum,follows,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,
      Fin.prod_univ_succ,mul_ite,mul_zero]

def output (n : ℕ) (ws : List Window) (v : Fin n → Name → R) :=
  if inputs n ws then wires ws 0 {fun _ => 0} n v else 0

theorem polynomial (n : ℕ) (ws : List Window) (fit : ∀ w ∈ ws, Fits n w) :
    output n ws (fun i x => X (i,x)) = unrestricted n ws := by
  rw [LaminarSlotPolynomial.visible_of_test n ws (test ws) (test_correct ws fit)]
  by_cases h : inputs n ws=true <;> simp [output,expansion,test,h]

/-- Syntactic degree at a wire, with variable inputs of degree one and terminal constants of degree zero. -/
def formalDegree (ws : List Window) (t : ℕ) (u : State ws t) : ℕ → ℕ
  | 0 => 0
  | l+1 => Finset.univ.sup fun x : Name => 1 + formalDegree ws (t+1) (child ws t (u,x)) l

theorem degree (ws : List Window) (t : ℕ) (u : State ws t) (len : ℕ) :
    formalDegree ws t u len ≤ len := by
  induction len generalizing t with
  | zero => rfl
  | succ l ih =>
    apply Finset.sup_le
    intro x _
    exact (Nat.add_le_add_left (ih _ _) 1).trans_eq (Nat.add_comm ..)

/-- Binary arithmetic gates including one addition from zero per term. Inputs and constants are shared. -/
def gateCount (n : ℕ) (ws : List Window) := ∑ i : Fin n, 2 * Fintype.card (Edge ws i.val)

theorem size (n h : ℕ) (ws : List Window) (bound : ∀ i : Fin n, (starts ws i.val).card ≤ h) :
    gateCount n ws ≤ 72*n*2^(9^h) := by
  unfold gateCount
  have each (i : Fin n) : 2*Fintype.card (Edge ws i.val) ≤ 72*2^(9^h) := by
    simp only [Edge,Fintype.card_prod,ActiveWindowStarts.state_count,names]
    have le : 2^(9^(starts ws i.val).card) ≤ 2^(9^h) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (bound i))
    omega
  calc
    _ ≤ ∑ _ : Fin n, 72*2^(9^h) := Finset.sum_le_sum (fun i _ => each i)
    _ = _ := by simp; ring

end D5.S3.Geometry.AngularReadouts.ActiveWindowCircuit
