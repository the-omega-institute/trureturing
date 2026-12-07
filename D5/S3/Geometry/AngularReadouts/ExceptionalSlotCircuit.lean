/- GID: D5/S3/Geometry/AngularReadouts/ExceptionalSlotCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExceptionalSlotCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With k exceptional windows the emitted shared circuit groups visible assignments by attainable joint residue sets and tests all exceptional targets on one joint vector. -/
import D5.S3.Geometry.AngularReadouts.ExceptionalSlotWindows
import D5.S3.Geometry.AngularReadouts.LaminarSlotGates

namespace D5.S3.Geometry.AngularReadouts.ExceptionalSlotCircuit
open IntervalTape FreeSlotPolynomial PartialSlotFeasibility LaminarSlotWindows LaminarSlotPolynomial
open LaminarSlotCircuit LaminarSlotGates ExceptionalSlotWindows MvPolynomial
set_option autoImplicit false
variable {k : ℕ}

abbrev StateSet (k : ℕ) := Finset (Summary k)
def capacity (k : ℕ) := 2^(9^(k+1))
theorem state_count (k : ℕ) : Fintype.card (StateSet k)=capacity k := by
  exact (Fintype.card_finset (α:=Summary k)).trans (congrArg (2^·) (summary_count k))

private def joinStates (ws : List Window) (a b : ℕ) (x y : StateSet k) :=
  (Finset.image₂ (·+·) x y).filter (fun u => whole ws a b u.1=true)

def tree (ws : List Window) (ex : Fin k → Window) (a len : ℕ) : Routed (Summary k) len :=
  match len with
  | 0 => .empty
  | 1 => .leaf (fun s => ((digits (some s)).image (contribution ex a)).filter (fun u => whole ws a (a+1) u.1=true))
  | j+2 =>
    let b := a+(j+2)
    let m := divider ws a b
    have hm : a < m ∧ m < b := bounds ws (by dsimp [b]; omega)
    have len : m-a+(b-m)=j+2 := by dsimp [b] at hm ⊢; omega
    len ▸ Routed.fork (tree ws ex a (m-a)) (tree ws ex m (b-m)) (joinStates ws a b)
termination_by len
decreasing_by all_goals dsimp [m,b] at hm; omega

theorem route (mask : ℕ → Option Name) (ws : List Window) (ex : Fin k → Window) (a n : ℕ)
    (s : Fin n → Name) (h : ∀ i : Fin n, mask (a+i.val)=some (s i)) :
    key (tree ws ex a n) s = ExceptionalSlotWindows.values mask ws ex a n := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    cases n with
    | zero => rw [tree,ExceptionalSlotWindows.values,key]
    | succ n =>
      cases n with
      | zero =>
        rw [tree,ExceptionalSlotWindows.values,key]
        rw [show mask a=some (s 0) from by simpa using h 0]
      | succ j =>
        let b := a+(j+2)
        let m := divider ws a b
        have hm : a < m ∧ m < b := bounds ws (by dsimp [b]; omega)
        rw [tree,key_cast,key,ExceptionalSlotWindows.values,joinStates]
        congr 2
        · apply ih (m-a) (by dsimp [b] at hm; omega)
          intro i
          exact h ⟨i.val,by have := i.isLt; dsimp [b] at hm; omega⟩
        · apply ih (b-m) (by dsimp [b] at hm; omega)
          intro i
          let idx : Fin (j+2) := ⟨(m-a)+i.val,by have := i.isLt; dsimp [b] at hm; omega⟩
          change mask (m+i.val)=some (s idx)
          rw [show m+i.val=a+((m-a)+i.val) by omega]; exact h idx

def keep (ex : Fin k → Window) (z : StateSet k) : Bool := decide (∃ u ∈ z, meetsTargets ex u=true)

def build (n : ℕ) (ws : List Window) (ex : Fin k → Window) : Option (Network (Summary k) n) :=
  if inputs n (ws++List.ofFn ex) then some (emit (tree ws ex 0 n)) else none

def roots {n : ℕ} (ex : Fin k → Window) (net : Network (Summary k) n) :=
  (outputs net).filter (fun z => keep ex z=true)

def run {R : Type*} [CommSemiring R] {n : ℕ} (ex : Fin k → Window)
    (net : Option (Network (Summary k) n)) (v : Fin n → Name → R) :=
  net.elim 0 (fun t => ∑ z ∈ roots ex t, read t v z)

private theorem routed_sum {R : Type*} [CommSemiring R] {n : ℕ} (t : Routed (Summary k) n)
    (ex : Fin k → Window) (v : Fin n → Name → R) :
    (∑ z ∈ roots ex (emit t), read (emit t) v z) =
    ∑ s : Fin n → Name, if keep ex (key t s) then (∏ i, v i (s i)) else 0 := by
  classical
  rw [roots,Finset.sum_filter]
  have expanded : (∑ z ∈ outputs (emit t), if keep ex z=true then read (emit t) v z else 0) =
      ∑ z : StateSet k, if keep ex z=true then read (emit t) v z else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz; simp [absent _ v z hz]
  rw [expanded]
  simp_rw [read_emit,distribution]
  simpa [mul_ite] using collect (key t) (fun s => ∏ i, v i (s i)) (fun z => if keep ex z then (1:R) else 0)

theorem polynomial (n : ℕ) (ws : List Window) (ex : Fin k → Window)
    (lam : Laminar ws) (fit : ∀ w ∈ ws++List.ofFn ex, Fits n w) :
    run ex (build n ws ex) (fun i s => X (i,s)) = unrestricted n (ws++List.ofFn ex) := by
  classical
  let test (s : Fin n → Name) := ExceptionalSlotWindows.accepts (pinned s) ws ex
  have spec (s : Fin n → Name) : test s=true ↔ feasible (fun i => some (s i)) (ws++List.ofFn ex) := by
    unfold test; rw [ExceptionalSlotWindows.correct,pinned_feasible]
    exact ⟨fun h => h.2.2,fun h => ⟨lam,by simpa [pinned] using fit,h⟩⟩
  rw [visible_of_test n _ test spec]
  have eq (s : Fin n → Name) : test s = (inputs n (ws++List.ofFn ex) && keep ex (key (tree ws ex 0 n) s)) := by
    rw [route (fun i => (pinned s).getD i none) ws ex 0 n s (pinned_read s)]
    simp [test,ExceptionalSlotWindows.accepts,pinned,lam,keep]
  simp_rw [eq]
  unfold build
  split
  · rename_i h
    simp only [h,Bool.true_and,run,Option.elim_some,routed_sum]
  · rename_i h
    simp [run,Bool.eq_false_iff.mpr h]

def gateCount {n : ℕ} (ex : Fin k → Window) (net : Option (Network (Summary k) n)) :=
  net.elim 0 (fun t => innerGates t+(roots ex t).card)

private theorem outputs_bound {n : ℕ} (net : Network (Summary k) n) : (outputs net).card ≤ capacity k :=
  (Finset.card_le_univ _).trans_eq (state_count k)

local instance (j : ℕ) : DecidableEq (StateSet j) := inferInstanceAs (DecidableEq (Finset (Summary j)))

private theorem pair_bound {i j : ℕ} (l : Network (Summary k) i) (r : Network (Summary k) j)
    (f : StateSet k → StateSet k → StateSet k) :
    ((outputs l ×ˢ outputs r).image (fun p : StateSet k × StateSet k => (p,f p.1 p.2))).card ≤ (capacity k)^2 := by
  apply Finset.card_image_le.trans
  rw [Finset.card_product,pow_two]; exact Nat.mul_le_mul (outputs_bound _) (outputs_bound _)

private theorem inner_size (ws : List Window) (ex : Fin k → Window) (a n : ℕ) :
    innerGates (emit (tree ws ex a n)) ≤ 36*n+(2*(capacity k)^2)*(n-1) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    cases n with
    | zero => simp [tree,emit,innerGates]
    | succ n =>
      cases n with
      | zero =>
        rw [tree,emit,innerGates]; exact Finset.card_image_le.trans (by simp [names])
      | succ j =>
        let b := a+(j+2)
        let m := divider ws a b
        have hm : a < m ∧ m < b := bounds ws (by dsimp [b]; omega)
        have len : m-a+(b-m)=j+2 := by dsimp [b] at hm ⊢; omega
        have len' : (m-a-1)+(b-m-1)+1=j+2-1 := by omega
        have cast_size {i n : ℕ} (eq : i=n) (t : Routed (Summary k) i) :
            innerGates (emit (eq ▸ t : Routed (Summary k) n))=innerGates (emit t) := by subst n; rfl
        rw [tree,cast_size,emit,innerGates]
        have L := ih (m-a) (by dsimp [b] at hm; omega) a
        have R := ih (b-m) (by dsimp [b] at hm; omega) m
        apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add L R) (Nat.mul_le_mul_left 2
          (pair_bound (emit (tree ws ex a (m-a))) (emit (tree ws ex m (b-m))) (joinStates ws a b))))
        calc
          _ = 36*((m-a)+(b-m)) + (2*(capacity k)^2)*((m-a-1)+(b-m-1)+1) := by ring
          _ ≤ _ := by rw [len,len']

theorem size (n : ℕ) (ws : List Window) (ex : Fin k → Window) :
    gateCount ex (build n ws ex) ≤ 36*n+2*(capacity k)^2*(n-1)+capacity k := by
  unfold build
  split
  · apply Nat.add_le_add (inner_size ws ex 0 n)
    exact (Finset.card_filter_le ..).trans (outputs_bound _)
  · exact Nat.zero_le _

def formalDegree {n : ℕ} (ex : Fin k → Window) (net : Option (Network (Summary k) n)) :=
  net.elim 0 (fun t => (roots ex t).sup (wireDegree t))

theorem degree {n : ℕ} (ex : Fin k → Window) (net : Option (Network (Summary k) n)) :
    formalDegree ex net ≤ n := by
  cases net with
  | none => exact Nat.zero_le _
  | some t => exact Finset.sup_le (fun z _ => wire_bound t z)

end D5.S3.Geometry.AngularReadouts.ExceptionalSlotCircuit
