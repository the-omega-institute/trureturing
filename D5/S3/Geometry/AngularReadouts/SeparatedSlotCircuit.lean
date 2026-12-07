/- GID: D5/S3/Geometry/AngularReadouts/SeparatedSlotCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SeparatedSlotCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Splitting at all clear cuts emits a product of local visible circuits, with size controlled by the largest local exception count. -/
import D5.S3.Geometry.AngularReadouts.SeparatedSlotWindows

namespace D5.S3.Geometry.AngularReadouts.SeparatedSlotCircuit
open IntervalTape FreeSlotPolynomial PartialSlotFeasibility SeparatedSlotWindows MvPolynomial
set_option autoImplicit false

/-- Leaf certificates say every strictly interior cut has a window crossing it. -/
inductive Blocks : ℕ → List Window → Type
  | leaf {n ws} (uncut : ∀ i : Fin (n-1), clear (i.val+1) ws ≠ true) : Blocks n ws
  | fork {c n ws} (lc : 0<c) (rn : 0<n) (cut : clear c ws=true)
      (l : Blocks c (left c ws)) (r : Blocks n (right c ws)) : Blocks (c+n) ws

def split (n : ℕ) (ws : List Window) : Blocks n ws :=
  match found : (List.finRange (n-1)).find? (fun i => clear (i.val+1) ws) with
  | none => .leaf (fun i => (List.find?_eq_none.mp found) i (List.mem_finRange i))
  | some i =>
    let c := i.val+1
    have inside : c<n := by have := i.isLt; dsimp [c]; omega
    have positive : 0<c := Nat.zero_lt_succ _
    have len : c+(n-c)=n := by omega
    len ▸ Blocks.fork positive (by omega : 0<n-c) (List.find?_some (p:=fun j : Fin (n-1) => clear (j.val+1) ws) found)
      (split c (left c ws)) (split (n-c) (right c ws))
termination_by n
decreasing_by all_goals omega

def decideBlocks {n ws} (p : Blocks n ws) (mask : Fin n → Option Name) : Bool :=
  match p with
  | .leaf _ => UnmarkedSlotWindows.accepts (Array.ofFn mask) ws
  | @Blocks.fork c m _ _ _ _ l r =>
    decideBlocks l (fun i => mask (Fin.castAdd m i)) && decideBlocks r (fun i => mask (Fin.natAdd c i))

private theorem feasible_cast {m n : ℕ} (size : m=n) (mask : Fin n → Option Name) (ws : List Window) :
    feasible (fun i => mask (i.cast size)) ws ↔ feasible mask ws := by subst m; rfl

theorem decision {n ws} (p : Blocks n ws) (mask : Fin n → Option Name) (fit : ∀ w ∈ ws, Fits n w) :
    decideBlocks p mask=true ↔ feasible mask ws := by
  induction p with
  | @leaf len wins _ =>
    rw [decideBlocks,UnmarkedSlotWindows.correct]
    simp
    have eq := feasible_cast (Array.size_ofFn (f:=mask)) mask wins
    exact ⟨fun h => eq.mp h.2,fun h => ⟨fit,eq.mpr h⟩⟩
  | fork _ _ cut l r ih jh =>
    rw [decideBlocks,Bool.and_eq_true,feasible_cut mask _ cut fit,ih _ (fits_left fit),jh _ (fits_right fit)]

def accepts (mask : Array (Option Name)) (ws : List Window) : Bool :=
  ws.all (fun w => decide (w.first ≤ w.last ∧ w.last ≤ mask.size)) &&
    decideBlocks (split mask.size ws) (fun i => mask[i])

theorem correct (mask : Array (Option Name)) (ws : List Window) :
    accepts mask ws=true ↔ (∀ w ∈ ws, Fits mask.size w) ∧ feasible (fun i : Fin mask.size => mask[i]) ws := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Fits]
  exact and_congr_right (fun h => decision _ _ h)

/-- Circuits contain their built local networks. A fork needs exactly one multiplication gate. -/
inductive Circuit : ℕ → Type
  | atom {n} (net : UnmarkedSlotWindows.Circuit n) : Circuit n
  | mul {n m} (l : Circuit n) (r : Circuit m) : Circuit (n+m)

def emit {n ws} (p : Blocks n ws) : Circuit n :=
  match p with
  | .leaf _ => .atom (UnmarkedSlotWindows.build n ws)
  | .fork _ _ _ l r => .mul (emit l) (emit r)

def run {R : Type*} [CommSemiring R] {n} (c : Circuit n) (v : Fin n → Name → R) : R :=
  match c with
  | .atom a => UnmarkedSlotWindows.run a v
  | @Circuit.mul k m l r => run l (fun i => v (Fin.castAdd m i)) * run r (fun i => v (Fin.natAdd k i))

private theorem map_read {G R S : Type} [Zero G] [DecidableEq G] [CommSemiring R] [CommSemiring S]
    (h : R →+* S) {n} (net : LaminarSlotGates.Network G n) (v : Fin n → Name → R) (z : Finset G) :
    h (LaminarSlotGates.read net v z)=LaminarSlotGates.read net (fun i s => h (v i s)) z := by
  induction net generalizing z with
  | empty => simp [LaminarSlotGates.read,apply_ite h]
  | leaf es => simp [LaminarSlotGates.read,apply_ite h]
  | fork l r es ih jh => simp [LaminarSlotGates.read,apply_ite h,ih,jh]

private theorem map_run {R S : Type} [CommSemiring R] [CommSemiring S] (h : R →+* S)
    {n} (c : Circuit n) (v : Fin n → Name → R) :
    h (run c v)=run c (fun i s => h (v i s)) := by
  induction c with
  | atom a =>
    obtain ⟨ex,net⟩ := a
    cases net <;> simp [run,UnmarkedSlotWindows.run,ExceptionalSlotCircuit.run,map_read]
  | mul l r ih jh => simp [run,ih,jh]

theorem polynomial {n ws} (p : Blocks n ws) (fit : ∀ w ∈ ws, Fits n w) :
    run (emit p) (fun i s => X (i,s)) = unrestricted n ws := by
  induction p with
  | leaf _ => exact UnmarkedSlotWindows.polynomial _ _ fit
  | @fork c m ws _ _ cut l r ih jh =>
    rw [polynomial_cut ws cut fit,← ih (fits_left fit),← jh (fits_right fit)]
    simp only [emit,run]
    congr 1 <;> symm <;> exact (map_run _ _ _).trans (by simp)

def gateCount {n} : Circuit n → ℕ
  | .atom a => UnmarkedSlotWindows.gateCount a
  | .mul l r => gateCount l + gateCount r + 1

def formalDegree {n} : Circuit n → ℕ
  | .atom a => ExceptionalSlotCircuit.formalDegree a.exceptions.get a.net
  | .mul l r => formalDegree l + formalDegree r

theorem degree {n} (c : Circuit n) : formalDegree c ≤ n := by
  induction c with
  | atom a => exact UnmarkedSlotWindows.degree a
  | mul _ _ ih jh => exact Nat.add_le_add ih jh

def leaves {n ws} : Blocks n ws → ℕ
  | .leaf _ => 1
  | .fork _ _ _ l r => leaves l + leaves r

theorem leaf_bound {n ws} (p : Blocks n ws) : leaves p ≤ max 1 n := by
  induction p with
  | leaf _ => exact Nat.le_max_left 1 _
  | fork lc rn _ l r ih jh =>
    change leaves l + leaves r ≤ _
    omega

def localExceptions {n ws} : Blocks n ws → ℕ
  | .leaf _ => (OptimalWindowPartition.partition ws).2.length
  | .fork _ _ _ l r => max (localExceptions l) (localExceptions r)

private theorem capacity_mono {k t : ℕ} (le : k≤t) :
    ExceptionalSlotCircuit.capacity k ≤ ExceptionalSlotCircuit.capacity t :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ le))

private theorem bounded {n ws} (p : Blocks n ws) (k : ℕ) (hk : localExceptions p ≤ k) :
    let q := ExceptionalSlotCircuit.capacity k
    gateCount (emit p)+1 ≤ (36+2*q^2)*n+(q+1)*leaves p := by
  dsimp only
  let q := ExceptionalSlotCircuit.capacity k
  induction p with
  | @leaf n ws _ =>
    have mono := capacity_mono hk
    let j := (OptimalWindowPartition.partition ws).2.length
    change ExceptionalSlotCircuit.capacity j ≤ q at mono
    have a := UnmarkedSlotWindows.size n ws
    change UnmarkedSlotWindows.gateCount (UnmarkedSlotWindows.build n ws) ≤
      36*n+2*(ExceptionalSlotCircuit.capacity j)^2*(n-1)+ExceptionalSlotCircuit.capacity j at a
    have prodBound : 2*(ExceptionalSlotCircuit.capacity j)^2*(n-1) ≤ 2*q^2*n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left mono 2)) (Nat.sub_le ..)
    change UnmarkedSlotWindows.gateCount (UnmarkedSlotWindows.build n ws)+1 ≤ (36+2*q^2)*n+(q+1)*1
    rw [Nat.add_mul,Nat.mul_one]
    omega
  | fork _ _ _ l r ih jh =>
    have hm := Nat.max_le.mp hk
    have a := ih hm.1
    have b := jh hm.2
    change gateCount (emit l)+gateCount (emit r)+1+1 ≤ _*(_+_)+_*(leaves l+leaves r)
    simp only [Nat.mul_add]
    omega

theorem size {n ws} (p : Blocks n ws) :
    let q := ExceptionalSlotCircuit.capacity (localExceptions p)
    gateCount (emit p)+1 ≤ (36+2*q^2)*n+(q+1)*leaves p :=
  bounded p _ le_rfl

end D5.S3.Geometry.AngularReadouts.SeparatedSlotCircuit
