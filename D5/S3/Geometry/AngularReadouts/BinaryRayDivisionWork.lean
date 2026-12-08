/- GID: D5/S3/Geometry/AngularReadouts/BinaryRayDivisionWork
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinaryRayDivisionWork
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Only corner batches divide. Their mass contraction gives a cubic total Boolean gate budget for every paired division in a compressed ray read, including failures. -/
import D5.S3.Geometry.AngularReadouts.PackedQuotientCircuit
import D5.S3.Geometry.AngularReadouts.RectangularQueryFile

namespace D5.S3.Geometry.AngularReadouts.BinaryRayDivisionWork
open BlueprintRayAddress CanonicalRayTerminal QuotientRayWalk BinaryRayTrace BinaryDepthReader
open PackedQuotientCircuit
set_option autoImplicit false

private def corner (w : ℕ) (d : Fin 4) (q : Ray) : (Batch × Ray) × ℕ :=
  let (u,r,s) := divide (BitVec.ofNat w (q.1-1)) (BitVec.ofNat w (q.2.1+q.2.2))
  (((d,u.toNat),(r.toNat+1,q.2.1,q.2.2)),s)

theorem corner_eq (w : ℕ) (d : Fin 4) (q : Ray) (good : positive q) (bound : mass q<2^w) :
    corner w d q=(((d,ones q),remainder q),9*w^2) := by
  have x : q.1-1<2^w := by unfold mass at bound; omega
  have yz : q.2.1+q.2.2<2^w := by unfold mass at bound; omega
  have pos : 0<(BitVec.ofNat w (q.2.1+q.2.2)) := by
    change 0 < (BitVec.ofNat w (q.2.1+q.2.2)).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt yz]
    exact Nat.add_pos_left good.2.1 _
  simp only [corner,divide_spec _ _ pos,BitVec.toNat_udiv,BitVec.toNat_umod,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt yz,ones,remainder]

def nextWithCost (w : ℕ) (p : Ray) : Option (Batch × Ray) × ℕ :=
  if spread p=0 then (none,0) else
    match peel p with
    | none => (none,0)
    | some (d,q) =>
      if d=0 then (some ((0,0),q),0) else
        let (out,s) := corner w d q
        (some out,s)

def potential (p : Ray) := (mass p^2).size

private theorem mono_potential (p q : Ray) (h : mass q ≤ mass p) : potential q≤potential p :=
  Nat.size_le_size (Nat.pow_le_pow_left h 2)

theorem drop_potential (p q : Ray) (pos : positive q) (h : 3*mass q≤2*mass p) :
    potential q<potential p := by
  have sq := Nat.mul_self_le_mul_self h
  have half : 2*mass q^2 ≤ mass p^2 := by nlinarith only [sq]
  have high := Nat.size_le_size half
  have hq : 0 < mass q := by unfold mass; have := pos.1; omega
  have shift := Nat.size_shiftLeft (pow_pos hq 2).ne' 1
  rw [Nat.shiftLeft_eq_mul_pow,Nat.mul_comm] at shift
  change (2*mass q^2).size=(mass q^2).size+1 at shift
  unfold potential; omega

private theorem step_spec (w : ℕ) (p : Ray) (bound : mass p<2^w) :
    (nextWithCost w p).1=next p ∧
    match (nextWithCost w p).1 with
    | none => (nextWithCost w p).2=0
    | some (_,r) => mass r ≤ mass p ∧
        (nextWithCost w p).2+9*w^2*potential r≤9*w^2*potential p := by
  unfold nextWithCost BinaryRayTrace.next
  by_cases stop : spread p=0
  · simp [stop]
  rw [ite_eq_right stop,ite_eq_right stop]
  cases e : peel p with
  | none => simp
  | some v =>
    obtain ⟨d,q⟩ := v
    have le := peel_mass _ _ _ e
    have pos := peel_positive _ _ _ e
    by_cases center : d=0
    · subst d; simpa using And.intro le (Nat.mul_le_mul_left (9*w^2) (mono_potential p q le))
    · simp only [center,ite_false,corner_eq w d q pos (le.trans_lt bound),Bind.bind,Option.bind,pure,
        true_and]
      have shrink := corner_shrinks _ _ _ e center
      have down := drop_potential _ _ (residual q pos).1 shrink
      have total := Nat.mul_le_mul_left (9*w^2) down
      rw [Nat.mul_succ] at total
      exact ⟨by omega,by omega⟩

/-- Run the same depth and fuel branches while accumulating the actual divider calls. -/
def readSteps (w : ℕ) : ℕ → ℕ → Ray → Option Observation × ℕ
  | 0,n,p => (finish n p,0)
  | _+1,0,p => (some ⟨[],0,p⟩,0)
  | fuel+1,k+1,p =>
    let (out,s) := nextWithCost w p
    match out with
    | none => (finish (k+1) p,s)
    | some (b,r) =>
      if k≤b.2 then (some ⟨[(b.1,k)],0,extend (b.2-k) r⟩,s)
      else
        let (o,t) := readSteps w fuel (k-b.2) r
        (o.map (prepend b),s+t)

theorem steps_spec (w fuel depth : ℕ) (p : Ray) (bound : mass p<2^w) :
    (readSteps w fuel depth p).1=seek fuel depth p ∧ (readSteps w fuel depth p).2≤9*w^2*potential p := by
  induction fuel generalizing depth p with
  | zero => simp [readSteps,seek]
  | succ fuel ih =>
    cases depth with
    | zero => simp [readSteps,seek]
    | succ k =>
      obtain ⟨v,spec⟩ := step_spec w p bound
      cases h : nextWithCost w p with
      | mk result s =>
        rw [h] at v spec
        rw [readSteps,seek,h,← v]
        cases result with
        | none => simpa using spec.le.trans (Nat.zero_le _)
        | some pair =>
          obtain ⟨b,r⟩ := pair
          obtain ⟨le,cost⟩ := spec
          by_cases cut : k≤b.2
          · simp [cut]; omega
          · have tail := ih (k-b.2) r (le.trans_lt bound)
            simp [cut,tail.1]; omega

def read (depth : ℕ) (p : Ray) := readSteps (mass p).size (budget p) depth p

theorem total (depth : ℕ) (p : Ray) :
    (read depth p).1=readAt depth p ∧ (read depth p).2≤18*(mass p).size^3 := by
  have bound := Nat.lt_size_self (mass p)
  have pot : potential p≤2*(mass p).size := by
    apply Nat.size_le.mpr
    rw [Nat.mul_comm 2,pow_mul]
    exact Nat.pow_lt_pow_left bound (by decide)
  obtain ⟨v,c⟩ := steps_spec _ (budget p) depth p bound
  exact ⟨v,c.trans ((Nat.mul_le_mul_left _ pot).trans (le_of_eq (by ring)))⟩

end D5.S3.Geometry.AngularReadouts.BinaryRayDivisionWork
