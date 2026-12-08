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

abbrev Divider (w : ℕ) := BitVec w → BitVec w → BitVec w × BitVec w × ℕ

def cornerUsing {w : ℕ} (divide : Divider w) (d : Fin 4) (q : Ray) : (Batch × Ray) × ℕ :=
  let (u,r,s) := divide (BitVec.ofNat w (q.1-1)) (BitVec.ofNat w (q.2.1+q.2.2))
  (((d,u.toNat),(r.toNat+1,q.2.1,q.2.2)),s)

theorem corner_using {w : ℕ} (divide : Divider w) (charge : ℕ → ℕ)
    (spec : ∀ x d, 0 < d → divide x d = (x/d,x%d,charge (x/d).toNat))
    (d : Fin 4) (q : Ray) (good : positive q) (bound : mass q<2^w) :
    cornerUsing divide d q=(((d,ones q),remainder q),charge (ones q)) := by
  have x : q.1-1<2^w := by unfold mass at bound; omega
  have yz : q.2.1+q.2.2<2^w := by unfold mass at bound; omega
  have pos : 0<(BitVec.ofNat w (q.2.1+q.2.2)) := by
    change 0 < (BitVec.ofNat w (q.2.1+q.2.2)).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt yz]
    exact Nat.add_pos_left good.2.1 _
  simp only [cornerUsing,spec _ _ pos,BitVec.toNat_udiv,BitVec.toNat_umod,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt yz,ones,remainder]

theorem corner_eq (w : ℕ) (d : Fin 4) (q : Ray) (good : positive q) (bound : mass q<2^w) :
    cornerUsing (w:=w) divide d q=(((d,ones q),remainder q),9*w^2) :=
  corner_using divide (fun _ => 9*w^2) divide_spec d q good bound

def nextUsing {w : ℕ} (divide : Divider w) (p : Ray) : Option (Batch × Ray) × ℕ :=
  if spread p=0 then (none,0) else
    match peel p with
    | none => (none,0)
    | some (d,q) =>
      if d=0 then (some ((0,0),q),0) else
        let (out,s) := cornerUsing divide d q
        (some out,s)

abbrev nextWithCost (w : ℕ) := nextUsing (w:=w) divide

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
  unfold nextWithCost nextUsing BinaryRayTrace.next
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
def walkUsing (step : Ray → Option (Batch × Ray) × ℕ) : ℕ → ℕ → Ray → Option Observation × ℕ
  | 0,n,p => (finish n p,0)
  | _+1,0,p => (some ⟨[],0,p⟩,0)
  | fuel+1,k+1,p =>
    let (out,s) := step p
    match out with
    | none => (finish (k+1) p,s)
    | some (b,r) =>
      if k≤b.2 then (some ⟨[(b.1,k)],0,extend (b.2-k) r⟩,s)
      else
        let (o,t) := walkUsing step fuel (k-b.2) r
        (o.map (prepend b),s+t)

abbrev readSteps (w : ℕ) := walkUsing (nextWithCost w)

/-- Any per-step potential bound pays for full, truncated and rejecting paths. -/
theorem walk_bound (step : Ray → Option (Batch × Ray) × ℕ) (w rate : ℕ)
    (specification : ∀ p, mass p < 2^w →
      (step p).1 = next p ∧ match (step p).1 with
        | none => (step p).2 = 0
        | some (_,r) => mass r ≤ mass p ∧ (step p).2+rate*potential r ≤ rate*potential p)
    (fuel depth : ℕ) (p : Ray) (bound : mass p < 2^w) :
    (walkUsing step fuel depth p).1=seek fuel depth p ∧
      (walkUsing step fuel depth p).2 ≤ rate*potential p := by
  induction fuel generalizing depth p with
  | zero => simp [walkUsing,seek]
  | succ fuel ih =>
    cases depth with
    | zero => simp [walkUsing,seek]
    | succ k =>
      obtain ⟨v,spec⟩ := specification p bound
      cases h : step p with
      | mk result s =>
        rw [h] at v spec
        rw [walkUsing,seek,h,← v]
        cases result with
        | none => simpa using spec.le.trans (Nat.zero_le _)
        | some pair =>
          obtain ⟨b,r⟩ := pair
          obtain ⟨le,cost⟩ := spec
          by_cases cut : k≤b.2
          · simp [cut]; omega
          · have tail := ih (k-b.2) r (le.trans_lt bound)
            simp [cut,tail.1]; omega

theorem steps_spec (w fuel depth : ℕ) (p : Ray) (bound : mass p<2^w) :
    (readSteps w fuel depth p).1=seek fuel depth p ∧ (readSteps w fuel depth p).2≤9*w^2*potential p :=
  walk_bound (nextWithCost w) w (9*w^2) (step_spec w) fuel depth p bound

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
