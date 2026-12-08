/- GID: D5/S3/Geometry/AngularReadouts/BinaryRayTrace
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinaryRayTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native ray peeling reaches a wall or a fixed diagonal in quadratically many quotient batches measured in the bit length of the coordinate sum. -/
import D5.S3.Geometry.AngularReadouts.QuotientRayWalk
import Mathlib.Data.Nat.Size

namespace D5.S3.Geometry.AngularReadouts.BinaryRayTrace
open BlueprintRayAddress CanonicalRayTerminal QuotientRayWalk
set_option autoImplicit false

/-- A batch stores its first digit followed by a binary count of digit 1. -/
abbrev Batch := Fin 4 × ℕ
def digits (b : Batch) : Word := b.1 :: List.replicate b.2 1

def next (p : Ray) : Option (Batch × Ray) :=
  if spread p=0 then none else do
    let (d,q) ← peel p
    return if d=0 then ((0,0),q) else ((d,ones q),remainder q)

theorem stopped (p : Ray) (pos : positive p) :
    next p=none ↔ ProjectiveRayTerminal.balanced p ∨ peel p=none := by
  rw [← zero_spread p pos]
  unfold next
  by_cases h : spread p=0
  · simp [h]
  · cases peel p <;> simp [h]

theorem diagonal (p : Ray) (h : ProjectiveRayTerminal.balanced p) : peel p=some (0,p) := by
  obtain ⟨x,y,z⟩ := p
  change 0<x ∧ x=y ∧ y=z at h
  obtain ⟨pos,rfl,rfl⟩ := h
  simp [peel]
  omega

private theorem size_double (n : ℕ) (pos : 0<n) : (2*n).size=n.size+1 := by
  simpa [Nat.shiftLeft_eq_mul_pow,Nat.mul_comm] using Nat.size_shiftLeft pos.ne' 1

/-- The low component counts the possible doublings of the coordinate spread. -/
def rank (bits : ℕ) (p : Ray) :=
  (mass p ^ 2).size * (bits+1) + (bits-(spread p).size)

private theorem corner_rank (bits : ℕ) (p r : Ray) (pos : positive r)
    (bound : 3*mass r ≤ 2*mass p) : rank bits r < rank bits p := by
  have sq := Nat.mul_self_le_mul_self bound
  have contracted : 9*mass r^2 ≤ 4*mass p^2 := by nlinarith only [sq]
  have half : 2*mass r^2 ≤ mass p^2 := by omega
  have hr : 0<mass r := by unfold mass; have := pos.1; omega
  have bitDrop := Nat.size_le_size half
  rw [size_double _ (pow_pos hr _)] at bitDrop
  have hi := Nat.mul_le_mul_right (bits+1) bitDrop
  unfold rank
  rw [Nat.add_mul] at hi
  omega

theorem next_spec (limit : ℕ) (p r : Ray) (b : Batch) (bounded : mass p≤limit)
    (h : next p=some (b,r)) :
    walk (digits b).length p=some (digits b,r) ∧ positive r ∧ mass r≤mass p ∧
      rank limit.size r < rank limit.size p := by
  unfold next at h
  split at h
  · contradiction
  rename_i spreadPos
  cases e : peel p with
  | none => simp [e] at h
  | some dq =>
    obtain ⟨d,q⟩ := dq
    have pos := peel_positive p q d e
    by_cases center : d=0
    · subst d
      simp [e] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨same,twice⟩ := central_change p q e
      refine ⟨?_,pos,same.le,?_⟩
      · simp [digits,walk,e]
      · have cap := Nat.size_le_size ((spread_le q).trans (same.le.trans bounded))
        rw [twice,size_double _ (Nat.pos_of_ne_zero spreadPos)] at cap
        simp only [rank,same,twice,size_double _ (Nat.pos_of_ne_zero spreadPos)]
        omega
    · simp [e,center] at h
      obtain ⟨rfl,rfl⟩ := h
      have shrink := corner_shrinks p q d e center
      have good := (residual q pos).1
      refine ⟨?_,good,by omega,corner_rank _ _ _ good shrink⟩
      simpa [digits] using corner_walk p q d e

def trace : ℕ → Ray → List Batch × Ray
  | 0,p => ([],p)
  | n+1,p =>
    match next p with
    | none => ([],p)
    | some (b,r) =>
      let tail := trace n r
      (b::tail.1,tail.2)

private theorem walk_append {p q r : Ray} {a b : Word}
    (ha : walk a.length p=some (a,q)) (hb : walk b.length q=some (b,r)) :
    walk (a++b).length p=some (a++b,r) := by
  induction a generalizing p with
  | nil => cases ha; exact hb
  | cons d ds ih =>
    simp only [List.length_cons,walk] at ha
    cases e : peel p with
    | none => simp [e] at ha
    | some v =>
      obtain ⟨k,s⟩ := v
      cases f : walk ds.length s with
      | none => simp [e,f] at ha
      | some v =>
        obtain ⟨w,t⟩ := v
        simp [e,f] at ha
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ha
        have joined := ih f
        simp only [List.length_append] at joined
        simp [walk,e,joined]

theorem trace_spec (fuel limit : ℕ) (p : Ray) (pos : positive p) (bounded : mass p≤limit) :
    let (bs,r) := trace fuel p
    let w := bs.flatMap digits
    bs.length≤fuel ∧ walk w.length p=some (w,r) ∧ positive r ∧
      (rank limit.size p≤fuel → next r=none) := by
  induction fuel generalizing p with
  | zero =>
    refine ⟨Nat.le_refl _,rfl,pos,?_⟩
    intro h
    cases e : next p with
    | none => rfl
    | some v => exact False.elim (by have := (next_spec limit p v.2 v.1 bounded e).2.2.2; omega)
  | succ fuel ih =>
    cases e : next p with
    | none => exact (by simpa [trace,e,walk] using And.intro pos (fun _ : rank limit.size p≤fuel+1 => e))
    | some v =>
      obtain ⟨b,s⟩ := v
      obtain ⟨w,pos',le,lt⟩ := next_spec limit p s b bounded e
      obtain ⟨len,rest,pos'',stop⟩ := ih s pos' (le.trans bounded)
      exact (by simpa only [trace,e,List.length_cons,List.flatMap_cons] using
        And.intro (Nat.succ_le_succ len) ⟨walk_append w rest,pos'',fun h => stop (by omega)⟩)

def budget (p : Ray) := (2*(mass p).size+1)*((mass p).size+1)

private theorem rank_le_budget (p : Ray) : rank (mass p).size p ≤ budget p := by
  have powBound := Nat.lt_size_self (mass p)
  have square : (mass p^2).size ≤ 2*(mass p).size := by
    apply Nat.size_le.mpr
    rw [Nat.mul_comm 2, pow_mul]
    exact Nat.pow_lt_pow_left powBound (by decide)
  have bound := Nat.mul_le_mul_right ((mass p).size+1) square
  unfold rank budget
  rw [Nat.add_mul]
  omega

/-- The comparison walk expands the trace only in the specification. -/
theorem complete (p : Ray) (pos : positive p) :
    let (bs,r) := trace (budget p) p
    let w := bs.flatMap digits
    bs.length≤budget p ∧ walk w.length p=some (w,r) ∧
      (ProjectiveRayTerminal.balanced r ∨ peel r=none) := by
  obtain ⟨len,walkOk,good,stop⟩ := trace_spec (budget p) (mass p) p pos (le_refl _)
  exact ⟨len,walkOk,(stopped _ good).mp (stop (rank_le_budget p))⟩

end D5.S3.Geometry.AngularReadouts.BinaryRayTrace
