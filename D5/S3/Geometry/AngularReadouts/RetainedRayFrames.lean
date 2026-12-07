/- GID: D5/S3/Geometry/AngularReadouts/RetainedRayFrames
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RetainedRayFrames
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual directions realize every binary stream of arithmetic frame gates zero and twenty-one, and triple retention tests exact-one. -/
import D5.S3.Geometry.AngularReadouts.BlueprintRayAddress
import D5.S3.Geometry.AngularReadouts.BlueprintWallProgram

namespace D5.S3.Geometry.AngularReadouts.RetainedRayFrames
open BlueprintWallProgram
set_option autoImplicit false

def offset (b : Bool) : Fin 3 := if b then 1 else 0
def gate (b : Bool) : ℕ := if b then 21 else 0

/-- The first corner resets the local cyclic order; the next two keep it. -/
def frame (prev bit : Bool) : Word :=
  [if prev == bit then 1 else if bit then 2 else 3,1,1]

def stream : Bool → List Bool → Word
  | _, [] => []
  | p, b::bs => frame p b ++ stream b bs

def digit (s : State) (k : Fin 4) : ℕ := if k=0 then 3 else (step s k).2.val

theorem arithmetic_frame : ∀ p b (q : Fin 9),
    let s := (q,offset p)
    let first := (frame p b).head!
    let s₁ := step s first
    let s₂ := step s₁ 1
    16*digit s first + 4*digit s₁ 1 + digit s₂ 1 = gate b ∧
      (step s₂ 1).2 = offset b := by decide

theorem stream_length (p : Bool) (bs : List Bool) : (stream p bs).length = 3*bs.length := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp [stream,frame,ih,Nat.mul_add,Nat.add_comm]; omega

theorem ray_witness (bs : List Bool) :
    let w := stream false bs
    let p := BlueprintRayAddress.encode w
    BlueprintRayAddress.read (3*bs.length) p = some w ∧
      BlueprintRayAddress.mass p ≤ 3*2^(3*bs.length) := by
  dsimp only
  rw [← stream_length false bs]
  exact ⟨by simpa [BlueprintRayAddress.scale] using
             (BlueprintRayAddress.read_scaled (stream false bs) 1 (by decide)),
         BlueprintRayAddress.short_witness _⟩

/-- Append the arithmetic gates of the observed record in their retained order. -/
def residue (bs : List Bool) : Fin 9 :=
  bs.foldl (fun q b => 64*q + (if b then 21 else 0)) 1

theorem triple : ∀ a b c, residue [a,b,c] = 4 ↔ a.toNat+b.toNat+c.toNat=1 := by decide

theorem pair : ∀ a b, residue [a,b] = 4 ↔ a.toNat+b.toNat=1 := by decide

/-- A query on the previous prefix, current board entry and complementary
    next prefix verifies the integer update without allowing an overflow. -/
theorem prefix_step : ∀ p x s, residue [p,x,!s] = 4 ↔ p.toNat+x.toNat=s.toNat := by decide

/-- Local constraints on an explicit prefix vector force the exact prefix sum
    and give a unique extension whenever this sum is at most one. -/
def valid : Bool → List Bool → List Bool → Prop
  | _, [], [] => True
  | p, x::xs, s::ss => residue [p,x,!s]=4 ∧ valid s xs ss
  | _, _, _ => False

def track (p : Bool) : List Bool → List Bool
  | [] => []
  | x::xs => (p || x) :: track (p || x) xs

theorem trace_iff (p : Bool) (xs ss : List Bool) :
    valid p xs ss ↔ p.toNat + (xs.map Bool.toNat).sum ≤ 1 ∧ ss=track p xs := by
  induction xs generalizing p ss with
  | nil => cases ss <;> cases p <;> simp [valid,track]
  | cons x xs ih =>
    cases ss with
    | nil => simp [valid,track]
    | cons s ss =>
      simp only [valid,prefix_step,ih,track,List.map_cons,List.sum_cons,List.cons.injEq]
      cases p <;> cases x <;> cases s <;> simp

/-- A six-frame path connecting two prefix residues. A sum of one modulo
    three on the first four frames and zero on the last four gives exactly
    two extensions for each endpoint difference. -/
def bridgeOK (x : Fin 6 → Bool) (d : Fin 3) : Prop :=
  residue [x 0,x 1,x 2,x 3] = 4 ∧
  residue [x 2,x 3,x 4,x 5] = 1 ∧
  residue [x 0,x 1,x 2,x 3,x 4,x 5] =
    (if d=0 then 1 else if d=1 then 4 else 7)

instance (x : Fin 6 → Bool) (d : Fin 3) : Decidable (bridgeOK x d) := by
  unfold bridgeOK
  infer_instance

theorem bridge_count : ∀ d : Fin 3,
    (Finset.univ.filter (fun x : Fin 6 → Bool => decide (bridgeOK x d))).card = 2 := by
  unfold bridgeOK
  decide

end D5.S3.Geometry.AngularReadouts.RetainedRayFrames
