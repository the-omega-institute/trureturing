/- GID: D5/S3/Geometry/AngularReadouts/BlueprintRayAddress
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BlueprintRayAddress
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every finite blueprint word has a short positive integral direction that decodes to its exact digits under projective midpoint subdivision. -/
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.BlueprintRayAddress
set_option autoImplicit false

abbrev Ray := ℕ × ℕ × ℕ
abbrev Word := List (Fin 4)

def positive (p : Ray) := 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2
def mass (p : Ray) := p.1 + p.2.1 + p.2.2
def scale (k : ℕ) (p : Ray) : Ray := (k*p.1,k*p.2.1,k*p.2.2)

/-- Parent coordinates of a direction expressed in one child basis.
    The column order is that of the book's splitTri, centre first. -/
def lift (digit : Fin 4) (p : Ray) : Ray :=
  match digit with
  | 0 => (p.1+p.2.2,p.1+p.2.1,p.2.1+p.2.2)
  | 1 => (mass p,p.2.1,p.2.2)
  | 2 => (p.2.2,mass p,p.2.1)
  | 3 => (p.2.1,p.2.2,mass p)

/-- Reject boundary directions. The centre inverse doubles the coordinates
    to keep an integer homogeneous representative. -/
def peel (p : Ray) : Option (Fin 4 × Ray) :=
  let (x,y,z) := p
  if x=0 ∨ y=0 ∨ z=0 then none
  else if y+z<x then some (1,(x-(y+z),y,z))
  else if z+x<y then some (2,(y-(z+x),z,x))
  else if x+y<z then some (3,(z-(x+y),x,y))
  else if x<y+z ∧ y<z+x ∧ z<x+y then some (0,(x+y-z,y+z-x,z+x-y))
  else none

def read : ℕ → Ray → Option Word
  | 0, _ => some []
  | n+1, p => do
    let (d,v) ← peel p
    let tail ← read n v
    return d::tail

def encode : Word → Ray
  | [] => (1,1,1)
  | d::w => lift d (encode w)

theorem lift_positive (d : Fin 4) (p : Ray) (hp : positive p) : positive (lift d p) := by
  obtain ⟨x,y,z⟩ := p
  simp only [positive] at hp
  fin_cases d <;> simp [lift,positive,mass] <;> omega

theorem encode_positive (w : Word) : positive (encode w) := by
  induction w with
  | nil => exact ⟨by decide, by decide, by decide⟩
  | cons d w h => exact lift_positive d _ h

theorem lift_scale (d : Fin 4) (k : ℕ) (p : Ray) :
    lift d (scale k p) = scale k (lift d p) := by
  fin_cases d <;> simp [lift,scale,mass,Nat.mul_add]

theorem peel_lift (d : Fin 4) (p : Ray) (hp : positive p) :
    peel (lift d p) = some (d,scale (if d=0 then 2 else 1) p) := by
  obtain ⟨x,y,z⟩ := p
  simp only [positive] at hp
  fin_cases d
  all_goals norm_num only [lift, mass, scale, Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false,
    one_mul, Prod.fst, Prod.snd]
  all_goals unfold peel
  all_goals dsimp only
  all_goals split_ifs <;> simp_all <;> omega

theorem read_scaled (w : Word) (k : ℕ) (hk : 0 < k) :
    read w.length (scale k (encode w)) = some w := by
  induction w generalizing k with
  | nil => rfl
  | cons d w ih =>
    have hp := encode_positive w
    have pos : positive (scale k (encode w)) :=
      ⟨Nat.mul_pos hk hp.1,Nat.mul_pos hk hp.2.1,Nat.mul_pos hk hp.2.2⟩
    simp only [List.length_cons,encode,read,← lift_scale,peel_lift _ _ pos]
    change (do let tail ← read w.length (scale (if d=0 then 2 else 1) (scale k (encode w)))
               pure (d::tail)) = _
    rw [show scale (if d=0 then 2 else 1) (scale k (encode w)) =
        scale ((if d=0 then 2 else 1)*k) (encode w) by simp [scale,Nat.mul_assoc]]
    rw [ih _ (Nat.mul_pos (by split <;> decide) hk)]
    rfl

theorem short_witness (w : Word) : mass (encode w) ≤ 3*2^w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have h : mass (lift d (encode w)) ≤ 2*mass (encode w) := by
      fin_cases d <;> simp [lift,mass] <;> omega
    change mass (lift d (encode w)) ≤ 3*2^(w.length+1)
    rw [pow_succ]
    omega

end D5.S3.Geometry.AngularReadouts.BlueprintRayAddress
