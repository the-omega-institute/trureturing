/- GID: D5/S3/Geometry/AngularReadouts/AdaptiveQuotientWork
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AdaptiveQuotientWork
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A branch-sensitive division routine stops when the remaining high prefix is below the divisor and bills the Boolean primitives in all comparisons and restoring rounds. -/
import D5.S3.Geometry.AngularReadouts.PackedQuotientCircuit

namespace D5.S3.Geometry.AngularReadouts.AdaptiveQuotientWork
open PackedQuotientCircuit
set_option autoImplicit false
variable {w : ℕ}

/-- Each return restores just the low bit saved by this call. All shifts have fixed length one. -/
def run (d : BitVec w) (fuel : ℕ) (x : BitVec w) : BitVec w × BitVec w × ℕ :=
  let ((take,s),_) := subtractWord x d 0
  match fuel with
  | 0 => (0,x,s)
  | k+1 =>
    if take then
      let (q,r,c) := run d k (x >>> 1)
      let (out,c') := PackedQuotientCircuit.round ⟨x,d⟩ ⟨1,w-1,q,r⟩ c
      (out.q,out.r,s+c')
    else (0,x,s)

private theorem half_size (t : ℕ) (positive : 0 < t) : (t/2).size+1 = t.size := by
  have e := Nat.bit_bodd_div2 t
  have s := Nat.size_bit (show Nat.bit (Nat.bodd t) (Nat.div2 t) ≠ 0 by rw [e]; omega)
  rw [e] at s
  exact s.symm

private theorem restore (x d : BitVec w) (positive : 0 < d) (s : ℕ) :
    let half := x >>> 1
    let state : BitVec.DivModState w := ⟨1,w-1,half/d,half%d⟩
    let (out,z) := PackedQuotientCircuit.round ⟨x,d⟩ state s
    out.q=x/d ∧ out.r=x%d ∧ z=s+9*w := by
  let half := x >>> 1
  let qr : BitVec.DivModState w := ⟨1,w-1,half/d,half%d⟩
  let args : BitVec.DivModArgs w := ⟨x,d⟩
  have hd : 0 < d.toNat := positive
  have hw : 1 ≤ w := by
    cases w with
    | zero => have := d.isLt; simp at this; omega
    | succ w => omega
  have hrange := BitVec.toNat_ushiftRight_lt x 1 hw
  have legal : qr.Lawful args := by
    refine ⟨by change w-1+1=w; omega,positive,?_,?_,?_,?_⟩
    · exact Nat.mod_lt _ hd
    · exact (Nat.mod_le half.toNat d.toNat).trans_lt hrange
    · exact (Nat.div_le_self half.toNat d.toNat).trans_lt hrange
    · exact (Nat.div_add_mod half.toNat d.toNat).symm
  have out := BitVec.lawful_divSubtractShift qr (show qr.Poised args from ⟨legal,by change 0 < 1; decide⟩)
  have done : (BitVec.divSubtractShift args qr).wn=0 := by
    simp only [args,BitVec.divSubtractShift]; split <;> rfl
  dsimp only
  rw [round_spec]
  exact ⟨(BitVec.DivModState.udiv_eq_of_lawful out done).symm,
    (BitVec.DivModState.umod_eq_of_lawful out done).symm,rfl⟩

theorem run_spec (x d : BitVec w) (fuel : ℕ) (positive : 0 < d) (budget : (x/d).toNat.size ≤ fuel) :
    run d fuel x = (x/d,x%d,6*w+15*w*(x/d).toNat.size) := by
  have hd : 0 < d.toNat := positive
  induction fuel generalizing x with
  | zero =>
    have zero := Nat.size_eq_zero.mp (show (x/d).toNat.size=0 by omega)
    have small : x.toNat < d.toNat := (Nat.div_eq_zero_iff.mp zero).resolve_left hd.ne'
    rw [run,subtract_word]
    have q : x/d=0 := BitVec.eq_of_toNat_eq zero
    have r : x%d=x := BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt small)
    simp [q,r]
  | succ k ih =>
    rw [run,subtract_word]
    by_cases le : d.toNat ≤ x.toNat
    · have take : d.ule x=true := decide_eq_true le
      simp only [take,ite_true,Nat.zero_add]
      have half : ((x >>> 1)/d).toNat = (x/d).toNat/2 := by
        simp only [BitVec.toNat_udiv,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,pow_one,
          Nat.div_div_eq_div_mul,Nat.mul_comm 2]
      have qpos := Nat.div_pos le hd
      have length := half_size (x/d).toNat qpos
      rw [← half] at length
      have tail := ih (x >>> 1) (by omega)
      rw [tail]
      have step := restore x d positive (6*w+15*w*((x >>> 1)/d).toNat.size)
      dsimp only at step
      simp only [step.1,step.2.1,step.2.2,← length,Nat.mul_succ]
      congr 2; ring
    · have take : d.ule x=false := decide_eq_false le
      have small := Nat.lt_of_not_ge le
      have q : x/d=0 := BitVec.eq_of_toNat_eq (Nat.div_eq_of_lt small)
      have r : x%d=x := BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt small)
      simp [take,q,r]

def divide (x d : BitVec w) := run d w x

theorem divide_spec (x d : BitVec w) (positive : 0 < d) :
    divide x d = (x/d,x%d,6*w+15*w*(x/d).toNat.size) :=
  run_spec x d w positive (Nat.size_le.mpr (x/d).isLt)

end D5.S3.Geometry.AngularReadouts.AdaptiveQuotientWork
