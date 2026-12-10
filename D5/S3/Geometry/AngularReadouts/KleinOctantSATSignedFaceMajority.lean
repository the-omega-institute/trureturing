/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedFaceMajority
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedFaceMajority
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count the accepting random branches for a fixed signed face table. One balancing bit per candidate yields exactly four to the vertex count plus the value of the face polynomial. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFaceBallot

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFaceMajority
open Complexity Finset MvPolynomial
open KleinOctantSATAxisTableWords (Table)
open KleinOctantSATSignedFaceBallot (Candidate fieldWeight charge charge_cases total)
set_option autoImplicit false

def accepts (t : Table 3) (ks : List ℕ) (q : Candidate t × Bool) : Bool :=
  let z := charge t ks q.1
  if 0<z then true else if z<0 then false else q.2

def yesCount (t : Table 3) (ks : List ℕ) :=
  (univ.filter fun q => accepts t ks q=true).card

theorem branches (t : Table 3) : Fintype.card (Candidate t × Bool)=2^(2*t.vertices+1) := by
  simp only [Candidate,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [pow_succ,pow_mul]
  rfl

theorem yes_count (t : Table 3) (ks : List ℕ) : (yesCount t ks : ℚ)=
    4^t.vertices+MvPolynomial.eval (fieldWeight t ks) (KleinOctantSATFirstTrueSignedFile.polynomial t) := by
  have balance (a : Candidate t) : (∑ b : Bool, if accepts t ks (a,b)=true then (1:ℚ) else 0)
      =1+charge t ks a := by
    rw [Fintype.sum_bool]
    rcases charge_cases t ks a with h|h|h <;> norm_num [accepts,h]
  rw [←total,yesCount,←Finset.sum_boole,Fintype.sum_prod_type]
  simp only [balance,sum_add_distrib,sum_const,card_univ,Candidate,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,nsmul_eq_mul,mul_one]

theorem strict (t : Table 3) (ks : List ℕ) :
    0<MvPolynomial.eval (fieldWeight t ks) (KleinOctantSATFirstTrueSignedFile.polynomial t) ↔
      4^t.vertices<yesCount t ks := by
  have h := yes_count t ks
  have eq : 0<(yesCount t ks : ℚ)-4^t.vertices ↔ 4^t.vertices<yesCount t ks := by
    rw [sub_pos]
    norm_cast
  rw [←eq,h]
  ring_nf

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFaceMajority
