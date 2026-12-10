/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFairBranchSmallGap
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFairBranchSmallGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Give every legal coloring a unary directory that keeps only its own unit contribution. Compute the exact acceptance probability on the physical coin words. Isolated vertices attain this gap with a linear-length file. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCoinMajority

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFairBranchSmallGap
open Complexity Finset
open KleinOctantSATAxisTableWords (Table file emit parse_iff)
open KleinOctantSATSharedAxisFaces (Axis Legal)
open KleinOctantSATSignedFaceBallot (Candidate fieldWeight charge usable axis)
open KleinOctantSATSignedFaceMajority (yesCount)
open KleinOctantSATSignedBranchBallot (row directory directory_eq)
open KleinOctantSATSignedWordMajority (ballot)
open KleinOctantSATFixedCoinMajority (count)
set_option autoImplicit false

def fields (t : Table 3) (z : Fin t.vertices → Axis) := List.ofFn (fun j : Fin (t.vertices*3) =>
  let p := finProdFinEquiv.symm j
  if p.2=z p.1 then 1 else (0 : ℕ))

private theorem lookup (t : Table 3) (z : Fin t.vertices → Axis) (i : Fin t.vertices) (c : Axis) :
    row t (fields t z) i c=(if c=z i then 1 else 0) := by
  have bound : (finProdFinEquiv (i,c)).val<(fields t z).length := by
    rw [fields,List.length_ofFn]; exact (finProdFinEquiv (i,c)).isLt
  rw [row,List.getElem?_eq_getElem bound,Option.getD_some]
  simp only [fields,List.getElem_ofFn]
  let p := (i,c)
  change (if (finProdFinEquiv.symm (finProdFinEquiv p)).2=z (finProdFinEquiv.symm (finProdFinEquiv p)).1 then 1 else 0)=_
  rw [Equiv.symm_apply_apply]

private theorem weight (t : Table 3) (z : Fin t.vertices → Axis) (i : Fin t.vertices) (c : Axis) :
    fieldWeight t (fields t z) (i,c)=(if c=z i then 1 else 0) := by
  change KleinOctantSATFirstTruePairReadout.value _ (row t (fields t z) i c)=_
  rw [lookup]
  split <;> rfl

theorem unit_ballot (t : Table 3) (z : Fin t.vertices → Axis) (ok : ∀ j,Legal (t.atIndex j) z) :
    yesCount t (fields t z)=4^t.vertices+1 := by
  let chosen : Candidate t := fun i => (z i).castSucc
  have back : axis ∘ chosen=z := by
    funext i; apply Fin.ext; exact Nat.mod_eq_of_lt (z i).isLt
  have us : usable t chosen := ⟨fun i => (z i).isLt,by rw [back]; exact ok⟩
  have masses (a : Candidate t) : charge t (fields t z) a=if a=chosen then 1 else 0 := by
    by_cases same : a=chosen
    · subst a
      have color (i : Fin t.vertices) : axis (chosen i)=z i := congrFun back i
      simp [charge,us,weight,color]
    · rw [ite_eq_right same,charge]
      split_ifs with legal
      · obtain ⟨i,ne⟩ : ∃ i,a i≠chosen i := by simpa only [Function.ne_iff] using same
        have diff : axis (a i)≠z i := by
          intro eq
          apply ne; apply Fin.ext
          exact (Nat.mod_eq_of_lt (legal.1 i)).symm.trans (congrArg Fin.val eq)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [weight,diff]
      · rfl
  have h := KleinOctantSATSignedFaceMajority.yes_count t (fields t z)
  rw [←KleinOctantSATSignedFaceBallot.total] at h
  simp only [masses,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact_mod_cast h

def instanceWord (t : Table 3) (z : Fin t.vertices → Axis) :=
  pairWords (file t) (SAT.writeValues SAT.writeNat (fields t z))

private theorem listed (t : Table 3) (z : Fin t.vertices → Axis) (ok : ∀ j,Legal (t.atIndex j) z) :
    ballot (instanceWord t z)=some (t.vertices,4^t.vertices+1) := by
  have h := SAT.readMany_writeValues SAT.readNat SAT.writeNat SAT.readNat_writeNat (fields t z) []
  rw [List.append_nil,show (fields t z).length=t.vertices*3 by simp [fields]] at h
  simp [ballot,instanceWord,(parse_iff _ t).mpr rfl,h,unit_ballot t z ok]

theorem acceptance_probability (t : Table 3) (z : Fin t.vertices → Axis) (ok : ∀ j,Legal (t.atIndex j) z) :
    let w := instanceWord t z
    (count w : ℚ)/2^(2*w.length+1)=1/2+1/(2*4^t.vertices) := by
  dsimp only
  rw [KleinOctantSATFixedCoinMajority.probability _ (listed t z ok)]
  push_cast
  field_simp

def isolated (v : ℕ) : Table 3 := ⟨v,0,Fin.elim0⟩

theorem isolated_length (v : ℕ) : (instanceWord (isolated v) (fun _ => 0)).length=6*v+5 := by
  let t := isolated v
  let z : Fin t.vertices → Axis := fun _ => 0
  have len : (fields t z).length=t.vertices*3 := by simp [fields]
  have flat : ∀ i : Fin t.vertices, KleinOctantSATSignedBranchScan.rowBits (row t (fields t z) i)=[true,false,false,false] := by
    intro i; simp only [KleinOctantSATSignedBranchScan.rowBits,lookup,z]; rfl
  have dir : (directory t (fields t z)).length=4*v := by
    change _=4*t.vertices
    simp [directory,List.length_flatMap,Function.comp_def,flat,Nat.mul_comm]
  change (pairWords (file t) (SAT.writeValues SAT.writeNat (fields t z))).length=_
  rw [pairWords_length,←directory_eq t _ len,dir]
  have face : (file t).length=v+2 := by
    simp [file,t,isolated,emit,SATBounds.writeNat_length]
  rw [face]; omega

theorem isolated_probability (v : ℕ) :
    let w := instanceWord (isolated v) (fun _ => 0)
    (count w : ℚ)/2^(2*w.length+1)=1/2+1/(2*4^v) :=
  acceptance_probability (isolated v) _ (fun j => Fin.elim0 j)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFairBranchSmallGap
