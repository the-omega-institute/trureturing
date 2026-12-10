/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallSingleCover
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallSingleCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: All vertex covers of a balanced bipartite graph are counted by the boundary zero rectangles of one Boolean matrix of order 2n+1. Testing a cover-count upper bound takes one strict Hall comparison with a nonpositive integer threshold. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallImplications
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCoverLayers

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSingleCover
set_option autoImplicit false

open Finset Equiv MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATMultipleCutBudget
open KleinOctantSATHallEdgeSieve KleinOctantSATHallPaddedRectangles KleinOctantSATHallCoverLayers
open KleinOctantSATHallImplications KleinOctantSATHallThreshold
variable {n : ℕ}

def arcs (x : Bits n) (i j : Fin (n+n)) : Bool :=
  match number.symm i,number.symm j with
  | .inl a,.inr b => x (a,b)
  | _,_ => false

private def swapLeft (n : ℕ) : Mask n ≃ Mask n where
  toFun d := d.toLeftᶜ.disjSum d.toRight
  invFun d := d.toLeftᶜ.disjSum d.toRight
  left_inv := by intro d; simp [toLeft_disjSum_toRight]
  right_inv := by intro d; simp [toLeft_disjSum_toRight]

def orientation (n : ℕ) : Mask n ≃ Finset (Fin (n+n)) :=
  (swapLeft n).trans number.finsetCongr

theorem correct (x : Bits n) (D : Mask n) : Closed (arcs x) (orientation n D) ↔ Cover x D := by
  have left (i : Fin n) : number (.inl i)∈orientation n D ↔ Sum.inl i∉D := by
    simp [orientation,swapLeft,finsetCongr_apply]
  have right (j : Fin n) : number (.inr j)∈orientation n D ↔ Sum.inr j∈D := by
    simp [orientation,swapLeft,finsetCongr_apply]
  constructor
  · intro h ⟨i,j⟩ hit
    by_contra! no
    have z := h _ ((left i).mpr no.1) _ (mem_compl.mpr (mt (right j).mp no.2))
    simp [arcs,hit] at z
  · intro cover i hi j hj
    obtain ⟨a,rfl⟩ := number.surjective i
    obtain ⟨b,rfl⟩ := number.surjective j
    cases a with
    | inr i => simp [arcs]
    | inl i =>
      cases b with
      | inl j => simp [arcs]
      | inr j =>
        have out := (left i).mp hi
        have out' := mt (right j).mpr (mem_compl.mp hj)
        cases v : x (i,j) with
        | false => simp [arcs,v]
        | true => exact ((cover (i,j) v).elim out out').elim

def graph (x : Bits n) (p : Cell ((n+n)+1)) : Bool :=
  Fin.cases false (fun i => Fin.cases false (fun j => decide (i=j) || arcs x i j) p.2) p.1

private theorem entry_eq (x : Bits n) :
    bit (graph x)=matrix (arcs x) (fun _ => 1) (fun _ => 1) 1 := by
  funext ⟨i,j⟩
  induction i using Fin.cases with
  | zero => induction j using Fin.cases <;> simp [bit,graph,matrix,KleinOctantSATHallImplications.factor]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [bit,graph,matrix,KleinOctantSATHallImplications.factor]
    | succ j => by_cases e : i=j <;> cases h : arcs x i j <;> simp [bit,graph,matrix,KleinOctantSATHallImplications.factor,e,h]

theorem exact_value (x : Bits n) :
    aeval (bit (graph x)) (polynomial (bank ((n+n)+1) ((n+n)+1))) = 1-((covers x).card:ℚ) := by
  classical
  rw [entry_eq,evaluate]
  simp only [prod_const_one,mul_one,one_mul]
  rw [←(orientation n).sum_comp (fun s => if Closed (arcs x) s then (1:ℚ) else 0)]
  simp only [correct,sum_boole,covers]

open scoped Classical in
theorem parsimonious (x : Bits n) :
    ((bank ((n+n)+1) ((n+n)+1)).filter (KleinOctantSATHallRectangles.Blank (graph x))).card=(covers x).card := by
  have h := exact_value x
  rw [counts] at h
  exact_mod_cast sub_right_injective h

theorem at_most (x : Bits n) (t : ℕ) :
    -(t:ℚ) < aeval (bit (graph x)) (polynomial (bank ((n+n)+1) ((n+n)+1))) ↔ (covers x).card≤t := by
  rw [exact_value]
  have h : -(t:ℚ)<1-((covers x).card:ℚ) ↔ ((covers x).card:ℚ)<((t+1:ℕ):ℚ) := by push_cast; constructor <;> intro e <;> linarith
  rw [h]
  exact_mod_cast Nat.lt_succ_iff


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSingleCover
