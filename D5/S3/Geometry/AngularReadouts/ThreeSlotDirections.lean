/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotDirections
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotDirections
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Frame-specific three-slot substitutions read the two directed unit increments independently, with an exact weighted graph sum and a triangle lift obstruction. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotWeights

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotDirections
open IntervalTape IntervalSlotReader FreeSlotPolynomial FreeSlotPrefixSum DiagonalSlotBlocks
open DiagonalSlotTransfer DiagonalSlotWiring SlotVisibleFrame VisibleGateResidue ThreeSlotWeights MvPolynomial
set_option autoImplicit false
variable {m : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- An unmarked step allows all nonzero differences modulo three. A marked step reads +1 or -1 modulo nine. -/
def kernel (mode : Option (R × R)) (a b : Fin 9) : R :=
  match mode with
  | none => if residue3 a=residue3 b then 0 else 1
  | some (x,y) => if b-a=1 then x else if b-a=8 then y else 0

def phases (mode : Option (R × R)) (j : Fin 3) : Fin 3 → R :=
  match mode with
  | none => fun _ => 1
  | some (x,y) => ![![1,0,0],![0,y,x],fun _ => 1] j

def weights (mode : Fin m → Option (R × R)) (j : Fin (3*m)) : Fin 3 → R :=
  phases (mode ⟨j.val/3,by omega⟩) ⟨j.val%3,by omega⟩

omit [Algebra ℚ R] in
theorem local_rule (mode : Fin m → Option (R × R)) (i : Fin m) (a b : Fin 9) :
    interaction (weights mode) i a b=kernel (mode i) a b := by
  have at_frame (k : Fin 3) : weights mode (frame i k)=phases (mode i) k := by
    simp [weights,frame,Nat.mul_add_div,Nat.div_eq_of_lt k.isLt,Nat.mod_eq_of_lt k.isLt]
  have shift : ∀ a : Fin 9, residue3 (a+6)=residue3 a := by decide
  have signs : ∀ a b : Fin 9,
      (b-a=1 → residue3 a≠residue3 b ∧ digit a b=0 ∧ digit b (a+6)=2) ∧
      (b-a=8 → residue3 a≠residue3 b ∧ digit a b=0 ∧ digit b (a+6)=1) ∧
      (b-a≠1 → b-a≠8 → residue3 a≠residue3 b → digit a b≠0) := by decide
  simp only [interaction,weight,at_frame,shift]
  cases h : mode i with
  | none =>
    by_cases eq : residue3 a=residue3 b <;> simp [kernel,phases,eq,eq_comm]
  | some xy =>
    obtain ⟨x,y⟩ := xy
    by_cases p : b-a=1
    · obtain ⟨ne,first,second⟩ := (signs a b).1 p
      simp [kernel,phases,p,ne,Ne.symm ne,first,second]
    · by_cases q : b-a=8
      · obtain ⟨ne,first,second⟩ := (signs a b).2.1 q
        simp [kernel,phases,q,ne,Ne.symm ne,first,second]
      · by_cases eq : residue3 a=residue3 b
        · simp [kernel,p,q,eq]
        · have off := (signs a b).2.2 p q eq
          have zero : ∀ k : Fin 3, k≠0 → (![1,0,0] : Fin 3 → R) k=0 := by
            intro k; fin_cases k <;> simp
          simp [kernel,phases,p,q,eq,Ne.symm eq,zero _ off]

theorem paths (mode : Fin m → Option (R × R)) (ws : List Window) :
    aeval (atFrame (weights mode)) (unrestricted (3*m) (compile m ws)) =
      ∑ c : Path m, if allowed c ws then ∏ i : Fin m, kernel (mode i) (c i.castSucc) (c i.succ) else 0 := by
  simp only [frames,local_rule]

theorem graph {V : Type*} [Fintype V] [DecidableEq V] (name : Fin (m+1) → V)
    (anchor : V → Fin (m+1)) (rep : ∀ v, name (anchor v)=v) (mode : Fin m → Option (R × R)) :
    aeval (atFrame (weights mode)) (unrestricted (3*m) (compile m (ties name anchor))) =
      ∑ c : V → Fin 9, if c (name 0)=1 then
        ∏ i : Fin m, kernel (mode i) (c (name i.castSucc)) (c (name i.succ)) else 0 := by
  rw [paths]
  have h := contract_weight name anchor rep [] (fun c =>
    ∏ i : Fin m, kernel (mode i) (c i.castSucc) (c i.succ))
  simpa only [List.append_nil,allowed,List.not_mem_nil,false_implies,implies_true,and_true,Function.comp_apply] using h

def triangle : Fin 4 → Fin 3 := ![0,1,2,0]
def triangleAnchor : Fin 3 → Fin 4 := ![0,1,2]

/-- All three marked edges cannot lift a proper ternary triangle to signed unit steps in nine states. -/
theorem triangle_zero (xy : Fin 3 → R × R) :
    aeval (atFrame (weights (fun i => some (xy i))))
      (unrestricted 9 (compile 3 (ties triangle triangleAnchor)))=0 := by
  rw [graph triangle triangleAnchor (by decide)]
  apply Finset.sum_eq_zero
  intro c _
  have impossible : ∀ c : Fin 3 → Fin 9, ∃ i : Fin 3,
      c (triangle i.succ)-c (triangle i.castSucc)≠1 ∧ c (triangle i.succ)-c (triangle i.castSucc)≠8 := by decide +kernel
  obtain ⟨i,p,q⟩ := impossible c
  split
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [kernel,p,q]
  · rfl

theorem triangle_ternary : (Finset.univ.filter (fun c : Fin 3 → Fin 3 =>
    c (triangle 0)=1 ∧ ∀ i : Fin 3, c (triangle i.castSucc)≠c (triangle i.succ))).card=2 := by decide

def backtrack : Fin 3 → Fin 2 := ![0,1,0]
def backtrackAnchor : Fin 2 → Fin 3 := ![0,1]

/-- Independently marking the two reads of one edge retains the two opposite orientations. -/
theorem backtrack_value (x y u v : R) :
    aeval (atFrame (weights (fun i : Fin 2 => some (![ (x,y),(u,v) ] i))))
      (unrestricted 6 (compile 2 (ties backtrack backtrackAnchor)))=x*v+y*u := by
  rw [graph backtrack backtrackAnchor (by decide)]
  let f (c : Fin 2 → Fin 9) : R := if c 0=1 then kernel (some (x,y)) (c 0) (c 1) *
    kernel (some (u,v)) (c 1) (c 0) else 0
  have eq (c : Fin 2 → Fin 9) : (if c (backtrack 0)=1 then ∏ i : Fin 2,
      kernel (some (![ (x,y),(u,v) ] i)) (c (backtrack i.castSucc)) (c (backtrack i.succ)) else 0)=f c := by
    rw [Fin.prod_univ_two]; rfl
  simp only [eq]
  rw [← (finTwoArrowEquiv (Fin 9)).symm.sum_comp f,Fintype.sum_prod_type]
  change (∑ a : Fin 9, ∑ b : Fin 9, if a=1 then kernel (some (x,y)) a b * kernel (some (u,v)) b a else 0) = _
  simp only [← Finset.ite_sum_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have term (b : Fin 9) : kernel (some (x,y)) 1 b * kernel (some (u,v)) b 1 =
      (if b=2 then x*v else 0) + (if b=0 then y*u else 0) := by
    fin_cases b <;> simp [kernel,show (-1 : Fin 9)=8 by decide]
  simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end D5.S3.Geometry.AngularReadouts.ThreeSlotDirections
