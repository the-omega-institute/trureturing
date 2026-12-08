/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotReturnBlock
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotReturnBlock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two overlapping nine-step returns force a twelve-step block from any directed two-slot palette to have one constant direction and displacement three or six. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotDifferenceClasses

namespace D5.S3.Geometry.AngularReadouts.TwoSlotReturnBlock
open TwoSlotDifferenceClasses TwoSlotGuardedPaths TwoSlotOrbit FreeSlotPolynomial FreeSlotPrefixSum
open DiagonalSlotBlocks
set_option autoImplicit false

def directed : Fin 3 → Kind := ![.sevenEight,.oneFive,.twoFour]
def increment (r : Fin 3) (bit : Bool) : Fin 9 :=
  if bit then ![8,5,2] r else ![7,1,4] r

theorem moves (r : Fin 3) (a b : Name) (h : kind a b=directed r) (d : Fin 9) :
    possible a b d ↔ ∃ bit, d=increment r bit := by
  rw [table,h]
  exact (show ∀ r : Fin 3, ∀ d : Fin 9, d ∈ differences (directed r) ↔ ∃ bit, d=increment r bit by decide) r d

def partialSum {n : ℕ} (r : Fin 3) (bits : Fin n → Bool) (j : Fin (n+1)) : Fin 9 :=
  (((List.ofFn bits).take j.val).map (increment r)).sum

theorem next {n : ℕ} (r : Fin 3) (bits : Fin n → Bool) (i : Fin n) :
    partialSum r bits i.succ=partialSum r bits i.castSucc+increment r (bits i) := by
  have hi : i.val<(List.ofFn bits).length := by simp
  simp [partialSum,List.take_succ_eq_append_getElem hi]

private theorem nine : ∀ (r : Fin 3) (bits : Fin 9 → Bool),
    partialSum r bits (Fin.last 9)=0 ↔ ∀ i, bits i=bits 0 := by decide +kernel

theorem lock (r : Fin 3) (p : Path 9)
    (mov : ∀ i : Fin 9, ∃ bit, p i.succ-p i.castSucc=increment r bit)
    (ret : p (Fin.last 9)=p 0) : ∃ bit, ∀ i : Fin 9, p i.succ-p i.castSucc=increment r bit := by
  choose bits h using mov
  have trace (j : Fin 10) : p j=p 0+partialSum r bits j := by
    induction j using Fin.induction with
    | zero => simp [partialSum]
    | succ i ih =>
      rw [next,← add_assoc,← ih,← h i]
      abel
  have zero : partialSum r bits (Fin.last 9)=0 := by
    exact add_left_cancel (a:=p 0) (by simpa only [add_zero] using (trace (Fin.last 9)).symm.trans ret)
  exact ⟨bits 0,fun i => (h i).trans (congrArg _ ((nine r bits).mp zero i))⟩

def straight (start : Fin 9) (r : Fin 3) (bit : Bool) (j : Fin 13) := start+j.val • increment r bit

theorem straight_diff (start : Fin 9) (r : Fin 3) (bit : Bool) (i : Fin 12) :
    straight start r bit i.succ-straight start r bit i.castSucc=increment r bit := by simp [straight,add_nsmul]

theorem ends : ∀ (start : Fin 9) (r : Fin 3) (bit : Bool),
    straight start r bit 9=start ∧ straight start r bit 12=straight start r bit 3 ∧
    straight start r bit 12=start+(if bit then 6 else 3) := by decide +kernel

/-- The windows tie positions 0 and 9, and positions 3 and 12. -/
theorem decode (r : Fin 3) (a b : Name) (h : kind a b=directed r) (p : Path 12)
    (mov : ∀ i : Fin 12, possible a b (p i.succ-p i.castSucc))
    (first : p 9=p 0) (last : p 12=p 3) : ∃! bit, p=straight (p 0) r bit := by
  let cut (k : Fin 2) (j : Fin 10) : Fin 13 := ⟨3*k.val+j.val,by omega⟩
  let idx (k : Fin 2) (i : Fin 9) : Fin 12 := ⟨3*k.val+i.val,by omega⟩
  have localMove (k : Fin 2) (i : Fin 9) : ∃ bit,
      p (cut k i.succ)-p (cut k i.castSucc)=increment r bit := (moves r a b h _).mp (mov (idx k i))
  obtain ⟨x,hx⟩ := lock r (p ∘ cut 0) (localMove 0) first
  obtain ⟨y,hy⟩ := lock r (p ∘ cut 1) (localMove 1) last
  have inj : ∀ r : Fin 3, Function.Injective (increment r) := by decide
  have xy : x=y := inj r ((hx 3).symm.trans (hy 0))
  subst y
  have full (i : Fin 12) : p i.succ-p i.castSucc=increment r x := by
    by_cases early : i.val<9
    · let j : Fin 9 := ⟨i.val,early⟩
      have atIdx : idx 0 j=i := Fin.ext (by simp [idx,j])
      rw [← atIdx]
      exact hx j
    · let j : Fin 9 := ⟨i.val-3,by omega⟩
      have atIdx : idx 1 j=i := Fin.ext (by simp [idx,j]; omega)
      rw [← atIdx]
      exact hy j
  have trace : p=straight (p 0) r x := by
    funext j
    induction j using Fin.induction with
    | zero => simp [straight]
    | succ i ih =>
      exact sub_left_inj.mp (by simpa only [ih] using (full i).trans (straight_diff (p 0) r x i).symm)
  refine ⟨x,trace,?_⟩
  intro z eq
  apply inj r
  have stepZ := straight_diff (p 0) r z 0
  rw [← eq] at stepZ
  exact stepZ.symm.trans (full 0)

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The payload frame reads the orientation; both helper frames have unit weight. -/
def mark (a b : Name) (r : Fin 3) (w : Fin m × Bool → R) (j : Fin (3*m) × Bool) : R :=
  if j.1.val%3=0 then
    w (⟨j.1.val/3,by omega⟩,decide (admits (if j.2 then b else a) (increment r true)))
  else 1

theorem weighted_step (r : Fin 3) (a b : Name) (h : kind a b=directed r) (w : Fin m × Bool → R)
    (i : Fin m) (bit : Bool) : factor a b (mark a b r w) i (increment r bit)=w (i,bit) := by
  have letters : ∀ (a b : Name) (r : Fin 3), kind a b=directed r →
      ((∀ z, admits a (increment r z) ↔ z=false) ∧ (∀ z, admits b (increment r z) ↔ z=true)) ∨
      ((∀ z, admits a (increment r z) ↔ z=true) ∧ (∀ z, admits b (increment r z) ↔ z=false)) := by decide +kernel
  have other : ∀ (r : Fin 3) (z : Bool), 6-increment r z=increment r (!z) := by decide
  rcases letters a b r h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> cases bit <;>
    simp [factor,linear,other,ha,hb,mark,frame]

end D5.S3.Geometry.AngularReadouts.TwoSlotReturnBlock
