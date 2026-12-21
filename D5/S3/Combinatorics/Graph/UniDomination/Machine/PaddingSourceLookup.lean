/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingSourceLookup
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Source Lookup for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingScan
import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingCellCounters
import D5.S3.Combinatorics.Graph.UniDomination.Machine.MatrixStride

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram MachineVerifier
open Complexity.StackMachine (Registers set branch)

private def readHead : Program 14 (Fin 3) where
  start := 0
  code q := if q = 0 then .peek 0 1 1 2 else .halt (q = 2)

private theorem exec_readHead (r : Registers 14) :
    Exec readHead readHead.start r 2 ((r 0).headD false,r) := by
  cases h : r 0 with
  | nil =>
    apply Exec.next (q' := 1) (r' := r)
    · simp [StackProgram.step,readHead,h,branch]
    · exact .halt (by simp [StackProgram.step,readHead,h])
  | cons b tail =>
    cases b
    · apply Exec.next (q' := 1) (r' := r)
      · simp [StackProgram.step,readHead,h,branch]
      · exact .halt (by simp [StackProgram.step,readHead,h])
    · apply Exec.next (q' := 2) (r' := r)
      · simp [StackProgram.step,readHead,h,branch]
      · exact .halt (by simp [StackProgram.step,readHead,h])

private def clearThenHalt (b : Bool) :=
  seq (StackWords.clear (k := 14) 0) (stop 14 b)

/-- Read a source payload bit at the prepared unary offset in register four.
The payload in register eleven and all other registers are restored. -/
def sourceLookup :=
  seq (StackWords.copy (k := 14) 11 0 1) <|
  seq (stride 0 4 1) <|
  StackControl.choose readHead (clearThenHalt true) (clearThenHalt false)

def sourceLookupEncoding :=
  StackWords.copyMapEncoding.sum <|
  strideEncoding.sum <|
  StackControl.chooseEncoding (Encoding.fin 2) (Encoding.bool.sum Encoding.unit)

private theorem headD_drop (data : Word) (i : Nat) :
    (data.drop i).headD false = data[i]?.getD false := by
  induction i generalizing data with
  | zero => cases data <;> rfl
  | succ i ih => cases data <;> simp [ih]

theorem exec_sourceLookup (r : Registers 14) (i : Nat) (h₀ : r 0 = [])
    (h₁ : r 1 = []) (h₄ : r 4 = Unary i) :
    ∃ u ≤ 6*(r 11).length+7*i+15,
      Exec sourceLookup sourceLookup.start r u ((r 11)[i]?.getD false,r) := by
  let data := r 11
  let s := set r 0 data
  let v := set r 0 (data.drop i)
  have hcopy := StackWords.exec_copy (k := 14) 11 0 1
    (by decide) (by decide) (by decide) r h₁
  rw [h₀] at hcopy
  simp only [List.length_nil, Nat.zero_add] at hcopy
  have hdrop := exec_stride (k := 14) 0 4 1 (by decide) (by decide) (by decide) i s
    (by simpa [s] using h₄) (by simpa [s] using h₁)
  have hv : set s 0 ((s 0).drop i) = v := by simp [s,v]
  rw [hv] at hdrop
  have hread := exec_readHead v
  let b := (data.drop i).headD false
  have hread' : Exec readHead readHead.start v 2 (b,v) := by simpa [v,b] using hread
  have hclear := StackWords.exec_clear 0 v
  have heq : set v 0 [] = r := by rw [show set v 0 [] = set r 0 [] by simp [v], ← h₀]; exact StackWords.set_unchanged _ _
  rw [heq] at hclear
  have hfinish : Exec (if b then clearThenHalt true else clearThenHalt false)
      (if b then clearThenHalt true else clearThenHalt false).start v
      ((v 0).length+2+1) (b,r) := by
    cases hb : b
    · exact exec_seq _ _ hclear (exec_stop _ false r)
    · exact exec_seq _ _ hclear (exec_stop _ true r)
  have hend := StackControl.exec_choose _ (clearThenHalt true) (clearThenHalt false) hread' hfinish
  have h := exec_seq _ _ hcopy (exec_seq _ _ hdrop hend)
  have hlen : (v 0).length ≤ data.length := by simp [v]
  refine ⟨5*data.length+6+(7*i+4+(2+((v 0).length+2+1))), ?_, ?_⟩
  · change _ ≤ 6*data.length+7*i+15
    omega
  · change Exec sourceLookup (.inl (.inl false)) r _ _
    dsimp only [b] at h
    rw [headD_drop] at h
    exact h

/-- The source block uses the original row-major offset; its counted lookup
can be called after the cell program has computed that offset. -/
theorem exec_sourceBlock (r : Registers 14) (m q i j : Nat)
    (hi : i < m) (hj : j < m) (h₀ : r 0 = []) (h₁ : r 1 = [])
    (h₄ : r 4 = Unary (m*i+j)) :
    ∃ u ≤ 6*(r 11).length+7*(m*i+j)+15,
      Exec sourceLookup sourceLookup.start r u (cellFromCounters m q (r 11) i j,r) := by
  simpa only [cellFromCounters, hi, hj, and_self, ite_true] using
    exec_sourceLookup r (m*i+j) h₀ h₁ h₄

end GraphDomination45946.MachinePadding
