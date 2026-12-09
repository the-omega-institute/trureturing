/- GID: D5/S3/Geometry/AngularReadouts/TernaryCarryWindow
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TernaryCarryWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three binary numerators have the prescribed sum exactly when consecutive triples of bit columns pass fixed local tests, including the terminal overflow test. No auxiliary carry witness is needed. -/
import D5.S3.Geometry.AngularReadouts.TernarySupportTransfer

namespace D5.S3.Geometry.AngularReadouts.TernaryCarryWindow
set_option autoImplicit false

open TernarySupportTransfer
variable {b : ℕ}
abbrev Bits := Fin 3 → Digit
structure Col where
  bits : Bits
  target : Digit

def empty : Col := ⟨fun _ => 0,0⟩
def totalBits (x : Col) := (x.bits 0).val+(x.bits 1).val+(x.bits 2).val
def high (x : Col) := totalBits x/2
def low (x : Col) := totalBits x%2

/-- After carry-save addition, the output bit determines the unique incoming binary carry. -/
def required (prev cur : Col) := (low cur+high prev+cur.target.val)%2
def outgoing (prev cur : Col) := (low cur+high prev+required prev cur)/2

def windows : {b : ℕ} → (Fin b → Col) → Col → Col → Prop
  | 0,_,u,v => high v+outgoing u v=0
  | _+1,z,u,v => outgoing u v=required v (z 0) ∧ windows (fun i => z i.succ) v (z 0)

def rowSum (z : Fin b → Col) := readWord (fun i => (z i).bits 0)+
  readWord (fun i => (z i).bits 1)+readWord (fun i => (z i).bits 2)
def targetSum (z : Fin b → Col) := readWord (fun i => (z i).target)

private theorem high_le (v : Col) : high v≤1 := by
  have := (v.bits 0).isLt
  have := (v.bits 1).isLt
  have := (v.bits 2).isLt
  unfold high totalBits
  omega

private theorem out_le (u v : Col) : outgoing u v≤1 := by
  have := high_le u
  unfold outgoing required low
  omega

private theorem step (n a c d x y : ℕ) (hn : n≤3) (ha : a≤1) (hc : c≤1) (hd : d≤1) :
    (c=(n%2+a+d)%2 ∧ n/2+(n%2+a+(n%2+a+d)%2)/2+x=y) ↔ a+c+(n+2*x)=d+2*y := by
  interval_cases n <;> interval_cases a <;> interval_cases c <;> interval_cases d <;> omega

theorem windows_iff (z : Fin b → Col) (u v : Col) :
    windows z u v ↔ high v+outgoing u v+rowSum z=targetSum z := by
  induction b generalizing u v with
  | zero => simp [windows,rowSum,targetSum,readWord]
  | succ b ih =>
    rw [windows,ih]
    let s := fun i : Fin b => z i.succ
    have expand : rowSum z=totalBits (z 0)+2*rowSum s := by
      simp only [rowSum,readWord,s,totalBits]
      omega
    have target : targetSum z=(z 0).target.val+2*targetSum s := rfl
    rw [expand,target]
    have carry := out_le u v
    have digit := (z 0).target.isLt
    have majority := high_le v
    change (outgoing u v=required v (z 0) ∧
      high (z 0)+outgoing v (z 0)+rowSum s=targetSum s) ↔ _
    apply step _ _ _ _ _ _ _ majority carry (by omega)
    have := ((z 0).bits 0).isLt
    have := ((z 0).bits 1).isLt
    have := ((z 0).bits 2).isLt
    unfold totalBits
    omega

theorem exact (z : Fin b → Col) : windows z empty empty ↔ rowSum z=targetSum z := by
  simpa [empty,high,outgoing,low,required,totalBits] using windows_iff z empty empty


end D5.S3.Geometry.AngularReadouts.TernaryCarryWindow
