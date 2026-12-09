/- GID: D5/S3/Geometry/AngularReadouts/SlabRookFrameLabels
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookFrameLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native frame numbers recover the board coordinates, role and letter. On a decoded word the slot labels enforce endpoint and role masks and assign a matrix entry only to a selected row occurrence. -/
import D5.S3.Geometry.AngularReadouts.SlabRookTapeEquiv

namespace D5.S3.Geometry.AngularReadouts.SlabRookFrameLabels
open SlabRookTapeEquiv SlabRookIncidences SlabRookTransitions SlabIncidenceTile
open IntervalSlotReader FreeSlotPolynomial
set_option autoImplicit false

def layout (k : ℕ) : ((Site k × Fin 3) ⊕ Fin 3) ≃ Fin (frames k) :=
  ((Equiv.sumCongr ((Equiv.prodCongr (offset k) (Equiv.refl _)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr (by unfold frames; ring))

def pos {k : ℕ} (p : Site k) (a : Fin 3) := layout k (.inl (p,a))
def tailPos (k : ℕ) (a : Fin 3) := layout k (.inr a)
def along {k : ℕ} (p : Site k) : Fin k := if p.2.1=0 then p.1.2 else p.1.1

theorem pos_val {k : ℕ} (p : Site k) (a : Fin 3) :
    (pos p a).val=start k p.1.1 p.1.2 p.2.1 p.2.2+a.val := by
  change a.val+3*(offset k p).val=_
  rw [offset_index]
  unfold SlabRookWindowWiring.index start
  ring

theorem tail_val (k : ℕ) (a : Fin 3) : (tailPos k a).val=18*k*k+a.val := by
  change 6*(k*k)*3+a.val=_
  ring

def nativeLabel {k : ℕ} (i : Fin (frames k)) (g : Gate) := label k (i,name (slot g))

def leftOK {k : ℕ} (p : Site k) (b : Bool) : Prop :=
  (p.2.2=0 → (along p).val=0 → b=false) ∧ (p.2.2=2 → (along p).val+1=k → b=true)

instance {k : ℕ} (p : Site k) (b : Bool) : Decidable (leftOK p b) := by unfold leftOK; infer_instance

def firstSlot {k : ℕ} (p : Site k) (g : Gate) := ∃ b : Bool, slot g=slot (left b) ∧ leftOK p b

private def core {k : ℕ} (p : Site k) (a : Fin 3) (g : Gate) : Label k :=
  if a=0 then
    if (slot g=slot (left false) ∧ ¬(p.2.2=2 ∧ (along p).val+1=k)) ∨
       (slot g=slot (left true) ∧ ¬(p.2.2=0 ∧ (along p).val=0)) then .one else .zero
  else if a=2 then
    if ∃ s : Fin 3, slot g=slot (right s) then .one else .zero
  else if ∃ s : Fin 3, slot g=roleSlot p.2.2 s then
    if p.2.1=0 ∧ p.2.2=1 ∧ slot g=roleSlot 1 1 then .entry p.1.1 p.1.2 else .one
  else .zero

private theorem native_core {k : ℕ} (p : Site k) (a : Fin 3) (g : Gate) :
    nativeLabel (pos p a) g=core p a g := by
  obtain ⟨⟨i,j⟩,s,r⟩ := p
  let x := (pos ((i,j),s,r) a).val
  have addr : x=18*(i.val*k+j.val)+9*s.val+3*r.val+a.val := pos_val ..
  have below := SlabRookWindowWiring.cell_lt i.isLt j.isLt
  have mul : 18*k*k=18*(k*k) := by ring
  have notTail : ¬ x≥18*k*k := by rw [mul]; omega
  have cell : x/18=i.val*k+j.val := by omega
  have div : x/18/k=i.val := by rw [cell,Nat.mul_comm i.val k,Nat.mul_add_div (by omega : 0<k),Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have mod : x/18%k=j.val := by rw [cell,Nat.mul_comm i.val k,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  have axis : x/9%2=s.val := by omega
  have role : x/3%3=r.val := by omega
  have letter : x%3=a.val := by omega
  have rEq : (⟨x/3%3,by omega⟩ : Fin 3)=r := Fin.ext role
  unfold nativeLabel label core
  simp only [FreeSlotPolynomial.native]
  dsimp only [x] at notTail div mod axis rEq letter
  simp only [notTail,ite_false,div,mod,axis,rEq,letter,along,
    dite_eq_left (And.intro i.isLt j.isLt)]
  have zero : (a.val=0)=(a=0) := propext ((by decide : ∀ z : Fin 3, z.val=0 ↔ z=0) a)
  have two : (a.val=2)=(a=2) := propext ((by decide : ∀ z : Fin 3, z.val=2 ↔ z=2) a)
  have side : (s.val=0)=(s=0) := propext ((by decide : ∀ z : Fin 2, z.val=0 ↔ z=0) s)
  simp only [zero,two,side]
  by_cases hs : s=0 <;> simp [hs]

def tailGate (a : Fin 3) : Gate := if a=1 then 0 else 21

theorem tail_label (k : ℕ) (a : Fin 3) (g : Gate) :
    nativeLabel (tailPos k a) g=if slot g=slot (tailGate a) then .one else .zero := by
  unfold nativeLabel label tailGate
  have ge : (tailPos k a).val≥18*k*k := by rw [tail_val]; omega
  simp only [FreeSlotPolynomial.native,ite_eq_left ge]
  simp [tail_val,Fin.ext_iff]

theorem left_support {k : ℕ} (p : Site k) (g : Gate) :
    nativeLabel (pos p 0) g≠.zero ↔ firstSlot p g := by
  rw [native_core]
  simp only [core,ite_true,ne_eq,firstSlot,Bool.exists_bool,leftOK]
  split <;> simp_all

theorem right_support {k : ℕ} (p : Site k) (g : Gate) :
    nativeLabel (pos p 2) g≠.zero ↔ ∃ s : Fin 3, slot g=slot (right s) := by
  rw [native_core]
  simp only [core,show (2 : Fin 3)≠0 by decide,ite_false,ite_true]
  split <;> simp_all

theorem left_label {k : ℕ} (p : Site k) (b : Bool) :
    nativeLabel (pos p 0) (left b)=if leftOK p b then .one else .zero := by
  rw [native_core]
  cases b <;> simp [core,leftOK,show slot (left true)≠slot (left false) by decide,
    show slot (left false)≠slot (left true) by decide,not_and]

theorem right_label {k : ℕ} (p : Site k) (s : Fin 3) :
    nativeLabel (pos p 2) (right s)=.one := by
  rw [native_core]
  simp [core,show ∃ t : Fin 3, slot (right s)=slot (right t) from ⟨s,rfl⟩]

theorem middle_label {k : ℕ} (p : Site k) (v : Symbol) :
    nativeLabel (pos p 1) (middle v)=
      if v.1=bitAt p.2.2 v.2 then
        if p.2.1=0 ∧ p.2.2=1 ∧ v.1=true then .entry p.1.1 p.1.2 else .one
      else .zero := by
  have mask : (∃ s, slot (middle v)=roleSlot p.2.2 s) ↔ v.1=bitAt p.2.2 v.2 := by
    simpa only [eq_comm (a:=slot (middle v))] using role_decode p.2.2 v.1 v.2
  rw [native_core]
  simp only [core,show (1 : Fin 3)≠0 by decide,show (1 : Fin 3)≠2 by decide,ite_false,mask]
  split <;> rename_i h
  · congr 1
    apply propext
    by_cases r : p.2.2=1
    · rw [r] at h
      have tab : ∀ v : Symbol, v.1=bitAt 1 v.2 → (slot (middle v)=roleSlot 1 1 ↔ v.1=true) := by decide
      rw [tab v h]
    · simp [r]
  · rfl

end D5.S3.Geometry.AngularReadouts.SlabRookFrameLabels
