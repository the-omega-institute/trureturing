/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPermissionWires
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPermissionWires
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For fixed CNF dimensions every bit of the unguarded dense grid permission table is a constant, a source occurrence bit or its negation. The selected address and both Boolean outcomes are independent of the input matrix. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPermissionPayload

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPermissionWires
set_option autoImplicit false

open KleinOctantBinaryGrid KleinOctantBinaryCNF KleinOctantMixedClausePairs KleinOctantDenseClauseVerifier
open KleinOctantClausePinTable KleinOctantClauseBits KleinOctantClauseLayout KleinOctantClauseFiber
open KleinOctantBinaryTests TernarySupportTransfer KleinOctantPermissionPayload
variable {c n : ℕ}
abbrev InputBit (c n : ℕ) := (Fin c × Fin n) × Bool

def origin (i : Fin (c+n*2+1)) (h : ℕ) : Option (InputBit c n) := do
  let .inl (.inl r) := (rows c n).symm i | none
  if shift i≤h then
    if lo : h-shift i<n*2+1 then
      let .inl (j,p) := (vars n).symm ⟨h-shift i,lo⟩ | none
      return ((r,j),p)
    else none
  else none

private theorem middle {f g : Matrix c n} {i : Fin (c+n*2+1)} {h : ℕ}
    (same : ∀ a : InputBit c n, origin i h=some a → f a.1.1 a.1.2 a.2=g a.1.1 a.1.2 a.2)
    (j : Fin (n*2+1)) (atj : h=shift i+j.val) : clauseSet f i j=clauseSet g i j := by
  subst h
  unfold clauseSet
  cases er : (rows c n).symm i with
  | inr u => cases (vars n).symm j <;> rfl
  | inl v =>
    cases v with
    | inr v => cases (vars n).symm j <;> rfl
    | inl r =>
      cases ev : (vars n).symm j with
      | inr u => rfl
      | inl v =>
        rcases v with ⟨k,p⟩
        apply same ((r,k),p)
        simp [origin,er,ev,j.isLt]

private theorem masked_eq {N : ℕ} {s t : Mask N} {k h : ℕ} (top : ℕ) (v : Bool)
    (hm : ∀ j : Fin N, h=k+j.val → s j=t j) : atBit k top s h v ↔ atBit k top t h v := by
  unfold atBit
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro e
  rw [hm j e]

private theorem threshold_eq (f g : Matrix c n) (i : Fin (c+n*2+1)) :
    threshold (4^i.val) (clauseSet f i) (signs c n i)=threshold (4^i.val) (clauseSet g i) (signs c n i) := by
  cases er : (rows c n).symm i with
  | inr u => simp [threshold,signs,er,sign]
  | inl v =>
    cases v with
    | inl r => simp [threshold,signs,er,sign]
    | inr v =>
      have e : clauseSet f i=clauseSet g i := by
        funext j
        simp only [clauseSet,er]
        cases (vars n).symm j <;> rfl
      rw [e]

theorem local_bit (f g : Matrix c n) (i : Fin (c+n*2+1)) (j : Fin 107)
    (h : Fin (width (c+n*2) (n*2+1))) (v : Digit)
    (same : ∀ a : InputBit c n, origin i h.val=some a → f a.1.1 a.1.2 a.2=g a.1.1 a.1.2 a.2) :
    permission (clauseSet f) (signs c n) i j h v=permission (clauseSet g) (signs c n) i j h v := by
  unfold permission
  rw [decide_eq_decide]
  unfold permits
  rw [threshold_eq f g i]
  have eq := middle same
  rw [propext (masked_eq (greenTop i) _ eq)]
  rw [propext (masked_eq (s:=fun k => !(clauseSet f i k)) (t:=fun k => !(clauseSet g i k)) 1 _
    (fun k e => congrArg Bool.not (eq k e)))]

/-- With the dimensions fixed, neither the address nor the two values read the source matrix. -/
structure Wire (c n : ℕ) where
  address : Option (InputBit c n)
  low : Bool
  high : Bool

def Wire.eval (w : Wire c n) (f : Matrix c n) :=
  if w.address.any (fun a => f a.1.1 a.1.2 a.2) then w.high else w.low

def wire (i : Fin (c+n*2+1)) (j : Fin 107) (h : Fin (width (c+n*2) (n*2+1))) (v : Digit) : Wire c n :=
  ⟨origin i h.val,permission (clauseSet (fun _ _ _ => false)) (signs c n) i j h v,
    permission (clauseSet (fun _ _ _ => true)) (signs c n) i j h v⟩

theorem wire_eq (f : Matrix c n) (i j h v) :
    (wire i j h v).eval f=permission (clauseSet f) (signs c n) i j h v := by
  unfold Wire.eval wire
  cases e : origin (c:=c) (n:=n) i h.val with
  | none =>
    simp only [Option.any_none,Bool.false_eq_true,ite_false]
    apply local_bit
    simp [e]
  | some a =>
    cases b : f a.1.1 a.1.2 a.2 <;>
      simp only [Option.any_some,b,Bool.false_eq_true,ite_false,ite_true] <;>
      apply local_bit <;> intro a' ha <;> rw [e] at ha <;> cases ha <;> exact b.symm

def table (c n : ℕ) := List.ofFn fun k =>
  let a : Addr (c+n*2) (width (c+n*2) (n*2+1)) := permIndex.symm k
  wire (c:=c) (n:=n) a.1.1.1 a.1.1.2 a.1.2 a.2

theorem table_eq (f : Matrix c n) : (table c n).map (fun w => w.eval f)=payload f := by
  simp only [table,List.map_ofFn,payload,permissionBits]
  apply congrArg List.ofFn
  funext k
  exact wire_eq f ..

open KleinOctantThirdsLink

def slot (i : Fin (c+n*2+1)) (j : Fin (n*2+1)) : Fin (width (c+n*2) (n*2+1)) :=
  ⟨shift i+j.val,by unfold shift width; omega⟩

private theorem at_slot {N : ℕ} (s : Mask N) (k top : ℕ) (j : Fin N) :
    atBit k top s (k+j.val) true ↔ s j=true := by
  constructor
  · intro h
    cases e : s j
    · exact Bool.noConfusion (h.2.1 j rfl e)
    · rfl
  · intro yes
    refine ⟨fun bad => (by omega : False).elim,fun i eq no => ?_,fun i eq => (by omega : False).elim⟩
    have e : i=j := Fin.ext (by omega)
    simp_all

private theorem coordinates (s : KleinOctantClauseReduction.Clauses (c+n*2) (n*2+1))
    (p : Fin (c+n*2+1) → Bool) (i) (j : Fin (n*2+1)) :
    permission s p i (coord 3 1) (slot i j) 1=s i j ∧
    permission s p i (slack 34) (slot i j) 1= !(s i j) := by
  have other (v : Vertex) (hv : v=8 ∨ v=7 ∨ v=10) (t : Color) :
      coord 3 1≠coord v t ∧ slack 34≠coord v t := by
    rcases hv with rfl|rfl|rfl <;> fin_cases t <;> decide
  have gates (u : Fin 107) (hu : u=coord 3 1 ∨ u=slack 34) :
      (∀ v : Vertex, v=8 ∨ v=7 ∨ v=10 → ∀ t, u=coord v t → true=(KleinOctantClauseReduction.scale (c+n*2) (n*2+1)).testBit (slot i j).val) := by
    intro v hv t eq
    rcases hu with rfl|rfl
    · exact ((other v hv t).1 eq).elim
    · exact ((other v hv t).2 eq).elim
  have different : coord 3 1≠coord 4 0 ∧ coord 3 1≠coord 3 2 ∧ coord 3 1≠slack 34 ∧ coord 3 1≠coord 3 0 ∧
      slack 34≠coord 4 0 ∧ slack 34≠coord 3 2 ∧ slack 34≠coord 3 1 ∧ slack 34≠coord 3 0 := by decide
  obtain ⟨a,b,d,e,f,g,h,k⟩ := different
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp only [permission,decide_eq_true_eq,permits]
  · simp [a,b,d,e,slot,at_slot]
    intro _
    simpa [slot] using gates _ (Or.inl rfl)
  · simp [f,g,h,k,slot,at_slot]
    intro _
    simpa [slot] using gates _ (Or.inr rfl)

/-- The two designated physical permissions recover the source bit and its complement. -/
theorem literal_cells (f : Matrix c n) (r : Fin c) (j : Fin n) (p : Bool) :
    let i := rows c n (.inl (.inl r))
    let h := slot i (vars n (.inl (j,p)))
    permission (clauseSet f) (signs c n) i (coord 3 1) h 1=f r j p ∧
    permission (clauseSet f) (signs c n) i (slack 34) h 1= !(f r j p) := by
  simpa [clauseSet,selected] using
    coordinates (clauseSet f) (signs c n) (rows c n (.inl (.inl r))) (vars n (.inl (j,p)))

theorem constant_elsewhere (f g : Matrix c n) (i j h v)
    (other : v≠1 ∨ (j≠coord 3 1 ∧ j≠slack 34)) :
    permission (clauseSet f) (signs c n) i j h v=permission (clauseSet g) (signs c n) i j h v := by
  unfold permission
  rw [decide_eq_decide]
  unfold permits
  rw [threshold_eq f g i]
  rcases other with digit|⟨green,edge⟩
  · fin_cases v
    · simp [atBit]
    · exact (digit rfl).elim
  · simp [green,edge]


end D5.S3.Geometry.AngularReadouts.KleinOctantPermissionWires
