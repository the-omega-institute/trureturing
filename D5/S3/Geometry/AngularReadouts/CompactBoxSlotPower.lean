/- GID: D5/S3/Geometry/AngularReadouts/CompactBoxSlotPower
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CompactBoxSlotPower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed nonnegative slot row on a complete binary-bounded primitive-ray box has exactly one contributing triple and a witness sum of exponential degree. -/
import D5.S3.Geometry.AngularReadouts.BinarySlotDegree
import D5.S3.Geometry.AngularReadouts.SortedRayRecords

namespace D5.S3.Geometry.AngularReadouts.CompactBoxSlotPower
open BlueprintRayAddress IntervalBlueprintSlots IntervalSlotReader BinarySlotDegree
open ProjectiveRayTerminal Polynomial
set_option autoImplicit false
noncomputable section

private def row (s : Slot) : ℚ[X] := if s=(0,0) then X else 0

def value (m : ℕ) (p : Ray) : ℚ[X] := (do
  let ds ← primitiveRead (3*2^m) p
  let ks ← SortedRayRecords.parse ds
  return SlotWeightFilter.term (List.replicate (2^m) row) ((gates 0 ks).map slot)).getD 0

private theorem gate_term (gs : List Gate) (n : ℕ) :
    SlotWeightFilter.term (List.replicate n row) (gs.map slot) =
      if gs=List.replicate n 0 then X^n else 0 := by
  have one : ∀ g : Gate, slot g=(0,0) ↔ g=0 := by decide
  induction n generalizing gs with
  | zero => cases gs <;> simp [SlotWeightFilter.term]
  | succ n ih =>
    cases gs with
    | nil => simp [List.replicate_succ,SlotWeightFilter.term]
    | cons g gs =>
      rw [List.replicate_succ,List.map_cons,SlotWeightFilter.term,ih]
      by_cases h : g=0 <;> by_cases tail : gs=List.replicate n 0 <;>
        simp [List.replicate_succ,row,one,h,tail,pow_succ']

private theorem unique_blocks (ks : List Block) (n : ℕ) :
    gates 0 ks=List.replicate n 0 ↔ ks=List.replicate n (1,1,1) := by
  have inv : ∀ k : Block, (frameRead 0 k).1=0 ↔ k=(1,1,1) := by decide
  have reset : (frameRead 0 (1,1,1)).2=0 := by decide
  induction ks generalizing n with
  | nil => cases n <;> simp [gates,List.replicate_succ]
  | cons k ks ih =>
    cases n with
    | zero => simp [gates]
    | succ n =>
      by_cases h : k=(1,1,1) <;> simp [gates,List.replicate_succ,inv,h,reset,ih]

private theorem parse_inverse (ds : Word) (ks : List Block)
    (h : SortedRayRecords.parse ds=some ks) : ds=word ks := by
  induction ds using SortedRayRecords.parse.induct generalizing ks with
  | case1 => cases h; rfl
  | case2 a b c ds ih =>
    obtain ⟨tail,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ih tail ok]; rfl
  | case3 ds nonempty short =>
    match ds with
    | [] => exact (nonempty rfl).elim
    | [_] | [_,_] => contradiction
    | a::b::c::rest => exact (short a b c rest rfl).elim

private theorem selected (m : ℕ) (p : Ray) :
    primitiveRead (3*2^m) p=some (word (frames m)) ↔ p=ray m := by
  have witness : primitiveRead (3*2^m) (ray m)=some (word (frames m)) := by
    have unit : ProjectiveRayTerminal.content (ray m)=1 := by simp [ProjectiveRayTerminal.content,ray]
    simp [primitiveRead,unit,observe,BinarySlotDegree.native,balanced]
  have ref := (primitive_iff ..).mp witness
  rw [primitive_iff,← ref.2,and_iff_right ref.1]

theorem value_eq (m : ℕ) (p : Ray) :
    value m p=if p=ray m then X^(2^m) else 0 := by
  by_cases h : p=ray m
  · subst p
    have ok := (selected m (ray m)).mpr rfl
    simp [value,ok,SortedRayRecords.parse_word,gate_term,unique_blocks,frames]
  · have off := (selected m p).not.mpr h
    cases raw : primitiveRead (3*2^m) p with
    | none => simp [value,raw,h]
    | some ds =>
      cases parsed : SortedRayRecords.parse ds with
      | none => simp [value,raw,parsed,h]
      | some ks =>
        have other : ks≠frames m := by
          intro eq
          apply off
          rw [raw,parse_inverse ds ks parsed,eq]
        simp [value,raw,parsed,gate_term,unique_blocks,h,frames] at other ⊢
        exact other

def boxSum (m : ℕ) : ℚ[X] :=
  let cap := (ray m).1
  ∑ p ∈ Finset.Iic ((cap,cap,cap) : Ray), value m p

theorem box_exact (m : ℕ) : boxSum m=X^(2^m) := by
  have inside : ray m ≤ ((ray m).1,(ray m).1,(ray m).1) := by
    change _≤_ ∧ 1≤6*2^m+1 ∧ 1≤6*2^m+1
    exact ⟨le_refl _,by omega,by omega⟩
  simp [boxSum,value_eq,Finset.mem_Iic,inside]

/-- The two varying fields are one common coordinate cap and the digit depth. -/
def inputSize (m : ℕ) := (ray m).1.size+(3*2^m).size

theorem input_size (m : ℕ) : inputSize m=2*m+5 := by
  have coordinates := input_bits m
  simp only [bits,ray,Nat.size_one] at coordinates
  have depthBits : (3*2^m).size=m+2 := by
    simpa [Nat.shiftLeft_eq_mul_pow,show Nat.size 3=2 by decide,Nat.add_comm] using Nat.size_shiftLeft (m := 3) (by decide) m
  simp only [inputSize,depthBits,ray]
  omega

theorem degree_obstruction (C d : ℕ) :
    ∃ m, C*(inputSize m)^d < (boxSum m).natDegree := by
  obtain ⟨m,large⟩ := exceeds_polynomial (C*2^d) d
  rw [BinarySlotDegree.degree,input_bits] at large
  refine ⟨m,?_⟩
  rw [input_size,box_exact,natDegree_X_pow]
  have le := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : 2*m+5≤2*(m+5)) d)
  rw [mul_pow,← mul_assoc] at le
  exact le.trans_lt large

end
end D5.S3.Geometry.AngularReadouts.CompactBoxSlotPower
