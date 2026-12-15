import NativeHopfSign
namespace NativeHopfMatrix
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfCofactor NativeHopfGlobal NativeHopfSign
local notation "Q" => Quaternion ℝ
abbrev Entries := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
noncomputable section

def first (q : Q) := (H q (axis 1 0)).imI
def middle (q : Q) := (H q (axis 0 1)).imJ
def bits (q : Q) := (decide (0 ≤ first q),bit q)

def rotation (q : Q) : Entries :=
  (first q,cross q,(H q ⟨0,0,0,1⟩).imI,
   (H q (axis 1 0)).imJ,middle q,(H q ⟨0,0,0,1⟩).imJ,
   (H q (axis 1 0)).imK,(H q (axis 0 1)).imK,height q)

def recoverAll (d : Data) (b : Bool × Bool) : Entries :=
  let m := Real.sqrt (1 - (d.1^2 + d.2.2.1^2))
  let x := if b.1 then m else -m
  let z := if b.2 then magnitude d else -magnitude d
  (x,d.1,d.2.2.1,decode d b.2,x*z+d.2.2.1*d.2.2.2.2,-d.2.2.2.1,
    -d.2.2.2.2,d.2.1,z)

theorem recoverMatrix (q : Q) (h : normSq q = 1) :
    recoverAll (five q) (bits q) = rotation q := by
  have a : (five q).1^2 + (five q).2.2.1^2 + first q ^ 2 = normSq q ^ 2 := by
    simp [five,first,cross,H,axis,normSq_def']
    ring
  rw [h,one_pow] at a
  have e : first q * height q + (five q).2.2.1 * (five q).2.2.2.2 =
      normSq q * middle q := by
    simp [first,height,five,middle,H,axis,normSq_def']
    ring
  rw [h,one_mul] at e
  have sign (x : ℝ) : (if decide (0 ≤ x) then |x| else -|x|) = x := by
    by_cases t : 0 ≤ x
    · simp [t,abs_of_nonneg t]
    · simp [t,abs_of_neg (lt_of_not_ge t)]
  simp only [recoverAll,bits,exactRead q h,mag q h,← eq_sub_of_add_eq' a,
    Real.sqrt_sq_eq_abs,sign,transpose]
  unfold bit
  rw [sign,e]
  simp [rotation,five]

def witness : Bool × Bool → Q
  | (true,true) => ⟨1,0,0,0⟩
  | (true,false) => ⟨0,1,0,0⟩
  | (false,false) => ⟨0,0,1,0⟩
  | (false,true) => ⟨0,0,0,1⟩

def readBits (r : Entries) := (decide (0 ≤ r.1),decide (0 ≤ r.2.2.2.2.2.2.2.2))

theorem lower {A : Type} (enc : Q → A) (dec : Data → A → Entries)
    (ok : ∀ q : Q, normSq q = 1 → dec (five q) (enc q) = rotation q) :
    Function.Injective (enc ∘ witness) := by
  have w (b : Bool × Bool) : normSq (witness b) = 1 ∧
      five (witness b) = (0,0,0,0,0) ∧ readBits (rotation (witness b)) = b := by
    rcases b with ⟨x,y⟩
    cases x <;> cases y <;>
      norm_num [witness,normSq_def',five,readBits,rotation,first,height,cross,H,axis]
  apply Function.LeftInverse.injective (g := fun a => readBits (dec (0,0,0,0,0) a))
  intro b
  simp only [Function.comp_apply,← (w b).2.1,ok _ (w b).1,(w b).2.2]

#print axioms recoverMatrix
#print axioms lower
end
end NativeHopfMatrix
