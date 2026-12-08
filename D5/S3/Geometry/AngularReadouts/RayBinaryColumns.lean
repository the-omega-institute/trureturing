/- GID: D5/S3/Geometry/AngularReadouts/RayBinaryColumns
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RayBinaryColumns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Column equations with ternary carries recognize sums of three unsigned fields and have exactly one carry assignment for every correct equality. -/
import D5.S3.Geometry.AngularReadouts.PrimitiveLiftParity

namespace D5.S3.Geometry.AngularReadouts.RayBinaryColumns
open BlueprintRayAddress PrimitiveLiftParity
set_option autoImplicit false

def bit (v i : ℕ) := v/2^i%2

def carry (a b c i : ℕ) := (a%2^i+b%2^i+c%2^i)/2^i

theorem carry_lt (a b c i : ℕ) : carry a b c i<3 := by
  have p : 0<2^i := by positivity
  apply (Nat.div_lt_iff_lt_mul p).mpr
  have := Nat.mod_lt a p
  have := Nat.mod_lt b p
  have := Nat.mod_lt c p
  omega

private theorem quotient (a b c i : ℕ) :
    (a+b+c)/2^i=a/2^i+b/2^i+c/2^i+carry a b c i := by
  let d := 2^i
  have hd : 0<d := by dsimp [d]; positivity
  have eq : a+b+c=(a%d+b%d+c%d)+d*(a/d+b/d+c/d) := by
    have := Nat.mod_add_div a d
    have := Nat.mod_add_div b d
    have := Nat.mod_add_div c d
    rw [Nat.mul_add,Nat.mul_add]
    omega
  change (a+b+c)/d=_
  rw [eq,Nat.add_mul_div_left _ _ hd]
  unfold carry
  dsimp [d]
  omega

private theorem split_bit (x i : ℕ) : x/2^i=bit x i+2*(x/2^(i+1)) := by
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div _ 2).symm

abbrev Carries (w : ℕ) := Fin (w+1) → Fin 3

def canonical (a b c w : ℕ) : Carries w := fun i => ⟨carry a b c i.val,carry_lt ..⟩

def Columns (w a b c out : ℕ) (t : Carries w) : Prop :=
  t 0=0 ∧ t (Fin.last w)=0 ∧ ∀ i : Fin w,
    bit a i+bit b i+bit c i+(t i.castSucc).val=bit out i+2*(t i.succ).val

private theorem next_column (a b c i : ℕ) :
    bit a i+bit b i+bit c i+carry a b c i=bit (a+b+c) i+2*carry a b c (i+1) := by
  have h := split_bit (a+b+c) i
  rw [quotient,quotient a b c (i+1)] at h
  have := split_bit a i
  have := split_bit b i
  have := split_bit c i
  omega

/-- The endpoint carry check rules out wraparound, even when both sides agree in their low bits. -/
theorem exact_columns (w a b c out : ℕ)
    (ha : a<2^w) (hb : b<2^w) (hc : c<2^w) (ho : out<2^w) (t : Carries w) :
    Columns w a b c out t ↔ out=a+b+c ∧ t=canonical a b c w := by
  constructor
  · rintro ⟨zero,last,localEq⟩
    have inv (i : Fin (w+1)) : out/2^i.val=a/2^i.val+b/2^i.val+c/2^i.val+(t i).val := by
      induction i using Fin.reverseInduction with
      | last => simp [last,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hc,Nat.div_eq_of_lt ho]
      | cast i ih =>
        have eq := localEq i
        have := split_bit out i
        have := split_bit a i
        have := split_bit b i
        have := split_bit c i
        simp only [Fin.val_succ,Fin.val_castSucc] at ih ⊢
        omega
    have sum : out=a+b+c := by simpa [zero] using inv 0
    refine ⟨sum,funext fun i => Fin.ext ?_⟩
    have h := inv i
    rw [sum,quotient] at h
    change (t i).val=carry a b c i.val
    omega
  · rintro ⟨rfl,rfl⟩
    refine ⟨by simp [canonical,carry,Fin.ext_iff]; omega,?_,fun i => next_column a b c i⟩
    apply Fin.ext
    change carry a b c w=0
    have h := quotient a b c w
    rw [Nat.div_eq_of_lt ho,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hc] at h
    omega

end D5.S3.Geometry.AngularReadouts.RayBinaryColumns
