/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathIndependentEncoding
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathIndependentEncoding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One ordinary path forbids adjacent selected vertices on opposite sides. Two permutations synchronize the two copies of any vertex with one internal extension for either common bit. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedPathProduct

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathIndependentEncoding
open KleinOctantSATSharedAxisFaces KleinOctantSATSharedPathProduct
open KleinOctantSATPairedListPath (counts)
set_option autoImplicit false
variable {V E : Type}

abbrev Path (V E : Type) := E ⊕ (V × Bool)
def ends (d : E → V × V) : Path V E → (V ⊕ V) × (V ⊕ V)
  | .inl e => (.inl (d e).1,.inr (d e).2)
  | .inr (v,_) => (.inl v,.inr v)

def twist : Bool → Equiv.Perm Axis
  | false => Equiv.swap 0 2
  | true => Equiv.swap 1 2

def orient : Path V E → Equiv.Perm Axis
  | .inl _ => Equiv.refl _
  | .inr (_,b) => twist b

def leftAxis (b : Bool) : Axis := if b then 1 else 2
def rightAxis (b : Bool) : Axis := if b then 0 else 2

def paint (a : V → Bool) : V ⊕ V → Axis := Sum.elim (leftAxis ∘ a) (rightAxis ∘ a)
def read (p : V ⊕ V → Axis) (v : V) := decide (p (.inl v)=1)

theorem inverse (a : V → Bool) : read (paint a)=a := by
  funext v
  cases h : a v <;> simp [paint,read,leftAxis,h]

def pairFactor (x y : Axis) := ∏ b : Bool,counts ((twist b).symm x) ((twist b).symm y)

theorem conflict : ∀ x y : Bool,counts (leftAxis x) (rightAxis y) = if x && y then 0 else 1 := by decide +kernel

theorem synchronizes : ∀ x y : Bool,pairFactor (leftAxis x) (rightAxis y) = if x=y then 1 else 0 := by decide +kernel

def Fits (x y : Axis) := (x=2 ∧ y=2) ∨ (x=1 ∧ y=0)
theorem mismatch : ∀ x y : Axis, x≠0 → y≠1 → ¬Fits x y → pairFactor x y=0 := by unfold Fits; decide +kernel

variable [Fintype V] [Fintype E] (d : E → V × V)
theorem factors (p : V ⊕ V → Axis) :
    multiplicity (ends d) orient p =
      (∏ e,counts (p (.inl (d e).1)) (p (.inr (d e).2))) * ∏ v,pairFactor (p (.inl v)) (p (.inr v)) := by
  unfold KleinOctantSATSharedPathProduct.multiplicity
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  rfl

def Independent (a : V → Bool) := ∀ e, ¬(a (d e).1=true ∧ a (d e).2=true)

open scoped Classical in
theorem paint_count (a : V → Bool) :
    multiplicity (ends d) orient (paint a) = if Independent d a then 1 else 0 := by
  rw [factors]
  change (∏ e,counts (leftAxis (a (d e).1)) (rightAxis (a (d e).2))) *
    (∏ v,pairFactor (leftAxis (a v)) (rightAxis (a v))) = _
  simp only [synchronizes,ite_true,Finset.prod_const_one,mul_one,conflict,Bool.and_eq_true]
  by_cases h : Independent d a
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one (fun e _ => ite_eq_right (h e))
  · rw [ite_eq_right h]
    obtain ⟨e,bad⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_left (not_not.mp bad))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathIndependentEncoding
