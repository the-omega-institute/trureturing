/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATRationalGateClearing
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATRationalGateClearing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Represent each rational polynomial wire by an integer numerator and a positive scalar denominator on a shared circuit. Cross multiplication costs at most four gates per ring operation. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntegerRoots

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalGateClearing
open Polynomial
open KleinOctantSATIntegerDecoderCircuit
open KleinOctantSATScalarIntegerRoots (liftQ)
set_option autoImplicit false

def Represents {s : ℕ} (A : Program s) (f : ℚ[X]) :=
  ∃ (p : ℤ[X]) (d : ℕ), 0<d ∧ Has A p ∧ Has A (C (d:ℤ)) ∧ liftQ p=f*C (d:ℚ)

theorem carry {s u : ℕ} {A : Program s} {T : Program u} (keep : Preserves A T)
    {f : ℚ[X]} (hf : Represents A f) : Represents T f := by
  obtain ⟨p,d,hd,hp,hw,eq⟩ := hf
  exact ⟨p,d,hd,keep _ hp,keep _ hw,eq⟩

theorem ringGate {s : ℕ} (A : Program s) (op : Op) {f g : ℚ[X]} (hf : Represents A f) (hg : Represents A g) :
    ∃ (u : ℕ) (T : Program u), u ≤ s + 4 ∧ Preserves A T ∧ Represents T (op.apply f g) := by
  obtain ⟨p,d,hd,hp,hdw,ep⟩ := hf
  obtain ⟨q,e,he,hq,hew,eq⟩ := hg
  obtain ⟨D,kD,den⟩ := append A .mul hdw hew
  have denWire : Has D (C ((d*e:ℕ):ℤ)) := by simpa [Op.apply] using den
  have pos := Nat.mul_pos hd he
  cases op
  case mul =>
    obtain ⟨T,kT,num⟩ := append D .mul (kD _ hp) (kD _ hq)
    refine ⟨_,T,by omega,fun _ h => kT _ (kD _ h),p*q,d*e,pos,num,kT _ denWire,?_⟩
    simp [liftQ,Op.apply] at ep eq ⊢
    rw [ep,eq]; ring
  all_goals
    obtain ⟨P,kP,left⟩ := append D .mul (kD _ hp) (kD _ hew)
    obtain ⟨Q,kQ,right⟩ := append P .mul (kP _ (kD _ hq)) (kP _ (kD _ hdw))
  case add =>
    obtain ⟨T,kT,num⟩ := append Q .add (kQ _ left) right
    refine ⟨_,T,by omega,fun _ h => kT _ (kQ _ (kP _ (kD _ h))),_,d*e,pos,num,kT _ (kQ _ (kP _ denWire)),?_⟩
    simp [Op.apply,liftQ] at ep eq ⊢
    rw [ep,eq]; ring
  case sub =>
    obtain ⟨T,kT,num⟩ := append Q .sub (kQ _ left) right
    refine ⟨_,T,by omega,fun _ h => kT _ (kQ _ (kP _ (kD _ h))),_,d*e,pos,num,kT _ (kQ _ (kP _ denWire)),?_⟩
    simp [Op.apply,liftQ] at ep eq ⊢
    rw [ep,eq]; ring

end D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalGateClearing
