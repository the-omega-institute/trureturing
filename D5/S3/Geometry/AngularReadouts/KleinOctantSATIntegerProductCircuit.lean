/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATIntegerProductCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATIntegerProductCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute a product of equally spaced linear factors in two shared gates per factor. Run the two progressions successively and retain both outputs together with the centered variable and the slope. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATIntegerDecoderCircuit

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATIntegerProductCircuit
open Polynomial
open KleinOctantSATIntegerDecoderCircuit (Program Has Preserves)
set_option autoImplicit false

noncomputable def term (x t : ℤ[X]) (i : ℕ) := x-C (i:ℤ)*t
noncomputable def product (x t : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | i+1 => product x t i*term x t (i+1)

theorem gates {s : ℕ} (A : Program s) {x t : ℤ[X]} (hx : Has A x) (ht : Has A t) (n : ℕ) :
    ∃ T : Program (s+2*n),Preserves A T ∧ Has T (term x t n) ∧ Has T (product x t n) := by
  induction n with
  | zero => exact ⟨A,fun _ => id,by simpa [term] using hx,(KleinOctantSATIntegerDecoderCircuit.inputs A).1⟩
  | succ n ih =>
    obtain ⟨S,keep,previous,prod⟩ := ih
    obtain ⟨T,kt,next⟩ := KleinOctantSATIntegerDecoderCircuit.append S .sub previous (keep _ ht)
    have diff : term x t n-t=term x t (n+1) := by simp [term,add_mul]; ring
    change Has T (term x t n-t) at next
    rw [diff] at next
    obtain ⟨U,ku,mul⟩ := KleinOctantSATIntegerDecoderCircuit.append T .mul (kt _ prod) next
    rw [show s+2*(n+1)=s+2*n+1+1 by omega]
    exact ⟨U,fun f hf => ku f (kt f (keep f hf)),ku _ next,mul⟩

theorem readout {s : ℕ} (A : Program s) {x t : ℤ[X]} (hx : Has A x) (ht : Has A t) (n : ℕ) :
    ∃ T : Program (s+4*n+4),
      Has T (x*(product x t n-product x 1 n)) ∧ Has T (product x t n+t*product x 1 n) := by
  obtain ⟨B,kb,_,u⟩ := gates A hx (KleinOctantSATIntegerDecoderCircuit.inputs A).1 n
  obtain ⟨C,kc,_,v⟩ := gates B (kb _ hx) (kb _ ht) n
  obtain ⟨D,kd,diff⟩ := KleinOctantSATIntegerDecoderCircuit.append C .sub v (kc _ u)
  obtain ⟨E,ke,p⟩ := KleinOctantSATIntegerDecoderCircuit.append D .mul (kd _ (kc _ (kb _ hx))) diff
  obtain ⟨F,kf,scaled⟩ := KleinOctantSATIntegerDecoderCircuit.append E .mul
    (ke _ (kd _ (kc _ (kb _ ht)))) (ke _ (kd _ (kc _ u)))
  obtain ⟨G,kg,q⟩ := KleinOctantSATIntegerDecoderCircuit.append F .add (kf _ (ke _ (kd _ v))) scaled
  rw [show s+4*n+4=(s+2*n+2*n)+1+1+1+1 by omega]
  exact ⟨G,kg _ (kf _ p),q⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATIntegerProductCircuit
