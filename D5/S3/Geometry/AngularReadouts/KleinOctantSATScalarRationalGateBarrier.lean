/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATScalarRationalGateBarrier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATScalarRationalGateBarrier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transfer one-query signed-board decoding to the integer-root bound after charging rational literal precision. Bound output multiplicative depth even with free rational constants. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalDecoderCircuit
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarTauBarrier

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarRationalGateBarrier
open Polynomial Filter
open KleinOctantSATRationalDecoderCircuit (Circuit ops payload value depth)
open KleinOctantSATIntegerDecoderCircuit (Program Op)
open KleinOctantSATScalarSignedInterval (Reads answer)
open KleinOctantSATScalarIntegerRoots (liftQ)
open KleinOctantSATScalarTauBarrier (RootBound)
set_option autoImplicit false

def Decoder (b : ℕ) {n : ℕ} (A : Circuit n) :=
  ∃ i j, Reads (2^b-1) (2^b) (value A i) (value A j)

/-- Multiply both output polynomials by the same positive constant using two final gates. -/
theorem clear {n b : ℕ} {A : Circuit n} (ok : Decoder b A) :
    ∃ (u : ℕ) (T : Program u), u≤4*ops A+2*payload A+2 ∧ KleinOctantSATScalarTauBarrier.Decoder b T := by
  obtain ⟨i,j,reads⟩ := ok
  obtain ⟨s,T,bound,allWires⟩ := KleinOctantSATRationalDecoderCircuit.simulate A
  obtain ⟨p,d,hd,hp,hdw,ep⟩ := allWires i
  obtain ⟨q,e,he,hq,hew,eq⟩ := allWires j
  obtain ⟨U,kU,a⟩ := KleinOctantSATIntegerDecoderCircuit.append T .mul hp hew
  obtain ⟨V,kV,h⟩ := KleinOctantSATIntegerDecoderCircuit.append U .mul (kU _ hq) (kU _ hdw)
  refine ⟨_,V,by omega,_,_,kV _ a,h,?_⟩
  intro z hz
  obtain ⟨nz,out⟩ := reads z hz
  let y := answer ((2:ℚ)^b) z
  change (value A j).eval y≠0 at nz
  change (value A i).eval y/(value A j).eval y=(z:ℚ) at out
  have dp : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  have eqp : (e:ℚ)≠0 := by exact_mod_cast he.ne'
  change (liftQ (q*C (d:ℤ))).eval y≠0 ∧
    (liftQ (p*C (e:ℤ))).eval y/(liftQ (q*C (d:ℤ))).eval y=(z:ℚ)
  have scaled (f : ℤ[X]) (m : ℕ) : liftQ (f*C (m:ℤ))=liftQ f*C (m:ℚ) := by simp [liftQ]
  rw [scaled,scaled,ep,eq]
  simp only [eval_mul,eval_C]
  exact ⟨mul_ne_zero (mul_ne_zero nz eqp) dp,(div_eq_iff (mul_ne_zero (mul_ne_zero nz eqp) dp)).mpr
    (by rw [(div_eq_iff nz).mp out]; ring)⟩

theorem unconditional {n b : ℕ} (hb : 2≤b) (A : Circuit n) (i j : Fin (n+2))
    (reads : Reads (2^b-1) (2^b) (value A i) (value A j)) : b ≤ max (depth A i) (depth A j) := by
  apply KleinOctantSATScalarTauBarrier.gates_of_degree hb
  apply (KleinOctantSATSingleNodePrecision.magnitude_bits (by omega : 0<b) _).mp
  exact ⟨_,_,(KleinOctantSATRationalDecoderCircuit.degree A i).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)),
    (KleinOctantSATRationalDecoderCircuit.degree A j).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)),reads⟩

/-- At one bit, (Y-3)/(13-3Y) uses only additions and subtractions before division. -/
theorem one_bit : ∃ (A : Circuit 6) (i j : Fin 8), depth A i=0 ∧ depth A j=0 ∧
    Reads 1 2 (value A i) (value A j) := by
  let three := Circuit.start.literal 3
  let numerator := three.gate .sub 2 0
  let thirteen := numerator.literal 13
  let twice := thirteen.gate .add 4 4
  let triple := twice.gate .add 0 5
  let decoder := triple.gate .sub 2 0
  refine ⟨decoder,4,0,rfl,rfl,?_⟩
  intro z hz
  have cases : z= -1 ∨ z=0 ∨ z=1 := by omega
  rcases cases with rfl | rfl | rfl <;>
    norm_num [decoder,triple,twice,thirteen,numerator,three,value,KleinOctantSATScalarSignedInterval.query,
      Op.apply,Polynomial.eval_sub,Polynomial.eval_add]

theorem conditional {n b c : ℕ} (hyp : RootBound c) (hb : 0<b) {A : Circuit n} (ok : Decoder b A) :
    2^b≤(4*ops A+2*payload A+b+7)^c := by
  obtain ⟨u,T,cost,valid⟩ := clear ok
  exact (KleinOctantSATScalarTauBarrier.conditional hyp hb valid).trans (Nat.pow_le_pow_left (by omega) c)

theorem superpolynomial {c : ℕ} (hyp : RootBound c) (d : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ (n : ℕ) (A : Circuit n), Decoder b A → b^d+d<ops A+payload A := by
  filter_upwards [KleinOctantSATScalarTauBarrier.superpolynomial hyp (d+2),
    eventually_ge_atTop (d+10)] with b hard large
  intro n A valid
  obtain ⟨u,T,cost,ok⟩ := clear valid
  have lower := hard u T ok
  by_contra! small
  have pos : 0<b := by omega
  have hpow : b^d≤b^(d+1) := Nat.pow_le_pow_right pos (by omega)
  have hbase : b≤b^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1≤d+1 by omega)
  have room := Nat.mul_le_mul_left (b^(d+1)) (show 10≤b by omega)
  rw [show b^(d+2)=b^(d+1)*b by rw [←pow_succ]] at lower
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarRationalGateBarrier
