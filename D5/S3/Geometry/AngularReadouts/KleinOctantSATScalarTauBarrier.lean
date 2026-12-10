/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATScalarTauBarrier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATScalarTauBarrier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit integer-root bound on constant-free programs would rule out every polynomial gate budget for one-query signed scalar decoding. Separately prove an unconditional linear lower bound from degree. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntegerRoots
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSingleNodePrecision
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarDecoderVP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarTauBarrier
open Polynomial Filter
open KleinOctantSATIntegerDecoderCircuit (Program Has run)
open KleinOctantSATScalarIntegerRoots (Correct liftQ)
set_option autoImplicit false

/-- The division gate is the final readout. Both integer polynomials come from the same gate list. -/
def Decoder (b : ℕ) {s : ℕ} (A : Program s) := ∃ p q : ℤ[X], Has A p ∧ Has A q ∧ Correct b p q

/-- The integer-root hypothesis in straight-line program form. Each operation costs one gate. -/
def RootBound (c : ℕ) := ∀ (s : ℕ) (A : Program s) (f : ℤ[X]), Has A f → f≠0 →
  f.roots.toFinset.card≤(1+s)^c

theorem certificate {s b : ℕ} (hb : 0<b) {A : Program s} (ok : Decoder b A) :
    ∃ (T : Program (s+b+4)) (f : ℤ[X]), Has T f ∧ f≠0 ∧ 2^b≤f.roots.toFinset.card := by
  obtain ⟨p,q,hp,hq,valid⟩ := ok
  obtain ⟨T,hit⟩ := KleinOctantSATIntegerDecoderCircuit.extend A b hp hq
  exact ⟨T,_,hit,KleinOctantSATScalarIntegerRoots.nonzero hb valid,KleinOctantSATScalarIntegerRoots.count hb valid⟩

theorem conditional {c s b : ℕ} (hyp : RootBound c) (hb : 0<b) {A : Program s} (ok : Decoder b A) :
    2^b≤(s+b+5)^c := by
  obtain ⟨T,f,hit,nz,roots⟩ := certificate hb ok
  exact roots.trans (by simpa only [show 1+(s+b+4)=s+b+5 by omega] using hyp _ T f hit nz)

theorem gates_of_degree {s b : ℕ} (hb : 2≤b) (low : 2^b-1≤2^s) : b ≤ s := by
  by_contra! smaller
  have step : 2^s≤(2:ℕ)^(b-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have twice : (2:ℕ)^b=2^(b-1)*2 := by convert pow_succ 2 (b-1) using 2; omega
  have one : 1<(2:ℕ)^(b-1) := one_lt_pow₀ (by decide) (by omega)
  omega

theorem unconditional {s b : ℕ} (hb : 2≤b) {A : Program s} (ok : Decoder b A) : b ≤ s := by
  obtain ⟨p,q,⟨i,hi⟩,⟨j,hj⟩,valid⟩ := ok
  have bound (f : ℤ[X]) (u : Fin (s+2)) (h : run A X u=f) : (liftQ f).natDegree≤2^s :=
    natDegree_map_le.trans (h ▸ KleinOctantSATIntegerDecoderCircuit.degree_le A u)
  have low := (KleinOctantSATSingleNodePrecision.magnitude_bits (by omega : 0<b) (2^s)).mp
    ⟨_,_,bound _ i hi,bound _ j hj,valid⟩
  exact gates_of_degree hb low

theorem superpolynomial {c : ℕ} (hyp : RootBound c) (d : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ (s : ℕ) (A : Program s), Decoder b A → b^d+d<s := by
  filter_upwards [KleinOctantSATScalarDecoderVP.eventually_pow_add_lt_two_pow ((d+2)*c),
    eventually_ge_atTop (d+5)] with b growth large
  intro s A ok
  by_contra! small
  have hb : 0<b := by omega
  have d1 : b^d≤b^(d+1) := Nat.pow_le_pow_right hb (by omega)
  have b1 : b≤b^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hb (show 1≤d+1 by omega)
  have triple := Nat.mul_le_mul_left (b^(d+1)) (show 3≤b by omega)
  have cost : s+b+5≤b^(d+2) := by rw [pow_succ]; omega
  have powered := Nat.pow_le_pow_left cost c
  rw [←pow_mul] at powered
  have endBound := (conditional hyp hb ok).trans powered
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarTauBarrier
