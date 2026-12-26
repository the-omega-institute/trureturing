/- GID: D5/S3/Quantum/FourierCircuit/SignedHeronResidueRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/SignedHeronResidueRefutation
   mirror-E: none(waiver:actual-rational-fixture-mod733-transport)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Quantum/FourierCircuit/SignedHeronResidueRefutation.modularTransportClaim; result=D5/S3/Quantum/FourierCircuit/SignedHeronResidueRefutation.modularTransportRefuted; claim=D5/S3/Quantum/FourierCircuit/SignedHeronResidueRefutation.modularTransportClaim
   digest: Actual fixture triangle modulo733 transport admits no choice of its six squared-root residues. -/
import D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace D5.S3.Quantum.FourierCircuit.SignedHeronResidueRefutation
open D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture

private def sign (s : Bool) (n : ℤ) : ℤ := if s then n else -n
private def diff (s0 s1 s2 r0 r1 r2 : Bool) : ℤ :=
  let k0 := sign s0 593
  let k1 := sign s1 676
  let k2 := sign s2 518
  let A := sign r0 440
  let B := sign r1 566
  let C := sign r2 670
  (644*44*298 - 644*k1*k2 - 44*k0*k2 - 298*k0*k1) -
    ((320*333-A*C)*(264*264-B*B)+(320*C+A*333)*(2*264*B))

theorem noReconciliation (s0 s1 s2 r0 r1 r2 : Bool) :
    diff s0 s1 s2 r0 r1 r2 % 733 ≠ 0 := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases r0 <;> cases r1 <;> cases r2 <;> decide

-- Rational endpoint reduction, not a ring map from the whole rationals.
private instance : Fact (Nat.Prime 733) := ⟨by norm_num⟩
def red (x : ℚ) : ZMod 733 := (x.num:ZMod 733)/(x.den:ZMod 733)
private def born (s : Fin 3) (i j : Fin 4) : ℚ := (1+frame s i j)/2
def hr (i j : Fin 4) : ℚ :=
  (born 0 i j*born 2 i j-born 0 i j*born 1 i j-born 1 i j*born 2 i j)/2
def hk (i j : Fin 4) : ℚ := born 0 i j*(born 1 i j)^2*born 2 i j-(hr i j)^2
def br (s : Fin 3) : ℚ := (1+frame s 0 1+frame s 1 2+frame s 2 0)/4
def bk (s : Fin 3) : ℚ :=
  let x := frame s 0 1
  let y := frame s 1 2
  let z := frame s 2 0
  (1-x^2-y^2-z^2+2*x*y*z)/16

-- Compute the actual rational endpoint first, then certify the residue
-- using exact numerator/denominator identities and finite-field multiplication.
-- In particular, no reduction of a noncomputable field division is required.
private theorem red_from_fraction (x : ℚ) (n : ℤ) (d : ℕ) (z : ZMod 733)
    (hx : x = Rat.divInt n d)
    (hn : (Rat.divInt n d).num = n)
    (hd : (Rat.divInt n d).den = d)
    (hunit : (d : ZMod 733) ≠ 0)
    (hmul : (n : ZMod 733) = z * (d : ZMod 733)) : red x = z := by
  rw [hx,red,hn,hd]
  exact (div_eq_iff hunit).mpr hmul

-- The proof below evaluates the actual fixture entries and each of the
-- twelve demanded normalized fraction residues, hence needs more heartbeats.
set_option maxHeartbeats 2000000 in
private theorem reduced_data :
    red (hr 0 1)=644 ∧ red (hr 1 2)=44 ∧ red (hr 2 0)=298 ∧
    red (hk 0 1)=(593:ZMod 733)^2 ∧ red (hk 1 2)=(676:ZMod 733)^2 ∧ red (hk 2 0)=(518:ZMod 733)^2 ∧
    red (br 0)=320 ∧ red (br 1)=264 ∧ red (br 2)=333 ∧
    red (bk 0)=(440:ZMod 733)^2 ∧ red (bk 1)=(566:ZMod 733)^2 ∧ red (bk 2)=(670:ZMod 733)^2 := by
  have f00 : frame 0 0 1=(-310372842653541051651 : ℚ)/643466116578123091264 := by
    change G0 0 1 = _
    norm_num [G0,D0,D1,D2,O,a,b,d,p,q,r,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]
  have f01 : frame 0 1 2=(-2053167268046876931475 : ℚ)/5966685808269868664448 := by
    change G0 1 2 = _
    norm_num [G0,D0,D1,D2,O,a,b,d,p,q,r,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]
  have f02 : frame 0 2 0=(-37922238304721562271391 : ℚ)/65633543890968555308928 := by
    change G0 2 0 = _
    norm_num [G0,D0,D1,D2,O,a,b,d,p,q,r,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]
  have f10 : frame 1 0 1=(428716651453362589835 : ℚ)/3860796699468738547584 := by
    change G1 0 1 = _
    norm_num [G1,D0,D1,D2,O,a,b,d,p,q,r,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]
  have f11 : frame 1 1 2=(-164156801897662435673 : ℚ)/1052944554400565058432 := by
    change G1 1 2 = _
    norm_num [G1,D0,D1,D2,O,a,b,d,p,q,r,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]
  have f12 : frame 1 2 0=(1849817097424732719535 : ℚ)/2895597524601553910688 := by
    change G1 2 0 = _
    norm_num [G1,D0,D1,D2,O,a,b,d,p,q,r,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]
  have f20 : frame 2 0 1=(1433520404467883720071 : ℚ)/3860796699468738547584 := by
    change G2 0 1 = _
    norm_num [G2,D0,D1,D2,O,a,b,d,p,q,r,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]
  have f21 : frame 2 1 2=(4475083718200446100433 : ℚ)/8950028712404802996672 := by
    change G2 1 2 = _
    norm_num [G2,D0,D1,D2,O,a,b,d,p,q,r,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]
  have f22 : frame 2 2 0=(-12020847710717138114207 : ℚ)/196900631672905665926784 := by
    change G2 2 0 = _
    norm_num [G2,D0,D1,D2,O,a,b,d,p,q,r,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply red_from_fraction (n := -20701883670891490815384631852375117249650437) (d := 119246009237029640605059512611385262657896448)
    · norm_num [hr,hk,br,bk,born,f00,f10,f20,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide
  · apply red_from_fraction (n := -267846663470472387286927897228548905179530497) (d := 2563296446491852026559998283489364199778418688)
    · norm_num [hr,hk,br,bk,born,f01,f11,f21,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide
  · apply red_from_fraction (n := -71115076562417771494558505539592899359906362285) (d := 310158870025514095213759792302213068173188661248)
    · norm_num [hr,hk,br,bk,born,f02,f12,f22,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide
  · apply red_from_fraction (n := 350191055090204435393097816455307313360108431977205796775012301118890078096299425090991) (d := 14219610718957758369898434698149398338542998738292422162786674942091780891526488291016704)
    · norm_num [hr,hk,br,bk,born,f00,f10,f20,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide
  · apply red_from_fraction (n := 216124271695543556881027040734274055641956624818967595794883719483127098420259064878200631) (d := 6570488672597756019520200827699952721078439560637567974052767987494997485085437477827641344)
    · norm_num [hr,hk,br,bk,born,f01,f11,f21,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide
  · apply red_from_fraction (n := 1344323687745633623157932158780980042465998079259849700021464209025663396321958453351590219223) (d := 96198524655503745881795260318355007789309433607294632708106576104914258179135890112874496917504)
    · norm_num [hr,hk,br,bk,born,f02,f12,f22,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide
  · apply red_from_fraction (n := -13265782156464920238545) (d := 131267087781937110617856)
    · norm_num [hr,hk,br,bk,born,f00,f01,f02,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide
  · apply red_from_fraction (n := 1025671312310608194333) (d := 2573864466312492365056)
    · norm_num [hr,hk,br,bk,born,f10,f11,f12,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide
  · apply red_from_fraction (n := 29703430532538367645477) (d := 65633543890968555308928)
    · norm_num [hr,hk,br,bk,born,f20,f21,f22,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide
  · apply red_from_fraction (n := 15534845196656793501960146634396417859259932915092723536597469913) (d := 2015926501187640206793450531166207870460110439082344191238055395328)
    · norm_num [hr,hk,br,bk,born,f00,f01,f02,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide
  · apply red_from_fraction (n := 3137794431433923218679911539367917850478400997422308893401152035) (d := 94169577045097379902116201282850540661631456496926112739493937152)
    · norm_num [hr,hk,br,bk,born,f10,f11,f12,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide
  · apply red_from_fraction (n := 181144238642975694285120418266526693901764786954153292132397405349) (d := 4948183230187844143947560394680692045674816532293026651220681424896)
    · norm_num [hr,hk,br,bk,born,f20,f21,f22,Rat.divInt_eq_div]
    · rw [Rat.num_divInt]; decide
    · rw [Rat.den_divInt]; decide
    · decide
    · decide

private theorem sign_representation (x : ZMod 733) (n : ℤ) (h : x^2=(n:ZMod 733)^2) :
    ∃ s : Bool, x=(sign s n:ZMod 733) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨true,by simpa [sign] using e⟩
  · exact ⟨false,by simpa [sign] using e⟩

/-- Actual finite residue transport cannot reconcile the triangle of
literal rational fixture Gram values. The six squared root constraints
are attached to actual reduced H/Heron and Bargmann formulas. This is
only an exact finite-field obstruction; no descent of a complex root
identity to this finite field is supplied by this theorem. -/
private theorem actual_modular_transport_impossible (k₀ k₁ k₂ A B C : ZMod 733)
    (h₀ : k₀^2=red (hk 0 1)) (h₁ : k₁^2=red (hk 1 2)) (h₂ : k₂^2=red (hk 2 0))
    (hA : A^2=red (bk 0)) (hB : B^2=red (bk 1)) (hC : C^2=red (bk 2)) :
    red (hr 0 1)*red (hr 1 2)*red (hr 2 0)-red (hr 0 1)*k₁*k₂-red (hr 1 2)*k₀*k₂-red (hr 2 0)*k₀*k₁ ≠
      (red (br 0)*red (br 2)-A*C)*((red (br 1))^2-B^2)+
      (red (br 0)*C+A*red (br 2))*(2*red (br 1)*B) := by
  rcases reduced_data with ⟨r0,r1,r2,s0,s1,s2,t0,t1,t2,u0,u1,u2⟩
  rw [s0] at h₀; rw [s1] at h₁; rw [s2] at h₂
  rw [u0] at hA; rw [u1] at hB; rw [u2] at hC
  obtain ⟨a₀,ha₀⟩ := sign_representation k₀ 593 h₀
  obtain ⟨a₁,ha₁⟩ := sign_representation k₁ 676 h₁
  obtain ⟨a₂,ha₂⟩ := sign_representation k₂ 518 h₂
  obtain ⟨b₀,hb₀⟩ := sign_representation A 440 hA
  obtain ⟨b₁,hb₁⟩ := sign_representation B 566 hB
  obtain ⟨b₂,hb₂⟩ := sign_representation C 670 hC
  intro he
  rw [r0,r1,r2,t0,t1,t2,ha₀,ha₁,ha₂,hb₀,hb₁,hb₂] at he
  have hz : (diff a₀ a₁ a₂ b₀ b₁ b₂:ZMod 733)=0 := by
    simp only [diff,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
    exact sub_eq_zero.mpr (by simpa only [pow_two] using he)
  exact noReconciliation a₀ a₁ a₂ b₀ b₁ b₂ (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))


/-- The literal finite residue reconciliation question for the original
rational Gram fixture: all six predicted squared-root constraints and
the actual real transport equation must hold simultaneously. -/
def modularTransportClaim : Prop :=
  ∃ k₀ k₁ k₂ A B C : ZMod 733,
    k₀^2=red (hk 0 1) ∧ k₁^2=red (hk 1 2) ∧ k₂^2=red (hk 2 0) ∧
    A^2=red (bk 0) ∧ B^2=red (bk 1) ∧ C^2=red (bk 2) ∧
    red (hr 0 1)*red (hr 1 2)*red (hr 2 0)-red (hr 0 1)*k₁*k₂-red (hr 1 2)*k₀*k₂-red (hr 2 0)*k₀*k₁ =
      (red (br 0)*red (br 2)-A*C)*((red (br 1))^2-B^2)+
      (red (br 0)*C+A*red (br 2))*(2*red (br 1)*B)

/-- The actual mod733 fixture transport existence claim is false.
The original 64-sign integer certificate is consumed, after proving
the six squared-root residues from actual rational frame coefficients. -/
theorem modularTransportRefuted : ¬ modularTransportClaim := by
  rintro ⟨k₀,k₁,k₂,A,B,C,h₀,h₁,h₂,hA,hB,hC,h⟩
  exact actual_modular_transport_impossible k₀ k₁ k₂ A B C h₀ h₁ h₂ hA hB hC h

#print axioms noReconciliation
#print axioms modularTransportRefuted
end D5.S3.Quantum.FourierCircuit.SignedHeronResidueRefutation
