/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBinaryRationalLiteral
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBinaryRationalLiteral
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Construct the reduced numerator and positive denominator of any rational literal from one with at most two ring operations per signed binary payload bit. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATIntegerDecoderCircuit

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBinaryRationalLiteral
open Polynomial
open KleinOctantSATIntegerDecoderCircuit
set_option autoImplicit false

/-- Zero has one magnitude bit. Fractions use a sign bit and both reduced magnitudes. -/
def width (n : ℕ) := n.log2+1
def bits (a : ℚ) := 1+width a.num.natAbs+width a.den

private theorem natural {s : ℕ} (A : Program s) (zero : Has A 0) (k n : ℕ) (small : n<2^k) :
    ∃ (u : ℕ) (T : Program u), u ≤ s + 2*k ∧ Preserves A T ∧ Has T (C (n:ℤ)) := by
  induction k generalizing n with
  | zero =>
    have eq : n=0 := by simpa using small
    subst n
    exact ⟨s,A,by omega,fun _ h => h,by simpa using zero⟩
  | succ k ih =>
    rw [pow_succ] at small
    obtain ⟨u,T,bound,keep,half⟩ := ih (n/2) (by omega)
    obtain ⟨U,keepU,dbl⟩ := append T .add half half
    have val : C ((n/2:ℕ):ℤ)+C ((n/2:ℕ):ℤ)=C ((n/2:ℕ)*2:ℤ) := by rw [mul_two,map_add]
    change Has U (C ((n/2:ℕ):ℤ)+C ((n/2:ℕ):ℤ)) at dbl
    rw [val] at dbl
    by_cases even : n%2=0
    · have eq : n=n/2*2 := by omega
      exact ⟨_,U,by omega,fun _ h => keepU _ (keep _ h),by convert dbl using 2; omega⟩
    · obtain ⟨V,keepV,addOne⟩ := append U .add dbl (inputs U).1
      have eq : ((n/2:ℕ):ℤ)*2+1=n := by omega
      change Has V (C _+1) at addOne
      rw [←map_one (C : ℤ →+* ℤ[X]),←map_add,eq] at addOne
      exact ⟨_,V,by omega,fun _ h => keepV _ (keepU _ (keep _ h)),addOne⟩

theorem literal {s : ℕ} (A : Program s) (a : ℚ) :
    ∃ (u : ℕ) (T : Program u), u ≤ s + 2*bits a ∧ Preserves A T ∧
      Has T (C a.num) ∧ Has T (C (a.den:ℤ)) := by
  obtain ⟨Z,kZ,zero⟩ := append A .sub (inputs A).1 (inputs A).1
  have z : Has Z 0 := by simpa [Op.apply] using zero
  obtain ⟨u,M,bM,kM,mag⟩ := natural Z z (width a.num.natAbs) _ (Nat.lt_log2_self)
  obtain ⟨v,D,bD,kD,den⟩ := natural M (kM _ z) (width a.den) _ (Nat.lt_log2_self)
  by_cases neg : a.num<0
  · obtain ⟨T,kT,sgn⟩ := append D .sub (kD _ (kM _ z)) (kD _ mag)
    have h := Int.eq_neg_natAbs_of_nonpos neg.le
    refine ⟨_,T,by unfold bits; omega,fun _ p => kT _ (kD _ (kM _ (kZ _ p))),?_,kT _ den⟩
    simpa only [Op.apply,zero_sub,←map_neg,←h] using sgn
  · exact ⟨_,D,by unfold bits; omega,fun _ p => kD _ (kM _ (kZ _ p)),
      by simpa only [Int.natAbs_of_nonneg (le_of_not_gt neg)] using kD _ mag,den⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBinaryRationalLiteral
