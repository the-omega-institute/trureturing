/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyStrictScaleWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyStrictScaleWitness
   mirror-E: none(waiver:strict-integer-scale-witness)
   anchors: []
   utility: none
   digest: Actual strict integral scale of a real positive exact-cap Farey circuit witness. -/
import D5.S3.Combinatorics.Probability.CategoricalFareyExactCapWitness
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareyStrictScaleWitness
open scoped BigOperators
open Matrix Set
open D5.S3.Combinatorics.Probability.CategoricalFareyExactCapWitness
/-- The explicit quotient also has the same one-dimensional real kernel,
so every strict real preimage lies on the translated primitive line. -/
theorem fareyWitness_real_kernel (q e B : ℕ) (u v : ℤ)
    (h : (q:ℤ)*u+(e:ℤ)*v=1) (z : Fin 3→ℝ)
    (hz : (fareyWitnessMatrix q e B u v).map (Int.castRingHom ℝ)*ᵥz=0) :
    ∃ t : ℝ,z=t • (fun j=>(fareyKernelVector q e B j:ℝ)) := by
  let t := (u:ℝ)*z 0+(v:ℝ)*z 1
  have hR : (q:ℝ)*(u:ℝ)+(e:ℝ)*(v:ℝ)=1 := by exact_mod_cast h
  have H0 := congrFun hz (0:Fin 2)
  have H1 := congrFun hz (1:Fin 2)
  simp [fareyWitnessMatrix,mulVec,dotProduct,Fin.sum_univ_three] at H0 H1
  refine ⟨t,?_⟩
  funext i
  fin_cases i
  · simp [fareyKernelVector,t]
    linear_combination -z 0*hR+(v:ℝ)*H0
  · simp [fareyKernelVector,t]
    linear_combination -z 1*hR-(u:ℝ)*H0
  · simp [fareyKernelVector,t]
    linear_combination H1

/-- A strict real preimage of an integral target for the exact-cap witness
has an actual strictly positive integral realization at some larger scale.
Rounding the single real kernel coordinate loses at most B on each
scaled coordinate, while strictness supplies arbitrarily large margins. -/
theorem fareyWitness_strict_integer_scale (q e B : ℕ) (u v : ℤ)
    (hq : q≤B) (he : e≤B) (h : (q:ℤ)*u+(e:ℤ)*v=1)
    (y : Fin 2→ℤ) (x : Fin 3→ℝ)
    (hx : (fareyWitnessMatrix q e B u v).map (Int.castRingHom ℝ)*ᵥx=(fun i=>(y i:ℝ)))
    (hpos : ∀ i,0<x i ∧ x i<1) :
    ∃ n : ℕ,0<n ∧ ∃ z : Fin 3→ℤ,(∀ i,0<z i ∧ z i<(n:ℤ)) ∧
      fareyWitnessMatrix q e B u v *ᵥz=(n:ℤ) • y := by
  classical
  let D := fareyWitnessMatrix q e B u v
  let G := fareyKernelVector q e B
  obtain ⟨z₀,hz₀⟩ := fareyWitness_surjective q e B u v h y
  have hG : D*ᵥG=0 := fareyWitness_annihilates q e B u v h
  have hzR : D.map (Int.castRingHom ℝ)*ᵥ(fun j=>(z₀ j:ℝ))=(fun i=>(y i:ℝ)) := by
    funext i
    have H := congrFun hz₀ i
    change (∑ j,(D i j:ℝ)*(z₀ j:ℝ))=(y i:ℝ)
    exact_mod_cast H
  have hzero : D.map (Int.castRingHom ℝ)*ᵥ(x-(fun j=>(z₀ j:ℝ)))=0 := by
    rw [mulVec_sub,hx,hzR,sub_self]
  obtain ⟨t,ht⟩ := fareyWitness_real_kernel q e B u v h _ hzero
  have hxrepr (j : Fin 3) : x j=(z₀ j:ℝ)+t*(G j:ℝ) := by
    have H := congrFun ht j
    change x j-(z₀ j:ℝ)=t*(G j:ℝ) at H
    linarith
  have hGpos (j : Fin 3) : (0:ℝ)≤(G j:ℝ) := by
    fin_cases j <;> simp [G,fareyKernelVector]
  have hGcap (j : Fin 3) : (G j:ℝ)≤(B:ℝ) := by
    fin_cases j <;> simp [G,fareyKernelVector,hq,he]
  let P : ℝ := ∑ j : Fin 3,(((B:ℝ)+1)/x j+((B:ℝ)+1)/(1-x j))
  have hPterm (j : Fin 3) : 0≤((B:ℝ)+1)/x j+((B:ℝ)+1)/(1-x j) :=
    add_nonneg (div_nonneg (by positivity) (hpos j).1.le)
      (div_nonneg (by positivity) (sub_nonneg.mpr (hpos j).2.le))
  have hP0 : 0≤P := Finset.sum_nonneg fun j _=>hPterm j
  obtain ⟨n,hn⟩ := exists_nat_gt P
  have hn' : 0<n := by
    have H : (0:ℝ)<n := hP0.trans_lt hn
    exact_mod_cast H
  have hMargin (j : Fin 3) : (B:ℝ)<(n:ℝ)*x j ∧
      (B:ℝ)<(n:ℝ)*(1-x j) := by
    have H : ((B:ℝ)+1)/x j+((B:ℝ)+1)/(1-x j)≤P :=
      Finset.single_le_sum (fun i _=>hPterm i) (Finset.mem_univ j)
    have H1 : 0≤((B:ℝ)+1)/x j := div_nonneg (by positivity) (hpos j).1.le
    have H2 : 0≤((B:ℝ)+1)/(1-x j) := div_nonneg (by positivity) (sub_nonneg.mpr (hpos j).2.le)
    have H3 : ((B:ℝ)+1)/x j<(n:ℝ) := by linarith
    have H4 : ((B:ℝ)+1)/(1-x j)<(n:ℝ) := by linarith
    have H5 := (div_lt_iff₀ (hpos j).1).mp H3
    have H6 := (div_lt_iff₀ (sub_pos.mpr (hpos j).2)).mp H4
    exact ⟨by linarith,by linarith⟩
  let s : ℤ := ⌊(n:ℝ)*t⌋
  let z := (n:ℤ) • z₀+s • G
  have hErr0 : 0≤(n:ℝ)*t-(s:ℝ) := sub_nonneg.mpr (Int.floor_le _)
  have hErr1 : (n:ℝ)*t-(s:ℝ)<1 := Int.fract_lt_one _
  have hz (j : Fin 3) : 0<z j ∧ z j<(n:ℤ) := by
    have heq : (z j:ℝ)=(n:ℝ)*x j-((n:ℝ)*t-(s:ℝ))*(G j:ℝ) := by
      dsimp [z]
      push_cast
      rw [hxrepr]
      ring
    have H0 := mul_nonneg hErr0 (hGpos j)
    have H1 : ((n:ℝ)*t-(s:ℝ))*(G j:ℝ)≤(B:ℝ) := by
      have H := mul_le_mul_of_nonneg_right hErr1.le (hGpos j)
      simpa using H.trans (by simpa using hGcap j)
    have hLo : (0:ℝ)<(z j:ℝ) := by linarith [(hMargin j).1]
    have hHi : (z j:ℝ)<(n:ℝ) := by linarith [(hMargin j).2]
    exact ⟨by exact_mod_cast hLo,by exact_mod_cast hHi⟩
  refine ⟨n,hn',z,hz,?_⟩
  change D*ᵥz=(n:ℤ) • y
  rw [show z=(n:ℤ) • z₀+s • G from rfl,mulVec_add,mulVec_smul,mulVec_smul,hz₀,hG,smul_zero,add_zero]


#print axioms fareyWitness_real_kernel
#print axioms fareyWitness_strict_integer_scale
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareyStrictScaleWitness
