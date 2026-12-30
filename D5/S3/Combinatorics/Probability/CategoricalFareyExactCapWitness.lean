/- GID: D5/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalFareyExactCapWitness
   mirror-E: none(waiver:exact-cap-farey-obstruction)
   anchors: []
   utility: none
   digest: Exact-cap intrinsic rank-two positive-box witness and Farey adjacent interval equivalence. -/
import D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
import Mathlib.Topology.Instances.Irrational
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalFareyExactCapWitness
open scoped BigOperators
open Matrix Set
open D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor

/-- The literal quotient of the primitive kernel vector (q,e,B).
Its two image coordinates are intrinsic, not merely rational. -/
def fareyWitnessMatrix (q e B : ℕ) (u v : ℤ) : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of ![![(e:ℤ),-(q:ℤ),0],![-(B:ℤ)*u,-(B:ℤ)*v,1]]

def fareyKernelVector (q e B : ℕ) : Fin 3→ℤ := ![(q:ℤ),(e:ℤ),(B:ℤ)]

/-- The displayed quotient has an integral preimage of every target. -/
theorem fareyWitness_surjective (q e B : ℕ) (u v : ℤ)
    (h : (q:ℤ)*u+(e:ℤ)*v=1) :
    Function.Surjective (fareyWitnessMatrix q e B u v).mulVec := by
  intro y
  refine ⟨![v*y 0,-u*y 0,y 1],?_⟩
  funext i
  fin_cases i
  · simp [fareyWitnessMatrix,mulVec,dotProduct,Fin.sum_univ_three]
    linear_combination y 0*h
  · simp [fareyWitnessMatrix,mulVec,dotProduct,Fin.sum_univ_three]
    ring

/-- Every full minor is bounded by the nominated cap, and the first
two columns attain it exactly. -/
theorem fareyWitness_exact_minor (q e B : ℕ) (u v : ℤ)
    (hq : q≤B) (he : e≤B) (h : (q:ℤ)*u+(e:ℤ)*v=1) :
    (∀ f : Fin 2→Fin 3,(Matrix.of (fun i j=>fareyWitnessMatrix q e B u v i (f j)):
      Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤B) ∧
    (∃ f : Fin 2→Fin 3,(Matrix.of (fun i j=>fareyWitnessMatrix q e B u v i (f j)):
      Matrix (Fin 2) (Fin 2) ℤ).det.natAbs=B) := by
  have hD : (-((e:ℤ)*((B:ℤ)*v))-(q:ℤ)*((B:ℤ)*u))=-(B:ℤ) := by
    linear_combination -(B:ℤ)*h
  have hD' : (q:ℤ)*((B:ℤ)*u)+(e:ℤ)*((B:ℤ)*v)=(B:ℤ) := by
    linear_combination (B:ℤ)*h
  have hpair (i j : Fin 3) :
      (Matrix.of (fun a b=>fareyWitnessMatrix q e B u v a (if b=0 then i else j)):
        Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤B := by
    fin_cases i <;> fin_cases j <;>
      simp [det_fin_two,fareyWitnessMatrix] <;> try omega
  refine ⟨fun f=>?_,⟨![0,1],?_⟩⟩
  · have H := hpair (f 0) (f 1)
    have H' : (Matrix.of (fun a b=>fareyWitnessMatrix q e B u v a (if b=0 then f 0 else f 1)):Matrix (Fin 2) (Fin 2) ℤ)=
        Matrix.of (fun i j=>fareyWitnessMatrix q e B u v i (f j)) := by
      ext i j
      fin_cases j <;> simp
    rwa [H'] at H
  · have H : (Matrix.of (fun i j=>fareyWitnessMatrix q e B u v i (![0,1] j)):
      Matrix (Fin 2) (Fin 2) ℤ).det=-(B:ℤ) := by
      simp [det_fin_two,fareyWitnessMatrix]
      linear_combination -(B:ℤ)*h
    rw [H]
    simp

/-- The integral kernel is exactly the line through the primitive
integer vector, witnessed by the Bezout readout on its first two entries. -/
theorem fareyWitness_kernel (q e B : ℕ) (u v : ℤ)
    (h : (q:ℤ)*u+(e:ℤ)*v=1) (z : Fin 3→ℤ)
    (hz : fareyWitnessMatrix q e B u v *ᵥ z=0) :
    ∃ t : ℤ,z=t • fareyKernelVector q e B := by
  let t := u*z 0+v*z 1
  have H0 := congrFun hz (0:Fin 2)
  have H1 := congrFun hz (1:Fin 2)
  simp [fareyWitnessMatrix,mulVec,dotProduct,Fin.sum_univ_three] at H0 H1
  refine ⟨t,?_⟩
  funext i
  fin_cases i
  · simp [fareyKernelVector,t]
    linear_combination -z 0*h+v*H0
  · simp [fareyKernelVector,t]
    linear_combination -z 1*h-u*H0
  · simp [fareyKernelVector,t]
    linear_combination H1

/-- Literal kernel balance of the nominated circuit. -/
theorem fareyWitness_annihilates (q e B : ℕ) (u v : ℤ)
    (h : (q:ℤ)*u+(e:ℤ)*v=1) :
    fareyWitnessMatrix q e B u v *ᵥ fareyKernelVector q e B=0 := by
  funext i
  fin_cases i
  · simp [fareyWitnessMatrix,fareyKernelVector,mulVec,dotProduct,Fin.sum_univ_three]
    ring
  · simp [fareyWitnessMatrix,fareyKernelVector,mulVec,dotProduct,Fin.sum_univ_three]
    linear_combination -(B:ℤ)*h

/-- A missed bounded coprime coin representation gives an actual strict
unit-box real preimage of a signed integral target, but no capped
integral solution at the named scale. -/
theorem fareyWitness_positive_box_gap (q e B m : ℕ) (u v : ℤ)
    (hq : 0<q) (he : 0<e) (hB : 0<B)
    (h : (q:ℤ)*u+(e:ℤ)*v=1)
    (hmiss : ¬∃ a b : ℕ,q*a+e*b=m) :
    ∃ y : Fin 2→ℤ,∃ x : Fin 3→ℝ,
      ((fareyWitnessMatrix q e B u v).map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ))) ∧
      (∀ i,0<x i ∧ x i<1) ∧
      ¬∃ z : Fin 3→ℤ,(∀ i,0≤z i ∧ z i≤(m:ℤ)) ∧
        fareyWitnessMatrix q e B u v *ᵥ z=(m:ℤ) • y := by
  classical
  let D := fareyWitnessMatrix q e B u v
  let G := fareyKernelVector q e B
  let a : ℤ := -v
  let b : ℤ := u
  have hdet : (q:ℤ)*b-(e:ℤ)*a=1 := by dsimp [a,b]; linarith
  have hdetR : (q:ℝ)*(b:ℝ)-(e:ℝ)*(a:ℝ)=1 := by exact_mod_cast hdet
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have heR : (0:ℝ)<e := by exact_mod_cast he
  have hlohi : (a:ℝ)/(q:ℝ)<(b:ℝ)/(e:ℝ) := by
    apply (div_lt_div_iff₀ hqR heR).mpr
    nlinarith
  obtain ⟨t,htI,ht⟩ := dense_irrational.exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr hlohi)
  have hI : Irrational t := htI
  have htLo : (a:ℝ)/(q:ℝ)<t := ht.1
  have htHi : t<(b:ℝ)/(e:ℝ) := ht.2
  have hqLo : (a:ℝ)<(q:ℝ)*t := by
    simpa [mul_comm] using (div_lt_iff₀ hqR).mp htLo
  have heHi : (e:ℝ)*t<(b:ℝ) := by
    simpa [mul_comm] using (lt_div_iff₀ heR).mp htHi
  have hqHi : (q:ℝ)*t<(a:ℝ)+1 := by
    have H := mul_lt_mul_of_pos_left heHi hqR
    have he1 : (1:ℝ)≤e := by exact_mod_cast he
    apply (mul_lt_mul_iff_right₀ heR).mp
    nlinarith
  have heLo : (b:ℝ)-1<(e:ℝ)*t := by
    have H := mul_lt_mul_of_pos_left hqLo heR
    have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
    apply (mul_lt_mul_iff_right₀ hqR).mp
    nlinarith
  have hIrrB : Irrational ((B:ℝ)*t) := by
    rw [mul_comm]
    exact irrational_mul_natCast_iff.mpr ⟨by omega,hI⟩
  have hBt : (⌊(B:ℝ)*t⌋:ℝ)<(B:ℝ)*t :=
    lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hIrrB.ne_int _))
  let z₀ : Fin 3→ℤ := ![-a,1-b,-⌊(B:ℝ)*t⌋]
  let y := D*ᵥz₀
  let x : Fin 3→ℝ := (fun j=>(z₀ j:ℝ))+t • (fun j=>(G j:ℝ))
  have hG : D*ᵥG=0 := fareyWitness_annihilates q e B u v h
  have hGR : D.map (Int.castRingHom ℝ)*ᵥ(fun j=>(G j:ℝ))=0 := by
    funext i
    have H := congrFun hG i
    change (∑ j,(D i j:ℝ)*(G j:ℝ))=0
    exact_mod_cast H
  have hx : D.map (Int.castRingHom ℝ)*ᵥx=(fun i=>(y i:ℝ)) := by
    unfold x
    rw [mulVec_add,mulVec_smul,hGR,smul_zero,add_zero]
    funext i
    change ∑ j,(D i j:ℝ)*(z₀ j:ℝ)=(y i:ℝ)
    simp [y,mulVec,dotProduct]
  have hpos (i : Fin 3) : 0<x i ∧ x i<1 := by
    fin_cases i
    · simp [x,z₀,G,fareyKernelVector]
      constructor <;> linarith
    · simp [x,z₀,G,fareyKernelVector]
      constructor <;> linarith
    · simp [x,z₀,G,fareyKernelVector]
      constructor <;> linarith [Int.lt_floor_add_one ((B:ℝ)*t)]
  refine ⟨y,x,hx,hpos,?_⟩
  rintro ⟨z,hz,hDz⟩
  change D*ᵥz=(m:ℤ) • y at hDz
  have hZero : D*ᵥ(z-(m:ℤ) • z₀)=0 := by
    rw [mulVec_sub,mulVec_smul,hDz,show y=D*ᵥz₀ from rfl,sub_self]
  obtain ⟨s,hs⟩ := fareyWitness_kernel q e B u v h _ hZero
  have H0 := congrFun hs (0:Fin 3)
  have H1 := congrFun hs (1:Fin 3)
  simp [z₀,fareyKernelVector] at H0 H1
  have hz0 := (hz 0).1
  have hz1 := (hz 1).2
  let U : ℤ := (m:ℤ)*b-(e:ℤ)*s
  let V : ℤ := (q:ℤ)*s-(m:ℤ)*a
  have hU : 0≤U := by dsimp [U]; linarith
  have hV : 0≤V := by dsimp [V]; linarith
  have hCoin : (q:ℤ)*U+(e:ℤ)*V=(m:ℤ) := by
    dsimp [U,V]
    linear_combination (m:ℤ)*hdet
  apply hmiss
  refine ⟨U.toNat,V.toNat,?_⟩
  have H : (q:ℤ)*(U.toNat:ℤ)+(e:ℤ)*(V.toNat:ℤ)=(m:ℤ) := by
    rw [Int.toNat_of_nonneg hU,Int.toNat_of_nonneg hV]
    exact hCoin
  exact_mod_cast H

/-- Positive-box scale feasibility in the actual intrinsic integer
coordinates of a given original matrix. -/
def PositiveBoxScaleForMatrix {r n : ℕ} (D : Matrix (Fin r) (Fin n) ℤ) (m : ℕ) : Prop :=
  ∀ (y : Fin r→ℤ) (cap : Fin n→ℤ) (x : Fin n→ℝ),
    D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)) →
    (∀ i,0<x i ∧ x i<(cap i:ℝ)) →
    ∃ z : Fin n→ℤ,(∀ i,0≤z i ∧ z i≤(m:ℤ)*cap i) ∧ D*ᵥz=(m:ℤ) • y

/-- Universality at a prescribed determinant cap across intrinsic rank and nullity. -/
def UniversalPositiveBoxScale (B m : ℕ) : Prop :=
  ∀ (r k : ℕ) (D : Matrix (Fin r) (Fin (r+k)) ℤ),
    Function.Surjective D.mulVec →
    (∀ f : Fin r→Fin (r+k),(Matrix.of (fun i j=>D i (f j)):
       Matrix (Fin r) (Fin r) ℤ).det.natAbs≤B) →
    PositiveBoxScaleForMatrix D m

/-- The same universal test restricted to matrices attaining the cap
at a literal full minor. -/
def ExactCapUniversalPositiveBoxScale (B m : ℕ) : Prop :=
  ∀ (r k : ℕ) (D : Matrix (Fin r) (Fin (r+k)) ℤ),
    Function.Surjective D.mulVec →
    (∀ f : Fin r→Fin (r+k),(Matrix.of (fun i j=>D i (f j)):
       Matrix (Fin r) (Fin r) ℤ).det.natAbs≤B) →
    (∃ f : Fin r→Fin (r+k),(Matrix.of (fun i j=>D i (f j)):
       Matrix (Fin r) (Fin r) ℤ).det.natAbs=B) →
    PositiveBoxScaleForMatrix D m

/-- Exact-cap universality already forces every bounded coprime coin
test. The refuting matrix has two intrinsic image coordinates, three
columns, exact cap B, and all unit caps. -/
theorem fareyPairScale_of_exact_cap_universal (B m : ℕ) (hB : 0<B)
    (hUniversal : ExactCapUniversalPositiveBoxScale B m) : FareyPairScale B m := by
  classical
  intro q e hq hqB he heB hco
  by_contra hmiss
  let u := Int.gcdA (q:ℤ) (e:ℤ)
  let v := Int.gcdB (q:ℤ) (e:ℤ)
  have H := Int.gcd_eq_gcd_ab (q:ℤ) (e:ℤ)
  have hgcd : Int.gcd (q:ℤ) (e:ℤ)=1 := by
    exact_mod_cast (Nat.coprime_iff_gcd_eq_one.mp hco)
  rw [hgcd] at H
  have h : (q:ℤ)*u+(e:ℤ)*v=1 := by simpa [u,v] using H.symm
  obtain ⟨hCap,hExact⟩ := fareyWitness_exact_minor q e B u v hqB heB h
  obtain ⟨y,x,hx,hpos,hgap⟩ :=
    fareyWitness_positive_box_gap q e B m u v hq he hB h hmiss
  obtain ⟨z,hz,hDz⟩ := hUniversal 2 1 (fareyWitnessMatrix q e B u v)
    (fareyWitness_surjective q e B u v h) hCap hExact y (fun _=>1) x hx
      (by simpa using hpos)
  exact hgap ⟨z,by simpa using hz,hDz⟩

theorem exact_cap_of_universal_positive_box (B m : ℕ)
    (h : UniversalPositiveBoxScale B m) : ExactCapUniversalPositiveBoxScale B m := by
  intro r k D hs hD _hExact
  exact h r k D hs hD

/-- Only denominator pairs with sum exceeding the cap need be tested:
refining a pair by its mediant reduces to the actual adjacent range. -/
def FareyAdjacentPairScale (B m : ℕ) : Prop :=
  ∀ q e : ℕ,0<q→q≤B→0<e→e≤B→q.Coprime e→B<q+e→
    ∃ u v : ℕ,q*u+e*v=m

theorem farey_pair_of_adjacent_pair (B m : ℕ) (h : FareyAdjacentPairScale B m)
    (q e : ℕ) (hq : 0<q) (hqB : q≤B) (he : 0<e) (heB : e≤B)
    (hco : q.Coprime e) : ∃ u v : ℕ,q*u+e*v=m := by
  by_cases HH : B<q+e
  · exact h q e hq hqB he heB hco HH
  · have hco' : q.Coprime (q+e) := by
      rw [add_comm q e,Nat.coprime_add_self_right]
      exact hco
    obtain ⟨u,v,hRep⟩ := farey_pair_of_adjacent_pair B m h q (q+e) hq hqB
      (by omega) (by omega) hco'
    exact ⟨u+v,v,by nlinarith⟩
termination_by B+1-(q+e)
decreasing_by omega

theorem farey_pair_iff_adjacent_pair (B m : ℕ) :
    FareyPairScale B m↔FareyAdjacentPairScale B m := by
  constructor
  · intro h q e hq hqB he heB hco _
    exact h q e hq hqB he heB hco
  · intro h q e hq hqB he heB hco
    exact farey_pair_of_adjacent_pair B m h q e hq hqB he heB hco

/-- Integral grid condition for the exact determinant-one adjacent
Farey intervals on [0,1]. Endpoint determinants and the denominator
sum are expressed as literal integer arithmetic. -/
def FareyAdjacentIntervalScale (B m : ℕ) : Prop :=
  ∀ q e : ℕ, 0<q→q≤B→0<e→e≤B→B<q+e →
  ∀ a b : ℤ,0≤a→a≤(q:ℤ)→0≤b→b≤(e:ℤ)→
    (q:ℤ)*b-(e:ℤ)*a=1→
    ∃ z : ℤ,(m:ℤ)*a≤(q:ℤ)*z ∧ (e:ℤ)*z≤(m:ℤ)*b

theorem farey_adjacent_interval_of_pair (B m : ℕ) (h : FareyPairScale B m) :
    FareyAdjacentIntervalScale B m := by
  intro q e hq hqB he heB hsum a b ha haq hb hbe hdet
  have hco : q.Coprime e := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have Hq : ((Nat.gcd q e):ℤ)∣(q:ℤ) := by exact_mod_cast Nat.gcd_dvd_left q e
    have He : ((Nat.gcd q e):ℤ)∣(e:ℤ) := by exact_mod_cast Nat.gcd_dvd_right q e
    have H : ((Nat.gcd q e):ℤ)∣1 := hdet ▸ dvd_sub (dvd_mul_of_dvd_left Hq b) (dvd_mul_of_dvd_left He a)
    have H' : Nat.gcd q e∣1 := by exact_mod_cast H
    exact Nat.dvd_one.mp H'
  obtain ⟨u,v,huv⟩ := h q e hq hqB he heB hco
  have H : (q:ℤ)*(u:ℤ)+(e:ℤ)*(v:ℤ)=(m:ℤ) := by exact_mod_cast huv
  let z := a*(u:ℤ)+b*(v:ℤ)
  have H₁ : (q:ℤ)*z-(m:ℤ)*a=(v:ℤ) := by dsimp [z]; linear_combination (v:ℤ)*hdet+a*H
  have H₂ : (m:ℤ)*b-(e:ℤ)*z=(u:ℤ) := by dsimp [z]; linear_combination (u:ℤ)*hdet-b*H
  exact ⟨z,by omega,by omega⟩

theorem farey_adjacent_pair_of_interval (B m : ℕ) (h : FareyAdjacentIntervalScale B m) :
    FareyAdjacentPairScale B m := by
  intro q e hq hqB he heB hco hsum
  let u := Int.gcdA (q:ℤ) (e:ℤ)
  let v := Int.gcdB (q:ℤ) (e:ℤ)
  have H := Int.gcd_eq_gcd_ab (q:ℤ) (e:ℤ)
  have hgcd : Int.gcd (q:ℤ) (e:ℤ)=1 := by
    exact_mod_cast (Nat.coprime_iff_gcd_eq_one.mp hco)
  rw [hgcd] at H
  have hbez : (q:ℤ)*u+(e:ℤ)*v=1 := by simpa [u,v] using H.symm
  let k := (-v)/(q:ℤ)
  let a := (-v)%(q:ℤ)
  let b := u-(e:ℤ)*k
  have ha : 0≤a := Int.emod_nonneg _ (by omega)
  have haq : a<(q:ℤ) := Int.emod_lt_of_pos _ (by omega)
  have Hmod : a+(q:ℤ)*k= -v := Int.emod_add_mul_ediv _ _
  have hdet : (q:ℤ)*b-(e:ℤ)*a=1 := by
    dsimp [b]
    linear_combination hbez-(e:ℤ)*Hmod
  have hb : 0≤b := by
    by_contra! HH
    nlinarith
  have hbe : b≤(e:ℤ) := by
    have haq' : a+1≤(q:ℤ) := by omega
    by_contra! HH
    have Hb := mul_le_mul_of_nonneg_left haq' (show (0:ℤ)≤e by omega)
    nlinarith
  obtain ⟨z,hz₁,hz₂⟩ := h q e hq hqB he heB hsum a b ha haq.le hb hbe hdet
  let U : ℤ := (m:ℤ)*b-(e:ℤ)*z
  let V : ℤ := (q:ℤ)*z-(m:ℤ)*a
  have hU : 0≤U := sub_nonneg.mpr hz₂
  have hV : 0≤V := sub_nonneg.mpr hz₁
  have hCoin : (q:ℤ)*U+(e:ℤ)*V=(m:ℤ) := by
    dsimp [U,V]
    linear_combination (m:ℤ)*hdet
  refine ⟨U.toNat,V.toNat,?_⟩
  have HH : (q:ℤ)*(U.toNat:ℤ)+(e:ℤ)*(V.toNat:ℤ)=(m:ℤ) := by
    rw [Int.toNat_of_nonneg hU,Int.toNat_of_nonneg hV]
    exact hCoin
  exact_mod_cast HH

theorem farey_pair_iff_adjacent_interval (B m : ℕ) :
    FareyPairScale B m↔FareyAdjacentIntervalScale B m := by
  exact ⟨farey_adjacent_interval_of_pair B m,
    fun h=>(farey_pair_iff_adjacent_pair B m).mpr (farey_adjacent_pair_of_interval B m h)⟩

#print axioms farey_pair_of_adjacent_pair
#print axioms farey_pair_iff_adjacent_pair
#print axioms farey_adjacent_interval_of_pair
#print axioms farey_adjacent_pair_of_interval
#print axioms farey_pair_iff_adjacent_interval
#print axioms fareyPairScale_of_exact_cap_universal
#print axioms exact_cap_of_universal_positive_box
#print axioms fareyWitness_positive_box_gap
#print axioms fareyWitness_annihilates
#print axioms fareyWitness_surjective
#print axioms fareyWitness_exact_minor
#print axioms fareyWitness_kernel
end D5.S3.Combinatorics.Probability.CategoricalFareyExactCapWitness
