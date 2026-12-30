/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersCrossMassCubeInvariant
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersCrossMassCubeInvariant
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual relative component mass equations force a character-free adjacent product cube invariant. -/
import D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

namespace D5.S3.Quantum.FourierCircuit.Axial.KramersCrossMassCubeInvariant
open KramersCommonPhaseAutocorrelation

def relativeMultiplier (a b c d : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => conj (a i*b i)*(c i*d i)

def adjacentProduct (m : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => conj (m (i+1))*m (i+2)

def massWeight (a c : Fin 3 → ℂ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => 2*x i-1-(2*Complex.normSq (a i)-1)*(2*Complex.normSq (c i)-1)

def weightedAdjacentSum (R : Fin 3 → ℂ) (w : Fin 3 → ℝ) : ℂ :=
  (w 0:ℂ)*R 0+(w 1:ℂ)*R 1+(w 2:ℂ)*R 2

def massCubeInvariant (R : Fin 3 → ℂ) (w : Fin 3 → ℝ) : ℝ :=
  (conj (R 0*R 1*R 2)*(weightedAdjacentSum R w)^3).im

private theorem actual_mass_factor (a b c d : Fin 3 → ℂ)
    (A B C D : ℂ) (hA : Complex.normSq A=1) (hB : Complex.normSq B=1)
    (hC : Complex.normSq C=1) (hD : Complex.normSq D=1)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (hv : ∀ i, Complex.normSq (c i)+Complex.normSq (d i)=1)
    (x : Fin 3 → ℝ) (hx : ∀ i, Complex.normSq (firstRelative a b c d A B C D i)=x i)
    (i : Fin 3) :
    massWeight a c x i=4*(conj (commonPhase A B C D)*relativeMultiplier a b c d i).re := by
  have ht := commonPhase_unit A B C D hA hB hC hD
  have hp := first_component_factor A B C D (a i) (b i) (c i) (d i) hA hC
  have hx' := hx i
  change Complex.normSq (conj (A*a i)*(C*c i)+(B*b i)*conj (D*d i))=x i at hx'
  rw [hp,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_conj,hA,hC,
    mul_one,one_mul,Complex.normSq_add] at hx'
  simp only [Complex.normSq_mul,Complex.normSq_conj,ht,one_mul] at hx'
  have he : (conj (a i)*c i)*conj (commonPhase A B C D*(b i*conj (d i)))=
      conj (commonPhase A B C D)*relativeMultiplier a b c d i := by
    simp only [relativeMultiplier,map_mul,Complex.conj_conj]
    ring
  rw [he] at hx'
  have hb : Complex.normSq (b i)=1-Complex.normSq (a i) := by linarith [hu i]
  have hd : Complex.normSq (d i)=1-Complex.normSq (c i) := by linarith [hv i]
  rw [hb,hd] at hx'
  unfold massWeight
  linear_combination -2*hx'

private theorem adjacent_multiplier (a b c d : Fin 3 → ℂ) (i : Fin 3) :
    adjacentProduct (relativeMultiplier a b c d) i =
      conj (adjacentProduct a i*adjacentProduct b i)*
        (adjacentProduct c i*adjacentProduct d i) := by
  simp only [relativeMultiplier,adjacentProduct,map_mul,Complex.conj_conj]
  ring

private theorem actual_weighted_sum_real (m : Fin 3 → ℂ) (w : Fin 3 → ℝ) (z : ℂ)
    (hw : ∀ i, w i=4*(z*m i).re) :
    (weightedAdjacentSum (adjacentProduct m) w).im=0 := by
  unfold weightedAdjacentSum adjacentProduct
  norm_num [hw,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private theorem adjacent_triple_product (m : Fin 3 → ℂ) :
    adjacentProduct m 0*adjacentProduct m 1*adjacentProduct m 2 =
      ((Complex.normSq (m 0)*Complex.normSq (m 1)*Complex.normSq (m 2) : ℝ):ℂ) := by
  unfold adjacentProduct
  norm_num only [Fin.reduceAdd]
  calc
    _=(m 0*conj (m 0))*(m 1*conj (m 1))*(m 2*conj (m 2)) := by ring
    _=_ := by simp [Complex.mul_conj]

private theorem correction_invariant_zero (m R : Fin 3 → ℂ) (w : Fin 3 → ℝ) (z η : ℂ)
    (hη : Complex.normSq η=1)
    (hw : ∀ i, w i=4*(z*m i).re)
    (hcor : ∀ i, adjacentProduct m i=η*R i) :
    massCubeInvariant R w=0 := by
  have hr := actual_weighted_sum_real m w z hw
  have hp := adjacent_triple_product m
  have hs : weightedAdjacentSum (adjacentProduct m) w=η*weightedAdjacentSum R w := by
    unfold weightedAdjacentSum
    rw [hcor 0,hcor 1,hcor 2]
    ring
  have hprod : adjacentProduct m 0*adjacentProduct m 1*adjacentProduct m 2=
      η^3*(R 0*R 1*R 2) := by rw [hcor 0,hcor 1,hcor 2]; ring
  have hreal : (conj (adjacentProduct m 0*adjacentProduct m 1*adjacentProduct m 2)*
      (weightedAdjacentSum (adjacentProduct m) w)^3).im=0 := by
    rw [hp]
    simp [Complex.mul_im,Complex.mul_re,pow_succ,hr]
  have he : conj (adjacentProduct m 0*adjacentProduct m 1*adjacentProduct m 2)*
      (weightedAdjacentSum (adjacentProduct m) w)^3=
        conj (R 0*R 1*R 2)*(weightedAdjacentSum R w)^3 := by
    rw [hprod,hs,map_mul,map_pow,mul_pow]
    calc
      _=(η*conj η)^3*conj (R 0*R 1*R 2)*(weightedAdjacentSum R w)^3 := by ring
      _=_ := by rw [Complex.mul_conj,hη]; norm_num
  rw [he] at hreal
  exact hreal

/-- The actual literal relative mass equations already force the
character-free cube invariant to vanish. The supplied raw adjacent rows
are related to the actual arrays by their four common unit phase
corrections. No coefficient-rank, division, or nonzero-support
assumption is needed for this necessary obstruction. -/
theorem actual_cross_mass_cube_invariant (a b c d La Lb Lc Ld : Fin 3 → ℂ)
    (A B C D ua ub uc ud : ℂ) (x : Fin 3 → ℝ)
    (hA : Complex.normSq A=1) (hB : Complex.normSq B=1)
    (hC : Complex.normSq C=1) (hD : Complex.normSq D=1)
    (hua : Complex.normSq ua=1) (hub : Complex.normSq ub=1)
    (huc : Complex.normSq uc=1) (hud : Complex.normSq ud=1)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (hv : ∀ i, Complex.normSq (c i)+Complex.normSq (d i)=1)
    (hLa : ∀ i, adjacentProduct a i=ua*La i)
    (hLb : ∀ i, adjacentProduct b i=ub*Lb i)
    (hLc : ∀ i, adjacentProduct c i=uc*Lc i)
    (hLd : ∀ i, adjacentProduct d i=ud*Ld i)
    (hx : ∀ i, Complex.normSq (firstRelative a b c d A B C D i)=x i) :
    massCubeInvariant (relativeMultiplier La Lb Lc Ld) (massWeight a c x)=0 := by
  let η := conj (ua*ub)*(uc*ud)
  have hη : Complex.normSq η=1 := by
    simp [η,Complex.normSq_mul,Complex.normSq_conj,hua,hub,huc,hud]
  have hcor (i : Fin 3) : adjacentProduct (relativeMultiplier a b c d) i=
      η*relativeMultiplier La Lb Lc Ld i := by
    rw [adjacent_multiplier,hLa i,hLb i,hLc i,hLd i]
    simp only [η,relativeMultiplier,map_mul]
    ring
  exact correction_invariant_zero (relativeMultiplier a b c d) (relativeMultiplier La Lb Lc Ld)
    (massWeight a c x) (conj (commonPhase A B C D)) η hη
      (actual_mass_factor a b c d A B C D hA hB hC hD hu hv x hx) hcor


private theorem nonzero_character_core (K Q : ℂ)
    (hK : Complex.normSq K=1) (hQ : Q≠0)
    (him : (K*Q^3).im=0) :
    let η := K*Q/conj Q
    Complex.normSq η=1 ∧ η^3=K ∧ (η*Q).im=0 := by
  let η := K*Q/conj Q
  have hQc : conj Q≠0 := by
    intro he
    apply hQ
    have hh := congrArg conj he
    simpa using hh
  have hQn : Complex.normSq Q≠0 := mt Complex.normSq_eq_zero.mp hQ
  have hreal : K*Q^3=conj (K*Q^3) := by
    apply Complex.ext
    · rw [Complex.conj_re]
    · rw [Complex.conj_im,him,neg_zero]
  have hKs : K^2*Q^3=(conj Q)^3 := by
    calc
      _=K*(K*Q^3) := by ring
      _=K*conj (K*Q^3) := congrArg (fun t=>K*t) hreal
      _=(K*conj K)*(conj Q)^3 := by rw [map_mul,map_pow]; ring
      _=_ := by rw [Complex.mul_conj,hK]; norm_num
  refine ⟨?_,?_,?_⟩
  · rw [Complex.normSq_div,Complex.normSq_mul,Complex.normSq_conj,hK,one_mul,div_self hQn]
  · rw [div_pow,mul_pow]
    apply (div_eq_iff (pow_ne_zero 3 hQc)).2
    calc
      _=K*(K^2*Q^3) := by ring
      _=_ := by rw [hKs]
  · have he : η*Q=(K*Q^3)/(Complex.normSq Q:ℂ) := by
      rw [←Complex.mul_conj Q]
      apply (eq_div_iff (mul_ne_zero hQ hQc)).2
      dsimp [η]
      calc
        _=(K*Q/conj Q*conj Q)*Q^2 := by ring
        _=_ := by rw [div_mul_cancel₀ _ hQc]; ring
    rw [he,Complex.div_ofReal_im,him,zero_div]

private theorem character_determined (K Q η : ℂ)
    (hQ : Q≠0) (hη : Complex.normSq η=1) (hcube : η^3=K)
    (hreal : (η*Q).im=0) : η=K*Q/conj Q := by
  have hQc : conj Q≠0 := by
    intro he
    apply hQ
    have hh := congrArg conj he
    simpa using hh
  have he : η*Q=conj (η*Q) := by
    apply Complex.ext
    · rw [Complex.conj_re]
    · rw [Complex.conj_im,hreal,neg_zero]
  have hη2 : η^2*Q=conj Q := by
    calc
      _=η*(η*Q) := by ring
      _=η*conj (η*Q) := congrArg (fun t=>η*t) he
      _=(η*conj η)*conj Q := by rw [map_mul]; ring
      _=_ := by rw [Complex.mul_conj,hη,Complex.ofReal_one,one_mul]
  apply (eq_div_iff hQc).2
  calc
    _=η*(η^2*Q) := by rw [hη2]
    _=η^3*Q := by ring
    _=_ := by rw [hcube]

/-- For a nonzero weighted adjacent sum, the cube invariant is exactly
the existence of an admissible character making the augmented determinant
zero. The unique such character is the displayed rational expression.
This concerns the determinant only, not the unit-circle mass solution. -/
theorem nonzero_mass_character_iff (R : Fin 3 → ℂ) (w : Fin 3 → ℝ) (K : ℂ) (n : ℝ)
    (hK : Complex.normSq K=1) (hn : 0<n)
    (hphase : conj (R 0*R 1*R 2)=(n:ℂ)*K)
    (hQ : weightedAdjacentSum R w≠0) :
    let Q := weightedAdjacentSum R w
    ((∃ η : ℂ, Complex.normSq η=1 ∧ η^3=K ∧ (η*Q).im=0) ↔
      massCubeInvariant R w=0) ∧
    (∀ η : ℂ, Complex.normSq η=1 → η^3=K → (η*Q).im=0 →
      η=K*Q/conj Q) := by
  let Q := weightedAdjacentSum R w
  have hI : massCubeInvariant R w=n*(K*Q^3).im := by
    unfold massCubeInvariant
    rw [hphase,mul_assoc]
    simp [Complex.mul_im,Q]
  constructor
  · constructor
    · rintro ⟨η,hη,hcube,hreal⟩
      rw [hI]
      have he : ((η*Q)^3).im=0 := by
        let T := η*Q
        have ht : T.im=0 := hreal
        change (T^3).im=0
        simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,ht,mul_zero,zero_mul,add_zero]
      rw [mul_pow,hcube] at he
      rw [he,mul_zero]
    · intro hi
      rw [hI] at hi
      have him := (mul_eq_zero.mp hi).resolve_left hn.ne'
      exact ⟨K*Q/conj Q,nonzero_character_core K Q hK hQ him⟩
  · intro η hη hcube hreal
    exact character_determined K Q η hQ hη hcube hreal

#print axioms nonzero_mass_character_iff

#print axioms actual_cross_mass_cube_invariant
end D5.S3.Quantum.FourierCircuit.Axial.KramersCrossMassCubeInvariant
