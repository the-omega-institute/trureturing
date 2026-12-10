/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassPureCorners
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read off the exact pure-state corner interval from the six transported address masses. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion

/-! Pure-state corner populations for the six transported address readings. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassPureCorners

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open Matrix
open scoped BigOperators ComplexConjugate

private def Population (f : Fin 4 → ℝ) : Prop := (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1

private theorem point_mass {p : Fin 4 → ℝ} (law : Population p)
    (fixed : ∑ i, p i ^ 2 = 1) : ∃ j, ∀ i, p i = if i = j then 1 else 0 := by
  obtain ⟨nonneg, total⟩ := law
  have leOne (i : Fin 4) : p i ≤ 1 := by
    rw [← total]
    exact Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)
  have vanish : ∑ i, (p i - p i ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib,total,fixed,sub_self]
  have nonneg_term (i : Fin 4) : 0 ≤ p i - p i ^ 2 := by
    nlinarith [mul_nonneg (nonneg i) (sub_nonneg.mpr (leOne i))]
  have binary (i : Fin 4) : p i = 0 ∨ p i = 1 := by
    have bound := Finset.single_le_sum (fun j _ => nonneg_term j) (Finset.mem_univ i)
    rw [vanish] at bound
    have prod : p i * (p i-1) = 0 := by nlinarith [nonneg_term i]
    rcases mul_eq_zero.mp prod with z | o
    · exact Or.inl z
    · exact Or.inr (sub_eq_zero.mp o)
  obtain ⟨j, hj⟩ : ∃ j, p j = 1 := by
    by_contra! none
    have zeros (i : Fin 4) := (binary i).resolve_right (none i)
    simp [zeros] at total
  refine ⟨j, fun i => ?_⟩
  by_cases eq : i = j
  · simpa [eq] using hj
  · have bound : p i + p j ≤ ∑ k, p k := by
      rw [← Finset.sum_pair eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => nonneg k)
    rw [total,hj] at bound
    simp [eq, le_antisymm (by linarith) (nonneg i)]

private theorem other_sum_le (r : Fin 3 → ℝ) (nonneg : ∀ i, 0 ≤ r i) :
    (∑ i, r i)^2 / 3 ≤ ∑ i, r i^2 ∧ ∑ i, r i^2 ≤ (∑ i, r i)^2 := by
  simp only [Fin.sum_univ_three]
  constructor
  · nlinarith [sq_nonneg (r 0-r 1),sq_nonneg (r 0-r 2),sq_nonneg (r 1-r 2)]
  · nlinarith [mul_nonneg (nonneg 0) (nonneg 1), mul_nonneg (nonneg 0) (nonneg 2),
      mul_nonneg (nonneg 1) (nonneg 2)]

/-- When one side's squared population sum is one, the common corner
overlap fixes the entry of the other population at its occupied corner. -/
private theorem pure_concentrated_population_region (β γ : ℝ) :
    (∃ p q : Fin 4 → ℝ, Population p ∧ Population q ∧
      (∑ i, p i^2) = 1 ∧ (∑ i, q i^2) = β ∧ (∑ i, p i*q i) = γ) ↔
    γ ∈ Set.Icc 0 1 ∧ γ^2+(1-γ)^2/3 ≤ β ∧ β ≤ γ^2+(1-γ)^2 := by
  constructor
  · rintro ⟨p,q,hp,hq,α,hβ,hγ⟩
    obtain ⟨j, hj⟩ := point_mass hp α
    have center : q j = γ := by
      rw [show (∑ i, p i*q i) = q j by simp_rw [hj,ite_mul,one_mul,zero_mul]; simp] at hγ
      exact hγ
    have qsum : (∑ i : Fin 3, q (j.succAbove i)) = 1-γ := by
      have h := Fin.sum_univ_succAbove q j
      rw [hq.2,center] at h
      linarith
    have sqsum : (∑ i : Fin 3, q (j.succAbove i)^2) = β-γ^2 := by
      have h := Fin.sum_univ_succAbove (fun i => q i^2) j
      rw [hβ,center] at h
      linarith
    have lim := other_sum_le (fun i => q (j.succAbove i)) (fun i => hq.1 _)
    rw [qsum,sqsum] at lim
    have leOne : q j ≤ 1 := by
      rw [← hq.2]
      exact Finset.single_le_sum (fun i _ => hq.1 i) (Finset.mem_univ j)
    exact ⟨⟨center ▸ hq.1 j, center ▸ leOne⟩, by linarith [lim.1], by linarith [lim.2]⟩
  · rintro ⟨⟨γ0, γ1⟩, lower, upper⟩
    let a := 1-γ
    have a0 : 0 ≤ a := sub_nonneg.mpr γ1
    have choose_t : ∃ t ∈ Set.Icc (0:ℝ) 1, β = γ^2+a^2*(1+2*t^2)/3 := by
      by_cases za : a = 0
      · use 0
        change γ^2+a^2/3 ≤ β at lower
        change β ≤ γ^2+a^2 at upper
        exact ⟨by norm_num, by rw [za] at lower upper ⊢; linarith⟩
      let d := (3*(β-γ^2)-a^2)/(2*a^2)
      have pos : 0 < 2*a^2 := by positivity
      have d0 : 0 ≤ d := by
        apply div_nonneg _ pos.le
        change γ^2+a^2/3 ≤ β at lower
        linarith
      have d1 : d ≤ 1 := by
        apply (div_le_iff₀ pos).2
        change β ≤ γ^2+a^2 at upper
        linarith
      use Real.sqrt d
      have sq := Real.sq_sqrt d0
      refine ⟨⟨Real.sqrt_nonneg d, by simpa using Real.sqrt_le_sqrt d1⟩, ?_⟩
      rw [sq]
      dsimp only [d]
      field_simp [za]
      ring
    obtain ⟨t,⟨t0,t1⟩, eq⟩ := choose_t
    let p : Fin 4 → ℝ := ![1,0,0,0]
    let q : Fin 4 → ℝ := ![γ,a*(1+2*t)/3,a*(1-t)/3,a*(1-t)/3]
    refine ⟨p,q,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
    · intro i
      fin_cases i <;> norm_num [p]
    · norm_num [p,Fin.sum_univ_four]
    · intro i
      fin_cases i <;> simp [q]
      · exact γ0
      · exact div_nonneg (mul_nonneg a0 (by linarith)) (by norm_num)
      · exact div_nonneg (mul_nonneg a0 (by linarith)) (by norm_num)
      · exact div_nonneg (mul_nonneg a0 (by linarith)) (by norm_num)
    · simp [q,Fin.sum_univ_four]
      dsimp [a]
      ring
    · norm_num [p,Fin.sum_univ_four]
    · simp [q,Fin.sum_univ_four,eq]
      ring
    · simp [p,q,Fin.sum_univ_four]

noncomputable def projector (u : Address → ℂ) : StateMatrix := fun i j => u i * conj (u j)

private def weight (u : Address → ℂ) (a : Address) : ℝ := Complex.normSq (u a)

private theorem rawWeight_projector (u : Address → ℂ) (i j : Address) :
    rawWeight (projector u) (i,j) = weight u i * weight u j := by
  simp [rawWeight, projector, weight, Complex.normSq_mul]

private theorem interleave_sides (f : Cell → ℝ) :
    (∑ c, f c) =
      (∑ i : Corner, ∑ j : Corner, f ((0,i),(0,j))) +
      (∑ i : Corner, ∑ j : Corner, f ((0,i),(1,j))) +
      (∑ i : Corner, ∑ j : Corner, f ((1,i),(0,j))) +
      ∑ i : Corner, ∑ j : Corner, f ((1,i),(1,j)) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib, add_assoc]
  abel

private theorem denominator_projector (u : Address → ℂ) :
    denominator (projector u) = (∑ i, weight u i)^2 := by
  rw [denominator, Fintype.sum_prod_type, pow_two, Finset.sum_mul]
  simp_rw [rawWeight_projector, Finset.mul_sum]

private theorem equal_positive_slot (u : Address → ℂ) :
    combine (rawWeight (projector u)) 0 = ∑ i : Corner, weight u (0,i)^2 := by
  unfold combine
  rw [interleave_sides]
  simp only [slot, rawWeight_projector]
  simp only [Fin.isValue, ↓reduceIte]
  simp only [Fin.reduceEq, ↓reduceIte]
  simp_rw [show ∀ i j : Corner,
      (if (if i = j then (0:Slot) else 1) = 0 then weight u (0,i) * weight u (0,j) else 0) =
      (if j = i then weight u (0,i) * weight u (0,j) else 0) by
      intro i j; by_cases h : i = j <;> simp [h,eq_comm]]
  simp [pow_two, apply_ite (fun k : Slot => k = 0)]

private theorem equal_negative_slot (u : Address → ℂ) :
    combine (rawWeight (projector u)) 2 = ∑ i : Corner, weight u (1,i)^2 := by
  unfold combine
  rw [interleave_sides]
  simp only [slot, rawWeight_projector, Fin.reduceEq, ↓reduceIte]
  simp_rw [show ∀ i j : Corner,
      (if (if i = j then (2:Slot) else 3) = 2 then weight u (1,i) * weight u (1,j) else 0) =
      (if j = i then weight u (1,i) * weight u (1,j) else 0) by
      intro i j; by_cases h : i = j <;> simp [h,eq_comm]]
  simp [pow_two, apply_ite (fun k : Slot => k = 2)]

private theorem equal_cross_slot (u : Address → ℂ) :
    combine (rawWeight (projector u)) 4 =
      2 * ∑ i : Corner, weight u (0,i) * weight u (1,i) := by
  unfold combine
  rw [interleave_sides]
  simp only [slot, rawWeight_projector, Fin.reduceEq, ↓reduceIte]
  simp_rw [show ∀ (i j : Corner) (a : ℝ),
      (if (if i = j then (4:Slot) else 5) = 4 then a else 0) =
      (if j = i then a else 0) by
      intro i j a; by_cases h : i = j <;> simp [h,eq_comm]]
  simp [apply_ite (fun k : Slot => k = 4), mul_comm, two_mul]

private theorem blockRaw_projector (u : Address → ℂ) (s t : Side) :
    blockRaw (projector u) s t =
      (∑ i : Corner, weight u (s,i)) * (∑ i : Corner, weight u (t,i)) := by
  change (∑ i : Corner, ∑ j : Corner, rawWeight (projector u) ((s,i),(t,j))) = _
  rw [Finset.sum_mul]
  simp_rw [rawWeight_projector, Finset.mul_sum]

/-- The actual grouped and equal-corner readings of a pure state depend
only on its two side populations. -/
private theorem pure_group_and_matching_readings (u : Address → ℂ) :
    let ρ := projector u
    let a := ∑ i : Corner, weight u (0,i)
    let b := ∑ i : Corner, weight u (1,i)
    let d := (a+b)^2
    coarseMass ρ 0 = a^2/d ∧ coarseMass ρ 1 = b^2/d ∧ coarseMass ρ 2 = 2*a*b/d ∧
      addressMass ρ 0 = (∑ i : Corner, weight u (0,i)^2)/d ∧
      addressMass ρ 2 = (∑ i : Corner, weight u (1,i)^2)/d ∧
      addressMass ρ 4 = (2 * ∑ i : Corner, weight u (0,i)*weight u (1,i))/d := by
  dsimp only
  let a : ℝ := ∑ i : Corner, weight u (0,i)
  let b : ℝ := ∑ i : Corner, weight u (1,i)
  have denom : denominator (projector u) = (a+b)^2 := by
    rw [denominator_projector, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 : coarseMass (projector u) 0 = a^2/(a+b)^2 := by
    change blockRaw (projector u) 0 0 / denominator (projector u) = _
    rw [blockRaw_projector, denom, pow_two a]
  have h1 : coarseMass (projector u) 1 = b^2/(a+b)^2 := by
    change blockRaw (projector u) 1 1 / denominator (projector u) = _
    rw [blockRaw_projector, denom, pow_two b]
  have h2 : coarseMass (projector u) 2 = 2*a*b/(a+b)^2 := by
    change (blockRaw (projector u) 0 1 + blockRaw (projector u) 1 0) /
      denominator (projector u) = _
    rw [blockRaw_projector, blockRaw_projector, denom]
    change (a*b+b*a)/(a+b)^2 = _
    ring
  exact ⟨h0,h1,h2, by rw [addressMass, equal_positive_slot, denom],
    by rw [addressMass, equal_negative_slot, denom], by rw [addressMass, equal_cross_slot, denom]⟩

private abbrev cornerEnum : Corner ≃ Fin 4 := finProdFinEquiv

private noncomputable def amplitude (a b : ℝ) (p q : Fin 4 → ℝ) (i : Address) : ℂ :=
  if i.1 = 0 then (Real.sqrt (a*p (cornerEnum i.2)) : ℂ)
  else (Real.sqrt (b*q (cornerEnum i.2)) : ℂ)

/-- A pure state with a unit equal-corner share on the positive side
exists precisely on the coarse boundary with the indicated overlap interval. -/
theorem pure_concentrated_readings_iff
    (x y z β γ : ℝ) (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (total : x+y+z=1) :
    (∃ u : Address → ℂ, (∑ i, Complex.normSq (u i)) = 1 ∧
      coarseMass (projector u) 0 = x ∧ coarseMass (projector u) 1 = y ∧
      coarseMass (projector u) 2 = z ∧
      addressMass (projector u) 0 = x ∧ addressMass (projector u) 2 = y*β ∧
      addressMass (projector u) 4 = z*γ) ↔
    z = 2 * Real.sqrt (x*y) ∧
      γ ∈ Set.Icc 0 1 ∧ γ^2+(1-γ)^2/3 ≤ β ∧ β ≤ γ^2+(1-γ)^2 := by
  constructor
  · rintro ⟨u, mass, m0, m1, m2, e0, e1, e2⟩
    let W := fun i : Address => Complex.normSq (u i)
    let a := ∑ i : Corner, W (0,i)
    let b := ∑ i : Corner, W (1,i)
    have sum : a+b=1 := by
      change (∑ i, W i) = 1 at mass
      rwa [Fintype.sum_prod_type, Fin.sum_univ_two] at mass
    have a_nn : 0 ≤ a := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have b_nn : 0 ≤ b := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have ⟨gx,gy,gz,px,py,pz⟩ := pure_group_and_matching_readings u
    change coarseMass (projector u) 0 = a^2/(a+b)^2 at gx
    change coarseMass (projector u) 1 = b^2/(a+b)^2 at gy
    change coarseMass (projector u) 2 = 2*a*b/(a+b)^2 at gz
    change addressMass (projector u) 0 = (∑ i : Corner, W (0,i)^2)/(a+b)^2 at px
    change addressMass (projector u) 2 = (∑ i : Corner, W (1,i)^2)/(a+b)^2 at py
    change addressMass (projector u) 4 = (2 * ∑ i : Corner, W (0,i)*W (1,i))/(a+b)^2 at pz
    rw [m0] at gx
    rw [m1] at gy
    rw [m2] at gz
    rw [e0] at px
    rw [e1] at py
    rw [e2] at pz
    norm_num [sum] at gx gy gz px py pz
    have ap : 0 < a := by
      by_contra! az
      have za : a=0 := le_antisymm az a_nn
      simp [za] at gx
      linarith
    have bp : 0 < b := by
      by_contra! bz
      have zb : b=0 := le_antisymm bz b_nn
      simp [zb] at gy
      linarith
    refine ⟨?_, (pure_concentrated_population_region β γ).1 ?_⟩
    · rw [gx,gy,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq a_nn,Real.sqrt_sq b_nn]
      simpa [mul_assoc] using gz
    let p : Fin 4 → ℝ := fun j => W (0,cornerEnum.symm j)/a
    let q : Fin 4 → ℝ := fun j => W (1,cornerEnum.symm j)/b
    refine ⟨p,q,⟨fun j => div_nonneg (Complex.normSq_nonneg _) ap.le,?_⟩,
      ⟨fun j => div_nonneg (Complex.normSq_nonneg _) bp.le,?_⟩,?_,?_,?_⟩
    · simp only [p, ← Finset.sum_div]
      exact div_self ap.ne'
    · simp only [q, ← Finset.sum_div]
      exact div_self bp.ne'
    · simp only [p, div_pow, ← Finset.sum_div]
      rw [Equiv.sum_comp cornerEnum.symm (fun i => W (0,i)^2), ← px, gx]
      exact div_self (pow_ne_zero _ ap.ne')
    · simp only [q, div_pow, ← Finset.sum_div]
      rw [Equiv.sum_comp cornerEnum.symm (fun i => W (1,i)^2), ← py, gy]
      field_simp
    · simp only [p, q, div_mul_div_comm, ← Finset.sum_div]
      rw [Equiv.sum_comp cornerEnum.symm (fun i => W (0,i)*W (1,i))]
      apply (div_eq_iff (mul_ne_zero ap.ne' bp.ne')).2
      rw [gz] at pz
      nlinarith
  · rintro ⟨hz, γ_interval, lo, hi⟩
    obtain ⟨p,q,hp,hq,p_sq,q_sq,pq⟩ :=
      (pure_concentrated_population_region β γ).2 ⟨γ_interval,lo,hi⟩
    let a := Real.sqrt x
    let b := Real.sqrt y
    let u := amplitude a b p q
    have a0 : 0 ≤ a := Real.sqrt_nonneg x
    have b0 : 0 ≤ b := Real.sqrt_nonneg y
    have ax : a^2=x := Real.sq_sqrt x0.le
    have byy : b^2=y := Real.sq_sqrt y0.le
    have abz : z=2*a*b := by rw [hz,Real.sqrt_mul x0.le]; ring
    have sum : a+b=1 := by
      have e : (a+b)^2=1 := by nlinarith
      have id := congrArg Real.sqrt e
      rw [Real.sqrt_sq (add_nonneg a0 b0), Real.sqrt_one] at id
      exact id
    have u0 (i : Corner) : Complex.normSq (u (0,i)) = a*p (cornerEnum i) := by
      have pos : 0 ≤ a*p (cornerEnum i) := mul_nonneg a0 (hp.1 _)
      simp [u,amplitude,Complex.normSq_ofReal,Real.mul_self_sqrt pos]
    have u1 (i : Corner) : Complex.normSq (u (1,i)) = b*q (cornerEnum i) := by
      have pos : 0 ≤ b*q (cornerEnum i) := mul_nonneg b0 (hq.1 _)
      simp [u,amplitude,Complex.normSq_ofReal,Real.mul_self_sqrt pos]
    have sumA : (∑ i : Corner, Complex.normSq (u (0,i))) = a := by
      simp_rw [u0]
      rw [← Finset.mul_sum, Equiv.sum_comp, hp.2, mul_one]
    have sumB : (∑ i : Corner, Complex.normSq (u (1,i))) = b := by
      simp_rw [u1]
      rw [← Finset.mul_sum, Equiv.sum_comp, hq.2, mul_one]
    have squaresA : (∑ i : Corner, Complex.normSq (u (0,i))^2) = a^2 := by
      simp_rw [u0, mul_pow]
      rw [← Finset.mul_sum, Equiv.sum_comp cornerEnum (fun i => p i^2), p_sq, mul_one]
    have squaresB : (∑ i : Corner, Complex.normSq (u (1,i))^2) = b^2*β := by
      simp_rw [u1, mul_pow]
      rw [← Finset.mul_sum, Equiv.sum_comp cornerEnum (fun i => q i^2), q_sq]
    have common : (∑ i : Corner, Complex.normSq (u (0,i))*Complex.normSq (u (1,i))) = a*b*γ := by
      have order (c d : ℝ) : a*c*(b*d) = (a*b)*(c*d) := by ring
      simp_rw [u0,u1,order]
      rw [← Finset.mul_sum, Equiv.sum_comp cornerEnum (fun i => p i*q i), pq]
    refine ⟨u, ?_, ?_⟩
    · rw [Fintype.sum_prod_type, Fin.sum_univ_two, sumA, sumB, sum]
    · let A := ∑ i : Corner, Complex.normSq (u (0,i))
      let B := ∑ i : Corner, Complex.normSq (u (1,i))
      let D := (A+B)^2
      have hv := pure_group_and_matching_readings u
      change coarseMass (projector u) 0 = A^2/D ∧
        coarseMass (projector u) 1 = B^2/D ∧ coarseMass (projector u) 2 = 2*A*B/D ∧
        addressMass (projector u) 0 = (∑ i : Corner, Complex.normSq (u (0,i))^2)/D ∧
        addressMass (projector u) 2 = (∑ i : Corner, Complex.normSq (u (1,i))^2)/D ∧
        addressMass (projector u) 4 =
          (2* ∑ i : Corner, Complex.normSq (u (0,i))*Complex.normSq (u (1,i)))/D at hv
      have d : D=1 := by dsimp [D,A,B]; rw [sumA,sumB,sum,one_pow]
      have comp : 2*(a*b*γ)=z*γ := by rw [abz]; ring
      simpa only [d,div_one,show A=a from sumA,show B=b from sumB,ax,byy,← abz,squaresA,
        squaresB,common,comp] using hv

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassPureCorners
