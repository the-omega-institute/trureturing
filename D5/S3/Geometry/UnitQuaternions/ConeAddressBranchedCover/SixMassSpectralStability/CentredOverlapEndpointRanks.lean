/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredOverlapEndpointRanks
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredOverlapEndpointRanks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact possible ranks at the centred overlap endpoints. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredEndpointPhysicalWitness
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredEndpointWitnesses

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open CentredEndpointWitnesses Matrix
open scoped ComplexOrder

noncomputable section

/-- The rank of a physical density realizing specified coarse masses and shares. -/
def RealizesReadoutRank (x y z α β γ : ℝ) (d : ℕ) : Prop :=
  ∃ ρ : StateMatrix, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = d ∧
    coarseMass ρ 0 = x ∧ coarseMass ρ 1 = y ∧ coarseMass ρ 2 = z ∧
    addressMass ρ 0 / coarseMass ρ 0 = α ∧
    addressMass ρ 2 / coarseMass ρ 1 = β ∧
    addressMass ρ 4 / coarseMass ρ 2 = γ

private theorem real_frames_realize_readout {K : Type*} [Fintype K] [DecidableEq K]
    (U V : Matrix Corner K ℝ) (p : K → ℝ) (x y z α β γ : ℝ)
    (hx : 0 < x) (hy : 0 < y) (sum : x + y + z = 1)
    (boundary : z = 2 * Real.sqrt (x * y))
    (positive : 0 < ∑ k, p k ^ 2)
    (left : Uᵀ * U = diagonal p) (right : Vᵀ * V = diagonal p)
    (αRead : (∑ i, ((U * Uᵀ) i i)^2) / (∑ k, p k ^ 2) = α)
    (βRead : (∑ i, ((V * Vᵀ) i i)^2) / (∑ k, p k ^ 2) = β)
    (γRead : (∑ i, ((U * Vᵀ) i i)^2) / (∑ k, p k ^ 2) = γ) :
    RealizesReadoutRank x y z α β γ (diagonal p).rank := by
  let a := Real.sqrt x
  let b := Real.sqrt y
  have cross : 2*a*b = z := by
    rw [boundary, Real.sqrt_mul hx.le]
    exact mul_assoc 2 a b
  have aSq : a^2 = x := Real.sq_sqrt hx.le
  have bSq : b^2 = y := Real.sq_sqrt hy.le
  have scale : (a+b)^2 = 1 := by nlinarith
  obtain ⟨ρ,psd,tr,rank,leftMass,rightMass,crossMass,leftRead,rightRead,crossRead⟩ :=
    GramReadings.actual_density_from_real_diagonal_frames U V p a b α β γ
      (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hy) positive left right αRead βRead γRead
  rw [aSq, scale, div_one] at leftMass
  rw [bSq, scale, div_one] at rightMass
  rw [cross, scale, div_one] at crossMass
  exact ⟨ρ,psd,tr,rank,leftMass,rightMass,crossMass,leftRead,rightRead,crossRead⟩

/-- The common upper endpoint is attained at each positive rank up to four. -/
private theorem upper_endpoint_actual_ranks (x y z a : ℝ)
    (hx : 0 < x) (hy : 0 < y) (sum : x+y+z = 1)
    (boundary : z = 2 * Real.sqrt (x*y)) (lo : 1/4 < a) (hi : a ≤ 1)
    (d : ℕ) (dlo : 1 ≤ d) (dhi : d ≤ 4) :
    RealizesReadoutRank x y z a a a d := by
  obtain ⟨U,p,gram,rank,positive,read⟩ := upper_endpoint_family_of_rank a lo hi d dlo dhi
  simpa only [rank] using real_frames_realize_readout U U p x y z a a a
    hx hy sum boundary positive gram gram read read read

private def cornerIndex : Corner ≃ Fin 4 := finProdFinEquiv

private theorem reindexed_frame (U : Matrix (Fin 4) (Fin 2) ℝ) (p : Fin 2 → ℝ)
    (gram : Uᵀ*U = diagonal p) :
    (U.submatrix cornerIndex (id : Fin 2 → Fin 2))ᵀ * U.submatrix cornerIndex (id : Fin 2 → Fin 2) = diagonal p := by
  ext i j
  change (∑ k : Corner, U (cornerIndex k) i * U (cornerIndex k) j) = _
  rw [Equiv.sum_comp cornerIndex (fun k => U k i * U k j)]
  exact congrFun (congrFun gram i) j

private theorem reindexed_reading (U V : Matrix (Fin 4) (Fin 2) ℝ) :
    (∑ i : Corner, (((U.submatrix cornerIndex (id : Fin 2 → Fin 2)) *
      (V.submatrix cornerIndex (id : Fin 2 → Fin 2))ᵀ) i i)^2) = ∑ i : Fin 4, ((U*Vᵀ) i i)^2 := by
  exact Equiv.sum_comp cornerIndex (fun k => ((U*Vᵀ) k k)^2)

private theorem lower_endpoint_actual_rank_two (x y z a : ℝ)
    (hx : 0 < x) (hy : 0 < y) (sum : x+y+z = 1)
    (boundary : z = 2 * Real.sqrt (x*y)) (lo : 1/4 < a) (hi : a ≤ 1/2) :
    RealizesReadoutRank x y z a a (1/2-a) 2 := by
  obtain ⟨U,V,p,left,right,rank,positive,α,β,γ⟩ := lower_endpoint_rank_two_witness a lo hi
  let L := U.submatrix (cornerIndex) id
  let R := V.submatrix (cornerIndex) id
  have first : (∑ i, ((L*Lᵀ) i i)^2) / (∑ k, p k^2) = a := by
    unfold L
    rw [reindexed_reading, α]
  have second : (∑ i, ((R*Rᵀ) i i)^2) / (∑ k, p k^2) = a := by
    unfold R
    rw [reindexed_reading, β]
  have cross : (∑ i, ((L*Rᵀ) i i)^2) / (∑ k, p k^2) = 1/2-a := by
    unfold L R
    rw [reindexed_reading, γ]
  simpa only [rank] using real_frames_realize_readout L R p x y z a a (1/2-a)
    hx hy sum boundary positive (reindexed_frame U p left) (reindexed_frame V p right)
    first second cross

private def scalarFactor (p : Fin 4 → ℝ) : Matrix Corner (Fin 1) ℝ :=
  fun i _ => Real.sqrt (p (cornerIndex i))

private theorem scalar_gram (p : Fin 4 → ℝ) (pos : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) :
    (scalarFactor p)ᵀ * scalarFactor p = diagonal (fun _ => 1) := by
  ext i j
  have iz : i = 0 := Subsingleton.elim _ _
  have jz : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  rw [Matrix.mul_apply]
  simp only [transpose_apply, diagonal_apply_eq, scalarFactor, ← pow_two, Real.sq_sqrt (pos _)]
  rw [Equiv.sum_comp cornerIndex p, mass]

private theorem scalar_reading (p q : Fin 4 → ℝ)
    (pp : ∀ i, 0 ≤ p i) (pq : ∀ i, 0 ≤ q i) :
    (∑ i, ((scalarFactor p * (scalarFactor q)ᵀ) i i)^2) /
        (∑ _ : Fin 1, (1 : ℝ)^2) = ∑ i : Fin 4, p i * q i := by
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_one, scalarFactor, mul_pow, one_pow,
    div_one, Real.sq_sqrt (pp _), Real.sq_sqrt (pq _)]
  exact Equiv.sum_comp cornerIndex (fun i => p i * q i)

private theorem lower_endpoint_actual_rank_one (x y z a : ℝ)
    (hx : 0 < x) (hy : 0 < y) (sum : x+y+z = 1)
    (boundary : z = 2 * Real.sqrt (x*y)) (lo : 1/4 ≤ a) (hi : a ≤ 1/2) :
    RealizesReadoutRank x y z a a (1/2-a) 1 := by
  obtain ⟨p,q,pos,pMass,qMass,α,β,γ⟩ := lower_endpoint_rank_one_population a lo hi
  let L := scalarFactor p
  let R := scalarFactor q
  have first : (∑ i, ((L*Lᵀ) i i)^2) / (∑ _ : Fin 1, (1 : ℝ)^2) = a := by
    rw [scalar_reading p p (fun i => (pos i).1) (fun i => (pos i).1)]
    simpa only [pow_two] using α
  have second : (∑ i, ((R*Rᵀ) i i)^2) / (∑ _ : Fin 1, (1 : ℝ)^2) = a := by
    rw [scalar_reading q q (fun i => (pos i).2) (fun i => (pos i).2)]
    simpa only [pow_two] using β
  have cross : (∑ i, ((L*Rᵀ) i i)^2) / (∑ _ : Fin 1, (1 : ℝ)^2) = 1/2-a := by
    rw [scalar_reading p q (fun i => (pos i).1) (fun i => (pos i).2), γ]
  have rank : (diagonal (fun _ : Fin 1 => (1 : ℝ))).rank = 1 := by
    suffices diagonal (fun _ : Fin 1 => (1 : ℝ)) = 1 by rw [this, rank_one, Fintype.card_fin]
    rfl
  simpa only [rank] using
    real_frames_realize_readout L R (fun _ => 1) x y z a a (1/2-a) hx hy sum boundary
      (by norm_num) (scalar_gram p (fun i => (pos i).1) pMass)
      (scalar_gram q (fun i => (pos i).2) qMass) first second cross

/-- The common lower endpoint has an actual rank-one density and an actual rank-two density. -/
private theorem lower_endpoint_actual_ranks (x y z a : ℝ)
    (hx : 0 < x) (hy : 0 < y) (sum : x+y+z = 1)
    (boundary : z = 2 * Real.sqrt (x*y)) (lo : 1/4 < a) (hi : a ≤ 1/2) :
    RealizesReadoutRank x y z a a (1/2-a) 1 ∧ RealizesReadoutRank x y z a a (1/2-a) 2 :=
  ⟨lower_endpoint_actual_rank_one x y z a hx hy sum boundary lo.le hi,
    lower_endpoint_actual_rank_two x y z a hx hy sum boundary lo hi⟩

end

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address)

private theorem rank_positive_of_trace_one (ρ : StateMatrix) (h : ρ.trace = 1) : 1 ≤ ρ.rank := by
  have someDiagonal : ∃ i : Address, ρ i i ≠ 0 := by
    by_contra! absent
    have zero : ρ.trace = 0 := by simp [Matrix.trace, absent]
    exact zero_ne_one (zero.symm.trans h)
  obtain ⟨i, nonzero⟩ := someDiagonal
  let minor := ρ.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => i)
  have det : minor.det ≠ 0 := by
    simpa [minor, Matrix.det_fin_one] using nonzero
  have lower : minor.rank ≤ ρ.rank :=
    ρ.rank_submatrix_le (fun _ : Fin 1 => i) (fun _ : Fin 1 => i)
  rwa [Matrix.rank_of_det_ne_zero det, Fintype.card_fin] at lower

/-- At a physically attainable equality of the centred overlap bound, the
three endpoint cases specify exactly the possible ranks. -/
theorem centred_overlap_endpoint_density_ranks (x y z α β γ : ℝ)
    (hx : 0 < x) (hy : 0 < y) (boundary : z = 2 * Real.sqrt (x * y))
    (endpoint : (γ - 1/4)^2 = (α - 1/4) * (β - 1/4))
    (attainable : ∃ d, RealizesReadoutRank x y z α β γ d) :
    ((min α β = 1/4 ∨ α ≠ β) → ∀ d, RealizesReadoutRank x y z α β γ d ↔ d = 1) ∧
    ((α = β ∧ 1/4 < α ∧ γ = α) →
      ∀ d, RealizesReadoutRank x y z α β γ d ↔ 1 ≤ d ∧ d ≤ 4) ∧
    ((α = β ∧ 1/4 < α ∧ γ = 1/2 - α) →
      ∀ d, RealizesReadoutRank x y z α β γ d ↔ d = 1 ∨ d = 2) := by
  have bounds (d : ℕ) (realized : RealizesReadoutRank x y z α β γ d) :
      1 ≤ d ∧ d ≤ 4 ∧ ((min α β = 1/4 ∨ α ≠ β) → d ≤ 1) ∧ (γ < 1/4 → d ≤ 2) := by
    obtain ⟨ρ,psd,tr,rank,l,r,c,αRead,βRead,γRead⟩ := realized
    have result := centred_endpoint_density_rank_bounds ρ psd tr (l.symm ▸ hx) (r.symm ▸ hy)
      (by rw [l, r, c]; exact boundary)
    dsimp only at result
    rw [αRead, βRead, γRead, rank] at result
    exact ⟨rank ▸ rank_positive_of_trace_one ρ tr, result endpoint⟩
  obtain ⟨d₀, actual⟩ := attainable
  have positiveZ : 0 < z := by rw [boundary]; positivity
  have ⟨sum, αmax, γnonneg⟩ : x + y + z = 1 ∧ α ≤ 1 ∧ 0 ≤ γ := by
    obtain ⟨ρ,psd,tr,_rank,l,r,c,αRead,_βRead,γRead⟩ := actual
    have coarse : coarseMass ρ = ![x,y,z] := by
      funext i
      fin_cases i
      · exact l
      · exact r
      · exact c
    have sum := ((coarse_region_iff x y z).1 ⟨ρ,psd,tr,coarse⟩).2.2.2.1
    refine ⟨sum, ?_, ?_⟩
    · rw [← αRead]
      apply (div_le_iff₀ (l.symm ▸ hx)).2
      rw [one_mul, (coarse_masses_sum_slots ρ).1]
      exact le_add_of_nonneg_right (address_masses_nonnegative ρ 1)
    · rw [← γRead]
      exact div_nonneg (address_masses_nonnegative ρ 4) (c.symm ▸ positiveZ.le)
  refine ⟨?_, ?_, ?_⟩
  · intro h d
    constructor
    · intro evidence
      obtain ⟨positive, _, one, _⟩ := bounds d evidence
      exact le_antisymm (one h) positive
    · rintro rfl
      obtain ⟨positive, _, one, _⟩ := bounds d₀ actual
      have dEq : d₀ = 1 := le_antisymm (one h) positive
      exact dEq ▸ actual
  · rintro ⟨same, lo, endPt⟩ d
    constructor
    · intro evidence
      exact ⟨(bounds d evidence).1, (bounds d evidence).2.1⟩
    · rintro ⟨loD, hiD⟩
      rw [← same, endPt]
      exact upper_endpoint_actual_ranks x y z α hx hy sum boundary lo αmax d loD hiD
  · rintro ⟨same, lo, endPt⟩ d
    have lt : γ < 1/4 := by rw [endPt]; linarith
    have hi : α ≤ 1/2 := by rw [endPt] at γnonneg; linarith
    constructor
    · intro evidence
      have b := bounds d evidence
      have loD := b.1
      have hiD := b.2.2.2 lt
      omega
    · intro r
      rw [← same, endPt]
      have found := lower_endpoint_actual_ranks x y z α hx hy sum boundary lo hi
      rcases r with rfl | rfl
      · exact found.1
      · exact found.2

/-- The conditional corner probabilities in the Appendix J example give a
physical rank-one state, and every state with those readings has rank one. -/
theorem unequal_centred_endpoint_example (d : ℕ) :
    RealizesReadoutRank (1/4) (1/4) (1/2) (1/3) (7/12) (5/12) d ↔ d = 1 := by
  let u : Corner → ℝ := fun i => if i = (0,0) then 1/2 else 1/6
  let v : Corner → ℝ := fun i => if i = (0,0) then 3/4 else 1/12
  let U : Matrix Corner (Fin 1) ℝ := fun i _ => Real.sqrt (u i)
  let V : Matrix Corner (Fin 1) ℝ := fun i _ => Real.sqrt (v i)
  let p : Fin 1 → ℝ := fun _ => 1
  have hu (i : Corner) : 0 ≤ u i := by dsimp [u]; split <;> norm_num
  have hv (i : Corner) : 0 ≤ v i := by dsimp [v]; split <;> norm_num
  have left : Uᵀ * U = diagonal p := by
    ext i j
    have ei : i = 0 := Subsingleton.elim _ _
    have ej : j = 0 := Subsingleton.elim _ _
    subst i j
    change (∑ k : Corner, Real.sqrt (u k) * Real.sqrt (u k)) = 1
    simp only [Real.mul_self_sqrt (hu _)]
    norm_num [u, Fintype.sum_prod_type, Fin.sum_univ_two]
  have right : Vᵀ * V = diagonal p := by
    ext i j
    have ei : i = 0 := Subsingleton.elim _ _
    have ej : j = 0 := Subsingleton.elim _ _
    subst i j
    change (∑ k : Corner, Real.sqrt (v k) * Real.sqrt (v k)) = 1
    simp only [Real.mul_self_sqrt (hv _)]
    norm_num [v, Fintype.sum_prod_type, Fin.sum_univ_two]
  have αRead : (∑ i, ((U * Uᵀ) i i)^2) / (∑ k, p k ^ 2) = (1/3 : ℝ) := by
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_one, p, one_pow]
    change (∑ i : Corner, (Real.sqrt (u i) * Real.sqrt (u i))^2) / (1 : ℝ) = _
    simp only [Real.mul_self_sqrt (hu _)]
    norm_num [u, p, Fintype.sum_prod_type, Fin.sum_univ_two]
  have βRead : (∑ i, ((V * Vᵀ) i i)^2) / (∑ k, p k ^ 2) = (7/12 : ℝ) := by
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_one, p, one_pow]
    change (∑ i : Corner, (Real.sqrt (v i) * Real.sqrt (v i))^2) / (1 : ℝ) = _
    simp only [Real.mul_self_sqrt (hv _)]
    norm_num [v, p, Fintype.sum_prod_type, Fin.sum_univ_two]
  have γRead : (∑ i, ((U * Vᵀ) i i)^2) / (∑ k, p k ^ 2) = (5/12 : ℝ) := by
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_one, p, one_pow]
    change (∑ i : Corner, (Real.sqrt (u i) * Real.sqrt (v i))^2) / (1 : ℝ) = _
    simp only [mul_pow,
      Real.sq_sqrt (hu _), Real.sq_sqrt (hv _)]
    norm_num [u, v, p, Fintype.sum_prod_type, Fin.sum_univ_two]
  have boundary : (1/2 : ℝ) = 2 * Real.sqrt ((1/4) * (1/4)) := by
    rw [← Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 1/4)] at *
    norm_num
  have rankOne : (diagonal p).rank = 1 := by
    change (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1
    rw [Matrix.rank_one, Fintype.card_fin]
  have attained := real_frames_realize_readout U V p _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) boundary (by norm_num [p])
    left right αRead βRead γRead
  rw [rankOne] at attained
  exact (centred_overlap_endpoint_density_ranks _ _ _ _ _ _ (by norm_num) (by norm_num)
    boundary (by norm_num) ⟨1, attained⟩).1 (Or.inr (by norm_num)) d

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability
