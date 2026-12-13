/- GID: D5/S3/VertexAlgebra/Modules/RankOne/RankOneTwistedTopDetection
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/RankOne/RankOneTwistedTopDetection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Twisted top detection and physical-mode actions for the standard coordinate. -/

import D5.S3.VertexAlgebra.Modules.RankOne.RankOneSource
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.OriginalOrbifoldField

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.RankOneTwistedTopDetection

open LatticeGeneratingFieldLocality LatticeAllStateField LatticeInvolution
open LatticePositiveEnergy LatticeAllStateReconstruction
open RankOneTwistedParity IntertwinerZhuTop MvPolynomial
open LatticeHalfFock LatticeHalfFockChargedTensorCoefficients
open LatticeHalfFockCorrectedField LatticeHalfFockGradedTrace LatticeHalfFockParityT
open HalfFock.LatticeHalfFockParityField HalfFock.ActualEnergyCovariance
open scoped VertexOperator TensorProduct DirectSum BigOperators

noncomputable section

variable {D : LatticeData} {hu : IsUnit D.G.det} {i : Fin D.rank}
  {a : ℂ} {g : ActualGround D hu} {e : ℕ}

abbrev Sector (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (a : ℂ) (g : ActualGround D hu) (e : ℕ) := ↥(sector D hu i a g e)

/-- The actual ground contribution and parity offset are retained in L(0). -/
def lowestWeight (D : LatticeData) (e : ℕ) : ℂ := (D.rank : ℂ) / 16 + (e : ℂ) / 2

def sectorGrade (D : LatticeData) (hu : IsUnit D.G.det) (i : Fin D.rank)
    (a : ℂ) (g : ActualGround D hu) (e : ℕ) (n : ℤ) :
    Submodule ℂ (Sector D hu i a g e) :=
  ((actualTensorL0 D hu).eigenspace (lowestWeight D e + (n : ℂ))).comap
    (sector D hu i a g e).subtype

theorem mem_sectorGrade_iff {n : ℤ} {v : Sector D hu i a g e} :
    v ∈ sectorGrade D hu i a g e n ↔
      actualTensorL0 D hu v.val = (lowestWeight D e + (n : ℂ)) • v.val :=
  Module.End.mem_eigenspace_iff

private abbrev Weight : (ℕ →₀ ℕ) →+ ℕ := Finsupp.weight (fun n : ℕ => 2 * n + 1)

private theorem weight_parity (d : ℕ →₀ ℕ) : Weight d % 2 = d.degree % 2 := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add n r d _ _ ih =>
    simp only [map_add, Finsupp.weight_single, nsmul_eq_mul, Finsupp.degree_single]
    rw [Nat.add_mod, Nat.add_mod (a := r), ih]
    have h : (r * (2*n+1)) % 2 = r % 2 := by rw [Nat.mul_mod]; simp
    simp only [Nat.cast_id, h]

private theorem oddWeight_map (d : ℕ →₀ ℕ) :
    oddWeight D (d.mapDomain fun n => (i,n)) = Weight d := by
  unfold oddWeight
  induction d using Finsupp.induction with
  | zero => simp
  | single_add n r d _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, map_add, ih,
      Finsupp.weight_single, Finsupp.weight_single]
    rfl

private theorem coordinate_monomial (d : ℕ →₀ ℕ) :
    coordinate D i a (monomial d (1 : ℂ)) =
      a ^ d.degree • monomial (d.mapDomain fun n => (i,n)) 1 := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add n r d _ _ ih =>
    rw [← show (monomial (Finsupp.single n r) (1 : ℂ) : Fock) * monomial d 1 =
      monomial (Finsupp.single n r + d) 1 by rw [monomial_mul_monomial, one_mul],
      map_mul, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
      Finsupp.degree_single, pow_add]
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    have hX : coordinate D i a (X n) = a • X (i,n) := by simp [coordinate]
    rw [hX, smul_pow, smul_mul_smul_comm, MvPolynomial.X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]

private theorem put_monomial_eigen (d : ℕ →₀ ℕ) :
    actualTensorL0 D hu (put D hu i a g (monomial d 1)) =
      ((D.rank : ℂ) / 16 + (Weight d : ℂ) / 2) • put D hu i a g (monomial d 1) := by
  simp only [put, LinearMap.coe_mk, AddHom.coe_mk, coordinate_monomial,
    ← TensorProduct.smul_tmul', map_smul]
  rw [smul_comm ((D.rank : ℂ) / 16 + (Weight d : ℂ) / 2)]
  congr 1
  let u := d.mapDomain fun n => (i,n)
  have h : g = ∑ b, g b • Pi.single b (1 : ℂ) := by
    classical
    ext b
    simp [Pi.single_apply]
  conv_lhs => rw [h]
  conv_rhs => rw [h]
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← actual_basis_apply, actual_basis_eigenvalue, oddWeight_map, smul_comm]

private theorem sector_generators :
    Submodule.span ℂ {v : ActualTensor D hu | ∃ d : ℕ →₀ ℕ, d.degree % 2 = e ∧
      v = put D hu i a g (monomial d 1)} = sector D hu i a g e := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨d, hd, rfl⟩
    refine Submodule.mem_map.mpr ⟨monomial d 1, ?_, rfl⟩
    intro u hu'
    simp [coeff_monomial, show d ≠ u by exact fun h => hu' (h ▸ hd)]
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hv
    nth_rw 1 [p.as_sum]
    rw [map_sum]
    apply Submodule.sum_mem
    intro d hd
    have hde : d.degree % 2 = e := by
      by_contra hn
      exact (mem_support_iff.mp hd) (hp d hn)
    rw [show monomial d (p.coeff d) = p.coeff d • monomial d 1 by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hde, rfl⟩)

private theorem weight_offset {d : ℕ →₀ ℕ} (hd : d.degree % 2 = e) :
    ∃ k : ℕ, Weight d = 2*k + e := by
  refine ⟨Weight d / 2, ?_⟩
  have h := weight_parity d
  rw [hd] at h
  omega

private theorem monomial_put_in_grade (d : ℕ →₀ ℕ) (k : ℕ)
    (h : Weight d = 2*k + e) :
    put D hu i a g (monomial d 1) ∈
      (actualTensorL0 D hu).eigenspace (lowestWeight D e + (k : ℂ)) := by
  apply Module.End.mem_eigenspace_iff.mpr
  rw [put_monomial_eigen, h]
  congr 1
  unfold lowestWeight
  push_cast
  ring

theorem sectorGrade_internal :
    DirectSum.IsInternal (sectorGrade D hu i a g e) := by
  let G := fun n : ℤ => (actualTensorL0 D hu).eigenspace (lowestWeight D e + (n : ℂ))
  have hG : iSupIndep G := by
    apply (actualTensorL0 D hu).eigenspaces_iSupIndep.comp
    intro n m h
    exact Int.cast_injective (α := ℂ) (add_left_cancel h)
  apply internal_comap_of_span G hG _ _ sector_generators
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨k, hk⟩ := weight_offset hd
  exact ⟨k, by simpa [G] using (monomial_put_in_grade (D := D) (hu := hu) (i := i)
    (a := a) (g := g) d k hk)⟩

noncomputable instance : DirectSum.Decomposition (sectorGrade D hu i a g e) :=
  sectorGrade_internal.chooseDecomposition

theorem sectorGrade_nonnegative (he : e < 2) :
    Nonnegative (M := Sector D hu i a g e) (sectorGrade D hu i a g e) := by
  intro n hn
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  apply Subtype.ext
  rw [mem_sectorGrade_iff] at hv
  by_contra hv0
  have hb := (actualAmbientBasis D hu).repr.injective.ne (show v.val ≠ 0 from hv0)
  rw [map_zero] at hb
  obtain ⟨ib, hib⟩ := Finsupp.support_nonempty_iff.mpr hb
  have heq := congrArg (fun x : ActualTensor D hu => (actualAmbientBasis D hu).repr x ib) hv
  rw [actualTensorL0_repr, map_smul, Finsupp.smul_apply, smul_eq_mul] at heq
  have hc := mul_right_cancel₀ (Finsupp.mem_support_iff.mp hib) heq
  -- For the two physical parities a negative relative grade has negative doubled energy.
  unfold lowestWeight at hc
  have hw : (oddWeight D ib.1 : ℂ) = ((e : ℤ) + 2*n : ℤ) := by
    push_cast
    linear_combination 2 * hc
  have hz : (oddWeight D ib.1 : ℤ) = (e : ℤ) + 2*n := by exact_mod_cast hw
  omega

def paritySign (e : ℕ) : ℂ := (-1 : ℂ) ^ e

theorem sector_le_parity : sector D hu i a g e ≤ paritySpace D hu (paritySign e) := by
  rw [← sector_generators]
  apply Submodule.span_le.mpr
  rintro _ ⟨d, hd, rfl⟩
  have hgen : put D hu i a g (monomial d 1) ∈ actualGrade D hu (Weight d) :=
    sub_eq_zero.mpr (put_monomial_eigen d)
  have h := actualParity_on_actualGrade D hu (Weight d) ⟨_, hgen⟩
  change actualParity D hu (put D hu i a g (monomial d 1)) -
    paritySign e • put D hu i a g (monomial d 1) = 0
  rw [sub_eq_zero, h, paritySign, neg_one_pow_eq_pow_mod_two (Weight d), weight_parity, hd]

def sectorIntoParity : Sector D hu i a g e →ₗ[ℂ] paritySpace D hu (paritySign e) :=
  (sector D hu i a g e).subtype.codRestrict _ fun v => sector_le_parity v.property

private theorem fixedSlice_val (s : FixedCarrier D) (n : ℤ) (sign : ℂ)
    (v : paritySpace D hu sign) :
    (((fixedParitySlice D hu sign s)[[n]]) v).val =
      (correctedField D hu s.val).coeff (2 * (-n - 1)) v.val := rfl

/-- Native fixed-source modes restricted to the literal single-ground-line sector. -/
def sectorModes (hn : a * (a * (D.G i i : ℂ)) = 1) (he : e < 2) :
    Modes (evenHeisenberg D i) (Sector D hu i a g e) (Sector D hu i a g e) :=
  fun n => LinearMap.mk₂ ℂ
    (fun s v => ⟨(((fixedParitySlice D hu (paritySign e) (sourceIntoFixed D i s))[[n]])
      (sectorIntoParity v)).val, by
        rw [fixedSlice_val]
        exact even_field_preserves_sector D hu i a hn g e he _ s.property _ _ v.property⟩)
    (fun s t v => Subtype.ext (by
      change (correctedField D hu (s.val + t.val)).coeff _ v.val = _
      simp only [map_add, Pi.add_apply, LinearMap.add_apply]
      rfl))
    (fun c s v => Subtype.ext (by
      change (correctedField D hu (c • s.val)).coeff _ v.val = _
      simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply]
      rfl))
    (fun s v w => Subtype.ext (by
      change (correctedField D hu s.val).coeff _ (v.val + w.val) = _
      rw [map_add]
      rfl))
    (fun c s v => Subtype.ext (by
      change (correctedField D hu s.val).coeff _ (c • v.val) = _
      rw [map_smul]
      rfl))

theorem sectorModes_val (hn : a * (a * (D.G i i : ℂ)) = 1) (he : e < 2)
    (n : ℤ) (s : evenHeisenberg D i) (v : Sector D hu i a g e) :
    (sectorModes hn he n s v).val = (correctedField D hu s.val).coeff (2 * (-n - 1)) v.val :=
  rfl

theorem sectorModes_shift (hn : a * (a * (D.G i i : ℂ)) = 1) (he : e < 2) :
    Shifts (sectorModes (hu := hu) (g := g) hn he) (sourceGrade D i)
      (sectorGrade D hu i a g e) (sectorGrade D hu i a g e) := by
  intro d b n s v hs hv
  have h : actualTensorL0 D hu v.val = ((D.rank : ℂ) / 16 +
      (((e : ℤ) + 2*b : ℤ) : ℂ) / 2) • v.val := by
    rw [mem_sectorGrade_iff] at hv
    rw [hv]
    congr 1
    unfold lowestWeight
    push_cast
    ring
  have hc := correctedField_signed_output D hu d ((e : ℤ) + 2*b) (2 * (-n - 1))
    s.val hs v.val h
  rw [mem_sectorGrade_iff, sectorModes_val, hc]
  congr 1
  unfold lowestWeight
  push_cast
  ring

theorem sectorModes_truncation (hn : a * (a * (D.G i i : ℂ)) = 1) (he : e < 2) :
    ModuleModesLowerTruncated (sectorModes (hu := hu) (g := g) hn he) := by
  intro s v
  let A := fixedParitySlice D hu (paritySign e) (sourceIntoFixed D i s)
  let w := sectorIntoParity v
  refine ⟨-((HahnModule.of ℂ).symm (A w)).order, ?_⟩
  intro n hn'
  apply Subtype.ext
  change ((A[[n]]) w).val = 0
  rw [VertexOperator.ncoeff_eq_zero_of_lt_order A n w (by omega)]
  rfl

open private vacuum_coeff from D5.S3.VertexAlgebra.LatticeHalfFockCurrentBorcherds

theorem sectorModes_vacuum (hn : a * (a * (D.G i i : ℂ)) = 1) (he : e < 2) :
    ∃ s : evenHeisenberg D i, ∀ v : Sector D hu i a g e, sectorModes hn he (-1) s v = v := by
  refine ⟨sourceVacuum D i, fun v => Subtype.ext ?_⟩
  rw [sectorModes_val]
  rw [show 2 * (-(-1 : ℤ) - 1) = 0 by decide]
  change (correctedField D hu (vacuum D)).coeff 0 v.val = v.val
  rw [vacuum_coeff, ite_eq_left rfl]

theorem sectorModes_irreducible (hn : a * (a * (D.G i i : ℂ)) = 1) (hg : g ≠ 0)
    (he : e < 2) : NoProperModeStableSubmodule (sectorModes (hu := hu) (g := g) hn he) := by
  intro S hS h0
  let t := sector D hu i a g e
  let W := S.map t.subtype
  have hinj := Submodule.map_injective_of_injective (f := t.subtype) Subtype.val_injective
  have hw : W ≠ ⊥ := by
    intro hz
    apply h0
    apply hinj
    simpa only [Submodule.map_bot] using hz
  have hle : W ≤ t := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  have stable : EvenStable D hu i W := by
    intro s hs m v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.mem_map.mpr ⟨sectorModes hn he (-m-1) ⟨s, hs⟩ w, hS _ _ hw, ?_⟩
    change (sectorModes hn he (-m-1) ⟨s, hs⟩ w).val =
      (correctedField D hu s).coeff (2*m) w.val
    rw [sectorModes_val, show -(-m-1)-1 = m by omega]
  have h := (irreducible D hu i a hn g hg e he W hw hle stable).2
  apply hinj
  rw [Submodule.map_top, Submodule.range_subtype]
  exact h

open StateFieldResidueReconstruction (integerBinomial)
open LatticeHalfFockGroundRightCurrentTransport
open LatticeHalfFockPhysicalRescaling (physicalSlice_mode)

/-- The ambient fixed-source law descends through the injective inclusion of
either literal sector. The source iterate is the original lattice product. -/
theorem sectorModes_borcherds (hn : a * (a * (D.G i i : ℂ)) = 1) (he : e < 2) :
    Borcherds (sourceModes D i) (sectorModes (hu := hu) (g := g) hn he)
      (sectorModes hn he) (sectorModes hn he) := by
  intro s t v m q r
  have hf : theta D s.val = (-1 : ℂ) ^ (0 : ℤ) • s.val := by
    simpa only [zpow_zero, one_smul] using evenHeisenberg_fixed D i _ s.property
  have hl := first_eigen_arbitrary_second D hu s.val 0 hf t.val 0
  unfold OriginalCompatible Calculus.fullLaw at hl
  have h := hl m q r v.val
  unfold Calculus.leftTerm Calculus.firstTerm Calculus.secondTerm residueWeight at h
  have hchoose (n : ℤ) (j : ℕ) : integerBinomial n j = Ring.choose (n : ℂ) j :=
    Ring.map_choose (Int.castRingHom ℂ) n j
  simp only [physicalSlice_mode, Int.cast_zero, zero_div, add_zero, sub_zero, ← hchoose] at h
  let incl := (sector D hu i a g e).subtype
  have hinj : Function.Injective incl := Subtype.val_injective
  have incl_val (w : Sector D hu i a g e) : incl w = w.val := rfl
  have finite_lift (f : ℕ → Sector D hu i a g e)
      (hf : Function.HasFiniteSupport (fun j => incl (f j))) :
      Function.HasFiniteSupport f := by
    apply hf.subset
    intro j hj hz
    exact hj (hinj (hz.trans (map_zero incl).symm))
  have sum_map (f : ℕ → Sector D hu i a g e) :
      incl (∑ᶠ j, f j) = ∑ᶠ j, incl (f j) :=
    incl.toAddMonoidHom.map_finsum_of_injective hinj f
  have modeVal (n : ℤ) (b : evenHeisenberg D i) (w : Sector D hu i a g e) :
      (sectorModes hn he n b w).val = (correctedField D hu b.val).coeff (-2*n-2) w.val := by
    rw [sectorModes_val, show 2*(-n-1) = -2*n-2 by omega]
  have sourceVal (n : ℤ) : (sourceModes D i n s t).val = mu D s.val n t.val := rfl
  refine ⟨finite_lift _ ?_, finite_lift _ ?_, finite_lift _ ?_, ?_⟩
  · simpa only [iterateTerm, incl_val, Submodule.coe_smul, modeVal, sourceVal] using h.1
  · simpa only [firstTerm, incl_val, Submodule.coe_smul, modeVal] using h.2.1
  · simpa only [secondTerm, incl_val, Submodule.coe_smul, modeVal,
      StateFieldResidueReconstruction.epsilon] using h.2.2.1
  · apply hinj
    rw [map_sub incl, sum_map, sum_map, sum_map]
    simpa only [iterateTerm, firstTerm, secondTerm, incl_val,
      Submodule.coe_smul, modeVal, sourceVal, StateFieldResidueReconstruction.epsilon] using
      h.2.2.2

private def seed (e : ℕ) : Fock := if e = 0 then 1 else X 0

private theorem seed_parity (he : e < 2) : seed e ∈ polynomialParity e := by
  intro d hd
  by_cases h : e = 0
  · have hd' : d ≠ 0 := fun hz => hd (by simp [hz,h])
    simp [seed, h, coeff_one, Ne.symm hd']
  · have h1 : e = 1 := by omega
    have hd' : d ≠ Finsupp.single 0 1 := fun hz => hd (by simp [hz,h1])
    simp [seed, h, coeff_X, Ne.symm hd']

/-- The actual lowest vector is the ground vector in the even sector and the
first creation vector on the same ground line in the odd sector. -/
def lowestVector (he : e < 2) : Sector D hu i a g e :=
  ⟨put D hu i a g (seed e), Submodule.mem_map.mpr ⟨_, seed_parity he, rfl⟩⟩

private theorem weight_lowest {d : ℕ →₀ ℕ} (he : e < 2)
    (h : Weight d = e) : monomial d (1 : ℂ) = seed e := by
  have hs (n : ℕ) (hn : d n ≠ 0) : 2*n+1 ≤ e := by
    rw [← h]
    exact Finsupp.le_weight_of_ne_zero' (fun n : ℕ => 2*n+1) hn
  by_cases h0 : e = 0
  · have hd : d = 0 := Finsupp.ext fun n => by
      by_contra hn
      have hb := hs n (by simpa using hn)
      omega
    simp [seed, h0, hd]
  · have hd : d = Finsupp.single 0 (d 0) := Finsupp.ext fun n => by
      by_cases hn : n = 0
      · subst n
        simp
      · rw [Finsupp.single_eq_of_ne hn]
        by_contra hf
        have hb := hs n hf
        omega
    have hdeg : d 0 = e := by
      simpa only [Finsupp.weight_single, nsmul_eq_mul, Nat.cast_id, Nat.mul_zero,
        Nat.zero_add, Nat.mul_one] using calc
          Weight (Finsupp.single 0 (d 0)) = Weight d := congrArg Weight hd.symm
          _ = e := h
    have h1 : e = 1 := by omega
    rw [hd, hdeg, h1]
    simp [seed, X]

theorem lowestVector_mem_grade_zero (he : e < 2) :
    lowestVector (D := D) (hu := hu) (i := i) (a := a) (g := g) he ∈
      sectorGrade D hu i a g e 0 := by
  rw [mem_sectorGrade_iff]
  change actualTensorL0 D hu (put D hu i a g (seed e)) =
    (lowestWeight D e + (0 : ℤ)) • put D hu i a g (seed e)
  by_cases h : e = 0
  · simpa [seed, h, lowestWeight] using
      (put_monomial_eigen (D := D) (hu := hu) (i := i) (a := a) (g := g) 0)
  · have h1 : e = 1 := by omega
    simpa [seed, h1, lowestWeight, X, Finsupp.weight_single] using
      (put_monomial_eigen (D := D) (hu := hu) (i := i) (a := a) (g := g) (Finsupp.single 0 1))

theorem lowestVector_ne_zero (ha : a ≠ 0) (hg : g ≠ 0) (he : e < 2) :
    lowestVector (D := D) (hu := hu) (i := i) (a := a) (g := g) he ≠ 0 := by
  intro h
  have hz := put_injective D hu i a ha g hg
    ((congrArg Subtype.val h).trans (map_zero (put D hu i a g)).symm)
  by_cases h0 : e = 0 <;> simp [seed, h0] at hz

theorem sectorGrade_zero_ne_bot (ha : a ≠ 0) (hg : g ≠ 0) (he : e < 2) :
    sectorGrade D hu i a g e 0 ≠ ⊥ :=
  (sectorGrade D hu i a g e 0).ne_bot_iff.mpr
    ⟨lowestVector he, lowestVector_mem_grade_zero he, lowestVector_ne_zero ha hg he⟩

theorem sectorGrade_zero_eq_line (he : e < 2) :
    sectorGrade D hu i a g e 0 = ℂ ∙ lowestVector he := by
  classical
  let G := sectorGrade D hu i a g e
  let line : Submodule ℂ (Sector D hu i a g e) := ℂ ∙ lowestVector he
  let T := topProjection (X := Sector D hu i a g e) G
  have hproj (v : Sector D hu i a g e) : (T v).val ∈ line := by
    have hsub : sector D hu i a g e ≤
        (line.comap ((G 0).subtype.comp T)).map (sector D hu i a g e).subtype := by
      apply (Eq.le sector_generators.symm).trans
      apply Submodule.span_le.mpr
      rintro _ ⟨d, hd, rfl⟩
      have hm : monomial d (1 : ℂ) ∈ polynomialParity e := by
        intro u hu'
        simp [coeff_monomial, show d ≠ u by exact fun h => hu' (h ▸ hd)]
      let v : Sector D hu i a g e := ⟨_, Submodule.mem_map.mpr ⟨_, hm, rfl⟩⟩
      refine Submodule.mem_map.mpr ⟨v, ?_, rfl⟩
      change (T v).val ∈ line
      obtain ⟨k, hk⟩ := weight_offset hd
      have hvg : v ∈ G (k : ℤ) := by
        simpa [G, sectorGrade, v] using
          (monomial_put_in_grade (D := D) (hu := hu) (i := i) (a := a) (g := g) d k hk)
      by_cases hk0 : k = 0
      · subst k
        have hv : v = lowestVector he :=
          Subtype.ext (congrArg (put D hu i a g) (weight_lowest he (by simpa using hk)))
        have hp : (T v).val = v := DirectSum.decompose_of_mem_same G hvg
        rw [hp, hv]
        exact Submodule.subset_span rfl
      · have hp : (T v).val = 0 :=
          DirectSum.decompose_of_mem_ne G hvg (by exact_mod_cast hk0)
        rw [hp]
        exact line.zero_mem
    obtain ⟨w, hw, h⟩ := Submodule.mem_map.mp (hsub v.property)
    exact (Subtype.ext h : w = v) ▸ hw
  apply le_antisymm
  · intro v hv
    have hp : (T v).val = v := DirectSum.decompose_of_mem_same G hv
    exact hp ▸ hproj v
  · apply Submodule.span_le.mpr
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    exact hv.symm ▸ lowestVector_mem_grade_zero he

section Detection

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  {GU : ℤ → Submodule ℂ U} [DirectSum.Decomposition GU]
  {f : ℕ}

private def modeDifference
    {Y X : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X] [Module ℂ X]
    (I J : Modes U Y X) : Modes U Y X := I - J

omit [DirectSum.Decomposition GU] in
private theorem borcherds_sub
    {V Y X : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X] [Module ℂ X]
    {A : Modes V U U} {C : Modes V Y Y} {B : Modes V X X} {I J : Modes U Y X}
    (hI : Borcherds A C B I) (hJ : Borcherds A C B J) :
    Borcherds A C B (I - J) := by
  intro s u v m q r
  obtain ⟨hi, hf, hs, h⟩ := hI s u v m q r
  obtain ⟨hi', hf', hs', h'⟩ := hJ s u v m q r
  have it : iterateTerm A (I-J) s u v m q r =
      iterateTerm A I s u v m q r - iterateTerm A J s u v m q r := by
    funext j
    simp [iterateTerm, Pi.sub_apply, LinearMap.sub_apply, smul_sub]
  have first : firstTerm B (I-J) s u v m q r =
      firstTerm B I s u v m q r - firstTerm B J s u v m q r := by
    funext j
    simp [firstTerm, Pi.sub_apply, LinearMap.sub_apply, smul_sub]
  have second : secondTerm C (I-J) s u v m q r =
      secondTerm C I s u v m q r - secondTerm C J s u v m q r := by
    funext j
    simp [secondTerm, Pi.sub_apply, LinearMap.sub_apply, smul_sub]
  rw [it, first, second]
  refine ⟨hi.sub hi', hf.sub hf', hs.sub hs', ?_⟩
  simp only [Pi.sub_apply]
  rw [finsum_sub_distrib hi hi', finsum_sub_distrib hf hf',
    finsum_sub_distrib hs hs', h, h']
  abel

omit [DirectSum.Decomposition GU] in
private theorem shifts_sub
    {Y X : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X] [Module ℂ X]
    {GY : ℤ → Submodule ℂ Y} {GX : ℤ → Submodule ℂ X} {I J : Modes U Y X}
    (hI : Shifts I GU GY GX) (hJ : Shifts J GU GY GX) : Shifts (I - J) GU GY GX := by
  intro d b n u v hu hv
  exact (GX _).sub_mem (hI hu hv) (hJ hu hv)

variable {A : Modes (evenHeisenberg D i) U U}
  (hn : a * (a * (D.G i i : ℂ)) = 1) (hg : g ≠ 0) (he : e < 2) (hf : f < 2)

private theorem normalization_ne_zero (hn : a * (a * (D.G i i : ℂ)) = 1) :
    a ≠ 0 := by
  intro h
  simp [h] at hn

include hg

theorem sector_oneModeTopSpan :
    OneModeTopSpan (sectorModes (hu := hu) (g := g) hn he) (sourceGrade D i)
      (sectorGrade D hu i a g e) :=
  oneModeTopSpan_of_mode_irreducible (sectorModes_borcherds hn he)
    (sectorModes_truncation hn he) (sectorModes_vacuum hn he)
    (sectorModes_irreducible hn hg he) (sectorGrade_zero_ne_bot (normalization_ne_zero hn) hg he)

theorem sector_oneModeTopSeparation :
    OneModeTopSeparation (X := Sector D hu i a g e) (sectorModes hn he)
      (sectorGrade D hu i a g e) :=
  oneModeTopSeparation_of_mode_irreducible (GV := sourceGrade D i)
    (sectorModes_borcherds hn he) (sectorModes_truncation hn he) (sectorModes_vacuum hn he)
    (sectorModes_irreducible hn hg he) (sectorGrade_zero_ne_bot (normalization_ne_zero hn) hg he)

/-- A homogeneous first input and a vector on the incoming lowest line
suffice for coefficient comparison. The two sectors use the same ground vector. -/
theorem eq_of_lowest_coefficients
    {I J : Modes U (Sector D hu i a g e) (Sector D hu i a g f)}
    (jacI : Borcherds A (sectorModes hn he) (sectorModes hn hf) I)
    (jacJ : Borcherds A (sectorModes hn he) (sectorModes hn hf) J)
    (hI : Shifts I GU (sectorGrade D hu i a g e) (sectorGrade D hu i a g f))
    (hJ : Shifts J GU (sectorGrade D hu i a g e) (sectorGrade D hu i a g f))
    (h : ∀ (d : ℤ) (u : GU d) (w : sectorGrade D hu i a g e 0),
      I (d-1) u w = J (d-1) u w) : I = J := by
  let K := modeDifference (Y := Sector D hu i a g e) (X := Sector D hu i a g f) I J
  have hd : K = 0 := by
    apply eq_zero_of_top_coefficients (borcherds_sub jacI jacJ)
      (sectorModes_shift hn he) (sectorModes_shift hn hf) (shifts_sub hI hJ)
      (sectorGrade_nonnegative he) (sectorGrade_nonnegative hf)
      (sector_oneModeTopSpan hn hg he) (sector_oneModeTopSeparation hn hg hf)
    intro d u w
    change I (d-1) u w - J (d-1) u w = 0
    exact sub_eq_zero.mpr (h d u w)
  funext n
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have hv := congrArg (fun K : Modes U (Sector D hu i a g e) (Sector D hu i a g f) =>
    K n u v) hd
  exact sub_eq_zero.mp hv

/-- Top evaluation is injective on the families satisfying mixed Jacobi and
the graded coefficient shift, for all four choices of the two parities. -/
theorem topMode_injective :
    Function.Injective (fun I :
      {I : Modes U (Sector D hu i a g e) (Sector D hu i a g f) //
        Borcherds A (sectorModes hn he) (sectorModes hn hf) I ∧
        Shifts I GU (sectorGrade D hu i a g e) (sectorGrade D hu i a g f)} =>
      topMode I.val GU (sectorGrade D hu i a g e) (sectorGrade D hu i a g f)) := by
  intro I J h
  apply Subtype.ext
  apply eq_of_lowest_coefficients hn hg he hf I.property.1 J.property.1
    I.property.2 J.property.2
  intro d u w
  dsimp only at h
  rw [← topMode_homogeneous I.property.2 u.property w,
    ← topMode_homogeneous J.property.2 u.property w, h]

end Detection

section Physical

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  {GU : ℤ → Submodule ℂ U} [DirectSum.Decomposition GU]
  {f : ℕ} (hU : ℂ)

abbrev PhysicalCoefficients (U Y X : Type*) [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X] [Module ℂ X] :=
  ℂ → U →ₗ[ℂ] Y →ₗ[ℂ] X

/-- The L(0) coefficient equation on homogeneous inputs, at every physical index. -/
def PhysicalCovariance (GU : ℤ → Submodule ℂ U)
    (F : PhysicalCoefficients U (Sector D hu i a g e) (Sector D hu i a g f)) : Prop :=
  ∀ (p : ℂ) (d b : ℤ) (u : GU d) (v : sectorGrade D hu i a g e b),
    actualTensorL0 D hu (F p u v).val =
      (hU + (d : ℂ) + (lowestWeight D e + (b : ℂ)) - p - 1) • (F p u v).val

private theorem sector_eigen_zero_off_coset (weight : ℂ) (v : Sector D hu i a g f)
    (hv : actualTensorL0 D hu v.val = weight • v.val)
    (hweight : ∀ n : ℤ, weight ≠ lowestWeight D f + (n : ℂ)) : v = 0 := by
  let E := (actualTensorL0 D hu).eigenspace
  have hle : sector D hu i a g f ≤ ⨆ (μ : ℂ) (_ : μ ≠ weight), E μ := by
    rw [← sector_generators]
    apply Submodule.span_le.mpr
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨k, hk⟩ := weight_offset hd
    have hm := monomial_put_in_grade (D := D) (hu := hu) (i := i)
      (a := a) (g := g) d k hk
    have hn : lowestWeight D f + (k : ℂ) ≠ weight := by simpa using (hweight (k : ℤ)).symm
    have hle' : E (lowestWeight D f + (k : ℂ)) ≤ ⨆ (z : ℂ) (_ : z ≠ weight), E z :=
      le_iSup₂ (f := fun z (_ : z ≠ weight) => E z) _ hn
    exact hle' hm
  apply Subtype.ext
  exact Submodule.disjoint_def.mp ((actualTensorL0 D hu).eigenspaces_iSupIndep weight)
    v.val (Module.End.mem_eigenspace_iff.mpr hv) (hle v.property)

/-- Ordinary coset support follows from the actual output spectrum and
covariance at all physical indices. -/
theorem physical_off_coset_eq_zero
    {F : PhysicalCoefficients U (Sector D hu i a g e) (Sector D hu i a g f)}
    (hF : PhysicalCovariance hU GU F) (p : ℂ)
    (hp : ∀ n : ℤ, p ≠ hU + lowestWeight D e - lowestWeight D f + (n : ℂ)) :
    F p = 0 := by
  apply DirectSum.decompose_lhom_ext GU
  intro d
  apply LinearMap.ext
  intro u
  change (F p) (u : U) = 0
  apply DirectSum.decompose_lhom_ext (sectorGrade D hu i a g e)
  intro b
  apply LinearMap.ext
  intro v
  change F p u v = 0
  apply sector_eigen_zero_off_coset _ _ (hF p d b u v)
  intro n hn
  apply hp (d+b-n-1)
  push_cast
  linear_combination -hn

omit [DirectSum.Decomposition GU] in
theorem physical_shifts
    {F : PhysicalCoefficients U (Sector D hu i a g e) (Sector D hu i a g f)}
    (hF : PhysicalCovariance hU GU F) :
    Shifts (X := Sector D hu i a g f) (Y := Sector D hu i a g e)
      (shiftedModes F (hU + lowestWeight D e - lowestWeight D f)) GU
      (sectorGrade D hu i a g e) (sectorGrade D hu i a g f) := by
  intro d b n u v hu' hv
  rw [mem_sectorGrade_iff]
  simpa only [shiftedModes, physical_weight_balance] using
    hF (hU + lowestWeight D e - lowestWeight D f + (n : ℂ)) d b ⟨u, hu'⟩ ⟨v, hv⟩

variable {A : Modes (evenHeisenberg D i) U U}
  (hn : a * (a * (D.G i i : ℂ)) = 1) (hg : g ≠ 0) (he : e < 2) (hf : f < 2)

include hg

/-- Top evaluation detects all physical coefficients. The mixed Jacobi premise
is on the ordinary coset and is equivalent to its physical formulation by
`borcherds_iff_physical`. Covariance supplies both the shift and coset support. -/
theorem physical_topMode_injective :
    Function.Injective (fun F :
      {F : PhysicalCoefficients U (Sector D hu i a g e) (Sector D hu i a g f) //
        PhysicalCovariance hU GU F ∧
        Borcherds A (sectorModes hn he) (sectorModes hn hf)
          (shiftedModes F (hU + lowestWeight D e - lowestWeight D f))} =>
      topMode (Y := Sector D hu i a g e) (X := Sector D hu i a g f)
        (shiftedModes F.val (hU + lowestWeight D e - lowestWeight D f)) GU
        (sectorGrade D hu i a g e) (sectorGrade D hu i a g f)) := by
  intro F G h
  let σ := hU + lowestWeight D e - lowestWeight D f
  let shift := fun F : PhysicalCoefficients U (Sector D hu i a g e) (Sector D hu i a g f) =>
    shiftedModes (Y := Sector D hu i a g e) (X := Sector D hu i a g f) F σ
  have hs : shift F.val = shift G.val := by
    have heq := topMode_injective hn hg he hf
      (a₁ := ⟨shift F.val, F.property.2, physical_shifts hU F.property.1⟩)
      (a₂ := ⟨shift G.val, G.property.2, physical_shifts hU G.property.1⟩) h
    exact congrArg Subtype.val heq
  apply Subtype.ext
  funext p
  by_cases hp : ∃ n : ℤ, p = σ + (n : ℂ)
  · obtain ⟨n, rfl⟩ := hp
    exact congrFun hs n
  · have hout : ∀ n : ℤ, p ≠ σ + (n : ℂ) := fun n heq => hp ⟨n, heq⟩
    rw [physical_off_coset_eq_zero hU F.property.1 p hout,
      physical_off_coset_eq_zero hU G.property.1 p hout]

end Physical

/-- The even Heisenberg state space itself can be the first input, with
its actual lattice modes and unshifted source grading. -/
theorem physical_topMode_injective_on_source {f : ℕ}
    (hn : a * (a * (D.G i i : ℂ)) = 1) (hg : g ≠ 0) (he : e < 2) (hf : f < 2) :
    Function.Injective (fun F :
      {F : PhysicalCoefficients (evenHeisenberg D i) (Sector D hu i a g e) (Sector D hu i a g f) //
        PhysicalCovariance 0 (sourceGrade D i) F ∧
        Borcherds (sourceModes D i) (sectorModes hn he) (sectorModes hn hf)
          (shiftedModes F (0 + lowestWeight D e - lowestWeight D f))} =>
      topMode (V := evenHeisenberg D i) (Y := Sector D hu i a g e) (X := Sector D hu i a g f)
        (shiftedModes F.val (0 + lowestWeight D e - lowestWeight D f)) (sourceGrade D i)
        (sectorGrade D hu i a g e) (sectorGrade D hu i a g f)) :=
  physical_topMode_injective (A := sourceModes D i) 0 hn hg he hf

#print axioms sectorGrade_internal
#print axioms sectorGrade_nonnegative
#print axioms sector_le_parity
#print axioms sectorModes_shift
#print axioms sectorModes_irreducible
#print axioms sectorModes_borcherds
#print axioms sectorGrade_zero_eq_line
#print axioms sectorGrade_zero_ne_bot
#print axioms sector_oneModeTopSpan
#print axioms sector_oneModeTopSeparation

end
end D5.S3.VertexAlgebra.RankOneTwistedTopDetection

#print axioms D5.S3.VertexAlgebra.RankOneTwistedTopDetection.topMode_injective

#print axioms D5.S3.VertexAlgebra.RankOneTwistedTopDetection.physical_off_coset_eq_zero
#print axioms D5.S3.VertexAlgebra.RankOneTwistedTopDetection.physical_topMode_injective

#print axioms D5.S3.VertexAlgebra.RankOneTwistedTopDetection.physical_topMode_injective_on_source
