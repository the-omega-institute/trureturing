/- GID: D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors
   mirror-E: none(waiver:matrix-transformations)
   anchors: []
   utility: none
   digest: Exact unitary factors on Walsh support sectors -/

import D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

namespace D5.S3.Quantum.Algebra.AffineWalsh

open Matrix

private theorem blockTriangular_unitary_offblock
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]
    {M : Matrix ι ι ℂ} {b : ι → α}
    (hU : Mᴴ * M = 1) (hT : M.BlockTriangular b) {i j : ι} (h : b i ≠ b j) :
    M i j = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · let : Invertible M := invertibleOfLeftInverse M Mᴴ hU
    have hInv : M⁻¹ = Mᴴ := inv_eq_left_inv hU
    have hTri := blockTriangular_inv_of_blockTriangular hT
    rw [hInv] at hTri
    have hz := hTri (i := j) (j := i) hlt
    simpa using congrArg star hz
  · exact hT hgt

private theorem blockTriangular_of_axis
    {M : Matrix Cell Cell ℂ} {c : Cell → Fin 4}
    (hM : ∀ i j, ¬ SupportIncluded i j → M i j = 0)
    (hAxis : ∀ i j, SupportIncluded i j → c i = 0 → c j = 0) :
    M.BlockTriangular (fun i => decide (c i = 0)) := by
  intro i j hij
  apply hM
  intro h
  have hncj : c j ≠ 0 := by
    intro hj
    simp [hj] at hij
    exact not_lt_of_ge (Bool.le_true _) hij
  have hci : c i = 0 := by
    by_contra hi
    simp [hi] at hij
    exact not_lt_of_ge (Bool.false_le _) hij
  exact hncj (hAxis i j h hci)

private theorem axis_eq_zero_iff_of_unitary
    {M : Matrix Cell Cell ℂ} {c : Cell → Fin 4}
    (hU : Mᴴ * M = 1) (hM : ∀ i j, ¬ SupportIncluded i j → M i j = 0)
    (hAxis : ∀ i j, SupportIncluded i j → c i = 0 → c j = 0)
    {i j : Cell} (h : M i j ≠ 0) : c i = 0 ↔ c j = 0 := by
  have hEqual : decide (c i = 0) = decide (c j = 0) := by
    by_contra hne
    exact h (blockTriangular_unitary_offblock hU (blockTriangular_of_axis hM hAxis) hne)
  exact decide_eq_decide.mp hEqual

/-- A unitary matrix supported by Walsh support inclusion has entries only within equal support. -/
private theorem walsh_unitary_preserves_exact_support {M : Matrix Cell Cell ℂ}
    (hU : Mᴴ * M = 1) :
    (∀ i j, ¬ SupportIncluded i j → M i j = 0) ↔
      ∀ i j, M i j ≠ 0 →
        (i.1 = 0 ↔ j.1 = 0) ∧ (i.2.1 = 0 ↔ j.2.1 = 0) ∧ (i.2.2 = 0 ↔ j.2.2 = 0) := by
  constructor
  · intro h i j hEntry
    exact ⟨axis_eq_zero_iff_of_unitary (c := Prod.fst) hU h (fun _ _ hs => hs.1) hEntry,
      axis_eq_zero_iff_of_unitary (c := fun x => x.2.1) hU h (fun _ _ hs => hs.2.1) hEntry,
      axis_eq_zero_iff_of_unitary (c := fun x => x.2.2) hU h (fun _ _ hs => hs.2.2) hEntry⟩
  · intro h i j hs
    by_contra hn
    have eq := h i j hn
    exact hs ⟨eq.1.mp, eq.2.1.mp, eq.2.2.mp⟩



abbrev Sector := Bool × Bool × Bool

def walshMask (i : Cell) : Sector :=
  (decide (i.1 = 0), decide (i.2.1 = 0), decide (i.2.2 = 0))

abbrev SectorBasis (s : Sector) := { i : Cell // walshMask i = s }

def walshSectorCoordinates : Cell ≃ (Σ s : Sector, SectorBasis s) :=
  (Equiv.sigmaFiberEquiv walshMask).symm

private theorem equal_mask_of_entry {M : Matrix Cell Cell ℂ}
    (hU : Mᴴ * M = 1) (hS : ∀ i j, ¬ SupportIncluded i j → M i j = 0)
    {i j : Cell} (hN : M i j ≠ 0) : walshMask i = walshMask j := by
  have h := (walsh_unitary_preserves_exact_support hU).mp hS i j hN
  exact Prod.ext (decide_eq_decide.mpr h.1) (Prod.ext (decide_eq_decide.mpr h.2.1) (decide_eq_decide.mpr h.2.2))

/-- A unitary in the support-inclusion algebra has a unique unitary factor on each sector. -/
private theorem walsh_unitary_factors {M : Matrix Cell Cell ℂ}
    (hU : Mᴴ * M = 1) (hS : ∀ i j, ¬ SupportIncluded i j → M i j = 0) :
    ∃! B : ∀ s : Sector, Matrix.unitaryGroup (SectorBasis s) ℂ,
      blockDiagonal' (fun s => (B s : Matrix (SectorBasis s) (SectorBasis s) ℂ)) =
        Matrix.reindex walshSectorCoordinates walshSectorCoordinates M := by
  classical
  let F := Matrix.reindex walshSectorCoordinates walshSectorCoordinates M
  let C := Matrix.blockDiag' F
  have hC : Matrix.blockDiagonal' C = F := by
    ext ⟨i,x⟩ ⟨j,y⟩
    obtain rfl | h := eq_or_ne i j
    · simp [C, blockDiag']
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      symm
      change M x.val y.val = 0
      by_contra hn
      exact h (x.property.symm.trans ((equal_mask_of_entry hU hS hn).trans y.property))
  have hF : Fᴴ * F = 1 := by
    let E := Matrix.reindexAlgEquiv ℂ ℂ walshSectorCoordinates
    change (Matrix.reindex walshSectorCoordinates walshSectorCoordinates M)ᴴ * E M = _
    rw [Matrix.conjTranspose_reindex]
    change E Mᴴ * E M = _
    rw [← map_mul, hU, map_one]
  have hBlocks : ∀ s : Sector, (C s)ᴴ * C s = 1 := by
    rw [← hC, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one] at hF
    intro s
    exact congrFun (blockDiagonal'_injective hF) s
  let B : ∀ s : Sector, Matrix.unitaryGroup (SectorBasis s) ℂ := fun s =>
    ⟨C s, (Matrix.mem_unitaryGroup_iff').mpr (hBlocks s)⟩
  refine ⟨B, hC, ?_⟩
  intro D hD
  funext s
  apply Subtype.ext
  exact congrFun (blockDiagonal'_injective (hD.trans hC.symm)) s



/-- The factorization is exact in both directions. -/
theorem walsh_unitary_factorization (M : Matrix Cell Cell ℂ) :
    (Mᴴ * M = 1 ∧ (∀ i j, ¬ SupportIncluded i j → M i j = 0)) ↔
    ∃! B : ∀ s : Sector, Matrix.unitaryGroup (SectorBasis s) ℂ,
      blockDiagonal' (fun s => (B s : Matrix (SectorBasis s) (SectorBasis s) ℂ)) =
        Matrix.reindex walshSectorCoordinates walshSectorCoordinates M := by
  classical
  constructor
  · exact fun ⟨hU, hS⟩ => walsh_unitary_factors hU hS
  · rintro ⟨B, hB, _⟩
    let E := Matrix.reindexAlgEquiv ℂ ℂ walshSectorCoordinates
    have hF : (E M)ᴴ * E M = 1 := by
      change (Matrix.reindex _ _ M)ᴴ * Matrix.reindex _ _ M = _
      rw [← hB, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
      congr
      funext s
      exact (Matrix.mem_unitaryGroup_iff').mp (B s).property
    refine ⟨E.injective ?_, ?_⟩
    · rw [map_mul, map_one]
      change Matrix.reindex _ _ Mᴴ * Matrix.reindex _ _ M = _
      rw [← Matrix.conjTranspose_reindex]
      exact hF
    · intro i j h
      have hMask : walshMask i ≠ walshMask j := by
        intro hEq
        have h1 := decide_eq_decide.mp (congrArg Prod.fst hEq)
        have h2 := decide_eq_decide.mp (congrArg (fun s : Sector => s.2.1) hEq)
        have h3 := decide_eq_decide.mp (congrArg (fun s : Sector => s.2.2) hEq)
        exact h ⟨h1.mp, h2.mp, h3.mp⟩
      have hv := congrArg (fun A => A (walshSectorCoordinates i) (walshSectorCoordinates j)) hB
      change blockDiagonal' (fun s => (B s : Matrix (SectorBasis s) (SectorBasis s) ℂ))
          ⟨walshMask i, ⟨i, rfl⟩⟩ ⟨walshMask j, ⟨j, rfl⟩⟩ =
        M (walshSectorCoordinates.symm (walshSectorCoordinates i))
          (walshSectorCoordinates.symm (walshSectorCoordinates j)) at hv
      rw [blockDiagonal'_apply_ne _ _ _ hMask, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hv
      exact hv.symm



private theorem complex_walshBasis_hermitian :
    ((Algebra.ofId ℚ ℂ).mapMatrix walshBasisMatrix)ᴴ =
      (Algebra.ofId ℚ ℂ).mapMatrix walshBasisMatrix := by
  ext i j
  change star ((walshBasisMatrix j i : ℚ) : ℂ) = (walshBasisMatrix i j : ℂ)
  rw [star_ratCast]
  exact congrArg (fun M : CellMatrix => ((M i j : ℚ) : ℂ)) walshBasis_symmetric

private theorem walshCoordinatesOver_conjTranspose (M : Matrix Cell Cell ℂ) :
    (walshCoordinatesOver ℂ M)ᴴ = walshCoordinatesOver ℂ Mᴴ := by
  let W := (Algebra.ofId ℚ ℂ).mapMatrix walshBasisMatrix
  change (W * M * W)ᴴ = W * Mᴴ * W
  simp only [conjTranspose_mul, show Wᴴ = W from complex_walshBasis_hermitian, Matrix.mul_assoc]

/-- In computational coordinates, the unitary matrices in the complex affine coefficient
image are exactly those with unique unitary factors in the Walsh support sectors. -/
theorem affine_unitary_factorization (M : Matrix Cell Cell ℂ) :
    (M ∈ LinearMap.range (affineCoefficients ℂ) ∧ Mᴴ * M = 1) ↔
    ∃! B : ∀ s : Sector, Matrix.unitaryGroup (SectorBasis s) ℂ,
      blockDiagonal' (fun s => (B s : Matrix (SectorBasis s) (SectorBasis s) ℂ)) =
        Matrix.reindex walshSectorCoordinates walshSectorCoordinates (walshCoordinatesOver ℂ M) := by
  have hU : Mᴴ * M = 1 ↔
      (walshCoordinatesOver ℂ M)ᴴ * walshCoordinatesOver ℂ M = 1 := by
    rw [walshCoordinatesOver_conjTranspose, ← map_mul]
    constructor
    · intro h
      rw [h, map_one]
    · intro h
      apply (walshCoordinatesOver ℂ).injective
      simpa only [map_one] using h
  rw [mem_affineCoefficients_iff_walsh_support, hU, and_comm]
  exact walsh_unitary_factorization _

private abbrev SectorUnitaries := ∀ s : Sector, Matrix.unitaryGroup (SectorBasis s) ℂ

private noncomputable def assembleSectors (B : SectorUnitaries) : Matrix Cell Cell ℂ :=
  ((walshCoordinatesOver ℂ).trans
    (Matrix.reindexAlgEquiv ℂ ℂ walshSectorCoordinates)).symm
      (blockDiagonal' fun s => (B s : Matrix (SectorBasis s) (SectorBasis s) ℂ))

private theorem assembleSectors_injective : Function.Injective assembleSectors := by
  intro B D h
  unfold assembleSectors at h
  have he := blockDiagonal'_injective
    (((walshCoordinatesOver ℂ).trans
      (Matrix.reindexAlgEquiv ℂ ℂ walshSectorCoordinates)).symm.injective h)
  exact funext fun s => Subtype.ext (congrFun he s)

private theorem affine_unitary_iff_assembled (M : Matrix Cell Cell ℂ) :
    (M ∈ LinearMap.range (affineCoefficients ℂ) ∧ Mᴴ * M = 1) ↔
      ∃! B : SectorUnitaries, assembleSectors B = M := by
  rw [affine_unitary_factorization]
  apply existsUnique_congr
  intro B
  exact (((walshCoordinatesOver ℂ).trans
    (Matrix.reindexAlgEquiv ℂ ℂ walshSectorCoordinates)).toEquiv.symm_apply_eq).symm

private theorem assembled_affine_unitary (B : SectorUnitaries) :
    assembleSectors B ∈ LinearMap.range (affineCoefficients ℂ) ∧
      (assembleSectors B)ᴴ * assembleSectors B = 1 :=
  (affine_unitary_iff_assembled _).mpr ⟨B, rfl, fun _ h => assembleSectors_injective h⟩

private noncomputable def assembleSectorsHom :
    SectorUnitaries →* Matrix.unitaryGroup Cell ℂ where
  toFun B := ⟨assembleSectors B, (Matrix.mem_unitaryGroup_iff').mpr (assembled_affine_unitary B).2⟩
  map_one' := by
    apply Subtype.ext
    change assembleSectors 1 = 1
    simp [assembleSectors]
    exact blockDiagonal'_one
  map_mul' B D := by
    apply Subtype.ext
    change assembleSectors (B * D) = assembleSectors B * assembleSectors D
    simp only [assembleSectors, Pi.mul_apply, Submonoid.coe_mul, blockDiagonal'_mul, map_mul]

/-- The subgroup of computational-basis unitaries in the affine coefficient image. -/
noncomputable def affineUnitarySubgroup : Subgroup (Matrix.unitaryGroup Cell ℂ) :=
  assembleSectorsHom.range

theorem mem_affineUnitarySubgroup_iff (U : Matrix.unitaryGroup Cell ℂ) :
    U ∈ affineUnitarySubgroup ↔ (U : Matrix Cell Cell ℂ) ∈ LinearMap.range (affineCoefficients ℂ) := by
  change U ∈ assembleSectorsHom.range ↔ _
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨B, rfl⟩
    exact (assembled_affine_unitary B).1
  · intro h
    obtain ⟨B, hB, _⟩ := (affine_unitary_iff_assembled _).mp
      ⟨h, (Matrix.mem_unitaryGroup_iff').mp U.property⟩
    exact ⟨B, Subtype.ext hB⟩

/-- Assembling the Walsh blocks gives an isomorphism onto the affine unitary subgroup. -/
noncomputable def affineUnitarySectorMulEquiv :
    (∀ s : Sector, Matrix.unitaryGroup (SectorBasis s) ℂ) ≃* affineUnitarySubgroup :=
  MonoidHom.ofInjective (f := assembleSectorsHom)
    (fun _ _ h => assembleSectors_injective (congrArg Subtype.val h))

private abbrev AxisSectorBasis (zero : Bool) := {i : Fin 4 // decide (i = 0) = zero}

private theorem axis_sector_cardinality (zero : Bool) :
    Fintype.card (AxisSectorBasis zero) = if zero then 1 else 3 := by
  cases zero
  · let e : AxisSectorBasis false ≃ {i : Fin 4 // i ≠ 0} :=
      Equiv.subtypeEquivRight fun i => by simp
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fin]
    rfl
  · let e : AxisSectorBasis true ≃ {i : Fin 4 // i = 0} :=
      Equiv.subtypeEquivRight fun i => by simp
    rw [Fintype.card_congr e, Fintype.card_subtype_eq]
    rfl

/-- Each zero coordinate admits one Walsh index and each nonzero coordinate admits three. -/
theorem walsh_sector_cardinality (s : Sector) :
    Fintype.card (SectorBasis s) = (if s.1 then 1 else 3) *
      (if s.2.1 then 1 else 3) * (if s.2.2 then 1 else 3) := by
  rcases s with ⟨x, y, z⟩
  let e : SectorBasis (x, y, z) ≃ {i : Cell //
      decide (i.1 = 0) = x ∧ decide (i.2.1 = 0) = y ∧ decide (i.2.2 = 0) = z} :=
    Equiv.subtypeEquivRight fun i => by simp only [walshMask, Prod.mk.injEq]
  let splitFirst := Equiv.subtypeProdEquivProd
    (p := fun i : Fin 4 => decide (i = 0) = x)
    (q := fun p : Fin 4 × Fin 4 => decide (p.1 = 0) = y ∧ decide (p.2 = 0) = z)
  let splitRemaining := Equiv.subtypeProdEquivProd
    (p := fun i : Fin 4 => decide (i = 0) = y)
    (q := fun i : Fin 4 => decide (i = 0) = z)
  let factors : SectorBasis (x, y, z) ≃ AxisSectorBasis x × AxisSectorBasis y × AxisSectorBasis z :=
    e.trans (splitFirst.trans (Equiv.prodCongr (Equiv.refl _) splitRemaining))
  rw [Fintype.card_congr factors, Fintype.card_prod, Fintype.card_prod]
  simp only [axis_sector_cardinality, Nat.mul_assoc]

end D5.S3.Quantum.Algebra.AffineWalsh
