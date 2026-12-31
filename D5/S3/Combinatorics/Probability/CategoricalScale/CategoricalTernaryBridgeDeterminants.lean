/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeDeterminants
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalTernaryBridgeDeterminants
   mirror-E: none(waiver:actual-raw-bridge-determinant)
   anchors: []
   utility: none
   digest: Exact generic ternary bridge raw determinants and sharp scales. -/
import D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalTernaryBridgeCactus
import D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalZeroCoordinateExtension
import D5.S3.Combinatorics.Probability.CategoricalComplementaryDeterminants
import D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
import D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalRawSignedCopy

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalTernaryBridgeDeterminants
open scoped BigOperators
open Matrix Set
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
open D5.S3.Combinatorics.Probability.CategoricalCycleConductor (localTable)
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalTernaryBoundaryCycles
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalTernaryBridgeCactus
open D5.S3.Combinatorics.Probability.CategoricalBoundarySharpConductor
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalZeroCoordinateExtension
open D5.S3.Combinatorics.Probability.CategoricalComplementaryDeterminants
open D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
open D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalRawSignedCopy

variable {J : Type*} [Fintype J] [DecidableEq J]
abbrev BridgeOwnerLabels (a b : J→ℕ) := TernaryVertices a b⊕(TernaryVertices a b⊕Fin 3)

/-- Full raw literal owner-incidence matrix, including every first and
second vertex, and all three third categories. -/
def rawBridgeMatrix (a b : J→ℕ) (r : J) : Matrix (BridgeOwnerLabels a b) (BridgeCells a b r) ℤ :=
  Matrix.of (fun v p => Sum.elim
    (fun v=>if bridgeFirst a b r p=v then 1 else 0)
    (Sum.elim (fun v=>if bridgeSecond a b r p=v then 1 else 0)
      (fun v=>if bridgeThird a b r p=v then 1 else 0)) v)

theorem rawBridge_first (a b : J→ℕ) (r : J) (z : BridgeCells a b r→ℤ) (v : TernaryVertices a b) :
    (rawBridgeMatrix a b r *ᵥ z) (Sum.inl v)=marginal (bridgeFirst a b r) z v := by
  simp [rawBridgeMatrix,mulVec,dotProduct,marginal,ite_mul]
theorem rawBridge_second (a b : J→ℕ) (r : J) (z : BridgeCells a b r→ℤ) (v : TernaryVertices a b) :
    (rawBridgeMatrix a b r *ᵥ z) (Sum.inr (Sum.inl v))=marginal (bridgeSecond a b r) z v := by
  simp [rawBridgeMatrix,mulVec,dotProduct,marginal,ite_mul]
theorem rawBridge_third (a b : J→ℕ) (r : J) (z : BridgeCells a b r→ℤ) (v : Fin 3) :
    (rawBridgeMatrix a b r *ᵥ z) (Sum.inr (Sum.inr v))=marginal (bridgeThird a b r) z v := by
  simp [rawBridgeMatrix,mulVec,dotProduct,marginal,ite_mul]

theorem bridgeTable_zero (a b : J→ℕ) (r : J) : bridgeTable a b r 0 0=0 := by
  funext p
  cases p with
  | inl q=>rcases q with ⟨i,j,k,b⟩; cases b <;> simp [bridgeTable,ternaryTable,localTable]
  | inr q=>rfl

/-- Full raw kernel iff the exact literal zero target, including the
default owner and all actual bridge counts. -/
theorem rawBridge_zero_iff (a b : J→ℕ) (r : J) (z : BridgeCells a b r→ℤ) :
    rawBridgeMatrix a b r *ᵥ z=0 ↔ bridgeTarget a b r 0 0 0 z := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro v
      rw [bridgeTable_zero]
      have H := congrFun h (Sum.inl v)
      rw [rawBridge_first] at H
      simpa [marginal] using H
    · intro v
      rw [bridgeTable_zero]
      have H := congrFun h (Sum.inr (Sum.inl v))
      rw [rawBridge_second] at H
      simpa [marginal] using H
    · have H := congrFun h (Sum.inr (Sum.inr (1:Fin 3)))
      rw [rawBridge_third] at H
      simpa using H
    · have H := congrFun h (Sum.inr (Sum.inr (2:Fin 3)))
      rw [rawBridge_third] at H
      simpa using H
  · intro h
    obtain ⟨hcycle,hbridge⟩ := (bridge_target_iff a b r 0 0 0 z).mp h
    funext v
    rcases v with v|v
    · rw [rawBridge_first,h.1,bridgeTable_zero]
      simp [marginal]
    · rcases v with v|v
      · rw [rawBridge_second,h.2.1,bridgeTable_zero]
        simp [marginal]
      · fin_cases v
        · change (rawBridgeMatrix a b r *ᵥ z) (Sum.inr (Sum.inr 0))=0
          rw [rawBridge_third]
          change marginal (Sum.elim (ternaryThird a b) (fun _ : BridgeIndex r=>0)) z 0=0
          rw [marginal_sum_carrier,ternary_default_margin a b 0 0 0 _ hcycle]
          have H : z∘Sum.inr=0 := funext hbridge
          simp [marginal,hbridge]
        · change (rawBridgeMatrix a b r *ᵥ z) (Sum.inr (Sum.inr 1))=0
          rw [rawBridge_third,h.2.2.1]
          simp
        · change (rawBridgeMatrix a b r *ᵥ z) (Sum.inr (Sum.inr 2))=0
          rw [rawBridge_third,h.2.2.2]
          simp

abbrev SharpBridgeCells (Δ t : ℕ) := BridgeCells (boundaryACol Δ t) boundaryBCol (0:Fin 5)

/-- Arbitrary two nonnegative integer observation rows. -/
def twoRow (k : ℕ) (a b : Fin (2+k)→ℕ) : Matrix (Fin 2) (Fin (2+k)) ℤ :=
  Matrix.of (fun i j=>if i=0 then (a j:ℤ) else (b j:ℤ))

abbrev GeneralBridgeCells (k : ℕ) (a b : Fin (2+k)→ℕ) := BridgeCells a b (0:Fin (2+k))

theorem two_row_kernel_iff (k : ℕ) (a b : Fin (2+k)→ℕ) (w : Fin (2+k)→ℤ) :
    twoRow k a b *ᵥ w=0 ↔ (∑ j,(a j:ℤ)*w j)=0 ∧ (∑ j,(b j:ℤ)*w j)=0 := by
  constructor
  · intro h
    exact ⟨by simpa [twoRow,mulVec,dotProduct] using congrFun h (0:Fin 2),
      by simpa [twoRow,mulVec,dotProduct] using congrFun h (1:Fin 2)⟩
  · rintro ⟨h₁,h₂⟩
    funext i
    fin_cases i
    · simpa [twoRow,mulVec,dotProduct] using h₁
    · simpa [twoRow,mulVec,dotProduct] using h₂

def generalBridgeSign (k : ℕ) (a b : Fin (2+k)→ℕ) : GeneralBridgeCells k a b→ℤ :=
  Sum.elim (fun q=>if q.2.2.2 then 1 else -1) (fun _=>1)

def generalBridgeParameter (k : ℕ) (a b : Fin (2+k)→ℕ) : GeneralBridgeCells k a b→(Fin (2+k)⊕BridgeIndex (0:Fin (2+k))) :=
  Sum.elim (fun q=>Sum.inl q.1) Sum.inr

theorem generalBridgeParameter_surj (k : ℕ) (a b : Fin (2+k)→ℕ) : Function.Surjective (generalBridgeParameter k a b) := by
  intro j
  cases j with
  | inl i=>exact ⟨Sum.inl ⟨i,(0,0,true)⟩,rfl⟩
  | inr i=>exact ⟨Sum.inr i,rfl⟩

/-- Exact actual zero fibre as a signed copy of reduced parameters and
explicit zero bridge coordinates. -/
theorem generalBridgeZero_signed (k : ℕ) (a b : Fin (2+k)→ℕ) (z : GeneralBridgeCells k a b→ℤ) :
    bridgeTarget (a) b 0 0 0 0 z ↔
    ∃ w : Fin (2+k)→ℤ,twoRow k a b *ᵥ w=0 ∧
      ∀ p,z p=generalBridgeSign k a b p*(Sum.elim w (fun _=>0)) (generalBridgeParameter k a b p) := by
  rw [bridge_zero_fibre]
  constructor
  · rintro ⟨w,h₁,h₂,hw⟩
    refine ⟨w,(two_row_kernel_iff k a b w).mpr ⟨h₁,h₂⟩,?_⟩
    intro p
    rw [hw]
    cases p <;> simp [generalBridgeSign,generalBridgeParameter]
  · rintro ⟨w,h,hw⟩
    obtain ⟨h₁,h₂⟩ := (two_row_kernel_iff k a b w).mp h
    refine ⟨w,h₁,h₂,?_⟩
    intro p
    rw [hw]
    cases p <;> simp [generalBridgeSign,generalBridgeParameter]

/-- The actual sharp bridge kernel is integrally linearly equivalent to
the true reduced rank-two coin kernel. -/
def generalBridgeKernelEquiv (k : ℕ) (a b : Fin (2+k)→ℕ) (s : ℕ) (B : Matrix (Fin s) (GeneralBridgeCells k a b) ℤ)
    (hker : ∀ z : GeneralBridgeCells k a b→ℤ,B *ᵥ z=0 ↔ bridgeTarget (a) b 0 0 0 0 z) :
    B.mulVecLin.ker≃ₗ[ℤ](twoRow k a b).mulVecLin.ker where
  toFun z := ⟨fun j=>z.1 (Sum.inl ⟨j,(0,0,true)⟩),by
    obtain ⟨w,hw,he⟩ := (generalBridgeZero_signed k a b z.1).mp ((hker z.1).mp z.2)
    have H : (fun j=>z.1 (Sum.inl ⟨j,(0,0,true)⟩))=w := by
      funext j; simpa [generalBridgeSign,generalBridgeParameter] using he (Sum.inl ⟨j,(0,0,true)⟩)
    rw [LinearMap.mem_ker]
    rw [H]
    exact hw⟩
  invFun w := ⟨fun p=>generalBridgeSign k a b p*(Sum.elim w.1 (fun _=>0)) (generalBridgeParameter k a b p),by
    apply (hker _).mpr
    exact (generalBridgeZero_signed k a b _).mpr ⟨w.1,w.2,fun _=>rfl⟩⟩
  left_inv z := by
    obtain ⟨w,hw,he⟩ := (generalBridgeZero_signed k a b z.1).mp ((hker z.1).mp z.2)
    have H : (fun j=>z.1 (Sum.inl ⟨j,(0,0,true)⟩))=w := by
      funext j; simpa [generalBridgeSign,generalBridgeParameter] using he (Sum.inl ⟨j,(0,0,true)⟩)
    apply Subtype.ext
    funext p
    change generalBridgeSign k a b p*(Sum.elim (fun j=>z.1 (Sum.inl ⟨j,(0,0,true)⟩)) (fun _=>0))
      (generalBridgeParameter k a b p)=z.1 p
    rw [H]
    exact (he p).symm
  right_inv w := by
    apply Subtype.ext
    funext j
    simp [generalBridgeSign,generalBridgeParameter]
  map_add' z w := by apply Subtype.ext; rfl
  map_smul' k z := by apply Subtype.ext; rfl

theorem two_row_reduced_nullity (k : ℕ) (a b : Fin (2+k)→ℕ) (hM : Function.Surjective (twoRow k a b).mulVec) :
    Module.finrank ℤ (twoRow k a b).mulVecLin.ker=k := by
  let F := (twoRow k a b).mulVecLin
  have hf : Function.Surjective F := hM
  have hr : F.range=⊤ := LinearMap.range_eq_top.mpr hf
  have H := F.finrank_range_add_finrank_ker
  change Module.finrank ℤ F.range+Module.finrank ℤ F.ker=Module.finrank ℤ (Fin (2+k)→ℤ) at H
  rw [hr,finrank_top,Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at H
  change Module.finrank ℤ F.ker=k
  omega

/-- The actual full raw owner-incidence image, with exactly its own
integer lattice coordinates, has maximal full determinant Delta.
This is not the determinant of the reduced coin representative. -/
theorem general_bridge_raw_intrinsic_matrix (k Δ : ℕ) (a b : Fin (2+k)→ℕ)
    (hM : Function.Surjective (twoRow k a b).mulVec) (hΔ : 0<Δ)
    (hcapM : ∀ f : Fin 2→Fin (2+k),(Matrix.of (fun i j=>twoRow k a b i (f j)) : Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤Δ)
    (hattM : ∃ f : Fin 2→Fin (2+k),(Matrix.of (fun i j=>twoRow k a b i (f j)) : Matrix (Fin 2) (Fin 2) ℤ).det.natAbs=Δ) :
    ∃ (s : ℕ) (e : Coord s k≃GeneralBridgeCells k a b)
      (D : Matrix (Fin s) (Coord s k) ℤ),
      Function.Surjective D.mulVec ∧
      (∀ z w : Coord s k→ℤ,D *ᵥ z=D *ᵥ w ↔ rawBridgeMatrix (a) b 0 *ᵥ (z∘e.symm)=
        rawBridgeMatrix (a) b 0 *ᵥ (w∘e.symm)) ∧
      (∀ f : Fin s→Coord s k,(Matrix.of (fun i j=>D i (f j)) :
        Matrix (Fin s) (Fin s) ℤ).det.natAbs≤Δ) ∧
      ∃ f : Fin s→Coord s k,(Matrix.of (fun i j=>D i (f j)) :
        Matrix (Fin s) (Fin s) ℤ).det.natAbs=Δ := by
  classical
  let r₀ := Fintype.card (BridgeOwnerLabels a b)
  let er : Fin r₀≃BridgeOwnerLabels a b := (Fintype.equivFinOfCardEq (show Fintype.card (BridgeOwnerLabels a b)=r₀ from rfl)).symm
  let R : Matrix (Fin r₀) (GeneralBridgeCells k a b) ℤ := Matrix.of (fun i j=>rawBridgeMatrix a b 0 (er i) j)
  have Hr (z : GeneralBridgeCells k a b→ℤ) :
      R *ᵥ z=0 ↔ rawBridgeMatrix a b 0 *ᵥ z=0 := by
    constructor
    · intro h; funext v
      have H := congrFun h (er.symm v)
      simpa [R,mulVec,dotProduct] using H
    · intro h; funext i; exact congrFun h (er i)
  have hK (z : GeneralBridgeCells k a b→ℤ) :
      R *ᵥ z=0 ↔ ∃ w : Fin (2+k)→ℤ,twoRow k a b *ᵥ w=0 ∧
        ∀ i,z i=generalBridgeSign k a b i*(Sum.elim w (fun _=>0)) (generalBridgeParameter k a b i) := by
    rw [Hr,rawBridge_zero_iff,generalBridgeZero_signed]
  have hσ (i : GeneralBridgeCells k a b) : (generalBridgeSign k a b i).natAbs=1 := by
    cases i with
    | inl q=>simp only [generalBridgeSign,Sum.elim_inl]; split <;> rfl
    | inr q=>rfl
  obtain ⟨s,e,A,hA,hEq,hCap,hAtt⟩ := signed_copy_zero_padded_raw_intrinsic R (twoRow k a b)
    hM (Fintype.card_fin _) (generalBridgeParameter k a b) (generalBridgeParameter_surj k a b)
    (generalBridgeSign k a b) hσ hK hΔ hcapM hattM
  refine ⟨s,e,A,hA,?_,hCap,hAtt⟩
  intro z w
  rw [hEq]
  have H := Hr ((z-w)∘e.symm)
  change R *ᵥ ((z∘e.symm)-(w∘e.symm))=0 ↔ rawBridgeMatrix a b 0 *ᵥ ((z∘e.symm)-(w∘e.symm))=0 at H
  rwa [mulVec_sub,sub_eq_zero,mulVec_sub,sub_eq_zero] at H

/-- The original consecutive-coin boundary matrix is the specialization
of the reusable two-row observation matrix. -/
theorem boundary_matrix_eq_twoRow (Δ t : ℕ) :
    boundaryMatrix Δ t=twoRow 3 (boundaryACol Δ t) boundaryBCol := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boundaryMatrix,twoRow,boundaryACol,boundaryBCol]

theorem boundary_matrix_kernel_iff (Δ t : ℕ) (w : Fin 5→ℤ) :
    boundaryMatrix Δ t *ᵥ w=0 ↔ (∑ j,(boundaryACol Δ t j:ℤ)*w j)=0 ∧
      (∑ j,(boundaryBCol j:ℤ)*w j)=0 := by
  rw [boundary_matrix_eq_twoRow]
  exact two_row_kernel_iff 3 _ _ _

abbrev sharpBridgeSign (Δ t : ℕ) : SharpBridgeCells Δ t→ℤ :=
  generalBridgeSign 3 (boundaryACol Δ t) boundaryBCol

abbrev sharpBridgeParameter (Δ t : ℕ) : SharpBridgeCells Δ t→(Fin 5⊕BridgeIndex (0:Fin 5)) :=
  generalBridgeParameter 3 (boundaryACol Δ t) boundaryBCol

theorem sharpBridgeParameter_surj (Δ t : ℕ) : Function.Surjective (sharpBridgeParameter Δ t) :=
  generalBridgeParameter_surj 3 _ _

/-- Exact actual zero fibre of the consecutive-coin specialization. -/
theorem sharpBridgeZero_signed (Δ t : ℕ) (z : SharpBridgeCells Δ t→ℤ) :
    bridgeTarget (boundaryACol Δ t) boundaryBCol 0 0 0 0 z ↔
    ∃ w : Fin 5→ℤ,boundaryMatrix Δ t *ᵥ w=0 ∧
      ∀ p,z p=sharpBridgeSign Δ t p*(Sum.elim w (fun _=>0)) (sharpBridgeParameter Δ t p) := by
  rw [boundary_matrix_eq_twoRow]
  exact generalBridgeZero_signed 3 _ _ z

/-- Integral linear kernel equivalence of the consecutive-coin specialization. -/
def sharpBridgeKernelEquiv (Δ t s : ℕ) (B : Matrix (Fin s) (SharpBridgeCells Δ t) ℤ)
    (hker : ∀ z : SharpBridgeCells Δ t→ℤ,B *ᵥ z=0 ↔ bridgeTarget (boundaryACol Δ t) boundaryBCol 0 0 0 0 z) :
    B.mulVecLin.ker≃ₗ[ℤ](boundaryMatrix Δ t).mulVecLin.ker := by
  rw [boundary_matrix_eq_twoRow]
  exact generalBridgeKernelEquiv 3 _ _ s B hker

theorem sharp_reduced_nullity (Δ t : ℕ) :
    Module.finrank ℤ (boundaryMatrix Δ t).mulVecLin.ker=3 := by
  rw [boundary_matrix_eq_twoRow]
  apply two_row_reduced_nullity 3 (boundaryACol Δ t) boundaryBCol
  rw [← boundary_matrix_eq_twoRow]
  exact boundary_matrix_surjective Δ t

/-- The original sharp consecutive-coin carrier is a specialization of
the reusable actual arbitrary two-row raw determinant supplier. -/
theorem sharp_bridge_raw_intrinsic_matrix (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ) :
    ∃ (s : ℕ) (e : Coord s 3≃SharpBridgeCells Δ t)
      (D : Matrix (Fin s) (Coord s 3) ℤ),
      Function.Surjective D.mulVec ∧
      (∀ z w : Coord s 3→ℤ,D *ᵥ z=D *ᵥ w ↔ rawBridgeMatrix (boundaryACol Δ t) boundaryBCol 0 *ᵥ (z∘e.symm)=
        rawBridgeMatrix (boundaryACol Δ t) boundaryBCol 0 *ᵥ (w∘e.symm)) ∧
      (∀ f : Fin s→Coord s 3,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs≤Δ) ∧
      ∃ f : Fin s→Coord s 3,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs=Δ := by
  apply general_bridge_raw_intrinsic_matrix 3 Δ (boundaryACol Δ t) boundaryBCol
  · rw [← boundary_matrix_eq_twoRow]; exact boundary_matrix_surjective Δ t
  · omega
  · rw [← boundary_matrix_eq_twoRow]; exact boundary_matrix_full_minor_cap Δ t ht hΔ
  · rw [← boundary_matrix_eq_twoRow]; exact boundary_matrix_full_minor_attained Δ t

theorem marginal_sub_smul {I A : Type*} [Fintype I] [DecidableEq A]
    (lab : I→A) (z z₀ : I→ℤ) (m : ℤ) (i : A) :
    marginal lab (z-m•z₀) i=marginal lab z i-m*marginal lab z₀ i := by
  exact congrFun (by rw [map_sub,map_smul] :
    (marginalLinear lab) (z-m•z₀)=(marginalLinear lab) z-m•(marginalLinear lab) z₀) i

/-- General scaling identity for all raw coordinates of an actual ternary
star bridge, derived from the exact full zero fibre and linear margins. -/
theorem raw_bridge_unit_scale_iff_general {J : Type*} [Fintype J] [DecidableEq J]
    (a b : J→ℕ) (r : J) (m : ℤ) (z z₀ : BridgeCells a b r→ℤ)
    (h₀ : bridgeTarget a b r 1 1 0 z₀) :
    rawBridgeMatrix a b r *ᵥ z=m • (rawBridgeMatrix a b r *ᵥ z₀) ↔ bridgeTarget a b r m m 0 z := by
  rw [← mulVec_smul,← sub_eq_zero,← mulVec_sub,rawBridge_zero_iff]
  have hs (v : TernaryVertices a b) :
      marginal (bridgeFirst a b r) (bridgeTable a b r m 0) v=
        m*marginal (bridgeFirst a b r) (bridgeTable a b r 1 0) v := by
    rw [bridge_baseline_scale]
    exact congrFun (map_smul (marginalLinear (bridgeFirst a b r)) m (bridgeTable a b r 1 0)) v
  have ht (v : TernaryVertices a b) :
      marginal (bridgeSecond a b r) (bridgeTable a b r m 0) v=
        m*marginal (bridgeSecond a b r) (bridgeTable a b r 1 0) v := by
    rw [bridge_baseline_scale]
    exact congrFun (map_smul (marginalLinear (bridgeSecond a b r)) m (bridgeTable a b r 1 0)) v
  constructor
  · intro h
    refine ⟨fun v=>?_,fun v=>?_,?_,?_⟩
    · have H := h.1 v
      rw [marginal_sub_smul,bridgeTable_zero,h₀.1 v] at H
      have Hz : marginal (bridgeFirst a b r) (0 : BridgeCells a b r→ℤ) v=0 := by simp [marginal]
      rw [Hz] at H
      rw [hs]; exact sub_eq_zero.mp H
    · have H := h.2.1 v
      rw [marginal_sub_smul,bridgeTable_zero,h₀.2.1 v] at H
      have Hz : marginal (bridgeSecond a b r) (0 : BridgeCells a b r→ℤ) v=0 := by simp [marginal]
      rw [Hz] at H
      rw [ht]; exact sub_eq_zero.mp H
    · have H := h.2.2.1
      rw [marginal_sub_smul,h₀.2.2.1] at H
      nlinarith
    · have H := h.2.2.2
      rw [marginal_sub_smul,h₀.2.2.2] at H
      nlinarith
  · intro h
    refine ⟨fun v=>?_,fun v=>?_,?_,?_⟩
    · rw [marginal_sub_smul,h.1 v,h₀.1 v,hs,bridgeTable_zero]
      simp [marginal]
    · rw [marginal_sub_smul,h.2.1 v,h₀.2.1 v,ht,bridgeTable_zero]
      simp [marginal]
    · rw [marginal_sub_smul,h.2.2.1,h₀.2.2.1]; ring
    · rw [marginal_sub_smul,h.2.2.2,h₀.2.2.2]; ring



/-- The original boundary unit target scaling is an instance of the full
raw arbitrary bridge scaling theorem. -/
theorem rawBridge_target_scale_iff (Δ t : ℕ) (m : ℤ)
    (z z₀ : SharpBridgeCells Δ t→ℤ)
    (h₀ : bridgeTarget (boundaryACol Δ t) boundaryBCol 0 1 1 0 z₀) :
    rawBridgeMatrix (boundaryACol Δ t) boundaryBCol 0 *ᵥ z=
      m • (rawBridgeMatrix (boundaryACol Δ t) boundaryBCol 0 *ᵥ z₀) ↔
    bridgeTarget (boundaryACol Δ t) boundaryBCol 0 m m 0 z :=
  raw_bridge_unit_scale_iff_general _ _ _ m z z₀ h₀

/-- Every positive bounded integer scale supplies an actual real unit-box
witness by exact normalization, for the very same full-lattice matrix. -/
theorem real_unit_box_from_positive_scale {I R : Type*} [Fintype I]
    (D : Matrix R I ℤ) (y : R→ℤ) (m : ℤ) (hm : 0<m)
    (z : I→ℤ) (hz : ∀ i,0≤z i ∧ z i≤m) (he : D *ᵥ z=m • y) :
    ∃ x : I→ℝ,(∀ i,0≤x i ∧ x i≤1) ∧
      D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)) := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  let zr : I→ℝ := fun i=>(z i:ℝ)
  have H : D.map (Int.castRingHom ℝ) *ᵥ zr=(m:ℝ) • (fun i=>(y i:ℝ)) := by
    funext i
    have H₁ := congrArg (fun j : ℤ=>(j:ℝ)) (congrFun he i)
    change (Int.castRingHom ℝ) ((D *ᵥ z) i)=((m • y) i:ℝ) at H₁
    rw [RingHom.map_mulVec (Int.castRingHom ℝ) D z i] at H₁
    simpa [zr,Function.comp_def] using H₁
  refine ⟨(m:ℝ)⁻¹ • zr,fun i=>?_,?_⟩
  · change 0≤(m:ℝ)⁻¹*(z i:ℝ) ∧ (m:ℝ)⁻¹*(z i:ℝ)≤1
    rw [← div_eq_inv_mul]
    have h₀ : (0:ℝ)≤z i := by exact_mod_cast (hz i).1
    have h₁ : (z i:ℝ)≤m := by exact_mod_cast (hz i).2
    exact ⟨div_nonneg h₀ hmR.le,(div_le_one hmR).mpr h₁⟩
  · rw [mulVec_smul,H,smul_smul,inv_mul_cancel₀ hmR.ne',one_smul]

/-- A full genuine connected categorical ternary example at every Delta,t:
own image lattice, exact raw determinant Delta, a positive signed target,
and all nonnegative feasible scales characterized by the sharp coin law. -/
theorem sharp_ternary_bridge_categorical (Δ t : ℕ) (ht : 1≤t) (hΔ : t≤Δ) :
    ∃ (s : ℕ) (e : Coord s 3≃SharpBridgeCells Δ t)
      (D : Matrix (Fin s) (Coord s 3) ℤ) (z₀ : SharpBridgeCells Δ t→ℤ),
      Function.Surjective D.mulVec ∧
      (∀ z w : Coord s 3→ℤ,D *ᵥ z=D *ᵥ w ↔ rawBridgeMatrix (boundaryACol Δ t) boundaryBCol 0 *ᵥ (z∘e.symm)=
        rawBridgeMatrix (boundaryACol Δ t) boundaryBCol 0 *ᵥ (w∘e.symm)) ∧
      (∀ f : Fin s→Coord s 3,(Matrix.of (fun i j=>D i (f j)) :
        Matrix (Fin s) (Fin s) ℤ).det.natAbs≤Δ) ∧
      (∃ f : Fin s→Coord s 3,(Matrix.of (fun i j=>D i (f j)) :
        Matrix (Fin s) (Fin s) ℤ).det.natAbs=Δ) ∧
      (∀ v,0<(rawBridgeMatrix (boundaryACol Δ t) boundaryBCol 0 *ᵥ z₀) v) ∧
      (∀ p q : SharpBridgeCells Δ t, Relation.ReflTransGen (bridgeTwoLink (boundaryACol Δ t) boundaryBCol 0) p q) ∧
      (∃ x : Coord s 3→ℝ,(∀ i,0≤x i ∧ x i≤1) ∧
        D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>( (D *ᵥ (z₀∘e)) i:ℝ))) ∧
      (∀ m : ℤ,0≤m→
        ((∃ z : Coord s 3→ℤ,(∀ i,0≤z i ∧ z i≤m) ∧ D *ᵥ z=m • (D *ᵥ (z₀∘e))) ↔
        ∃ q u v : ℤ,0≤q ∧ 0≤u ∧ 0≤v ∧ m=(t:ℤ)*q ∧
          (boundaryA Δ t:ℤ)*u+(boundaryB Δ t:ℤ)*v=q)) := by
  obtain ⟨s,e,D,hs,he,hc,ha⟩ := sharp_bridge_raw_intrinsic_matrix Δ t ht hΔ
  obtain ⟨z₀,h₀⟩ := bridge_boundary_signed_target Δ t
  obtain ⟨hp₁,hp₂,hp₃⟩ := bridge_boundary_owner_positive Δ t z₀ h₀
  have scale (m : ℤ) (hm : 0≤m) :
      ((∃ z : Coord s 3→ℤ,(∀ i,0≤z i ∧ z i≤m) ∧ D *ᵥ z=m • (D *ᵥ (z₀∘e))) ↔
      ∃ q u v : ℤ,0≤q ∧ 0≤u ∧ 0≤v ∧ m=(t:ℤ)*q ∧
        (boundaryA Δ t:ℤ)*u+(boundaryB Δ t:ℤ)*v=q) := by
    rw [← boundary_scale_period_coin_iff Δ t ht hΔ m hm,← bridge_boundary_actual_iff Δ t m hm]
    have H (z : Coord s 3→ℤ) :
        D *ᵥ z=m • (D *ᵥ (z₀∘e)) ↔ bridgeTarget (boundaryACol Δ t) boundaryBCol 0 m m 0 (z∘e.symm) := by
      rw [← mulVec_smul,he,← rawBridge_target_scale_iff Δ t m _ z₀ h₀,← mulVec_smul]
      have H₀ : (m • (z₀∘e))∘e.symm=m • z₀ := by
        funext p; simp
      rw [H₀]
    constructor
    · rintro ⟨z,hz,heq⟩
      exact ⟨z∘e.symm,(H z).mp heq,fun p=>(hz (e.symm p)).1⟩
    · rintro ⟨z,hz,hpos⟩
      have hcap := bridge_nonnegative_cap _ _ _ _ _ _ z hz hpos
      have H₀ : (z∘e)∘e.symm=z := by funext p; simp
      refine ⟨z∘e,fun i=>⟨hpos _,hcap _⟩,(H _).mpr ?_⟩
      rwa [H₀]

  refine ⟨s,e,D,z₀,hs,he,hc,ha,?_,bridge_first_two_connected _ _ _,?_,scale⟩
  · intro v
    rcases v with v|v
    · rw [rawBridge_first]; exact hp₁ v
    · rcases v with v|v
      · rw [rawBridge_second]; exact hp₂ v
      · rw [rawBridge_third]; exact hp₃ v

  · let m : ℤ := (t:ℤ)*(boundaryA Δ t:ℤ)
    have hA := (boundary_coeff_bounds Δ t ht hΔ).2.1
    have htZ : (0:ℤ)<t := by exact_mod_cast (show 0<t by omega)
    have hAZ : (0:ℤ)<boundaryA Δ t := by exact_mod_cast (show 0<boundaryA Δ t by omega)
    have hm : 0<m := mul_pos htZ hAZ
    obtain ⟨z,hz,hze⟩ := (scale m hm.le).mpr ⟨_,1,0,hAZ.le,by norm_num,by norm_num,rfl,by ring⟩
    exact real_unit_box_from_positive_scale D _ m hm z hz hze

#print axioms real_unit_box_from_positive_scale
#print axioms rawBridge_target_scale_iff
#print axioms sharp_ternary_bridge_categorical

#print axioms general_bridge_raw_intrinsic_matrix
#print axioms generalBridgeKernelEquiv
#print axioms raw_bridge_unit_scale_iff_general
#print axioms rawBridge_zero_iff
#print axioms sharpBridgeZero_signed
#print axioms sharpBridgeKernelEquiv
#print axioms sharp_bridge_raw_intrinsic_matrix
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalTernaryBridgeDeterminants
