/- GID: D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants
   mirror-E: none(waiver:complementary-minor-transfer)
   anchors: []
   utility: none
   digest: Exact complementary determinant identity and reverse full minor transfer. -/
import D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
import D5.S3.Combinatorics.Probability.CategoricalSharpConductor

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalComplementaryDeterminants
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
open D5.S3.Combinatorics.Probability.CategoricalSharpConductor
open D5.S3.Combinatorics.Probability.CategoricalCycleConductor (LocalCell localTable)
variable {r k : ℕ}

/-- Complementary determinant cap also transports in the reverse direction.
This is a theorem about the actual integral matrix, not its rational row
normalization. -/
theorem kernel_full_minor_cap_reverse
    (D : Matrix (Fin r) (Coord r k) ℤ)
    (U S : Matrix (Coord r k) (Coord r k) ℤ) (hUS : U*S=1)
    (hDU : D*U=leftProjection) (Δ : ℕ)
    (hG : ∀ f : Fin k→Coord r k,(Matrix.of (fun i j=>kernelRows U (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤Δ) :
    ∀ g : Fin r→Coord r k,(Matrix.of (fun i j=>D i (g j)) :
      Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ := by
  classical
  intro g
  by_cases hg : Function.Injective g
  · let q : Fin r→Coord k r := fun j=>Equiv.sumComm _ _ (g j)
    have hq : Function.Injective q := fun i j h=>hg ((Equiv.sumComm _ _).injective h)
    obtain ⟨e',he'⟩ := complete_right_coordinate_selection q hq
    let e : Coord r k≃Coord r k :=
      (Equiv.sumComm _ _).trans (e'.trans (Equiv.sumComm _ _))
    have he : ∀ j,e (Sum.inl j)=g j := by
      intro j
      change Equiv.sumComm _ _ (e' (Sum.inr j))=g j
      rw [he' j]
      simp [q]
    have H := complementary_minor_exact D U S hUS hDU e
    simp_rw [he] at H
    rw [← H]
    exact hG _
  · unfold Function.Injective at hg
    push Not at hg
    obtain ⟨i,j,hij,hne⟩ := hg
    have H : (Matrix.of (fun i j=>D i (g j)) : Matrix (Fin r) (Fin r) ℤ).det=0 :=
      Matrix.det_zero_of_column_eq hne (fun t=>by simp [hij])
    rw [H]; exact Nat.zero_le _


/-- Literal kernel matrix as the right block of an integral split. -/
def kernelMat (U : Matrix (Coord r k) (Coord r k) ℤ) :
    Matrix (Coord r k) (Fin k) ℤ := Matrix.of (kernelRows U)

def kernelLeft (S : Matrix (Coord r k) (Coord r k) ℤ) :
    Matrix (Fin k) (Coord r k) ℤ := Matrix.of (fun j i=>S (Sum.inr j) i)

theorem kernel_left_inverse (U S : Matrix (Coord r k) (Coord r k) ℤ) (hSU : S*U=1) :
    kernelLeft S * kernelMat U=1 := by
  ext i j
  have H := congrFun (congrFun hSU (Sum.inr i)) (Sum.inr j)
  simpa [kernelLeft,kernelMat,kernelRows,Matrix.mul_apply,Matrix.one_apply] using H

theorem kernel_mat_injective (U S : Matrix (Coord r k) (Coord r k) ℤ) (hSU : S*U=1) :
    Function.Injective (kernelMat U).mulVec := by
  intro x y h
  have H := congrArg (kernelLeft S).mulVec h
  simpa only [mulVec_mulVec,kernel_left_inverse U S hSU,one_mulVec] using H

/-- Exact integral chart for every true kernel vector. -/
theorem integer_kernel_chart
    (D : Matrix (Fin r) (Coord r k) ℤ)
    (U S : Matrix (Coord r k) (Coord r k) ℤ) (hUS : U*S=1)
    (hDU : D*U=leftProjection) (z : Coord r k→ℤ) (hz : D *ᵥ z=0) :
    ∃ q : Fin k→ℤ,kernelMat U *ᵥ q=z := by
  let t := S *ᵥ z
  have ht : U *ᵥ t=z := by dsimp [t]; rw [mulVec_mulVec,hUS,one_mulVec]
  have hleft : leftProjection *ᵥ t=0 := by rw [← hDU,← mulVec_mulVec,ht,hz]
  have hzero (i : Fin r) : t (Sum.inl i)=0 := by
    have H := congrFun hleft i
    simpa [leftProjection,mulVec,dotProduct,Finset.sum_ite_eq'] using H
  let q : Fin k→ℤ := fun i=>t (Sum.inr i)
  refine ⟨q,?_⟩
  rw [← ht]
  funext i
  simp [kernelMat,kernelRows,mulVec,dotProduct,Fintype.sum_sum_type,hzero,q]

variable {s : ℕ}

/-- Signed pullback of the source kernel basis. -/
def signedKernelPullback
    (U : Matrix (Coord s k) (Coord s k) ℤ)
    (π : Coord r k→Coord s k) (σ : Coord r k→ℤ) :
    Matrix (Coord r k) (Fin k) ℤ := Matrix.of (fun i j=>σ i*kernelRows U (π i) j)

theorem signed_kernel_pullback_injective
    (U S : Matrix (Coord s k) (Coord s k) ℤ) (hSU : S*U=1)
    (π : Coord r k→Coord s k) (hπ : Function.Surjective π)
    (σ : Coord r k→ℤ) (hσ : ∀ i,σ i≠0) :
    Function.Injective (signedKernelPullback U π σ).mulVec := by
  intro x y h
  apply kernel_mat_injective U S hSU
  funext j
  obtain ⟨i,hi⟩ := hπ j
  have H := congrFun h i
  have H' : σ i*((kernelMat U *ᵥ x) j)=σ i*((kernelMat U *ᵥ y) j) := by
    simp only [signedKernelPullback,mulVec,dotProduct,Matrix.of_apply,mul_assoc,← Finset.mul_sum] at H
    simpa [kernelMat,hi,mulVec,dotProduct] using H
  exact mul_left_cancel₀ (hσ i) H'

/-- A bijective signed-copy description of integral kernels forces their
actual split bases to differ by a unimodular kernel-coordinate matrix. -/
theorem signed_kernel_basis_change
    (DA : Matrix (Fin r) (Coord r k) ℤ) (UA SA : Matrix (Coord r k) (Coord r k) ℤ)
    (DB : Matrix (Fin s) (Coord s k) ℤ) (UB SB : Matrix (Coord s k) (Coord s k) ℤ)
    (hAUS : UA*SA=1) (hADU : DA*UA=leftProjection)
    (hBUS : UB*SB=1) (hBSU : SB*UB=1) (hBDU : DB*UB=leftProjection)
    (π : Coord r k→Coord s k) (hπ : Function.Surjective π)
    (σ : Coord r k→ℤ) (hσ : ∀ i,σ i≠0)
    (hker : ∀ z : Coord r k→ℤ,DA *ᵥ z=0 ↔
      ∃ w : Coord s k→ℤ, DB *ᵥ w=0 ∧ ∀ i,z i=σ i*w (π i)) :
    ∃ M N : Matrix (Fin k) (Fin k) ℤ,M*N=1 ∧
      kernelMat UA=signedKernelPullback UB π σ * M := by
  have hAcol (j : Fin k) : DA *ᵥ (fun i=>kernelRows UA i j)=0 := by
    funext i
    have H := congrFun (congrFun (kernel_rows_annihilate DA UA hADU) i) j
    simpa [Matrix.mul_apply,mulVec,dotProduct] using H
  have hBcol (j : Fin k) : DB *ᵥ (fun i=>kernelRows UB i j)=0 := by
    funext i
    have H := congrFun (congrFun (kernel_rows_annihilate DB UB hBDU) i) j
    simpa [Matrix.mul_apply,mulVec,dotProduct] using H
  choose w hw0 hw using fun j=>(hker (fun i=>kernelRows UA i j)).mp (hAcol j)
  choose m hm using fun j=>integer_kernel_chart DB UB SB hBUS hBDU (w j) (hw0 j)
  let M : Matrix (Fin k) (Fin k) ℤ := Matrix.of (fun i j=>m j i)
  let P := signedKernelPullback UB π σ
  have hM : kernelMat UA=P*M := by
    ext i j
    have H := hw j i
    rw [← congrFun (hm j) (π i)] at H
    simpa [P,signedKernelPullback,M,kernelMat,Matrix.mul_apply,mulVec,dotProduct,mul_assoc,← Finset.mul_sum] using H
  have hPcol (j : Fin k) : DA *ᵥ (fun i=>P i j)=0 := by
    apply (hker _).mpr
    exact ⟨fun i=>kernelRows UB i j,hBcol j,fun i=>rfl⟩
  choose n hn using fun j=>integer_kernel_chart DA UA SA hAUS hADU _ (hPcol j)
  let N : Matrix (Fin k) (Fin k) ℤ := Matrix.of (fun i j=>n j i)
  have hN : P=kernelMat UA*N := by
    ext i j
    have H := congrFun (hn j) i
    simpa [N,Matrix.mul_apply,mulVec,dotProduct] using H.symm
  have hPN : P*(M*N)=P := by rw [← Matrix.mul_assoc,← hM,← hN]
  have hMN : M*N=1 := by
    ext i j
    have Hj : P *ᵥ (fun l=>(M*N) l j)=P *ᵥ (fun l=>(1 : Matrix (Fin k) (Fin k) ℤ) l j) := by
      funext l
      have H := congrFun (congrFun hPN l) j
      have H' := congrFun (congrFun (Matrix.mul_one P) l) j
      simpa [Matrix.mul_apply,mulVec,dotProduct] using H.trans H'.symm
    exact congrFun (signed_kernel_pullback_injective UB SB hBSU π hπ σ hσ Hj) i
  exact ⟨M,N,hMN,hM⟩

/-- All full kernel minors are unchanged up to absolute values by an
integral signed-copy basis description. -/
theorem signed_kernel_minor_exact
    (UA : Matrix (Coord r k) (Coord r k) ℤ) (UB : Matrix (Coord s k) (Coord s k) ℤ)
    (π : Coord r k→Coord s k) (σ : Coord r k→ℤ)
    (hσ : ∀ i,(σ i).natAbs=1)
    (M N : Matrix (Fin k) (Fin k) ℤ) (hMN : M*N=1)
    (hM : kernelMat UA=signedKernelPullback UB π σ * M) :
    ∀ f : Fin k→Coord r k, (Matrix.of (fun i j=>kernelRows UA (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs=
      (Matrix.of (fun i j=>kernelRows UB (π (f i)) j) : Matrix (Fin k) (Fin k) ℤ).det.natAbs := by
  classical
  intro f
  let G : Matrix (Fin k) (Fin k) ℤ := Matrix.of (fun i j=>kernelRows UB (π (f i)) j)
  let T := Matrix.diagonal (fun i=>σ (f i))
  have H : (Matrix.of (fun i j=>kernelRows UA (f i) j) : Matrix (Fin k) (Fin k) ℤ)=T*G*M := by
    ext i j
    have HH := congrFun (congrFun hM (f i)) j
    simpa [kernelMat,signedKernelPullback,Matrix.mul_apply,T,G,Matrix.diagonal,Finset.sum_ite_eq'] using HH
  have hm : M.det.natAbs=1 := by
    have HH : M.det.natAbs*N.det.natAbs=1 := by rw [← Int.natAbs_mul,←det_mul,hMN,det_one]; rfl
    exact Nat.dvd_one.mp ⟨_,HH.symm⟩
  have ht : T.det.natAbs=1 := by
    change (Matrix.diagonal (fun i=>σ (f i))).det.natAbs=1
    rw [Matrix.det_diagonal]
    change Int.natAbsHom (∏ i,σ (f i))=1
    rw [map_prod]
    simp [hσ,Int.natAbsHom]
  rw [H,det_mul,det_mul,Int.natAbs_mul,Int.natAbs_mul,hm,ht,one_mul,mul_one]


/-- If a second genuine surjective matrix has exactly the signed-copy kernel
of the first, its full determinant cap is the same. -/
theorem signed_kernel_full_minor_cap_transfer
    (DA : Matrix (Fin r) (Coord r k) ℤ) (hA : Function.Surjective DA.mulVec)
    (DB : Matrix (Fin s) (Coord s k) ℤ) (hB : Function.Surjective DB.mulVec)
    (π : Coord r k→Coord s k) (hπ : Function.Surjective π)
    (σ : Coord r k→ℤ) (hσ : ∀ i,(σ i).natAbs=1)
    (hker : ∀ z : Coord r k→ℤ,DA *ᵥ z=0 ↔
      ∃ w : Coord s k→ℤ, DB *ᵥ w=0 ∧ ∀ i,z i=σ i*w (π i))
    (Δ : ℕ) (hDB : ∀ f : Fin s→Coord s k,(Matrix.of (fun i j=>DB i (f j)) :
      Matrix (Fin s) (Fin s) ℤ).det.natAbs≤Δ) :
    ∀ f : Fin r→Coord r k,(Matrix.of (fun i j=>DA i (f j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ := by
  obtain ⟨UA,SA,hAUS,hASU,hADU⟩ := own_lattice_split_matrix DA hA
  obtain ⟨UB,SB,hBUS,hBSU,hBDU⟩ := own_lattice_split_matrix DB hB
  have hσ₀ (i : Coord r k) : σ i≠0 := by intro H; have hh := hσ i; simpa [H] using hh
  obtain ⟨M,N,hMN,hM⟩ := signed_kernel_basis_change DA UA SA DB UB SB hAUS hADU hBUS hBSU hBDU
    π hπ σ hσ₀ hker
  have hGB := kernel_complementary_full_minor_bound DB UB SB hBUS hBDU Δ hDB
  apply kernel_full_minor_cap_reverse DA UA SA hAUS hADU Δ
  intro f
  rw [signed_kernel_minor_exact UA UB π σ hσ M N hMN hM f]
  exact hGB (π∘f)

/-- Any positive attained full determinant of the source is attained on
the destination: select its complementary kernel rows, lift those through
the surjective copy map, then take the complementary destination columns. -/
theorem signed_kernel_full_minor_attainment_transfer
    (DA : Matrix (Fin r) (Coord r k) ℤ) (hA : Function.Surjective DA.mulVec)
    (DB : Matrix (Fin s) (Coord s k) ℤ) (hB : Function.Surjective DB.mulVec)
    (π : Coord r k→Coord s k) (hπ : Function.Surjective π)
    (σ : Coord r k→ℤ) (hσ : ∀ i,(σ i).natAbs=1)
    (hker : ∀ z : Coord r k→ℤ,DA *ᵥ z=0 ↔
      ∃ w : Coord s k→ℤ, DB *ᵥ w=0 ∧ ∀ i,z i=σ i*w (π i))
    (Δ : ℕ) (hΔ : 0<Δ) (hDB : ∃ f : Fin s→Coord s k,(Matrix.of (fun i j=>DB i (f j)) :
      Matrix (Fin s) (Fin s) ℤ).det.natAbs=Δ) :
    ∃ f : Fin r→Coord r k,(Matrix.of (fun i j=>DA i (f j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs=Δ := by
  classical
  obtain ⟨UA,SA,hAUS,hASU,hADU⟩ := own_lattice_split_matrix DA hA
  obtain ⟨UB,SB,hBUS,hBSU,hBDU⟩ := own_lattice_split_matrix DB hB
  have hσ₀ (i : Coord r k) : σ i≠0 := by intro H; have hh := hσ i; simpa [H] using hh
  obtain ⟨M,N,hMN,hM⟩ := signed_kernel_basis_change DA UA SA DB UB SB hAUS hADU hBUS hBSU hBDU
    π hπ σ hσ₀ hker
  obtain ⟨g,hg⟩ := hDB
  have hgi : Function.Injective g := by
    by_contra H
    unfold Function.Injective at H
    push Not at H
    obtain ⟨i,j,hij,hne⟩ := H
    have H0 : (Matrix.of (fun i j=>DB i (g j)) : Matrix (Fin s) (Fin s) ℤ).det=0 :=
      Matrix.det_zero_of_column_eq hne (fun t=>by simp [hij])
    rw [H0] at hg
    omega
  let q : Fin s→Coord k s := fun j=>Equiv.sumComm _ _ (g j)
  have hq : Function.Injective q := fun i j h=>hgi ((Equiv.sumComm _ _).injective h)
  obtain ⟨e',he'⟩ := complete_right_coordinate_selection q hq
  let eB : Coord s k≃Coord s k := (Equiv.sumComm _ _).trans (e'.trans (Equiv.sumComm _ _))
  have heB : ∀ j,eB (Sum.inl j)=g j := by
    intro j
    change Equiv.sumComm _ _ (e' (Sum.inr j))=g j
    rw [he' j]
    simp [q]
  have hGB := complementary_minor_exact DB UB SB hBUS hBDU eB
  simp_rw [heB,hg] at hGB
  choose f hf using fun i : Fin k=>hπ (eB (Sum.inr i))
  have hfi : Function.Injective f := fun i j h=>Sum.inr.inj (eB.injective (by rw [←hf i,←hf j,h]))
  obtain ⟨eA,heA⟩ := complete_right_coordinate_selection f hfi
  have hGA := signed_kernel_minor_exact UA UB π σ hσ M N hMN hM f
  simp_rw [hf,hGB] at hGA
  refine ⟨fun j=>eA (Sum.inl j),?_⟩
  rw [← complementary_minor_exact DA UA SA hAUS hADU eA]
  simpa only [heA] using hGA

/-- Exact literal multicycle zero fibre is the signed repetition of the sharp
coin row kernel. This is independent of any coordinate choice on the full
categorical image lattice. -/
theorem multi_zero_fibre_signed_copy (a k : ℕ) (ha : 1≤a) (z : MultiCells a k→ℤ) :
    multiTarget a k 0 0 z ↔
    ∃ t : Columns k→ℤ,sharpRow a k *ᵥ t=0 ∧
      ∀ p,z p=(if multiBinary a k p then 1 else -1)*t p.1 := by
  constructor
  · intro h
    let t : Columns k→ℤ := fun i=>z ⟨i,(0,0,true)⟩
    have H : z=multiTable a k 0 t := multi_target_repr a k 0 0 z h
    refine ⟨t,?_,?_⟩
    · funext i
      have hi : i=0 := Subsingleton.elim _ _
      rw [hi,← multi_binary_table a k ha 0 t,← H]
      exact h.2.2
    · intro p
      rw [H]
      rcases p with ⟨i,j,l,b⟩
      cases b <;> simp [multiTable,localTable,multiBinary]
  · rintro ⟨t,ht,h⟩
    have H : z=multiTable a k 0 t := by
      funext p
      rw [h]
      rcases p with ⟨i,j,l,b⟩
      cases b <;> simp [multiTable,localTable,multiBinary]
    rw [H]
    have HH := multi_target_table a k ha 0 t
    simpa only [congrFun ht 0,Pi.zero_apply] using HH

/-- Every genuine surjective coordinate representation of the actual
connected categorical image lattice (with the displayed complementary
nullity) has the same full determinant bound as the intrinsic coin row.
The zero-fibre premise states exactly that the coordinates capture all
literal categorical margins, including the determined default. -/
theorem multi_intrinsic_full_minor_exact
    (a k r : ℕ) (ha : 1≤a)
    (eA : Coord r (k+1)≃MultiCells a k)
    (DA : Matrix (Fin r) (Coord r (k+1)) ℤ) (hA : Function.Surjective DA.mulVec)
    (hactual : ∀ z : Coord r (k+1)→ℤ,DA *ᵥ z=0 ↔ multiTarget a k 0 0 (z∘eA.symm)) :
    (∀ f : Fin r→Coord r (k+1),(Matrix.of (fun i j=>DA i (f j)) :
      Matrix (Fin r) (Fin r) ℤ).det.natAbs≤a+1) ∧
    (∃ f : Fin r→Coord r (k+1),(Matrix.of (fun i j=>DA i (f j)) :
      Matrix (Fin r) (Fin r) ℤ).det.natAbs=a+1) := by
  classical
  let eB : Coord 1 (k+1)≃Columns k := Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let DB : Matrix (Fin 1) (Coord 1 (k+1)) ℤ := Matrix.of (fun i j=>sharpRow a k i (eB j))
  have hB : Function.Surjective DB.mulVec := by
    intro y
    obtain ⟨t,ht⟩ := sharpRow_surjective a k y
    refine ⟨t∘eB,?_⟩
    funext i
    rw [← congrFun ht i]
    change (∑ j,sharpRow a k i (eB j)*t (eB j))=∑ j,sharpRow a k i j*t j
    exact eB.sum_comp (fun j=>sharpRow a k i j*t j)
  let π : Coord r (k+1)→Coord 1 (k+1) := fun i=>eB.symm (eA i).1
  have hπ : Function.Surjective π := by
    intro j
    exact ⟨eA.symm ⟨eB j,(0,0,true)⟩,by simp [π]⟩
  let σ : Coord r (k+1)→ℤ := fun i=>if multiBinary a k (eA i) then 1 else -1
  have hσ : ∀ i,(σ i).natAbs=1 := by intro i; by_cases h : multiBinary a k (eA i)=true <;> simp [σ,h]
  have hker (z : Coord r (k+1)→ℤ) : DA *ᵥ z=0 ↔
      ∃ w : Coord 1 (k+1)→ℤ,DB *ᵥ w=0 ∧ ∀ i,z i=σ i*w (π i) := by
    rw [hactual,multi_zero_fibre_signed_copy a k ha]
    constructor
    · rintro ⟨t,ht,he⟩
      refine ⟨t∘eB,?_,?_⟩
      · funext i
        have H := congrFun ht i
        rw [← H]
        change (∑ j,sharpRow a k i (eB j)*t (eB j))=∑ j,sharpRow a k i j*t j
        exact eB.sum_comp (fun j=>sharpRow a k i j*t j)
      · intro i
        simpa [π,σ] using he (eA i)
    · rintro ⟨w,hw,he⟩
      refine ⟨w∘eB.symm,?_,?_⟩
      · funext i
        have H := congrFun hw i
        rw [← H]
        change (∑ j,sharpRow a k i j*w (eB.symm j))=∑ j,sharpRow a k i (eB j)*w j
        calc
          _ = ∑ j,sharpRow a k i (eB j)*w (eB.symm (eB j)) :=
            (eB.sum_comp (fun j=>sharpRow a k i j*w (eB.symm j))).symm
          _ = _ := by simp
      · intro p; simpa [π,σ] using he (eA.symm p)
  refine ⟨signed_kernel_full_minor_cap_transfer DA hA DB hB π hπ σ hσ hker (a+1)
    (fun f=>sharpRow_full_minor_cap a k (eB∘f)),?_⟩
  apply signed_kernel_full_minor_attainment_transfer DA hA DB hB π hπ σ hσ hker (a+1) (by omega)
  refine ⟨fun _=>eB.symm none,?_⟩
  simpa [DB] using sharpRow_exact_minor a k


open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
open D5.S3.Combinatorics.Probability.CategoricalCycleConductor (LocalCell localTable)

def marginalLinear {I T : Type*} [Fintype I] [DecidableEq T] (lab : I→T) :
    (I→ℤ)→ₗ[ℤ](T→ℤ) where
  toFun := marginal lab
  map_add' x y := by
    funext v
    change marginal lab (x+y) v=marginal lab x v+marginal lab y v
    unfold marginal
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : lab i=v <;> simp [h]
  map_smul' c x := by
    funext v
    change marginal lab (c • x) v=c*marginal lab x v
    unfold marginal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : lab i=v <;> simp [h]

abbrev MultiOwnerLabels (a k : ℕ) := MultiVertices a k ⊕ (MultiVertices a k ⊕ Bool)

/-- The full original literal categorical marginal map, not just a reduced
coin readout. Its integer range is the actual image lattice. -/
def fullMultiMarginalMap (a k : ℕ) :
    (MultiCells a k→ℤ)→ₗ[ℤ](MultiOwnerLabels a k→ℤ) where
  toFun x := Sum.elim (marginal (multiFirst a k) x)
    (Sum.elim (marginal (multiSecond a k) x) (marginal (multiBinary a k) x))
  map_add' x y := by
    funext i
    rcases i with i|i
    · exact congrFun (map_add (marginalLinear (multiFirst a k)) x y) i
    · rcases i with i|i
      · exact congrFun (map_add (marginalLinear (multiSecond a k)) x y) i
      · exact congrFun (map_add (marginalLinear (multiBinary a k)) x y) i
  map_smul' c x := by
    funext i
    rcases i with i|i
    · exact congrFun (map_smul (marginalLinear (multiFirst a k)) c x) i
    · rcases i with i|i
      · exact congrFun (map_smul (marginalLinear (multiSecond a k)) c x) i
      · exact congrFun (map_smul (marginalLinear (multiBinary a k)) c x) i

theorem fullMultiMarginal_zero_iff (a k : ℕ) (ha : 1≤a) (z : MultiCells a k→ℤ) :
    fullMultiMarginalMap a k z=0 ↔ multiTarget a k 0 0 z := by
  constructor
  · intro h
    exact ⟨fun v=>congrFun h (Sum.inl v),fun v=>congrFun h (Sum.inr (Sum.inl v)),
      congrFun h (Sum.inr (Sum.inr true))⟩
  · intro h
    funext i
    rcases i with i|i
    · exact h.1 i
    · rcases i with i|i
      · exact h.2.1 i
      · cases i
        · change marginal (multiBinary a k) z false=0
          simpa using multi_default_margin a k ha 0 0 z h
        · exact h.2.2

/-- The actual signed-copy kernel is integrally linearly equivalent to the
coin-row kernel, giving the true original nullity. -/
def multiKernelEquiv (a k : ℕ) (ha : 1≤a) :
    (fullMultiMarginalMap a k).ker ≃ₗ[ℤ] (sharpRow a k).mulVecLin.ker where
  toFun z := ⟨fun i=>z.1 ⟨i,(0,0,true)⟩,by
    obtain ⟨w,hw,he⟩ := (multi_zero_fibre_signed_copy a k ha z.1).mp
      ((fullMultiMarginal_zero_iff a k ha z.1).mp z.2)
    have H : (fun i=>z.1 ⟨i,(0,0,true)⟩)=w := by
      funext i; simpa [multiBinary] using he ⟨i,(0,0,true)⟩
    change sharpRow a k *ᵥ (fun i=>z.1 ⟨i,(0,0,true)⟩)=0
    rw [H]; exact hw⟩
  invFun t := ⟨multiTable a k 0 t.1,by
    apply (fullMultiMarginal_zero_iff a k ha _).mpr
    have H := multi_target_table a k ha 0 t.1
    have Ht : sharpRow a k *ᵥ t.1=0 := t.2
    simpa only [congrFun Ht 0,Pi.zero_apply] using H⟩
  left_inv z := by
    apply Subtype.ext
    have H := multi_target_repr a k 0 0 z.1 ((fullMultiMarginal_zero_iff a k ha z.1).mp z.2)
    exact H.symm
  right_inv t := by
    apply Subtype.ext
    funext i
    simp [multiTable,localTable]
  map_add' z w := by apply Subtype.ext; rfl
  map_smul' c z := by apply Subtype.ext; rfl

theorem multi_actual_nullity (a k : ℕ) (ha : 1≤a) :
    Module.finrank ℤ (fullMultiMarginalMap a k).ker=k+1 := by
  rw [(multiKernelEquiv a k ha).finrank_eq]
  let F := (sharpRow a k).mulVecLin
  have hf : Function.Surjective F := sharpRow_surjective a k
  have hr : F.range=⊤ := LinearMap.range_eq_top.mpr hf
  have H := F.finrank_range_add_finrank_ker
  rw [hr,finrank_top,Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card] at H
  have hc : Fintype.card (Columns k)=k+2 := by simp
  rw [hc] at H
  change Module.finrank ℤ F.ker=k+1
  omega

/-- Construct actual coordinates on the common categorical image lattice
using its free integral basis, with exact original nullity and maximal
full determinant. The coordinate kernel iff is proved rather than assumed. -/
theorem multi_actual_intrinsic_matrix (a k : ℕ) (ha : 1≤a) :
    ∃ (r : ℕ) (e : Coord r (k+1)≃MultiCells a k)
      (D : Matrix (Fin r) (Coord r (k+1)) ℤ),
      Function.Surjective D.mulVec ∧
      (∀ z : Coord r (k+1)→ℤ,D *ᵥ z=0 ↔ multiTarget a k 0 0 (z∘e.symm)) ∧
      (∀ f : Fin r→Coord r (k+1),(Matrix.of (fun i j=>D i (f j)) :
        Matrix (Fin r) (Fin r) ℤ).det.natAbs≤a+1) ∧
      (∃ f : Fin r→Coord r (k+1),(Matrix.of (fun i j=>D i (f j)) :
        Matrix (Fin r) (Fin r) ℤ).det.natAbs=a+1) := by
  classical
  let F := fullMultiMarginalMap a k
  let r := Module.finrank ℤ F.range
  have hcard : Fintype.card (MultiCells a k)=r+(k+1) := by
    have H := F.finrank_range_add_finrank_ker
    change r+Module.finrank ℤ (fullMultiMarginalMap a k).ker=_
      at H
    rw [multi_actual_nullity a k ha,Module.finrank_fintype_fun_eq_card] at H
    exact H.symm
  let e : Coord r (k+1)≃MultiCells a k := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let B := (Module.Free.chooseBasis ℤ F.range).reindex
    (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_chooseBasisIndex ℤ F.range).symm.trans (show Module.finrank ℤ F.range=r from rfl)))
  let L₀ : (Coord r (k+1)→ℤ)→ₗ[ℤ](MultiCells a k→ℤ) :=
    { toFun := fun z=>z∘e.symm
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let L := B.equivFun.toLinearMap.comp (F.rangeRestrict.comp L₀)
  let D := LinearMap.toMatrix' L
  have hD (z : Coord r (k+1)→ℤ) : D *ᵥ z=L z := LinearMap.toMatrix'_mulVec L z
  have hsurj : Function.Surjective D.mulVec := by
    intro y
    obtain ⟨x,hx⟩ := F.surjective_rangeRestrict (B.equivFun.symm y)
    refine ⟨x∘e,?_⟩
    rw [hD]
    have H : L₀ (x∘e)=x := by funext p; simp [L₀]
    change B.equivFun (F.rangeRestrict (L₀ (x∘e)))=y
    rw [H,hx]
    exact B.equivFun.apply_symm_apply y
  have hker (z : Coord r (k+1)→ℤ) : D *ᵥ z=0 ↔ multiTarget a k 0 0 (z∘e.symm) := by
    rw [hD,← fullMultiMarginal_zero_iff a k ha]
    change B.equivFun (F.rangeRestrict (z∘e.symm))=0 ↔ F (z∘e.symm)=0
    constructor
    · intro hh
      have H : F.rangeRestrict (z∘e.symm)=0 := B.equivFun.injective (by simpa using hh)
      exact congrArg Subtype.val H
    · intro hh
      have H : F.rangeRestrict (z∘e.symm)=0 := Subtype.ext hh
      simp [H]
  exact ⟨r,e,D,hsurj,hker,multi_intrinsic_full_minor_exact a k r ha e D hsurj hker⟩


/-- Intrinsic coordinates preserve equality of all literal categorical
margins, since their zero fibres agree and both maps are integral linear. -/
theorem multi_intrinsic_full_equality_iff (a k r : ℕ) (ha : 1≤a)
    (e : Coord r (k+1)≃MultiCells a k)
    (D : Matrix (Fin r) (Coord r (k+1)) ℤ)
    (hker : ∀ z : Coord r (k+1)→ℤ,D *ᵥ z=0 ↔ multiTarget a k 0 0 (z∘e.symm))
    (z w : Coord r (k+1)→ℤ) :
    D *ᵥ z=D *ᵥ w ↔ fullMultiMarginalMap a k (z∘e.symm)=fullMultiMarginalMap a k (w∘e.symm) := by
  have H := hker (z-w)
  rw [mulVec_sub,sub_eq_zero,← fullMultiMarginal_zero_iff a k ha] at H
  change _ ↔ fullMultiMarginalMap a k ((z∘e.symm)-(w∘e.symm))=0 at H
  rwa [map_sub,sub_eq_zero] at H

/-- Scaling of every uniform vertex target and the named binary target
also scales the entire original full marginal vector. -/
theorem multi_full_margin_scale (a k : ℕ) (ha : 1≤a)
    (z w : MultiCells a k→ℤ) (P n m : ℤ)
    (hz : multiTarget a k P n z) (hw : multiTarget a k (m*P) (m*n) w) :
    fullMultiMarginalMap a k w=m • fullMultiMarginalMap a k z := by
  funext i
  rcases i with i|i
  · change marginal (multiFirst a k) w i=m*marginal (multiFirst a k) z i
    rw [hw.1,hz.1]
  · rcases i with i|i
    · change marginal (multiSecond a k) w i=m*marginal (multiSecond a k) z i
      rw [hw.2.1,hz.2.1]
    · change marginal (multiBinary a k) w i=m*marginal (multiBinary a k) z i
      cases i
      · rw [multi_default_margin a k ha (m*P) (m*n) w hw,
            multi_default_margin a k ha P n z hz]
        ring
      · rw [hw.2.2,hz.2.2]

/-- Complete original categorical own-lattice sharp lower family:
connected literal margins, actual maximal full determinant, signed
integer target, strictly positive real witness in the unit box, and no
nonnegative integral table at the preceding positive scale. -/
theorem multi_connected_sharp_original (a k : ℕ) (ha : 2≤a) :
    ∃ (r : ℕ) (e : Coord r (k+1)≃MultiCells a k)
      (D : Matrix (Fin r) (Coord r (k+1)) ℤ) (z₀ : Coord r (k+1)→ℤ)
      (x : Coord r (k+1)→ℝ),
      Function.Surjective D.mulVec ∧
      (∀ z w : Coord r (k+1)→ℤ,D *ᵥ z=D *ᵥ w ↔
        fullMultiMarginalMap a k (z∘e.symm)=fullMultiMarginalMap a k (w∘e.symm)) ∧
      (∀ f : Fin r→Coord r (k+1),(Matrix.of (fun i j=>D i (f j)) :
        Matrix (Fin r) (Fin r) ℤ).det.natAbs≤a+1) ∧
      (∃ f : Fin r→Coord r (k+1),(Matrix.of (fun i j=>D i (f j)) :
        Matrix (Fin r) (Fin r) ℤ).det.natAbs=a+1) ∧
      D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>((D *ᵥ z₀) i:ℝ)) ∧
      (∀ i,0<x i ∧ x i<1) ∧
      (¬∃ z : Coord r (k+1)→ℤ,(∀ i,0≤z i) ∧
        D *ᵥ z=((a:ℤ)*((a:ℤ)-1)-1) • (D *ᵥ z₀)) := by
  obtain ⟨r,e,D,hD,hker,hcap,hatt⟩ := multi_actual_intrinsic_matrix a k (by omega)
  have hEq := multi_intrinsic_full_equality_iff a k r (by omega) e D hker
  obtain ⟨v,hv⟩ := multi_signed_target a k (by omega)
  obtain ⟨Q,hQ,w,hw,hpos⟩ := multi_positive_target_denominator a k ha
  let z₀ : Coord r (k+1)→ℤ := v∘e
  let u : Coord r (k+1)→ℤ := w∘e
  have hze : z₀∘e.symm=v := by funext p; simp [z₀]
  have hue : u∘e.symm=w := by funext p; simp [u]
  have H : D *ᵥ u=Q • (D *ᵥ z₀) := by
    rw [← Matrix.mulVec_smul]
    apply (hEq u (Q • z₀)).mpr
    rw [hue]
    have H' : (Q • z₀)∘e.symm=Q • v := by
      funext p; simp [z₀]
    rw [H',map_smul]
    exact multi_full_margin_scale a k (by omega) v w 1 1 Q hv (by simpa using hw)
  let x : Coord r (k+1)→ℝ := fun i=>(u i:ℝ)/(Q:ℝ)
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast (show 0<Q by omega)
  refine ⟨r,e,D,z₀,x,hD,hEq,hcap,hatt,?_,?_,?_⟩
  · funext i
    have Hi : (D *ᵥ u) i=Q*(D *ᵥ z₀) i := congrFun H i
    have HR : ((D *ᵥ u) i:ℝ)=(Q:ℝ)*((D *ᵥ z₀) i:ℝ) := by exact_mod_cast Hi
    change (∑ j,(D i j:ℝ)*((u j:ℝ)/(Q:ℝ)))=((D *ᵥ z₀) i:ℝ)
    rw [show (∑ j,(D i j:ℝ)*((u j:ℝ)/(Q:ℝ)))=
        (∑ j,(D i j:ℝ)*(u j:ℝ))/(Q:ℝ) by simp only [div_eq_mul_inv,mul_assoc,Finset.sum_mul]]
    have HH : (∑ j,(D i j:ℝ)*(u j:ℝ))=((D *ᵥ u) i:ℝ) := by simp [mulVec,dotProduct]
    rw [HH,HR]
    field_simp
  · intro i
    have hi := hpos (e i)
    have hp : 0<(u i:ℝ) := by dsimp [u]; exact_mod_cast hi.1
    have hp' : (u i:ℝ)<(Q:ℝ) := by dsimp [u]; exact_mod_cast hi.2
    exact ⟨div_pos hp hQ',(div_lt_one hQ').mpr hp'⟩
  · rintro ⟨z,hz,h⟩
    let m : ℤ := (a:ℤ)*((a:ℤ)-1)-1
    have h' : D *ᵥ z=D *ᵥ (m • z₀) := by rw [Matrix.mulVec_smul]; exact h
    have HH := (hEq z (m • z₀)).mp h'
    have H' : (m • z₀)∘e.symm=m • v := by funext p; simp [z₀]
    rw [H',map_smul] at HH
    have htarget : multiTarget a k m m (z∘e.symm) := by
      refine ⟨fun p=>?_,fun p=>?_,?_⟩
      · have T := congrFun HH (Sum.inl p)
        change marginal (multiFirst a k) (z∘e.symm) p=m*marginal (multiFirst a k) v p at T
        rwa [hv.1,mul_one] at T
      · have T := congrFun HH (Sum.inr (Sum.inl p))
        change marginal (multiSecond a k) (z∘e.symm) p=m*marginal (multiSecond a k) v p at T
        rwa [hv.2.1,mul_one] at T
      · have T := congrFun HH (Sum.inr (Sum.inr true))
        change marginal (multiBinary a k) (z∘e.symm) true=m*marginal (multiBinary a k) v true at T
        rwa [hv.2.2,mul_one] at T
    exact multi_actual_last_gap a k ha ⟨z∘e.symm,htarget,fun p=>hz (e.symm p)⟩


open D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor

/-- Full original connected categorical matrix sharp conductor, combining
the constructed normalized matrix and strict witness with the universal
actual box theorem, not just the reduced coin-row feasibility formula. -/
theorem multi_original_exact_conductor (a k : ℕ) (ha : 2≤a) :
    ∃ (r : ℕ) (e : Coord r (k+1)≃MultiCells a k)
      (D : Matrix (Fin r) (Coord r (k+1)) ℤ) (z₀ : Coord r (k+1)→ℤ),
      Function.Surjective D.mulVec ∧
      (∀ z w : Coord r (k+1)→ℤ,D *ᵥ z=D *ᵥ w ↔
        fullMultiMarginalMap a k (z∘e.symm)=fullMultiMarginalMap a k (w∘e.symm)) ∧
      (∀ f : Fin r→Coord r (k+1),(Matrix.of (fun i j=>D i (f j)) :
        Matrix (Fin r) (Fin r) ℤ).det.natAbs≤a+1) ∧
      (∃ f : Fin r→Coord r (k+1),(Matrix.of (fun i j=>D i (f j)) :
        Matrix (Fin r) (Fin r) ℤ).det.natAbs=a+1) ∧
      (∀ m : ℤ,(a:ℤ)*((a:ℤ)-1)≤m→
        ∃ z : Coord r (k+1)→ℤ,(∀ i,0≤z i ∧ z i≤m) ∧ D *ᵥ z=m • (D *ᵥ z₀)) ∧
      (¬∃ z : Coord r (k+1)→ℤ,(∀ i,0≤z i) ∧
        D *ᵥ z=((a:ℤ)*((a:ℤ)-1)-1) • (D *ᵥ z₀)) := by
  obtain ⟨r,e,D,z₀,x,hD,hEq,hcap,hatt,hX,hpos,hgap⟩ := multi_connected_sharp_original a k ha
  refine ⟨r,e,D,z₀,hD,hEq,hcap,hatt,?_,hgap⟩
  intro m hm
  have hA : (2:ℤ)≤a := by exact_mod_cast ha
  have hC : positiveConductor (a+1)≤m := by
    unfold positiveConductor
    simp only [Nat.cast_add,Nat.cast_one]
    apply max_le <;> nlinarith
  obtain ⟨z,hz,he⟩ := own_lattice_positive_box_sum_coordinates D hD (a+1) (by omega)
    hcap (D *ᵥ z₀) (fun _=>1) x hX (by simpa using hpos) m hC
  exact ⟨z,by simpa using hz,he⟩

#print axioms multi_original_exact_conductor
#print axioms multi_intrinsic_full_equality_iff
#print axioms multi_full_margin_scale
#print axioms multi_connected_sharp_original
#print axioms fullMultiMarginal_zero_iff
#print axioms multiKernelEquiv
#print axioms multi_actual_nullity
#print axioms multi_actual_intrinsic_matrix
#print axioms signed_kernel_full_minor_attainment_transfer
#print axioms signed_kernel_full_minor_cap_transfer
#print axioms multi_zero_fibre_signed_copy
#print axioms multi_intrinsic_full_minor_exact
#print axioms kernel_left_inverse
#print axioms integer_kernel_chart
#print axioms signed_kernel_basis_change
#print axioms signed_kernel_minor_exact
#print axioms kernel_full_minor_cap_reverse
end D5.S3.Combinatorics.Probability.CategoricalComplementaryDeterminants
