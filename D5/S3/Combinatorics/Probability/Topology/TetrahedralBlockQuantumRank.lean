/- GID: D5/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/TetrahedralBlockQuantumRank
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual tetrahedral full pair-Q marginal support and matrix-valued diagonal fibre, with exact arbitrary side-register Gram rank law. -/
import D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
import D5.S3.Combinatorics.Probability.Topology.TetrahedralMixedFlagRank
import Mathlib.Tactic

open scoped BigOperators ComplexOrder
open Matrix
namespace D5.S3.Combinatorics.Probability.Topology.TetrahedralBlockQuantumRank
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
open D5.S3.Combinatorics.Probability.Topology.TetrahedralMixedFlagRank
noncomputable section
set_option autoImplicit false

/-- Original tetrahedral boundary, all actual vertex subsets of size≤3. -/
def tetraComplex : Finset (Finset (Fin 4)) :=
  (Finset.univ : Finset (Fin 4)).powerset.filter (fun x=>x.card≤3)

abbrev TX := ColoredFace (n:=3) tetraComplex
abbrev TCell := Cell TX
abbrev TR := faceInclusion (n:=3) tetraComplex

/-- Actual full positive/negative oriented flag labels as original face sets. -/
def tetraSet (h : Fin 24) (i : Fin 3) : Finset (Fin 4) :=
  ![{fullVertex h},fullEdge h,fullFace h] i

theorem tetra_set_spec (h : Fin 24) (i : Fin 3) :
    tetraSet h i∈tetraComplex ∧ (tetraSet h i).card=i.val+1 := by
  revert h i
  decide

def flagCell (h : Fin 24) : TCell := fun i=>⟨tetraSet h i,tetra_set_spec h i⟩

private instance chainDecidable (x : TCell) : Decidable (Chain TR x) := by
  unfold Chain TR faceInclusion
  infer_instance

private instance facetDecidable (j : Fin 3) (y : Facet TX j) : Decidable (FacetChain TR j y) := by
  unfold FacetChain TR faceInclusion
  infer_instance

theorem every_label_chain (h : Fin 24) : Chain TR (flagCell h) := by revert h; decide

theorem flag_cell_injective : Function.Injective flagCell := by
  intro h k he
  have hh : ∀ h k : Fin 24, flagCell h=flagCell k→h=k := by decide
  exact hh h k he

theorem full_corners_covered (a b c : Fin 4) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ∃ h : Fin 24,fullCorners h=(a,b,c) := by
  revert a b c
  decide

theorem chain_covered (x : TCell) : Chain TR x → ∃ h : Fin 24,flagCell h=x := by
  intro hx
  have h0 : (x 0).val.card=1 := (x 0).property.2
  have h1c : (x 1).val.card=2 := (x 1).property.2
  have h2c : (x 2).val.card=3 := (x 2).property.2
  have h01 : (x 0).val⊆(x 1).val := hx 0 1 (by decide)
  have h12 : (x 1).val⊆(x 2).val := hx 1 2 (by decide)
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h0
  have hv1 : v∈(x 1).val := h01 (by simp [hv])
  have hc1 : ((x 1).val.erase v).card=1 := by rw [Finset.card_erase_of_mem hv1,h1c]
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc1
  have hwm : w∈(x 1).val.erase v := by simp [hw]
  have hvw : v≠w := (Finset.mem_erase.mp hwm).1.symm
  have h1 : (x 1).val={v,w} := by
    calc
      _ = insert v ((x 1).val.erase v) := (Finset.insert_erase hv1).symm
      _ = _ := by rw [hw]
  have hc2 : ((x 2).val \ (x 1).val).card=1 := by rw [Finset.card_sdiff_of_subset h12,h2c,h1c]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc2
  have hzm : z∈(x 2).val \ (x 1).val := by simp [hz]
  have hzn := (Finset.mem_sdiff.mp hzm).2
  have hvz : v≠z := fun he=>hzn (he ▸ hv1)
  have hwz : w≠z := fun he=>hzn (he ▸ (Finset.mem_erase.mp hwm).2)
  have h2 : (x 2).val={v,w,z} := by
    calc
      _ = ((x 2).val \ (x 1).val)∪(x 1).val := (Finset.sdiff_union_of_subset h12).symm
      _ = _ := by rw [hz,h1]; ext a; simp [or_comm]
  obtain ⟨h,he⟩ := full_corners_covered v w z hvw hvz hwz
  refine ⟨h,?_⟩
  funext i
  apply Subtype.ext
  fin_cases i
  · simp [flagCell,tetraSet,fullVertex,he,hv]
  · simp [flagCell,tetraSet,fullEdge,he,h1]
  · simp [flagCell,tetraSet,fullFace,he,h2]

/-- The actual flag labels exhaust the protected top-chain carrier. -/
def flagEquiv : Fin 24 ≃ TopCell TR :=
  Equiv.ofBijective (fun h=>⟨flagCell h,every_label_chain h⟩) ⟨
    fun _ _ h=>flag_cell_injective (congrArg Subtype.val h),
    fun x=>by obtain ⟨h,hh⟩:=chain_covered x.val x.property; exact ⟨h,Subtype.ext hh⟩⟩

theorem flag_conflict_actual (h k : Fin 24) :
    fullConflict h k ↔ h≠k ∧ Shares (flagCell h) (flagCell k) := by
  unfold Shares
  revert h k
  decide

/-- The other actual flag of each literal two-flag pair row, computed from
original labels in the three possible omitted ranks. -/
def mate : Fin 3→Fin 24→Fin 24 :=
  ![![13,14,12,16,17,15,19,20,18,22,23,21,2,0,1,5,3,4,8,6,7,11,9,10],
    ![12,13,14,15,16,17,18,19,20,21,22,23,0,1,2,3,4,5,6,7,8,9,10,11],
    ![15,21,19,18,22,13,12,23,16,17,20,14,6,5,11,0,8,9,3,2,10,1,4,7]]

theorem mate_sign (j : Fin 3) (h : Fin 24) :
    (mate j h).val<12 ↔ ¬h.val<12 := by revert j h; decide

theorem mate_distinct (j : Fin 3) (h : Fin 24) : mate j h≠h := by revert j h; decide

theorem pair_row_two_flags (j : Fin 3) (h k : Fin 24) :
    delete j (flagCell k)=delete j (flagCell h) ↔ k=h ∨ k=mate j h := by
  revert j h k
  decide

theorem valid_row_has_flag (j : Fin 3) (y : Facet TX j) :
    FacetChain TR j y→∃ h : Fin 24,delete j (flagCell h)=y := by
  revert j y
  decide

/-- Explicit rooted traversal of the genuine 24-flag dual adjacency graph. -/
def parentFlag : Fin 24→Fin 24 :=
  ![0,13,12,15,17,13,12,19,18,21,23,14,0,0,1,0,3,5,6,2,7,1,9,11]
def levelFlag : Fin 24→ℕ :=
  ![0,2,2,2,4,2,2,4,4,4,6,4,1,1,3,1,3,3,3,3,5,3,5,5]
def parentRank : Fin 24→Fin 3 :=
  ![0,1,0,1,0,2,2,1,0,1,0,2,1,0,0,2,0,1,1,2,0,2,0,1]

theorem parent_traversal (h : Fin 24) : h≠0 →
    levelFlag (parentFlag h)<levelFlag h ∧ mate (parentRank h) h=parentFlag h := by
  revert h
  decide

/-- Pairwise sums on the actual connected two-flag literal rows have exactly
one matrix parameter, with the opposite orientation receiving its complement. -/
theorem matrix_fibre_propagation {Q : Type*} (B : Fin 24→Matrix Q Q ℂ)
    (T : Matrix Q Q ℂ) (hB : ∀ j h,B h+B (mate j h)=T) :
    ∀ h,B h=if h.val<12 then B 0 else T-B 0 := by
  intro h
  generalize hl : levelFlag h = l
  induction l using Nat.strong_induction_on generalizing h with
  | h l ih =>
    by_cases he : h=0
    · subst h; simp
    · obtain ⟨hlevel,hparent⟩ := parent_traversal h he
      have hh := ih (levelFlag (parentFlag h)) (by omega) (parentFlag h) rfl
      have hsign := mate_sign (parentRank h) h
      rw [hparent] at hsign
      have hb := hB (parentRank h) h
      rw [hparent,hh] at hb
      by_cases hs : h.val<12
      · have hp : ¬(parentFlag h).val<12 := fun ht=>(hsign.1 ht) hs
        simp [hs,hp] at hb ⊢
        calc
          B h = (B h+(T-B 0))-(T-B 0) := by abel
          _ = B 0 := by rw [hb]; abel
      · have hp := hsign.2 hs
        simp [hs,hp] at hb ⊢
        exact eq_sub_of_add_eq hb

section BlockFibre
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The exact uniform pair-Q target: every literal valid complement row
carries the same side density block, invalid rows carry zero. -/
def uniformTarget (T : Matrix Q Q ℂ) (j : Fin 3) (y : Facet TX j) : Matrix Q Q ℂ :=
  if FacetChain TR j y then T else 0

omit [Fintype Q] [DecidableEq Q] in
theorem flag_block_sum (M : FullDensity TX Q) (hs : BlockChainSupport TR M)
    (j : Fin 3) (y : Facet TX j) :
    blockMarginal M j y =
      ∑ h : Fin 24,if delete j (flagCell h)=y then blockAt M (flagCell h) (flagCell h) else 0 := by
  rw [block_marginal_supported_sum TR M hs]
  symm
  exact Fintype.sum_equiv flagEquiv _ _ (fun h=>rfl)

omit [Fintype Q] [DecidableEq Q] in
theorem block_row_two_sum (M : FullDensity TX Q) (hs : BlockChainSupport TR M)
    (j : Fin 3) (h : Fin 24) :
    blockMarginal M j (delete j (flagCell h)) =
      blockAt M (flagCell h) (flagCell h)+blockAt M (flagCell (mate j h)) (flagCell (mate j h)) := by
  classical
  rw [flag_block_sum M hs]
  let f : Fin 24→Matrix Q Q ℂ := fun k=>if delete j (flagCell k)=delete j (flagCell h) then
    blockAt M (flagCell k) (flagCell k) else 0
  have hh : (∑ k ∈ ({h,mate j h} : Finset (Fin 24)),f k)=∑ k : Fin 24,f k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hne : ¬(k=h ∨ k=mate j h) := by simpa using hk
    have hz : delete j (flagCell k)≠delete j (flagCell h) :=
      fun he=>hne ((pair_row_two_flags j h k).1 he)
    simp [f,hz]
  change (∑ k : Fin 24,f k)=_
  rw [←hh,Finset.sum_insert (by simp [Ne.symm (mate_distinct j h)]),Finset.sum_singleton]
  simp [f,pair_row_two_flags]

/-- Actual three full pair-Q reduced matrices are characterized by an entire
matrix-valued flag fibre and exact shared-label block coherence vanishing. -/
theorem tetra_block_fibre_iff (M : FullDensity TX Q) (hM : M.PosSemidef)
    (T : Matrix Q Q ℂ) :
    (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (uniformTarget T j)) ↔
      BlockChainSupport TR M ∧ BlockSharedZero M ∧
        ∀ h,blockAt M (flagCell h) (flagCell h)=
          if h.val<12 then blockAt M (flagCell 0) (flagCell 0)
          else T-blockAt M (flagCell 0) (flagCell 0) := by
  have hbase := actual_face_block_marginal_iff (n:=3) (by norm_num) tetraComplex M hM
    (uniformTarget T) (by intro j y hy; simp [uniformTarget,hy])
  rw [hbase]
  constructor
  · rintro ⟨hs,hd,hc⟩
    refine ⟨hs,hc,?_⟩
    apply matrix_fibre_propagation (fun h=>blockAt M (flagCell h) (flagCell h)) T
    intro j h
    rw [←block_row_two_sum M hs j h,hd]
    have hv := chain_implies_facets TR (flagCell h) (every_label_chain h) j
    simp [uniformTarget,hv]
  · rintro ⟨hs,hc,hd⟩
    refine ⟨hs,?_,hc⟩
    intro j y
    by_cases hv : FacetChain TR j y
    · obtain ⟨h,rfl⟩ := valid_row_has_flag j y hv
      rw [block_row_two_sum M hs j h,hd h,hd (mate j h)]
      by_cases he : h.val<12
      · have he' : ¬(mate j h).val<12 := fun hh=>(mate_sign j h).1 hh he
        simp [he,he',uniformTarget,hv]
      · have he' := (mate_sign j h).2 he
        simp [he,he',uniformTarget,hv]
    · rw [flag_block_sum M hs]
      simp only [uniformTarget,hv]
      apply Finset.sum_eq_zero
      intro h _
      have hne : delete j (flagCell h)≠y := by
        intro he
        apply hv
        rw [←he]
        exact chain_implies_facets TR (flagCell h) (every_label_chain h) j
      simp [hne]

theorem tetra_block_fixed_iff (M : FullDensity TX Q) (hM : M.PosSemidef)
    (A B : Matrix Q Q ℂ) :
    ((∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (uniformTarget (A+B) j)) ∧
      blockAt M (flagCell 0) (flagCell 0)=A) ↔
      BlockChainSupport TR M ∧ BlockSharedZero M ∧
      ∀ h,blockAt M (flagCell h) (flagCell h)=if h.val<12 then A else B := by
  rw [tetra_block_fibre_iff M hM (A+B)]
  constructor
  · rintro ⟨⟨hs,hc,hd⟩,hA⟩
    refine ⟨hs,hc,?_⟩
    intro h
    rw [hd,hA]
    simp
  · rintro ⟨hs,hc,hd⟩
    have hA : blockAt M (flagCell 0) (flagCell 0)=A := by simpa using hd 0
    refine ⟨⟨hs,hc,?_⟩,hA⟩
    intro h
    rw [hd,hA]
    simp

end BlockFibre

section Normalizer
open Unitary

/-- Normalize precisely the nonzero spectral coordinates of a PSD matrix.
This gives a common post-coordinate map for every Gram factor with the
same actual diagonal block. -/
theorem psd_active_normalizer {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : Matrix Q Q ℂ) (hA : A.PosSemidef) :
    ∃ L : Matrix Q (Fin A.rank) ℂ, Lᴴ*A*L=1 := by
  classical
  let H := hA.isHermitian
  let U : Matrix Q Q ℂ := H.eigenvectorUnitary
  let J := {i : Q // H.eigenvalues i≠0}
  have hJ : Fintype.card J=A.rank := H.rank_eq_card_non_zero_eigs.symm
  let e : Fin A.rank ≃ J := Fintype.equivOfCardEq (by simpa using hJ.symm)
  let E : Matrix Q (Fin A.rank) ℂ :=
    fun i a=>if i=(e a).val then ((Real.sqrt (H.eigenvalues i))⁻¹:ℂ) else 0
  have heinj : Function.Injective (fun a : Fin A.rank=>(e a).val) :=
    fun _ _ h=>e.injective (Subtype.ext h)
  have he : Uᴴ*A*U=Matrix.diagonal (fun i=>(H.eigenvalues i:ℂ)) := by
    have hh := H.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_apply] at hh
    simp only [Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose,Function.comp_def] at hh
    change (↑H.eigenvectorUnitary : Matrix Q Q ℂ)ᴴ * A * (↑H.eigenvectorUnitary : Matrix Q Q ℂ) = _
    rw [hh]
    ext i j
    by_cases hij : i=j <;> simp [hij]
  refine ⟨U*E,?_⟩
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Eᴴ*(Uᴴ*A*U)*E := by simp only [Matrix.mul_assoc]
    _ = Eᴴ*Matrix.diagonal (fun i=>(H.eigenvalues i:ℂ))*E := by rw [he]
    _ = 1 := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
      by_cases hab : a=b
      · subst b
        rw [Matrix.one_apply_eq,Finset.sum_eq_single (e a).val]
        · have hs : 0<H.eigenvalues (e a).val := lt_of_le_of_ne
            (hA.eigenvalues_nonneg _) (Ne.symm (e a).property)
          have hsq : (Real.sqrt (H.eigenvalues (e a).val):ℂ)^2=(H.eigenvalues (e a).val:ℂ) := by
            exact_mod_cast Real.sq_sqrt hs.le
          have hne : (Real.sqrt (H.eigenvalues (e a).val):ℂ)≠0 := by
            exact_mod_cast Real.sqrt_ne_zero'.2 hs
          change star (E (e a).val a)*(H.eigenvalues (e a).val:ℂ)*E (e a).val a=1
          simp only [E,ite_eq_left rfl,star_inv₀,Complex.star_def,Complex.conj_ofReal]
          rw [←hsq]
          field_simp
        · intro i _ hn
          have h : E i a=0 := by simp [E,hn]
          rw [h,star_zero,zero_mul,zero_mul]
        · simp
      · rw [Matrix.one_apply_ne hab]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : i=(e a).val
        · have hb : i≠(e b).val := fun h=>hab (heinj (hi.symm.trans h))
          have hz : E i b=0 := by simp [E,hb]
          rw [hz,mul_zero]
        · have hz : E i a=0 := by simp [E,hi]
          rw [hz,star_zero,zero_mul,zero_mul]

end Normalizer

section RankLaw
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Extract the actual Q-column block of a Gram factor at one physical
tetrahedral flag. -/
def blockFactor {I : Type*} (G : Matrix I (TCell×Q) ℂ) (h : Fin 24) : Matrix I Q ℂ :=
  fun i a=>G i (flagCell h,a)

omit [Fintype Q] [DecidableEq Q] in
theorem actual_block_gram {I : Type*} [Fintype I] (G : Matrix I (TCell×Q) ℂ)
    (h k : Fin 24) :
    (blockFactor G h)ᴴ*blockFactor G k=blockAt (Gᴴ*G) (flagCell h) (flagCell k) := rfl

theorem compose_gram {I J K A B : Type*} [Fintype I] [Fintype J] [Fintype K]
    (G : Matrix I J ℂ) (H : Matrix I K ℂ) (L : Matrix J A ℂ) (N : Matrix K B ℂ) :
    (G*L)ᴴ*(H*N)=Lᴴ*(Gᴴ*H)*N := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Any physical PSD matrix with the actual fixed flag diagonal blocks has
rank at least the exact mixed orientation dimension. -/
theorem fixed_block_rank_lower (M : FullDensity TX Q) (hM : M.PosSemidef)
    (A B : Matrix Q Q ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hc : BlockSharedZero M)
    (hd : ∀ h,blockAt M (flagCell h) (flagCell h)=if h.val<12 then A else B) :
    max (max (4*A.rank) (4*B.rank)) (3*(A.rank+B.rank)) ≤ M.rank := by
  obtain ⟨G,hG⟩ := psd_exact_rank_gram M hM
  obtain ⟨L,hL⟩ := psd_active_normalizer A hA
  obtain ⟨N,hN⟩ := psd_active_normalizer B hB
  let U := fun i : Fin 12=>blockFactor G (posIndex i)*L
  let V := fun i : Fin 12=>blockFactor G (negIndex i)*N
  have hz (h k : Fin 24) (hh : fullConflict h k) :
      (blockFactor G h)ᴴ*blockFactor G k=0 := by
    rw [actual_block_gram,hG]
    obtain ⟨hne,hshare⟩ := (flag_conflict_actual h k).1 hh
    exact hc _ _ (fun he=>hne (flag_cell_injective he)) hshare
  have hp (i : Fin 12) : (blockFactor G (posIndex i))ᴴ*blockFactor G (posIndex i)=A := by
    rw [actual_block_gram,hG,hd]
    simp [posIndex,i.isLt]
  have hn (i : Fin 12) : (blockFactor G (negIndex i))ᴴ*blockFactor G (negIndex i)=B := by
    rw [actual_block_gram,hG,hd]
    simp [negIndex]
  have hm : MixedFamily U V := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i
      change ((blockFactor G (posIndex i)*L)ᴴ*(blockFactor G (posIndex i)*L))=1
      rw [compose_gram,hp,hL]
    · intro i
      change ((blockFactor G (negIndex i)*N)ᴴ*(blockFactor G (negIndex i)*N))=1
      rw [compose_gram,hn,hN]
    · intro i j he
      change ((blockFactor G (posIndex i)*L)ᴴ*(blockFactor G (posIndex j)*L))=0
      rw [compose_gram,hz _ _ he,Matrix.mul_zero,Matrix.zero_mul]
    · intro i j he
      change ((blockFactor G (negIndex i)*N)ᴴ*(blockFactor G (negIndex j)*N))=0
      rw [compose_gram,hz _ _ he,Matrix.mul_zero,Matrix.zero_mul]
    · intro i j he
      change ((blockFactor G (posIndex i)*L)ᴴ*(blockFactor G (negIndex j)*N))=0
      rw [compose_gram,hz _ _ he,Matrix.mul_zero,Matrix.zero_mul]
  have hh := mixed_dimension_lower U V hm
  simpa using hh

theorem split_full_flag (h : Fin 24) :
    (∃ i : Fin 12,h=posIndex i) ∨ (∃ i : Fin 12,h=negIndex i) := by
  by_cases he : h.val<12
  · exact Or.inl ⟨⟨h.val,he⟩,Fin.ext rfl⟩
  · exact Or.inr ⟨⟨h.val-12,by omega⟩,Fin.ext (by simp [negIndex]; omega)⟩

/-- Lift exact mixed isometry families by the chosen spectral Gram-root
factors of the two actual Q diagonal blocks. -/
def joinedFactor {D p q : ℕ} (U : Fin 12→Matrix (Fin D) (Fin p) ℂ)
    (V : Fin 12→Matrix (Fin D) (Fin q) ℂ)
    (L : Matrix (Fin p) Q ℂ) (N : Matrix (Fin q) Q ℂ) (h : Fin 24) :
    Matrix (Fin D) Q ℂ :=
  if he : h.val<12 then U ⟨h.val,he⟩*L else V ⟨h.val-12,by omega⟩*N

omit [Fintype Q] [DecidableEq Q] in
theorem joined_pos {D p q : ℕ} (U : Fin 12→Matrix (Fin D) (Fin p) ℂ)
    (V : Fin 12→Matrix (Fin D) (Fin q) ℂ) (L : Matrix (Fin p) Q ℂ)
    (N : Matrix (Fin q) Q ℂ) (i : Fin 12) :
    joinedFactor U V L N (posIndex i)=U i*L := by simp [joinedFactor,posIndex,i.isLt]

omit [Fintype Q] [DecidableEq Q] in
theorem joined_neg {D p q : ℕ} (U : Fin 12→Matrix (Fin D) (Fin p) ℂ)
    (V : Fin 12→Matrix (Fin D) (Fin q) ℂ) (L : Matrix (Fin p) Q ℂ)
    (N : Matrix (Fin q) Q ℂ) (i : Fin 12) :
    joinedFactor U V L N (negIndex i)=V i*N := by simp [joinedFactor,negIndex]

omit [Fintype Q] [DecidableEq Q] in
theorem joined_diag {D p q : ℕ} (U : Fin 12→Matrix (Fin D) (Fin p) ℂ)
    (V : Fin 12→Matrix (Fin D) (Fin q) ℂ) (L : Matrix (Fin p) Q ℂ)
    (N : Matrix (Fin q) Q ℂ) (hm : MixedFamily U V) (h : Fin 24) :
    (joinedFactor U V L N h)ᴴ*joinedFactor U V L N h=
      if h.val<12 then Lᴴ*L else Nᴴ*N := by
  rcases split_full_flag h with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [joined_pos,compose_gram,hm.1 i,Matrix.mul_one]
    simp [posIndex,i.isLt]
  · rw [joined_neg,compose_gram,hm.2.1 i,Matrix.mul_one]
    simp [negIndex]

omit [Fintype Q] [DecidableEq Q] in
theorem joined_cross {D p q : ℕ} (U : Fin 12→Matrix (Fin D) (Fin p) ℂ)
    (V : Fin 12→Matrix (Fin D) (Fin q) ℂ) (L : Matrix (Fin p) Q ℂ)
    (N : Matrix (Fin q) Q ℂ) (hm : MixedFamily U V)
    (h k : Fin 24) (hc : fullConflict h k) :
    (joinedFactor U V L N h)ᴴ*joinedFactor U V L N k=0 := by
  rcases split_full_flag h with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases split_full_flag k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [joined_pos,joined_pos,compose_gram,hm.2.2.1 i j hc,Matrix.mul_zero,Matrix.zero_mul]
  · rw [joined_pos,joined_neg,compose_gram,hm.2.2.2.2 i j hc,Matrix.mul_zero,Matrix.zero_mul]
  · have hc' : fullConflict (posIndex j) (negIndex i) := by
      unfold fullConflict at hc ⊢
      aesop
    have hh := congrArg Matrix.conjTranspose (hm.2.2.2.2 j i hc')
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] at hh
    rw [joined_neg,joined_pos,compose_gram,hh,Matrix.mul_zero,Matrix.zero_mul]
  · rw [joined_neg,joined_neg,compose_gram,hm.2.2.2.1 i j hc,Matrix.mul_zero,Matrix.zero_mul]

/-- Extend the actual flag Gram factor to the full tensor-product basis by
zero on nonflag indices. -/
def extendBlockFactor {D : ℕ} (H : Fin 24→Matrix (Fin D) Q ℂ) :
    Matrix (Fin D) (TCell×Q) ℂ :=
  fun i x => if h : Chain TR x.1 then H (flagEquiv.symm ⟨x.1,h⟩) i x.2 else 0

omit [Fintype Q] [DecidableEq Q] in
theorem extend_block_factor_at {D : ℕ} (H : Fin 24→Matrix (Fin D) Q ℂ)
    (h : Fin 24) : blockFactor (extendBlockFactor H) h=H h := by
  ext i a
  change (if hh : Chain TR (flagCell h) then
    H (flagEquiv.symm ⟨flagCell h,hh⟩) i a else 0)=H h i a
  rw [dite_eq_left (every_label_chain h)]
  have he : flagEquiv.symm ⟨flagCell h,every_label_chain h⟩=h := flagEquiv.symm_apply_apply h
  rw [he]

omit [Fintype Q] [DecidableEq Q] in
theorem extend_block_support {D : ℕ} (H : Fin 24→Matrix (Fin D) Q ℂ) :
    BlockChainSupport TR ((extendBlockFactor H)ᴴ*extendBlockFactor H) := by
  intro x y hs
  ext a b
  change (∑ i : Fin D,star (extendBlockFactor H i (x,a))*extendBlockFactor H i (y,b))=0
  apply Finset.sum_eq_zero
  intro i _
  rcases hs with hx|hy
  · simp [extendBlockFactor,hx]
  · simp [extendBlockFactor,hy]

omit [Fintype Q] [DecidableEq Q] in
theorem extend_block_gram {D : ℕ} (H : Fin 24→Matrix (Fin D) Q ℂ)
    (h k : Fin 24) :
    blockAt ((extendBlockFactor H)ᴴ*extendBlockFactor H) (flagCell h) (flagCell k)=
      (H h)ᴴ*H k := by
  rw [←actual_block_gram,extend_block_factor_at,extend_block_factor_at]

/-- Exact upper construction in the dimension furnished by the actual mixed
flag palette theorem, for arbitrary noncommuting PSD side blocks. -/
theorem fixed_block_rank_upper (A B : Matrix Q Q ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ M : FullDensity TX Q, M.PosSemidef ∧
      M.rank≤max (max (4*A.rank) (4*B.rank)) (3*(A.rank+B.rank)) ∧
      BlockChainSupport TR M ∧ BlockSharedZero M ∧
      ∀ h,blockAt M (flagCell h) (flagCell h)=if h.val<12 then A else B := by
  obtain ⟨L,hL⟩ := psd_exact_rank_gram A hA
  obtain ⟨N,hN⟩ := psd_exact_rank_gram B hB
  obtain ⟨U,V,hm⟩ := mixed_dimension_upper A.rank B.rank
  let H := joinedFactor U V L N
  let G := extendBlockFactor H
  let M := Gᴴ*G
  have hM : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self G
  have hs : BlockChainSupport TR M := extend_block_support H
  refine ⟨M,hM,?_,hs,?_,?_⟩
  · change (Gᴴ*G).rank≤_
    rw [Matrix.rank_conjTranspose_mul_self]
    exact G.rank_le_card_height.trans (by simp)
  · intro x y hne hshare
    by_cases hx : Chain TR x
    · by_cases hy : Chain TR y
      · obtain ⟨h,rfl⟩ := chain_covered x hx
        obtain ⟨k,rfl⟩ := chain_covered y hy
        have hc := (flag_conflict_actual h k).2 ⟨fun he=>hne (congrArg flagCell he),hshare⟩
        exact (extend_block_gram H h k).trans (joined_cross U V L N hm h k hc)
      · exact hs x y (Or.inr hy)
    · exact hs x y (Or.inl hx)
  · intro h
    change blockAt (Gᴴ*G) (flagCell h) (flagCell h)=_
    rw [extend_block_gram,joined_diag U V L N hm h,hL,hN]

/-- Exact fixed-matrix block rank of the actual tetrahedral quantum pair-Q
marginal fibre. Both directions use true arbitrary complex PSD matrices on
the full tensor basis. -/
theorem actual_block_rank_iff (A B : Matrix Q Q ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (R : ℕ) :
    (∃ M : FullDensity TX Q,M.PosSemidef ∧ M.rank≤R ∧
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (uniformTarget (A+B) j)) ∧
      blockAt M (flagCell 0) (flagCell 0)=A) ↔
    max (max (4*A.rank) (4*B.rank)) (3*(A.rank+B.rank)) ≤ R := by
  constructor
  · rintro ⟨M,hM,hr,hm,hA'⟩
    obtain ⟨_,hc,hd⟩ := (tetra_block_fixed_iff M hM A B).1 ⟨hm,hA'⟩
    exact (fixed_block_rank_lower M hM A B hA hB hc hd).trans hr
  · intro h
    obtain ⟨M,hM,hr,hs,hc,hd⟩ := fixed_block_rank_upper A B hA hB
    obtain ⟨hm,hA'⟩ := (tetra_block_fixed_iff M hM A B).2 ⟨hs,hc,hd⟩
    exact ⟨M,hM,hr.trans h,hm,hA'⟩

end RankLaw

section Normalized
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- Total trace is exactly twelve times the trace of the sum of the two
matrix-valued orientation blocks, using the actual full tensor basis. -/
theorem trace_of_fixed_blocks (M : FullDensity TX Q) (hs : BlockChainSupport TR M)
    (A B : Matrix Q Q ℂ)
    (hd : ∀ h,blockAt M (flagCell h) (flagCell h)=if h.val<12 then A else B) :
    M.trace=12*(A.trace+B.trace) := by
  classical
  have he : M.trace=∑ x : TCell,(blockAt M x x).trace := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply]
    rw [Fintype.sum_prod_type]
    rfl
  rw [he]
  let f : TCell→ℂ := fun x=>(blockAt M x x).trace
  have hh : (∑ x : TCell,f x)=∑ x : TopCell TR,f x.val := by
    rw [←Finset.sum_subtype (Finset.univ.filter (Chain TR)) (by simp) f]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    have hh : ¬Chain TR x := by simpa using hx
    simp [f,hs x x (Or.inl hh)]
  rw [hh]
  have hh' : (∑ x : TopCell TR,f x.val)=∑ h : Fin 24,f (flagCell h) :=
    (Fintype.sum_equiv flagEquiv _ _ (fun h=>rfl)).symm
  rw [hh']
  calc
    _ = ∑ h : Fin 24, if h.val<12 then A.trace else B.trace := by
      apply Finset.sum_congr rfl
      intro h _
      dsimp [f]
      rw [hd]
      split <;> rfl
    _ = _ := by
      rw [Finset.sum_ite]
      have hp : (Finset.univ.filter fun h : Fin 24=>h.val<12).card=12 := by decide
      have hn : (Finset.univ.filter fun h : Fin 24=>¬h.val<12).card=12 := by decide
      simp only [Finset.sum_const,hp,hn,nsmul_eq_mul,Nat.cast_ofNat]
      ring

/-- Normalized actual full quantum density rank classification at a fixed
matrix-valued orientation parameter. -/
theorem actual_block_density_rank_iff (A B : Matrix Q Q ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ht : A.trace+B.trace=1/12)
    (R : ℕ) :
    (∃ M : FullDensity TX Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤R ∧
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (uniformTarget (A+B) j)) ∧
      blockAt M (flagCell 0) (flagCell 0)=A) ↔
    max (max (4*A.rank) (4*B.rank)) (3*(A.rank+B.rank)) ≤ R := by
  constructor
  · rintro ⟨M,hM,_,hr,hm,hA'⟩
    exact (actual_block_rank_iff A B hA hB R).1 ⟨M,hM,hr,hm,hA'⟩
  · intro h
    obtain ⟨M,hM,hr,hm,hA'⟩ := (actual_block_rank_iff A B hA hB R).2 h
    obtain ⟨hs,_,hd⟩ := (tetra_block_fixed_iff M hM A B).1 ⟨hm,hA'⟩
    have htr := trace_of_fixed_blocks M hs A B hd
    rw [ht] at htr
    norm_num at htr
    exact ⟨M,hM,htr,hr,hm,hA'⟩

/-- Exact Gram row splitting produces PSD blocks of any prescribed ranks
whose sum is the original actual PSD matrix. -/
theorem psd_rank_split (T : Matrix Q Q ℂ) (hT : T.PosSemidef)
    (p q : ℕ) (hr : p+q=T.rank) :
    ∃ A B : Matrix Q Q ℂ,A.PosSemidef ∧ B.PosSemidef ∧ A+B=T ∧ A.rank=p ∧ B.rank=q := by
  classical
  obtain ⟨G,hG⟩ := psd_exact_rank_gram T hT
  have hGr : G.rank=T.rank :=
    (Matrix.rank_conjTranspose_mul_self G).symm.trans (congrArg Matrix.rank hG)
  have hsurj : Function.Surjective G.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hGr)
  let e : Sum (Fin p) (Fin q) ≃ Fin T.rank :=
    finSumFinEquiv.trans (finCongr hr)
  let L : Matrix (Fin p) Q ℂ := fun i a=>G (e (Sum.inl i)) a
  let N : Matrix (Fin q) Q ℂ := fun i a=>G (e (Sum.inr i)) a
  let A := Lᴴ*L
  let B := Nᴴ*N
  have hAB : A+B=T := by
    ext a b
    change (∑ i : Fin p,star (L i a)*L i b)+(∑ i : Fin q,star (N i a)*N i b)=T a b
    calc
      _ = ∑ i : Sum (Fin p) (Fin q),star (G (e i) a)*G (e i) b := by
        rw [Fintype.sum_sum_type]
      _ = ∑ i : Fin T.rank,star (G i a)*G i b := Fintype.sum_equiv e _ _ (fun _=>rfl)
      _ = _ := congrFun (congrFun hG a) b
  have hL : Function.Surjective L.mulVec := by
    intro y
    let Y : Fin T.rank→ℂ := fun i=>match e.symm i with
      | Sum.inl a=>y a
      | Sum.inr _=>0
    obtain ⟨x,hx⟩ := hsurj Y
    refine ⟨x,?_⟩
    funext a
    have he := congrFun hx (e (Sum.inl a))
    simpa [Y,L,Matrix.mulVec, dotProduct] using he
  have hN : Function.Surjective N.mulVec := by
    intro y
    let Y : Fin T.rank→ℂ := fun i=>match e.symm i with
      | Sum.inl _=>0
      | Sum.inr a=>y a
    obtain ⟨x,hx⟩ := hsurj Y
    refine ⟨x,?_⟩
    funext a
    have he := congrFun hx (e (Sum.inr a))
    simpa [Y,N,Matrix.mulVec,dotProduct] using he
  refine ⟨A,B,Matrix.posSemidef_conjTranspose_mul_self _,Matrix.posSemidef_conjTranspose_mul_self _,hAB,?_,?_⟩
  · change (Lᴴ*L).rank=p
    rw [Matrix.rank_conjTranspose_mul_self]
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hL
  · change (Nᴴ*N).rank=q
    rw [Matrix.rank_conjTranspose_mul_self]
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hN

/-- Rank subadditivity of PSD blocks follows from their actual Gram factors. -/
theorem psd_sum_rank_le (A B : Matrix Q Q ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A+B).rank≤A.rank+B.rank := by
  obtain ⟨L,hL⟩ := psd_exact_rank_gram A hA
  obtain ⟨N,hN⟩ := psd_exact_rank_gram B hB
  let G : Matrix (Sum (Fin A.rank) (Fin B.rank)) Q ℂ :=
    fun i a=>match i with | Sum.inl b=>L b a | Sum.inr b=>N b a
  have hG : Gᴴ*G=A+B := by
    ext a b
    change (∑ i : Sum (Fin A.rank) (Fin B.rank),star (G i a)*G i b)=(A+B) a b
    rw [Fintype.sum_sum_type]
    calc
      _ = (Lᴴ*L+Nᴴ*N) a b := rfl
      _ = _ := congrFun (congrFun (congrArg₂ (·+·) hL hN) a) b
  rw [←hG,Matrix.rank_conjTranspose_mul_self]
  simpa using G.rank_le_card_height

/-- With arbitrary normalized positive side block T, the global minimum
rank is four at support rank one, and exactly three times support rank
otherwise. This quantifies over actual full density matrices. -/
theorem actual_block_global_rank_iff (T : Matrix Q Q ℂ) (hT : T.PosSemidef)
    (ht : T.trace=1/12) (R : ℕ) :
    (∃ M : FullDensity TX Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤R ∧
      ∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (uniformTarget T j)) ↔
    (if T.rank=1 then 4 else 3*T.rank)≤R := by
  have hrpos : 0<T.rank := by
    by_contra h
    have hz : T.rank=0 := Nat.eq_zero_of_not_pos h
    obtain ⟨G,hG⟩ := psd_exact_rank_gram T hT
    let : IsEmpty (Fin T.rank) := by rw [hz]; infer_instance
    have hT0 : T=0 := by
      rw [←hG]
      ext i j
      simp [Matrix.mul_apply]
    rw [hT0,Matrix.trace_zero] at ht
    norm_num at ht
  constructor
  · rintro ⟨M,hM,htr,hr,hm⟩
    let A := blockAt M (flagCell 0) (flagCell 0)
    let B := T-A
    have hA : A.PosSemidef := hM.submatrix (fun q=>(flagCell 0,q))
    obtain ⟨hs,hc,hd⟩ := (tetra_block_fibre_iff M hM T).1 hm
    have hb : blockAt M (flagCell 12) (flagCell 12)=B := by
      have hh := hd 12
      norm_num at hh
      exact hh
    have hB : B.PosSemidef := by
      rw [←hb]
      exact hM.submatrix (fun q=>(flagCell 12,q))
    have hAB : A+B=T := by dsimp [B]; abel
    have hlow := fixed_block_rank_lower M hM A B hA hB hc hd
    have hsum := psd_sum_rank_le A B hA hB
    rw [hAB] at hsum
    split <;> omega
  · intro h
    let p:=T.rank/2
    let q:=T.rank-p
    obtain ⟨A,B,hA,hB,hAB,hAr,hBr⟩ := psd_rank_split T hT p q (by dsimp [p,q]; omega)
    have htrace : A.trace+B.trace=1/12 := by rw [←Matrix.trace_add,hAB,ht]
    have hdim : max (max (4*A.rank) (4*B.rank)) (3*(A.rank+B.rank))≤R := by
      rw [hAr,hBr]
      dsimp [p,q]
      split at h <;> omega
    obtain ⟨M,hM,htr,hr,hm,_⟩ := (actual_block_density_rank_iff A B hA hB htrace R).2 hdim
    refine ⟨M,hM,htr,hr,?_⟩
    simpa [hAB] using hm

end Normalized

end
end D5.S3.Combinatorics.Probability.Topology.TetrahedralBlockQuantumRank
