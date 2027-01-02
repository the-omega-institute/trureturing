/- GID: D5/S3/Combinatorics/Probability/Topology/CrossPolytopeBlockQuantumRank
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/CrossPolytopeBlockQuantumRank
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact cross-polytope boundary full side-register quantum marginal rank with arbitrary PSD blocks. -/
import D5.S3.Combinatorics.Probability.Topology.CrossPolytopeFlagCarrier
import D5.S3.Combinatorics.Probability.Topology.TetrahedralBlockQuantumRank
import Mathlib.Tactic

open scoped BigOperators ComplexOrder
open Matrix Equiv Equiv.Perm
namespace D5.S3.Combinatorics.Probability.Topology.CrossPolytopeBlockQuantumRank
open D5.S3.Combinatorics.Probability.Topology.CrossPolytopeFlagCarrier
open D5.S3.Combinatorics.Probability.Topology.CrossPolytopeSignedWord
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
open D5.S3.Combinatorics.Probability.Topology.TetrahedralBlockQuantumRank (psd_active_normalizer compose_gram psd_sum_rank_le)
noncomputable section
set_option autoImplicit false

variable {n : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

def crossTarget (T : Matrix Q Q ℂ) (j : Fin (n+1)) (y : Facet (CX (n+1)) j) :
    Matrix Q Q ℂ := by
  classical
  exact if FacetChain (CR (n+1)) j y then T else 0

omit [Fintype Q] [DecidableEq Q] in
theorem flag_block_sum (M : FullDensity (CX (n+1)) Q) (hs : BlockChainSupport (CR (n+1)) M)
    (j : Fin (n+1)) (y : Facet (CX (n+1)) j) :
    blockMarginal M j y =
      ∑ p : SignedWord (n+1),if delete j (wordCell p)=y then
        blockAt M (wordCell p) (wordCell p) else 0 := by
  rw [block_marginal_supported_sum (CR (n+1)) M hs]
  symm
  exact Fintype.sum_equiv (flagEquiv (n+1)) _ _ (fun p=>rfl)

omit [Fintype Q] [DecidableEq Q] in
theorem block_row_two_sum (M : FullDensity (CX (n+1)) Q) (hs : BlockChainSupport (CR (n+1)) M)
    (j : Fin (n+1)) (p : SignedWord (n+1)) :
    blockMarginal M j (delete j (wordCell p)) =
      blockAt M (wordCell p) (wordCell p)+
      blockAt M (wordCell (mate p j)) (wordCell (mate p j)) := by
  classical
  rw [flag_block_sum M hs]
  let f : SignedWord (n+1)→Matrix Q Q ℂ := fun q=>if delete j (wordCell q)=delete j (wordCell p) then
    blockAt M (wordCell q) (wordCell q) else 0
  have hh : (∑ q ∈ ({p,mate p j} : Finset (SignedWord (n+1))),f q)=∑ q : SignedWord (n+1),f q := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    have hne : ¬(q=p ∨ q=mate p j) := by simpa using hq
    have hz : delete j (wordCell q)≠delete j (wordCell p) := fun he=>hne ((delete_row_two p q j).1 he)
    simp [f,hz]
  change (∑ q : SignedWord (n+1),f q)=_
  rw [←hh,Finset.sum_insert (by simp [Ne.symm (mate_different p j)]),Finset.sum_singleton]
  simp [f,delete_row_two]

/-- For every actual cross-polytope boundary, the complete side-register
partial traces force literal support and the alternating matrix diagonal fibre. -/
theorem cross_block_fibre_iff (hn : 2≤n) (M : FullDensity (CX (n+1)) Q) (hM : M.PosSemidef)
    (T : Matrix Q Q ℂ) :
    (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (crossTarget T j)) ↔
      BlockChainSupport (CR (n+1)) M ∧ BlockSharedZero M ∧
      ∀ p : SignedWord (n+1),blockAt M (wordCell p) (wordCell p)=
        if orientation p=1 then blockAt M (wordCell (identityWord (n+1))) (wordCell (identityWord (n+1)))
        else T-blockAt M (wordCell (identityWord (n+1))) (wordCell (identityWord (n+1))) := by
  have hbase := actual_face_block_marginal_iff (n:=n+1) (by omega) (crossComplex (n+1)) M hM
    (crossTarget T) (by intro j y hy; simp [crossTarget,hy])
  rw [hbase]
  constructor
  · rintro ⟨hs,hd,hc⟩
    refine ⟨hs,hc,?_⟩
    apply signed_propagation T (fun p=>blockAt M (wordCell p) (wordCell p))
    intro p j
    rw [←block_row_two_sum M hs j p,hd]
    have hv:=chain_implies_facets (CR (n+1)) (wordCell p) (wordCell_chain p) j
    simp [crossTarget,hv]
  · rintro ⟨hs,hc,hd⟩
    refine ⟨hs,?_,hc⟩
    intro j y
    by_cases hv : FacetChain (CR (n+1)) j y
    · obtain ⟨p,rfl⟩:=valid_partial_completion j y hv
      rw [block_row_two_sum M hs j p,hd p,hd (mate p j)]
      by_cases he : orientation p=1
      · have he' : orientation (mate p j)≠1 := by rw [mate_orientation,he]; decide
        rw [ite_eq_left he,ite_eq_right he']
        simp [crossTarget,hv]
      · have hn : orientation p=(-1 : ℤˣ) := (Int.units_eq_one_or (orientation p)).resolve_left he
        have he' : orientation (mate p j)=1 := by rw [mate_orientation,hn]; decide
        rw [ite_eq_right he,ite_eq_left he']
        simp [crossTarget,hv]
    · rw [flag_block_sum M hs]
      simp only [crossTarget,hv]
      apply Finset.sum_eq_zero
      intro p _
      have hne : delete j (wordCell p)≠y := by
        intro he
        apply hv
        rw [←he]
        exact chain_implies_facets (CR (n+1)) (wordCell p) (wordCell_chain p) j
      simp [hne]

theorem cross_block_fixed_iff (hn : 2≤n) (M : FullDensity (CX (n+1)) Q) (hM : M.PosSemidef)
    (A B : Matrix Q Q ℂ) :
    ((∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (crossTarget (A+B) j)) ∧
      blockAt M (wordCell (identityWord (n+1))) (wordCell (identityWord (n+1)))=A) ↔
      BlockChainSupport (CR (n+1)) M ∧ BlockSharedZero M ∧
      ∀ p : SignedWord (n+1),blockAt M (wordCell p) (wordCell p)=if orientation p=1 then A else B := by
  rw [cross_block_fibre_iff hn M hM (A+B)]
  constructor
  · rintro ⟨⟨hs,hc,hd⟩,hA⟩
    refine ⟨hs,hc,?_⟩
    intro p
    rw [hd,hA]
    simp
  · rintro ⟨hs,hc,hd⟩
    have hA : blockAt M (wordCell (identityWord (n+1))) (wordCell (identityWord (n+1)))=A := by simpa [identity_orientation] using hd (identityWord (n+1))
    refine ⟨⟨hs,hc,?_⟩,hA⟩
    intro p
    rw [hd,hA]
    simp

/-- Restrict an actual full Gram factor to the columns of one cross flag
and the complete side register. -/
def flagFactor {I : Type*} (G : Matrix I (CC (n+1)×Q) ℂ) (p : SignedWord (n+1)) :
    Matrix I Q ℂ := fun i a=>G i (wordCell p,a)

omit [Fintype Q] [DecidableEq Q] in
theorem flag_factor_gram {I : Type*} [Fintype I] (G : Matrix I (CC (n+1)×Q) ℂ)
    (p q : SignedWord (n+1)) :
    (flagFactor G p)ᴴ*flagFactor G q=blockAt (Gᴴ*G) (wordCell p) (wordCell q) := rfl

/-- Exact lower bound from the actual clique of all flags with first vertex zero,
with independently normalized arbitrary PSD side blocks of both signs. -/
theorem cross_fixed_rank_lower (hn : 2≤n) (M : FullDensity (CX (n+1)) Q) (hM : M.PosSemidef)
    (A B : Matrix Q Q ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hc : BlockSharedZero M)
    (hd : ∀ p : SignedWord (n+1),blockAt M (wordCell p) (wordCell p)=if orientation p=1 then A else B) :
    (2^(n-1)*n.factorial)*(A.rank+B.rank)≤M.rank := by
  classical
  obtain ⟨G,hG⟩:=psd_exact_rank_gram M hM
  obtain ⟨L,hL⟩:=psd_active_normalizer A hA
  obtain ⟨N,hN⟩:=psd_active_normalizer B hB
  let U := fun p : CanonicalSign n 1=>flagFactor G p.val.val*L
  let V := fun p : CanonicalSign n (-1)=>flagFactor G p.val.val*N
  have hU (p : CanonicalSign n 1) : (U p)ᴴ*U p=1 := by
    change (flagFactor G p.val.val*L)ᴴ*(flagFactor G p.val.val*L)=1
    rw [compose_gram,flag_factor_gram,hG,hd,p.property]
    simp [hL]
  have hV (p : CanonicalSign n (-1)) : (V p)ᴴ*V p=1 := by
    change (flagFactor G p.val.val*N)ᴴ*(flagFactor G p.val.val*N)=1
    rw [compose_gram,flag_factor_gram,hG,hd,p.property]
    simp [hN]
  have hz {e f : ℤˣ} (p : CanonicalSign n e) (q : CanonicalSign n f)
      (hne : p.val.val≠q.val.val) : (flagFactor G p.val.val)ᴴ*flagFactor G q.val.val=0 := by
    rw [flag_factor_gram,hG]
    exact hc _ _ (fun he=>hne (wordCell_injective he)) (actual_first_clique_shared e f p q)
  let W : Matrix (Fin M.rank)
      (Sum (CanonicalSign n 1×Fin A.rank) (CanonicalSign n (-1)×Fin B.rank)) ℂ :=
    fun k a=>match a with
      | Sum.inl pa=>U pa.1 k pa.2
      | Sum.inr pa=>V pa.1 k pa.2
  have hW : Wᴴ*W=1 := by
    ext x y
    rcases x with ⟨i,a⟩|⟨i,a⟩ <;> rcases y with ⟨j,b⟩|⟨j,b⟩
    · change ((U i)ᴴ*U j) a b=_
      by_cases he:i=j
      · subst j
        rw [hU]; simp [Matrix.one_apply]
      · have hn' : i.val.val≠j.val.val := fun hh=>he (Subtype.ext (Subtype.ext hh))
        change ((flagFactor G i.val.val*L)ᴴ*(flagFactor G j.val.val*L)) a b=_
        rw [compose_gram,hz i j hn',Matrix.mul_zero,Matrix.zero_mul]
        simp [he]
    · change ((U i)ᴴ*V j) a b=_
      have hn' : i.val.val≠j.val.val := fun hh=>by have hsign:=congrArg orientation hh; rw [i.property,j.property] at hsign; contradiction
      change ((flagFactor G i.val.val*L)ᴴ*(flagFactor G j.val.val*N)) a b=_
      rw [compose_gram,hz i j hn',Matrix.mul_zero,Matrix.zero_mul]
      simp
    · change ((V i)ᴴ*U j) a b=_
      have hn' : i.val.val≠j.val.val := fun hh=>by have hsign:=congrArg orientation hh; rw [i.property,j.property] at hsign; contradiction
      change ((flagFactor G i.val.val*N)ᴴ*(flagFactor G j.val.val*L)) a b=_
      rw [compose_gram,hz i j hn',Matrix.mul_zero,Matrix.zero_mul]
      simp
    · change ((V i)ᴴ*V j) a b=_
      by_cases he:i=j
      · subst j
        rw [hV]; simp [Matrix.one_apply]
      · have hn' : i.val.val≠j.val.val := fun hh=>he (Subtype.ext (Subtype.ext hh))
        change ((flagFactor G i.val.val*N)ᴴ*(flagFactor G j.val.val*N)) a b=_
        rw [compose_gram,hz i j hn',Matrix.mul_zero,Matrix.zero_mul]
        simp [he]
  have hr:=congrArg Matrix.rank hW
  rw [Matrix.rank_conjTranspose_mul_self,Matrix.rank_one] at hr
  have hle:=W.rank_le_card_height
  rw [hr] at hle
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    actual_first_clique_card hn] at hle
  simpa only [Nat.mul_add] using hle

section CoordinateFrames
variable {I J K : Type*} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype J] [Fintype K]

def coordinateFrame (s : J→I) : Matrix I J ℂ :=
  fun i a=>if i=s a then 1 else 0

omit [DecidableEq J] [Fintype J] [Fintype K] in
theorem coordinate_gram (s : J→I) (t : K→I) (a : J) (b : K) :
    ((coordinateFrame s)ᴴ*coordinateFrame t) a b=if s a=t b then 1 else 0 := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (s a)]
  · simp [coordinateFrame]
  · intro i _ hi
    simp [coordinateFrame,hi]
  · simp

omit [Fintype J] in
theorem coordinate_isometry (s : J→I) (hs : Function.Injective s) :
    (coordinateFrame s)ᴴ*coordinateFrame s=1 := by
  ext a b
  rw [coordinate_gram]
  simp [hs.eq_iff,Matrix.one_apply]

omit [DecidableEq J] [Fintype J] [Fintype K] in
theorem coordinate_orthogonal (s : J→I) (t : K→I) (h : ∀ a b,s a≠t b) :
    (coordinateFrame s)ᴴ*coordinateFrame t=0 := by
  ext a b
  rw [coordinate_gram]
  simp [h]

end CoordinateFrames

abbrev PaletteRows (n p q : ℕ) :=
  Sum (Fin (2^(n-1)*n.factorial)×Fin p) (Fin (2^(n-1)*n.factorial)×Fin q)

def positiveSlot {p q : ℕ} (c : Fin (2^(n-1)*n.factorial)) : Fin p→PaletteRows n p q := fun a=>Sum.inl (c,a)
def negativeSlot {p q : ℕ} (c : Fin (2^(n-1)*n.factorial)) : Fin q→PaletteRows n p q := fun a=>Sum.inr (c,a)

theorem positive_slot_injective {p q : ℕ} (c : Fin (2^(n-1)*n.factorial)) :
    Function.Injective (positiveSlot (n:=n) (p:=p) (q:=q) c) := by
  intro a b h
  exact congrArg Prod.snd (Sum.inl.inj h)

theorem negative_slot_injective {p q : ℕ} (c : Fin (2^(n-1)*n.factorial)) :
    Function.Injective (negativeSlot (n:=n) (p:=p) (q:=q) c) := by
  intro a b h
  exact congrArg Prod.snd (Sum.inr.inj h)

def flagOrientationFactor {p q : ℕ}
    (cp : {f : SignedWord (n+1) // orientation f=1}→Fin (2^(n-1)*n.factorial))
    (cq : {f : SignedWord (n+1) // orientation f=(-1 : ℤˣ)}→Fin (2^(n-1)*n.factorial))
    (L : Matrix (Fin p) Q ℂ) (N : Matrix (Fin q) Q ℂ) (f : SignedWord (n+1)) :
    Matrix (PaletteRows n p q) Q ℂ :=
  if h : orientation f=1 then coordinateFrame (positiveSlot (cp ⟨f,h⟩))*L
  else coordinateFrame (negativeSlot (cq ⟨f,(Int.units_eq_one_or (orientation f)).resolve_left h⟩))*N

omit [Fintype Q] [DecidableEq Q] in
theorem orientation_factor_diag {p q : ℕ}
    (cp : {f : SignedWord (n+1) // orientation f=1}→Fin (2^(n-1)*n.factorial))
    (cq : {f : SignedWord (n+1) // orientation f=(-1 : ℤˣ)}→Fin (2^(n-1)*n.factorial))
    (L : Matrix (Fin p) Q ℂ) (N : Matrix (Fin q) Q ℂ) (f : SignedWord (n+1)) :
    (flagOrientationFactor cp cq L N f)ᴴ*flagOrientationFactor cp cq L N f =
      if orientation f=1 then Lᴴ*L else Nᴴ*N := by
  unfold flagOrientationFactor
  split_ifs with h
  · rw [compose_gram,coordinate_isometry _ (positive_slot_injective (q:=q) _)]; simp
  · rw [compose_gram,coordinate_isometry _ (negative_slot_injective (p:=p) _)]; simp

omit [Fintype Q] [DecidableEq Q] in
theorem orientation_factor_cross {p q : ℕ}
    (cp : {f : SignedWord (n+1) // orientation f=1}→Fin (2^(n-1)*n.factorial))
    (cq : {f : SignedWord (n+1) // orientation f=(-1 : ℤˣ)}→Fin (2^(n-1)*n.factorial))
    (hp : ∀ f g,f≠g→Shares (wordCell f.val) (wordCell g.val)→cp f≠cp g)
    (hq : ∀ f g,f≠g→Shares (wordCell f.val) (wordCell g.val)→cq f≠cq g)
    (L : Matrix (Fin p) Q ℂ) (N : Matrix (Fin q) Q ℂ)
    (f g : SignedWord (n+1)) (hne : f≠g) (hs : Shares (wordCell f) (wordCell g)) :
    (flagOrientationFactor cp cq L N f)ᴴ*flagOrientationFactor cp cq L N g=0 := by
  by_cases hf : orientation f=1 <;> by_cases hg : orientation g=1
  · simp only [flagOrientationFactor,dite_eq_left hf,dite_eq_left hg]
    have hc := hp ⟨f,hf⟩ ⟨g,hg⟩ (fun he=>hne (congrArg Subtype.val he)) hs
    rw [compose_gram,coordinate_orthogonal]
    · simp
    · intro a b h
      exact hc (congrArg Prod.fst (Sum.inl.inj h))
  · simp only [flagOrientationFactor,dite_eq_left hf,dite_eq_right hg]
    rw [compose_gram,coordinate_orthogonal]
    · simp
    · intro a b h
      contradiction
  · simp only [flagOrientationFactor,dite_eq_right hf,dite_eq_left hg]
    rw [compose_gram,coordinate_orthogonal]
    · simp
    · intro a b h
      contradiction
  · simp only [flagOrientationFactor,dite_eq_right hf,dite_eq_right hg]
    have hf'  := (Int.units_eq_one_or (orientation f)).resolve_left hf
    have hg' := (Int.units_eq_one_or (orientation g)).resolve_left hg
    have hc := hq ⟨f,hf'⟩ ⟨g,hg'⟩ (fun he=>hne (congrArg Subtype.val he)) hs
    rw [compose_gram,coordinate_orthogonal]
    · simp
    · intro a b h
      exact hc (congrArg Prod.fst (Sum.inr.inj h))

/-- Full actual tensor factor from the permutation-indexed flag factors,
extended by zero to each invalid complete cell. -/
def extendFlagFactor {I : Type*} (H : SignedWord (n+1)→Matrix I Q ℂ) :
    Matrix I (CC (n+1)×Q) ℂ := by
  classical
  exact fun i x=>if h : Chain (CR (n+1)) x.1 then H ((flagEquiv (n+1)).symm ⟨x.1,h⟩) i x.2 else 0

omit [Fintype Q] [DecidableEq Q] in
theorem extend_flag_factor_at {I : Type*} (H : SignedWord (n+1)→Matrix I Q ℂ)
    (p : SignedWord (n+1)) : flagFactor (extendFlagFactor H) p=H p := by
  classical
  ext i a
  change (if hh : Chain (CR (n+1)) (wordCell p) then
    H ((flagEquiv (n+1)).symm ⟨wordCell p,hh⟩) i a else 0)=H p i a
  rw [dite_eq_left (wordCell_chain p)]
  have he : (flagEquiv (n+1)).symm ⟨wordCell p,wordCell_chain p⟩=p := (flagEquiv (n+1)).symm_apply_apply p
  rw [he]

omit [Fintype Q] [DecidableEq Q] in
theorem extend_flag_support {I : Type*} [Fintype I] (H : SignedWord (n+1)→Matrix I Q ℂ) :
    BlockChainSupport (CR (n+1)) ((extendFlagFactor H)ᴴ*extendFlagFactor H) := by
  classical
  intro x y hs
  ext a b
  change (∑ i : I,star (extendFlagFactor H i (x,a))*extendFlagFactor H i (y,b))=0
  apply Finset.sum_eq_zero
  intro i _
  rcases hs with hx|hy
  · simp [extendFlagFactor,hx]
  · simp [extendFlagFactor,hy]

omit [Fintype Q] [DecidableEq Q] in
theorem extend_flag_gram {I : Type*} [Fintype I] (H : SignedWord (n+1)→Matrix I Q ℂ)
    (p q : SignedWord (n+1)) :
    blockAt ((extendFlagFactor H)ᴴ*extendFlagFactor H) (wordCell p) (wordCell q)=
      (H p)ᴴ*H q := by
  rw [←flag_factor_gram,extend_flag_factor_at,extend_flag_factor_at]

/-- Exact upper rank, using the actual arbitrary-order orientation coloring
and complete side-register physical Gram factor on every actual full cell. -/
theorem cross_fixed_rank_upper (hn : 2≤n) (A B : Matrix Q Q ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ M : FullDensity (CX (n+1)) Q,M.PosSemidef ∧
      M.rank≤(2^(n-1)*n.factorial)*(A.rank+B.rank) ∧ BlockChainSupport (CR (n+1)) M ∧ BlockSharedZero M ∧
      ∀ p : SignedWord (n+1),blockAt M (wordCell p) (wordCell p)=if orientation p=1 then A else B := by
  classical
  obtain ⟨L,hL⟩:=psd_exact_rank_gram A hA
  obtain ⟨N,hN⟩:=psd_exact_rank_gram B hB
  obtain ⟨cp,hp⟩:=actual_orientation_coloring hn 1
  obtain ⟨cq,hq⟩:=actual_orientation_coloring hn (-1)
  let H:=flagOrientationFactor cp cq L N
  let G:=extendFlagFactor H
  let M:=Gᴴ*G
  have hM : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self G
  have hs : BlockChainSupport (CR (n+1)) M := extend_flag_support H
  refine ⟨M,hM,?_,hs,?_,?_⟩
  · change (Gᴴ*G).rank≤_
    rw [Matrix.rank_conjTranspose_mul_self]
    exact G.rank_le_card_height.trans (by simp [PaletteRows,Nat.mul_add])
  · intro x y hne hshare
    by_cases hx : Chain (CR (n+1)) x
    · by_cases hy : Chain (CR (n+1)) y
      · let p:=chainWord x hx
        let q:=chainWord y hy
        have hpx : wordCell p=x := wordCell_chainWord x hx
        have hqy : wordCell q=y := wordCell_chainWord y hy
        have hneq : p≠q := fun h=>hne (hpx.symm.trans ((congrArg wordCell h).trans hqy))
        have hsh : Shares (wordCell p) (wordCell q) := by rwa [hpx,hqy]
        rw [←hpx,←hqy]
        exact (extend_flag_gram H p q).trans (orientation_factor_cross cp cq hp hq L N p q hneq hsh)
      · exact hs x y (Or.inr hy)
    · exact hs x y (Or.inl hx)
  · intro p
    change blockAt (Gᴴ*G) (wordCell p) (wordCell p)=_
    rw [extend_flag_gram,orientation_factor_diag,hL,hN]

/-- Exact fixed-side-block rank law on all original cross-polytope full
tensor density matrices and their actual complete reduced matrices. -/
theorem actual_cross_block_rank_iff (hn : 2≤n) (A B : Matrix Q Q ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (r : ℕ) :
    (∃ M : FullDensity (CX (n+1)) Q,M.PosSemidef ∧ M.rank≤r ∧
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (crossTarget (A+B) j)) ∧
      blockAt M (wordCell (identityWord (n+1))) (wordCell (identityWord (n+1)))=A) ↔ (2^(n-1)*n.factorial)*(A.rank+B.rank)≤r := by
  constructor
  · rintro ⟨M,hM,hr,hm,hA'⟩
    obtain ⟨_,hc,hd⟩ := (cross_block_fixed_iff hn M hM A B).1 ⟨hm,hA'⟩
    exact (cross_fixed_rank_lower hn M hM A B hA hB hc hd).trans hr
  · intro h
    obtain ⟨M,hM,hr,hs,hc,hd⟩:=cross_fixed_rank_upper hn A B hA hB
    obtain ⟨hm,hA'⟩ := (cross_block_fixed_iff hn M hM A B).2 ⟨hs,hc,hd⟩
    exact ⟨M,hM,hr.trans h,hm,hA'⟩

omit [DecidableEq Q] in
theorem cross_trace_fixed (M : FullDensity (CX (n+1)) Q) (hs : BlockChainSupport (CR (n+1)) M)
    (A B : Matrix Q Q ℂ)
    (hd : ∀ p : SignedWord (n+1),blockAt M (wordCell p) (wordCell p)=if orientation p=1 then A else B) :
    M.trace=((2^n*(n+1).factorial : ℕ):ℂ)*(A.trace+B.trace) := by
  classical
  have he : M.trace=∑ x : CC (n+1),(blockAt M x x).trace := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply]
    rw [Fintype.sum_prod_type]
    rfl
  rw [he]
  let f : CC (n+1)→ℂ := fun x=>(blockAt M x x).trace
  have hh : (∑ x : CC (n+1),f x)=∑ x : TopCell (CR (n+1)),f x.val := by
    rw [←Finset.sum_subtype (Finset.univ.filter (Chain (CR (n+1)))) (by simp) f]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    have hh : ¬Chain (CR (n+1)) x := by simpa using hx
    simp [f,hs x x (Or.inl hh)]
  rw [hh]
  have hh' : (∑ x : TopCell (CR (n+1)),f x.val)=∑ p : SignedWord (n+1),f (wordCell p) :=
    (Fintype.sum_equiv (flagEquiv (n+1)) _ _ (fun p=>rfl)).symm
  rw [hh']
  calc
    _ = ∑ p : SignedWord (n+1),if orientation p=1 then A.trace else B.trace := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp [f]
      rw [hd]
      split <;> rfl
    _ = _ := by
      rw [Finset.sum_ite]
      have hp : (Finset.univ.filter fun p : SignedWord (n+1)=>orientation p=1).card=2^n*(n+1).factorial := by
        rw [←Fintype.card_subtype]
        exact orientation_word_card n 1
      have hn : (Finset.univ.filter fun p : SignedWord (n+1)=>¬orientation p=1).card=2^n*(n+1).factorial := by
        rw [←Fintype.card_subtype,Fintype.card_congr (signComplementEquiv n)]
        exact orientation_word_card n (-1)
      simp only [Finset.sum_const,hp,hn,nsmul_eq_mul]
      ring

/-- Normalized exact full quantum density rank iff, for arbitrary complex PSD
orientation blocks including zero and singular blocks. -/
theorem actual_cross_density_rank_iff (hn : 2≤n) (A B : Matrix Q Q ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ht : ((2^n*(n+1).factorial : ℕ):ℂ)*(A.trace+B.trace)=1) (r : ℕ) :
    (∃ M : FullDensity (CX (n+1)) Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤r ∧
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (crossTarget (A+B) j)) ∧
      blockAt M (wordCell (identityWord (n+1))) (wordCell (identityWord (n+1)))=A) ↔ (2^(n-1)*n.factorial)*(A.rank+B.rank)≤r := by
  constructor
  · rintro ⟨M,hM,_,hr,hm,hA'⟩
    exact (actual_cross_block_rank_iff hn A B hA hB r).1 ⟨M,hM,hr,hm,hA'⟩
  · intro h
    obtain ⟨M,hM,hr,hm,hA'⟩:=(actual_cross_block_rank_iff hn A B hA hB r).2 h
    obtain ⟨hs,_,hd⟩:=(cross_block_fixed_iff hn M hM A B).1 ⟨hm,hA'⟩
    have htr := cross_trace_fixed M hs A B hd
    rw [ht] at htr
    exact ⟨M,hM,htr,hr,hm,hA'⟩

/-- Exact global optimum with no fixed orientation parameter: the first-face
clique size 2^(n-1)*n.factorial times the support rank of the prescribed side block,
for the actual full tensor density and all physical reduced matrices. -/
theorem actual_cross_global_rank_iff (hn : 2≤n) (T : Matrix Q Q ℂ) (hT : T.PosSemidef)
    (ht : ((2^n*(n+1).factorial : ℕ):ℂ)*T.trace=1) (r : ℕ) :
    (∃ M : FullDensity (CX (n+1)) Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤r ∧
      ∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (crossTarget T j)) ↔
      (2^(n-1)*n.factorial)*T.rank≤r := by
  constructor
  · rintro ⟨M,hM,_,hr,hm⟩
    let A:=blockAt M (wordCell (identityWord (n+1))) (wordCell (identityWord (n+1)))
    let B:=T-A
    have hA : A.PosSemidef := hM.submatrix (fun q=>(wordCell (identityWord (n+1)),q))
    obtain ⟨_,hc,hd⟩:=(cross_block_fibre_iff hn M hM T).1 hm
    have hb : blockAt M (wordCell (mate (identityWord (n+1)) 0)) (wordCell (mate (identityWord (n+1)) 0))=B := by
      rw [hd,mate_orientation,identity_orientation]
      simp [B,A]
    have hB : B.PosSemidef := by
      rw [←hb]
      exact hM.submatrix (fun q=>(wordCell (mate (identityWord (n+1)) 0),q))
    have hAB : A+B=T := by dsimp [B]; abel
    have hsum:=psd_sum_rank_le A B hA hB
    rw [hAB] at hsum
    exact (Nat.mul_le_mul_left _ hsum).trans ((cross_fixed_rank_lower hn M hM A B hA hB hc hd).trans hr)
  · intro h
    have h0 : (0 : Matrix Q Q ℂ).PosSemidef := Matrix.PosSemidef.zero
    have htrace : ((2^n*(n+1).factorial : ℕ):ℂ)*(T.trace+(0 : Matrix Q Q ℂ).trace)=1 := by simpa using ht
    have hdim : (2^(n-1)*n.factorial)*(T.rank+(0 : Matrix Q Q ℂ).rank)≤r := by simpa using h
    obtain ⟨M,hM,htr,hr,hm,_⟩ := (actual_cross_density_rank_iff hn T 0 hT h0 htrace r).2 hdim
    exact ⟨M,hM,htr,hr,by simpa using hm⟩

end
end D5.S3.Combinatorics.Probability.Topology.CrossPolytopeBlockQuantumRank
