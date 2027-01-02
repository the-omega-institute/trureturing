/- GID: D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/SimplexBoundaryBlockQuantumRank
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact higher simplex boundary full side-register quantum marginal rank with arbitrary PSD blocks. -/
import D5.S3.Combinatorics.Probability.Topology.SimplexBoundaryFlagCarrier
import D5.S3.Combinatorics.Probability.Topology.TetrahedralBlockQuantumRank
import Mathlib.Tactic

open scoped BigOperators ComplexOrder
open Matrix Equiv Equiv.Perm
namespace D5.S3.Combinatorics.Probability.Topology.SimplexBoundaryBlockQuantumRank
open D5.S3.Combinatorics.Probability.Topology.SimplexBoundaryFlagCarrier
open D5.S3.Combinatorics.Probability.Topology.SimplexParityFlagColoring
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
open D5.S3.Combinatorics.Probability.Topology.TetrahedralBlockQuantumRank (psd_active_normalizer compose_gram psd_sum_rank_le)
noncomputable section
set_option autoImplicit false

variable {n : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

def simplexTarget (T : Matrix Q Q ℂ) (j : Fin (n+1)) (y : Facet (SX n) j) :
    Matrix Q Q ℂ := by
  classical
  exact if FacetChain (SR n) j y then T else 0

omit [Fintype Q] [DecidableEq Q] in
theorem flag_block_sum (M : FullDensity (SX n) Q) (hs : BlockChainSupport (SR n) M)
    (j : Fin (n+1)) (y : Facet (SX n) j) :
    blockMarginal M j y =
      ∑ p : Perm (Fin (n+2)),if delete j (permCell p)=y then
        blockAt M (permCell p) (permCell p) else 0 := by
  rw [block_marginal_supported_sum (SR n) M hs]
  symm
  exact Fintype.sum_equiv (flagEquiv n) _ _ (fun p=>rfl)

omit [Fintype Q] [DecidableEq Q] in
theorem block_row_two_sum (M : FullDensity (SX n) Q) (hs : BlockChainSupport (SR n) M)
    (j : Fin (n+1)) (p : Perm (Fin (n+2))) :
    blockMarginal M j (delete j (permCell p)) =
      blockAt M (permCell p) (permCell p)+
      blockAt M (permCell (p*adjacent j)) (permCell (p*adjacent j)) := by
  classical
  rw [flag_block_sum M hs]
  let f : Perm (Fin (n+2))→Matrix Q Q ℂ := fun q=>if delete j (permCell q)=delete j (permCell p) then
    blockAt M (permCell q) (permCell q) else 0
  have hh : (∑ q ∈ ({p,p*adjacent j} : Finset (Perm (Fin (n+2)))),f q)=∑ q : Perm (Fin (n+2)),f q := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    have hne : ¬(q=p ∨ q=p*adjacent j) := by simpa using hq
    have hz : delete j (permCell q)≠delete j (permCell p) := fun he=>hne ((delete_row_two p q j).1 he)
    simp [f,hz]
  change (∑ q : Perm (Fin (n+2)),f q)=_
  rw [←hh,Finset.sum_insert (by simp [Ne.symm (adjacent_different p j)]),Finset.sum_singleton]
  simp [f,delete_row_two]

/-- For every actual higher simplex boundary, the complete side-register
partial traces force literal support and the alternating matrix diagonal fibre. -/
theorem simplex_block_fibre_iff (hn : 3≤n) (M : FullDensity (SX n) Q) (hM : M.PosSemidef)
    (T : Matrix Q Q ℂ) :
    (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (simplexTarget T j)) ↔
      BlockChainSupport (SR n) M ∧ BlockSharedZero M ∧
      ∀ p : Perm (Fin (n+2)),blockAt M (permCell p) (permCell p)=
        if sign p=1 then blockAt M (permCell 1) (permCell 1)
        else T-blockAt M (permCell 1) (permCell 1) := by
  have hbase := actual_face_block_marginal_iff (n:=n+1) (by omega) (simplexBoundary n) M hM
    (simplexTarget T) (by intro j y hy; simp [simplexTarget,hy])
  rw [hbase]
  constructor
  · rintro ⟨hs,hd,hc⟩
    refine ⟨hs,hc,?_⟩
    apply adjacent_propagation T (fun p=>blockAt M (permCell p) (permCell p))
    intro p j
    rw [←block_row_two_sum M hs j p,hd]
    have hv:=chain_implies_facets (SR n) (permCell p) (permCell_chain p) j
    simp [simplexTarget,hv]
  · rintro ⟨hs,hc,hd⟩
    refine ⟨hs,?_,hc⟩
    intro j y
    by_cases hv : FacetChain (SR n) j y
    · obtain ⟨p,rfl⟩:=valid_partial_completion j y hv
      rw [block_row_two_sum M hs j p,hd p,hd (p*adjacent j)]
      by_cases he : sign p=1
      · have he' : sign (p*adjacent j)≠1 := by rw [Perm.sign_mul,he,adjacent_sign]; decide
        rw [ite_eq_left he,ite_eq_right he']
        simp [simplexTarget,hv]
      · have hn : sign p=(-1 : ℤˣ) := (Int.units_eq_one_or (sign p)).resolve_left he
        have he' : sign (p*adjacent j)=1 := by rw [Perm.sign_mul,hn,adjacent_sign]; decide
        rw [ite_eq_right he,ite_eq_left he']
        simp [simplexTarget,hv]
    · rw [flag_block_sum M hs]
      simp only [simplexTarget,hv]
      apply Finset.sum_eq_zero
      intro p _
      have hne : delete j (permCell p)≠y := by
        intro he
        apply hv
        rw [←he]
        exact chain_implies_facets (SR n) (permCell p) (permCell_chain p) j
      simp [hne]

theorem simplex_block_fixed_iff (hn : 3≤n) (M : FullDensity (SX n) Q) (hM : M.PosSemidef)
    (A B : Matrix Q Q ℂ) :
    ((∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (simplexTarget (A+B) j)) ∧
      blockAt M (permCell 1) (permCell 1)=A) ↔
      BlockChainSupport (SR n) M ∧ BlockSharedZero M ∧
      ∀ p : Perm (Fin (n+2)),blockAt M (permCell p) (permCell p)=if sign p=1 then A else B := by
  rw [simplex_block_fibre_iff hn M hM (A+B)]
  constructor
  · rintro ⟨⟨hs,hc,hd⟩,hA⟩
    refine ⟨hs,hc,?_⟩
    intro p
    rw [hd,hA]
    simp
  · rintro ⟨hs,hc,hd⟩
    have hA : blockAt M (permCell 1) (permCell 1)=A := by simpa using hd 1
    refine ⟨⟨hs,hc,?_⟩,hA⟩
    intro p
    rw [hd,hA]
    simp

/-- Restrict an actual full Gram factor to the columns of one simplex flag
and the complete side register. -/
def flagFactor {I : Type*} (G : Matrix I (SC n×Q) ℂ) (p : Perm (Fin (n+2))) :
    Matrix I Q ℂ := fun i a=>G i (permCell p,a)

omit [Fintype Q] [DecidableEq Q] in
theorem flag_factor_gram {I : Type*} [Fintype I] (G : Matrix I (SC n×Q) ℂ)
    (p q : Perm (Fin (n+2))) :
    (flagFactor G p)ᴴ*flagFactor G q=blockAt (Gᴴ*G) (permCell p) (permCell q) := rfl

/-- Exact lower bound from the actual clique of all flags with first vertex zero,
with independently normalized arbitrary PSD side blocks of both signs. -/
theorem simplex_fixed_rank_lower (hn : 3≤n) (M : FullDensity (SX n) Q) (hM : M.PosSemidef)
    (A B : Matrix Q Q ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hc : BlockSharedZero M)
    (hd : ∀ p : Perm (Fin (n+2)),blockAt M (permCell p) (permCell p)=if sign p=1 then A else B) :
    ((n+1).factorial/2)*(A.rank+B.rank)≤M.rank := by
  classical
  obtain ⟨G,hG⟩:=psd_exact_rank_gram M hM
  obtain ⟨L,hL⟩:=psd_active_normalizer A hA
  obtain ⟨N,hN⟩:=psd_active_normalizer B hB
  let U := fun p : CanonicalPalette n 1=>flagFactor G p.val*L
  let V := fun p : CanonicalPalette n (-1)=>flagFactor G p.val*N
  have hU (p : CanonicalPalette n 1) : (U p)ᴴ*U p=1 := by
    change (flagFactor G p.val*L)ᴴ*(flagFactor G p.val*L)=1
    rw [compose_gram,flag_factor_gram,hG,hd,p.property.2]
    simp [hL]
  have hV (p : CanonicalPalette n (-1)) : (V p)ᴴ*V p=1 := by
    change (flagFactor G p.val*N)ᴴ*(flagFactor G p.val*N)=1
    rw [compose_gram,flag_factor_gram,hG,hd,p.property.2]
    simp [hN]
  have hz {e f : ℤˣ} (p : CanonicalPalette n e) (q : CanonicalPalette n f)
      (hne : p.val≠q.val) : (flagFactor G p.val)ᴴ*flagFactor G q.val=0 := by
    rw [flag_factor_gram,hG]
    exact hc _ _ (fun he=>hne (permCell_injective he)) (actual_first_clique_shared e f p q)
  let W : Matrix (Fin M.rank)
      (Sum (CanonicalPalette n 1×Fin A.rank) (CanonicalPalette n (-1)×Fin B.rank)) ℂ :=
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
      · have hn' : i.val≠j.val := fun hh=>he (Subtype.ext hh)
        change ((flagFactor G i.val*L)ᴴ*(flagFactor G j.val*L)) a b=_
        rw [compose_gram,hz i j hn',Matrix.mul_zero,Matrix.zero_mul]
        simp [he]
    · change ((U i)ᴴ*V j) a b=_
      have hn' : i.val≠j.val := fun hh=>by have hsign:=congrArg sign hh; rw [i.property.2,j.property.2] at hsign; contradiction
      change ((flagFactor G i.val*L)ᴴ*(flagFactor G j.val*N)) a b=_
      rw [compose_gram,hz i j hn',Matrix.mul_zero,Matrix.zero_mul]
      simp
    · change ((V i)ᴴ*U j) a b=_
      have hn' : i.val≠j.val := fun hh=>by have hsign:=congrArg sign hh; rw [i.property.2,j.property.2] at hsign; contradiction
      change ((flagFactor G i.val*N)ᴴ*(flagFactor G j.val*L)) a b=_
      rw [compose_gram,hz i j hn',Matrix.mul_zero,Matrix.zero_mul]
      simp
    · change ((V i)ᴴ*V j) a b=_
      by_cases he:i=j
      · subst j
        rw [hV]; simp [Matrix.one_apply]
      · have hn' : i.val≠j.val := fun hh=>he (Subtype.ext hh)
        change ((flagFactor G i.val*N)ᴴ*(flagFactor G j.val*N)) a b=_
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
  Sum (Fin ((n+1).factorial/2)×Fin p) (Fin ((n+1).factorial/2)×Fin q)

def positiveSlot {p q : ℕ} (c : Fin ((n+1).factorial/2)) : Fin p→PaletteRows n p q := fun a=>Sum.inl (c,a)
def negativeSlot {p q : ℕ} (c : Fin ((n+1).factorial/2)) : Fin q→PaletteRows n p q := fun a=>Sum.inr (c,a)

theorem positive_slot_injective {p q : ℕ} (c : Fin ((n+1).factorial/2)) :
    Function.Injective (positiveSlot (n:=n) (p:=p) (q:=q) c) := by
  intro a b h
  exact congrArg Prod.snd (Sum.inl.inj h)

theorem negative_slot_injective {p q : ℕ} (c : Fin ((n+1).factorial/2)) :
    Function.Injective (negativeSlot (n:=n) (p:=p) (q:=q) c) := by
  intro a b h
  exact congrArg Prod.snd (Sum.inr.inj h)

def flagOrientationFactor {p q : ℕ}
    (cp : {f : Perm (Fin (n+2)) // sign f=1}→Fin ((n+1).factorial/2))
    (cq : {f : Perm (Fin (n+2)) // sign f=(-1 : ℤˣ)}→Fin ((n+1).factorial/2))
    (L : Matrix (Fin p) Q ℂ) (N : Matrix (Fin q) Q ℂ) (f : Perm (Fin (n+2))) :
    Matrix (PaletteRows n p q) Q ℂ :=
  if h : sign f=1 then coordinateFrame (positiveSlot (cp ⟨f,h⟩))*L
  else coordinateFrame (negativeSlot (cq ⟨f,(Int.units_eq_one_or (sign f)).resolve_left h⟩))*N

omit [Fintype Q] [DecidableEq Q] in
theorem orientation_factor_diag {p q : ℕ}
    (cp : {f : Perm (Fin (n+2)) // sign f=1}→Fin ((n+1).factorial/2))
    (cq : {f : Perm (Fin (n+2)) // sign f=(-1 : ℤˣ)}→Fin ((n+1).factorial/2))
    (L : Matrix (Fin p) Q ℂ) (N : Matrix (Fin q) Q ℂ) (f : Perm (Fin (n+2))) :
    (flagOrientationFactor cp cq L N f)ᴴ*flagOrientationFactor cp cq L N f =
      if sign f=1 then Lᴴ*L else Nᴴ*N := by
  unfold flagOrientationFactor
  split_ifs with h
  · rw [compose_gram,coordinate_isometry _ (positive_slot_injective (q:=q) _)]; simp
  · rw [compose_gram,coordinate_isometry _ (negative_slot_injective (p:=p) _)]; simp

omit [Fintype Q] [DecidableEq Q] in
theorem orientation_factor_cross {p q : ℕ}
    (cp : {f : Perm (Fin (n+2)) // sign f=1}→Fin ((n+1).factorial/2))
    (cq : {f : Perm (Fin (n+2)) // sign f=(-1 : ℤˣ)}→Fin ((n+1).factorial/2))
    (hp : ∀ f g,f≠g→Shares (permCell f.val) (permCell g.val)→cp f≠cp g)
    (hq : ∀ f g,f≠g→Shares (permCell f.val) (permCell g.val)→cq f≠cq g)
    (L : Matrix (Fin p) Q ℂ) (N : Matrix (Fin q) Q ℂ)
    (f g : Perm (Fin (n+2))) (hne : f≠g) (hs : Shares (permCell f) (permCell g)) :
    (flagOrientationFactor cp cq L N f)ᴴ*flagOrientationFactor cp cq L N g=0 := by
  by_cases hf : sign f=1 <;> by_cases hg : sign g=1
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
    have hf'  := (Int.units_eq_one_or (sign f)).resolve_left hf
    have hg' := (Int.units_eq_one_or (sign g)).resolve_left hg
    have hc := hq ⟨f,hf'⟩ ⟨g,hg'⟩ (fun he=>hne (congrArg Subtype.val he)) hs
    rw [compose_gram,coordinate_orthogonal]
    · simp
    · intro a b h
      exact hc (congrArg Prod.fst (Sum.inr.inj h))

/-- Full actual tensor factor from the permutation-indexed flag factors,
extended by zero to each invalid complete cell. -/
def extendFlagFactor {I : Type*} (H : Perm (Fin (n+2))→Matrix I Q ℂ) :
    Matrix I (SC n×Q) ℂ := by
  classical
  exact fun i x=>if h : Chain (SR n) x.1 then H ((flagEquiv n).symm ⟨x.1,h⟩) i x.2 else 0

omit [Fintype Q] [DecidableEq Q] in
theorem extend_flag_factor_at {I : Type*} (H : Perm (Fin (n+2))→Matrix I Q ℂ)
    (p : Perm (Fin (n+2))) : flagFactor (extendFlagFactor H) p=H p := by
  classical
  ext i a
  change (if hh : Chain (SR n) (permCell p) then
    H ((flagEquiv n).symm ⟨permCell p,hh⟩) i a else 0)=H p i a
  rw [dite_eq_left (permCell_chain p)]
  have he : (flagEquiv n).symm ⟨permCell p,permCell_chain p⟩=p := (flagEquiv n).symm_apply_apply p
  rw [he]

omit [Fintype Q] [DecidableEq Q] in
theorem extend_flag_support {I : Type*} [Fintype I] (H : Perm (Fin (n+2))→Matrix I Q ℂ) :
    BlockChainSupport (SR n) ((extendFlagFactor H)ᴴ*extendFlagFactor H) := by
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
theorem extend_flag_gram {I : Type*} [Fintype I] (H : Perm (Fin (n+2))→Matrix I Q ℂ)
    (p q : Perm (Fin (n+2))) :
    blockAt ((extendFlagFactor H)ᴴ*extendFlagFactor H) (permCell p) (permCell q)=
      (H p)ᴴ*H q := by
  rw [←flag_factor_gram,extend_flag_factor_at,extend_flag_factor_at]

/-- Exact upper rank, using the actual arbitrary-order orientation coloring
and complete side-register physical Gram factor on every actual full cell. -/
theorem simplex_fixed_rank_upper (hn : 3≤n) (A B : Matrix Q Q ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ M : FullDensity (SX n) Q,M.PosSemidef ∧
      M.rank≤((n+1).factorial/2)*(A.rank+B.rank) ∧ BlockChainSupport (SR n) M ∧ BlockSharedZero M ∧
      ∀ p : Perm (Fin (n+2)),blockAt M (permCell p) (permCell p)=if sign p=1 then A else B := by
  classical
  obtain ⟨L,hL⟩:=psd_exact_rank_gram A hA
  obtain ⟨N,hN⟩:=psd_exact_rank_gram B hB
  obtain ⟨cp,hp⟩:=actual_orientation_coloring hn 1
  obtain ⟨cq,hq⟩:=actual_orientation_coloring hn (-1)
  let H:=flagOrientationFactor cp cq L N
  let G:=extendFlagFactor H
  let M:=Gᴴ*G
  have hM : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self G
  have hs : BlockChainSupport (SR n) M := extend_flag_support H
  refine ⟨M,hM,?_,hs,?_,?_⟩
  · change (Gᴴ*G).rank≤_
    rw [Matrix.rank_conjTranspose_mul_self]
    exact G.rank_le_card_height.trans (by simp [PaletteRows,Nat.mul_add])
  · intro x y hne hshare
    by_cases hx : Chain (SR n) x
    · by_cases hy : Chain (SR n) y
      · let p:=chainPerm x hx
        let q:=chainPerm y hy
        have hpx : permCell p=x := permCell_chainPerm x hx
        have hqy : permCell q=y := permCell_chainPerm y hy
        have hneq : p≠q := fun h=>hne (hpx.symm.trans ((congrArg permCell h).trans hqy))
        have hsh : Shares (permCell p) (permCell q) := by rwa [hpx,hqy]
        rw [←hpx,←hqy]
        exact (extend_flag_gram H p q).trans (orientation_factor_cross cp cq hp hq L N p q hneq hsh)
      · exact hs x y (Or.inr hy)
    · exact hs x y (Or.inl hx)
  · intro p
    change blockAt (Gᴴ*G) (permCell p) (permCell p)=_
    rw [extend_flag_gram,orientation_factor_diag,hL,hN]

/-- Exact fixed-side-block rank law on all original higher-simplex full
tensor density matrices and their actual complete reduced matrices. -/
theorem actual_simplex_block_rank_iff (hn : 3≤n) (A B : Matrix Q Q ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (r : ℕ) :
    (∃ M : FullDensity (SX n) Q,M.PosSemidef ∧ M.rank≤r ∧
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (simplexTarget (A+B) j)) ∧
      blockAt M (permCell 1) (permCell 1)=A) ↔ ((n+1).factorial/2)*(A.rank+B.rank)≤r := by
  constructor
  · rintro ⟨M,hM,hr,hm,hA'⟩
    obtain ⟨_,hc,hd⟩ := (simplex_block_fixed_iff hn M hM A B).1 ⟨hm,hA'⟩
    exact (simplex_fixed_rank_lower hn M hM A B hA hB hc hd).trans hr
  · intro h
    obtain ⟨M,hM,hr,hs,hc,hd⟩:=simplex_fixed_rank_upper hn A B hA hB
    obtain ⟨hm,hA'⟩ := (simplex_block_fixed_iff hn M hM A B).2 ⟨hs,hc,hd⟩
    exact ⟨M,hM,hr.trans h,hm,hA'⟩

omit [DecidableEq Q] in
theorem simplex_trace_fixed (M : FullDensity (SX n) Q) (hs : BlockChainSupport (SR n) M)
    (A B : Matrix Q Q ℂ)
    (hd : ∀ p : Perm (Fin (n+2)),blockAt M (permCell p) (permCell p)=if sign p=1 then A else B) :
    M.trace=(((n+2).factorial/2 : ℕ):ℂ)*(A.trace+B.trace) := by
  classical
  have he : M.trace=∑ x : SC n,(blockAt M x x).trace := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply]
    rw [Fintype.sum_prod_type]
    rfl
  rw [he]
  let f : SC n→ℂ := fun x=>(blockAt M x x).trace
  have hh : (∑ x : SC n,f x)=∑ x : TopCell (SR n),f x.val := by
    rw [←Finset.sum_subtype (Finset.univ.filter (Chain (SR n))) (by simp) f]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    have hh : ¬Chain (SR n) x := by simpa using hx
    simp [f,hs x x (Or.inl hh)]
  rw [hh]
  have hh' : (∑ x : TopCell (SR n),f x.val)=∑ p : Perm (Fin (n+2)),f (permCell p) :=
    (Fintype.sum_equiv (flagEquiv n) _ _ (fun p=>rfl)).symm
  rw [hh']
  calc
    _ = ∑ p : Perm (Fin (n+2)),if sign p=1 then A.trace else B.trace := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp [f]
      rw [hd]
      split <;> rfl
    _ = _ := by
      rw [Finset.sum_ite]
      have hp : (Finset.univ.filter fun p : Perm (Fin (n+2))=>sign p=1).card=(n+2).factorial/2 := by
        rw [←Fintype.card_subtype]
        exact positive_permutation_card (n:=n+1) (by omega)
      have hn : (Finset.univ.filter fun p : Perm (Fin (n+2))=>¬sign p=1).card=(n+2).factorial/2 := by
        rw [←Fintype.card_subtype,Fintype.card_congr (signComplementEquiv (n+1)),
          Fintype.card_congr (negativeSignEquiv (n+1) (by omega))]
        exact positive_permutation_card (n:=n+1) (by omega)
      simp only [Finset.sum_const,hp,hn,nsmul_eq_mul]
      ring

/-- Normalized exact full quantum density rank iff, for arbitrary complex PSD
orientation blocks including zero and singular blocks. -/
theorem actual_simplex_density_rank_iff (hn : 3≤n) (A B : Matrix Q Q ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ht : (((n+2).factorial/2 : ℕ):ℂ)*(A.trace+B.trace)=1) (r : ℕ) :
    (∃ M : FullDensity (SX n) Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤r ∧
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (simplexTarget (A+B) j)) ∧
      blockAt M (permCell 1) (permCell 1)=A) ↔ ((n+1).factorial/2)*(A.rank+B.rank)≤r := by
  constructor
  · rintro ⟨M,hM,_,hr,hm,hA'⟩
    exact (actual_simplex_block_rank_iff hn A B hA hB r).1 ⟨M,hM,hr,hm,hA'⟩
  · intro h
    obtain ⟨M,hM,hr,hm,hA'⟩:=(actual_simplex_block_rank_iff hn A B hA hB r).2 h
    obtain ⟨hs,_,hd⟩:=(simplex_block_fixed_iff hn M hM A B).1 ⟨hm,hA'⟩
    have htr := simplex_trace_fixed M hs A B hd
    rw [ht] at htr
    exact ⟨M,hM,htr,hr,hm,hA'⟩

/-- Exact global optimum with no fixed orientation parameter: the first-face
clique half-factorial times the support rank of the prescribed side block,
for the actual full tensor density and all physical reduced matrices. -/
theorem actual_simplex_global_rank_iff (hn : 3≤n) (T : Matrix Q Q ℂ) (hT : T.PosSemidef)
    (ht : (((n+2).factorial/2 : ℕ):ℂ)*T.trace=1) (r : ℕ) :
    (∃ M : FullDensity (SX n) Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤r ∧
      ∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (simplexTarget T j)) ↔
      ((n+1).factorial/2)*T.rank≤r := by
  constructor
  · rintro ⟨M,hM,_,hr,hm⟩
    let A:=blockAt M (permCell 1) (permCell 1)
    let B:=T-A
    have hA : A.PosSemidef := hM.submatrix (fun q=>(permCell 1,q))
    obtain ⟨_,hc,hd⟩:=(simplex_block_fibre_iff hn M hM T).1 hm
    have hb : blockAt M (permCell (adjacent 0)) (permCell (adjacent 0))=B := by
      rw [hd,adjacent_sign]
      simp [B,A]
    have hB : B.PosSemidef := by
      rw [←hb]
      exact hM.submatrix (fun q=>(permCell (adjacent 0),q))
    have hAB : A+B=T := by dsimp [B]; abel
    have hsum:=psd_sum_rank_le A B hA hB
    rw [hAB] at hsum
    exact (Nat.mul_le_mul_left _ hsum).trans ((simplex_fixed_rank_lower hn M hM A B hA hB hc hd).trans hr)
  · intro h
    have h0 : (0 : Matrix Q Q ℂ).PosSemidef := Matrix.PosSemidef.zero
    have htrace : (((n+2).factorial/2 : ℕ):ℂ)*(T.trace+(0 : Matrix Q Q ℂ).trace)=1 := by simpa using ht
    have hdim : ((n+1).factorial/2)*(T.rank+(0 : Matrix Q Q ℂ).rank)≤r := by simpa using h
    obtain ⟨M,hM,htr,hr,hm,_⟩ := (actual_simplex_density_rank_iff hn T 0 hT h0 htrace r).2 hdim
    exact ⟨M,hM,htr,hr,by simpa using hm⟩

end
end D5.S3.Combinatorics.Probability.Topology.SimplexBoundaryBlockQuantumRank
