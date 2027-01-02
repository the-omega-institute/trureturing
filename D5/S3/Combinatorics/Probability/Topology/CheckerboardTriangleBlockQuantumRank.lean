/- GID: D5/S3/Combinatorics/Probability/Topology/CheckerboardTriangleBlockQuantumRank
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/CheckerboardTriangleBlockQuantumRank
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact checkerboard triangular surface boundary full side-register quantum marginal rank with arbitrary PSD blocks. -/
import D5.S3.Combinatorics.Probability.Topology.CheckerboardTriangleFlagColoring
import D5.S3.Combinatorics.Probability.Topology.CrossPolytopeBlockQuantumRank
import D5.S3.Combinatorics.Probability.Topology.TetrahedralBlockQuantumRank
import Mathlib.Tactic

open scoped BigOperators ComplexOrder
open Matrix Equiv Equiv.Perm
namespace D5.S3.Combinatorics.Probability.Topology.CheckerboardTriangleBlockQuantumRank
open D5.S3.Combinatorics.Probability.Topology.CheckerboardTriangleFlagCarrier
open D5.S3.Combinatorics.Probability.Topology.CheckerboardTriangleFlagColoring
open D5.S3.Combinatorics.Probability.Topology.CrossPolytopeBlockQuantumRank (coordinateFrame coordinate_gram coordinate_isometry coordinate_orthogonal)
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
open D5.S3.Combinatorics.Probability.Topology.TetrahedralBlockQuantumRank (psd_active_normalizer compose_gram psd_sum_rank_le)
noncomputable section
set_option autoImplicit false

variable {V F:Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
variable (S:SurfaceData V F) {k:ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

def surfaceTarget (S:SurfaceData V F) (T : Matrix Q Q ℂ) (j : Fin 3) (y : Facet (SX S) j) :
    Matrix Q Q ℂ := by
  classical
  exact if FacetChain (SR S) j y then T else 0

omit [Fintype Q] [DecidableEq Q] in
theorem flag_block_sum (M : FullDensity (SX S) Q) (hs : BlockChainSupport (SR S) M)
    (j : Fin 3) (y : Facet (SX S) j) :
    blockMarginal M j y =
      ∑ p : FlagWord F,if delete j (wordCell S p)=y then
        blockAt M (wordCell S p) (wordCell S p) else 0 := by
  rw [block_marginal_supported_sum (SR S) M hs]
  symm
  exact Fintype.sum_equiv (flagEquiv S) _ _ (fun p=>rfl)

omit [Fintype Q] [DecidableEq Q] in
theorem block_row_two_sum (M : FullDensity (SX S) Q) (hs : BlockChainSupport (SR S) M)
    (j : Fin 3) (p : FlagWord F) :
    blockMarginal M j (delete j (wordCell S p)) =
      blockAt M (wordCell S p) (wordCell S p)+
      blockAt M (wordCell S (orientationMate S p j)) (wordCell S (orientationMate S p j)) := by
  classical
  rw [flag_block_sum S M hs]
  let f : FlagWord F→Matrix Q Q ℂ := fun q=>if delete j (wordCell S q)=delete j (wordCell S p) then
    blockAt M (wordCell S q) (wordCell S q) else 0
  have hh : (∑ q ∈ ({p,orientationMate S p j} : Finset (FlagWord F)),f q)=∑ q : FlagWord F,f q := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    have hne : ¬(q=p ∨ q=orientationMate S p j) := by simpa using hq
    have hz : delete j (wordCell S q)≠delete j (wordCell S p) := fun he=>hne ((delete_row_two S p q j).1 he)
    simp [f,hz]
  change (∑ q : FlagWord F,f q)=_
  rw [←hh,Finset.sum_insert (by simp [Ne.symm (orientation_mate_ne S p j)]),Finset.sum_singleton]
  simp [f,delete_row_two S]

/-- For every actual checkerboard triangular surface boundary, the complete side-register
partial traces force literal support and the alternating matrix diagonal fibre. -/
theorem surface_block_fibre_iff (a:F) (M : FullDensity (SX S) Q) (hM : M.PosSemidef)
    (T : Matrix Q Q ℂ) :
    (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (surfaceTarget S T j)) ↔
      BlockChainSupport (SR S) M ∧ BlockSharedZero M ∧
      ∀ p : FlagWord F,blockAt M (wordCell S p) (wordCell S p)=
        if p.2.2=false then blockAt M (wordCell S ((a,0,false))) (wordCell S ((a,0,false)))
        else T-blockAt M (wordCell S ((a,0,false))) (wordCell S ((a,0,false))) := by
  have hbase := actual_face_block_marginal_iff (n:=3) (by decide) (faceComplex S) M hM
    (surfaceTarget S T) (by intro j y hy; simp [surfaceTarget,hy])
  rw [hbase]
  constructor
  · rintro ⟨hs,hd,hc⟩
    refine ⟨hs,hc,?_⟩
    intro p
    rw [show (if p.2.2=false then blockAt M (wordCell S (a,0,false)) (wordCell S (a,0,false)) else T-blockAt M (wordCell S (a,0,false)) (wordCell S (a,0,false))) =
      (if p.2.2 then T-blockAt M (wordCell S (a,0,false)) (wordCell S (a,0,false)) else blockAt M (wordCell S (a,0,false)) (wordCell S (a,0,false))) by cases p.2.2 <;> rfl]
    apply signed_propagation S T (fun p=>blockAt M (wordCell S p) (wordCell S p)) _ a p
    intro p j
    rw [←block_row_two_sum S M hs j p,hd]
    have hv:=chain_implies_facets (SR S) (wordCell S p) (wordCell_chain S p) j
    simp [surfaceTarget,hv]
  · rintro ⟨hs,hc,hd⟩
    refine ⟨hs,?_,hc⟩
    intro j y
    by_cases hv : FacetChain (SR S) j y
    · obtain ⟨p,rfl⟩:=valid_partial_completion S j y hv
      rw [block_row_two_sum S M hs j p,hd p,hd (orientationMate S p j)]
      by_cases he : p.2.2=false
      · have he' : (orientationMate S p j).2.2≠false := by rw [mate_sign S,he]; decide
        rw [ite_eq_left he,ite_eq_right he']
        simp [surfaceTarget,hv]
      · have hn : p.2.2=true := Bool.eq_true_of_not_eq_false he
        have he' : (orientationMate S p j).2.2=false := by rw [mate_sign S,hn]; decide
        rw [ite_eq_right he,ite_eq_left he']
        simp [surfaceTarget,hv]
    · rw [flag_block_sum S M hs]
      simp only [surfaceTarget,hv]
      apply Finset.sum_eq_zero
      intro p _
      have hne : delete j (wordCell S p)≠y := by
        intro he
        apply hv
        rw [←he]
        exact chain_implies_facets (SR S) (wordCell S p) (wordCell_chain S p) j
      simp [hne]

theorem surface_block_fixed_iff (a:F) (M : FullDensity (SX S) Q) (hM : M.PosSemidef)
    (A B : Matrix Q Q ℂ) :
    ((∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (surfaceTarget S (A+B) j)) ∧
      blockAt M (wordCell S ((a,0,false))) (wordCell S ((a,0,false)))=A) ↔
      BlockChainSupport (SR S) M ∧ BlockSharedZero M ∧
      ∀ p : FlagWord F,blockAt M (wordCell S p) (wordCell S p)=if p.2.2=false then A else B := by
  rw [surface_block_fibre_iff S a M hM (A+B)]
  constructor
  · rintro ⟨⟨hs,hc,hd⟩,hA⟩
    refine ⟨hs,hc,?_⟩
    intro p
    rw [hd,hA]
    simp
  · rintro ⟨hs,hc,hd⟩
    have hA : blockAt M (wordCell S ((a,0,false))) (wordCell S ((a,0,false)))=A := by simpa using hd ((a,0,false))
    refine ⟨⟨hs,hc,?_⟩,hA⟩
    intro p
    rw [hd,hA]
    simp

/-- Restrict an actual full Gram factor to the columns of one cross flag
and the complete side register. -/
def flagFactor {I : Type*} (G : Matrix I (SC S×Q) ℂ) (p : FlagWord F) :
    Matrix I Q ℂ := fun i a=>G i (wordCell S p,a)

omit [Fintype Q] [DecidableEq Q] in
theorem flag_factor_gram {I : Type*} [Fintype I] (G : Matrix I (SC S×Q) ℂ)
    (p q : FlagWord F) :
    (flagFactor S G p)ᴴ*flagFactor S G q=blockAt (Gᴴ*G) (wordCell S p) (wordCell S q) := rfl

/-- Actual maximal-original-vertex clique bound, both orientation classes. -/
theorem surface_fixed_rank_lower (v:V) (M:FullDensity (SX S) Q) (hM:M.PosSemidef)
    (A B:Matrix Q Q ℂ) (hA:A.PosSemidef) (hB:B.PosSemidef) (hc:BlockSharedZero M)
    (hd:∀ p:FlagWord F,blockAt M (wordCell S p) (wordCell S p)=if p.2.2=false then A else B) :
    vertexDegree S v*(A.rank+B.rank)≤M.rank := by
  classical
  obtain ⟨G,hG⟩:=psd_exact_rank_gram M hM
  obtain ⟨L,hL⟩:=psd_active_normalizer A hA
  obtain ⟨N,hN⟩:=psd_active_normalizer B hB
  let U:=fun p:VertexFaces S v=>flagFactor S G (cliqueWord S v false p)*L
  let W:=fun p:VertexFaces S v=>flagFactor S G (cliqueWord S v true p)*N
  have hU (p:VertexFaces S v) : (U p)ᴴ*U p=1 := by
    change (flagFactor S G (cliqueWord S v false p)*L)ᴴ*(flagFactor S G (cliqueWord S v false p)*L)=1
    rw [compose_gram,flag_factor_gram S,hG,hd,clique_sign]
    simp [hL]
  have hW (p:VertexFaces S v) : (W p)ᴴ*W p=1 := by
    change (flagFactor S G (cliqueWord S v true p)*N)ᴴ*(flagFactor S G (cliqueWord S v true p)*N)=1
    rw [compose_gram,flag_factor_gram S,hG,hd,clique_sign]
    simp [hN]
  have hz (a b:Bool) (p q:VertexFaces S v)
      (hne:cliqueWord S v a p≠cliqueWord S v b q) :
      (flagFactor S G (cliqueWord S v a p))ᴴ*flagFactor S G (cliqueWord S v b q)=0 := by
    rw [flag_factor_gram S,hG]
    exact hc _ _ (fun he=>hne (wordCell_injective S he)) (clique_shared S v a b p q)
  let H:Matrix (Fin M.rank)
      (Sum (VertexFaces S v×Fin A.rank) (VertexFaces S v×Fin B.rank)) ℂ :=
    fun k a=>match a with | Sum.inl pa=>U pa.1 k pa.2 | Sum.inr pa=>W pa.1 k pa.2
  have hH:Hᴴ*H=1 := by
    ext x y
    rcases x with ⟨i,a⟩|⟨i,a⟩ <;> rcases y with ⟨j,b⟩|⟨j,b⟩
    · change ((U i)ᴴ*U j) a b=_
      by_cases he:i=j
      · subst j; rw [hU]; simp [Matrix.one_apply]
      · have hn:cliqueWord S v false i≠cliqueWord S v false j :=
          fun hh=>he (clique_word_injective S v false hh)
        change ((flagFactor S G (cliqueWord S v false i)*L)ᴴ*(flagFactor S G (cliqueWord S v false j)*L)) a b=_
        rw [compose_gram,hz false false i j hn,Matrix.mul_zero,Matrix.zero_mul]
        simp [he]
    · change ((U i)ᴴ*W j) a b=_
      have hn:cliqueWord S v false i≠cliqueWord S v true j := by
        intro hh; have he:=congrArg (fun p:FlagWord F=>p.2.2) hh
        rw [clique_sign,clique_sign] at he; contradiction
      change ((flagFactor S G (cliqueWord S v false i)*L)ᴴ*(flagFactor S G (cliqueWord S v true j)*N)) a b=_
      rw [compose_gram,hz false true i j hn,Matrix.mul_zero,Matrix.zero_mul]
      simp
    · change ((W i)ᴴ*U j) a b=_
      have hn:cliqueWord S v true i≠cliqueWord S v false j := by
        intro hh; have he:=congrArg (fun p:FlagWord F=>p.2.2) hh
        rw [clique_sign,clique_sign] at he; contradiction
      change ((flagFactor S G (cliqueWord S v true i)*N)ᴴ*(flagFactor S G (cliqueWord S v false j)*L)) a b=_
      rw [compose_gram,hz true false i j hn,Matrix.mul_zero,Matrix.zero_mul]
      simp
    · change ((W i)ᴴ*W j) a b=_
      by_cases he:i=j
      · subst j; rw [hW]; simp [Matrix.one_apply]
      · have hn:cliqueWord S v true i≠cliqueWord S v true j :=
          fun hh=>he (clique_word_injective S v true hh)
        change ((flagFactor S G (cliqueWord S v true i)*N)ᴴ*(flagFactor S G (cliqueWord S v true j)*N)) a b=_
        rw [compose_gram,hz true true i j hn,Matrix.mul_zero,Matrix.zero_mul]
        simp [he]
  have hr:=congrArg Matrix.rank hH
  rw [Matrix.rank_conjTranspose_mul_self,Matrix.rank_one] at hr
  have hle:=H.rank_le_card_height
  rw [hr] at hle
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,clique_card] at hle
  simpa only [Nat.mul_add] using hle

abbrev PaletteRows (k p q : ℕ) :=
  Sum (Fin (2*k)×Fin p) (Fin (2*k)×Fin q)

def positiveSlot {p q : ℕ} (c : Fin (2*k)) : Fin p→PaletteRows k p q := fun a=>Sum.inl (c,a)
def negativeSlot {p q : ℕ} (c : Fin (2*k)) : Fin q→PaletteRows k p q := fun a=>Sum.inr (c,a)

theorem positive_slot_injective {p q : ℕ} (c : Fin (2*k)) :
    Function.Injective (positiveSlot (k:=k) (p:=p) (q:=q) c) := by
  intro a b h
  exact congrArg Prod.snd (Sum.inl.inj h)

theorem negative_slot_injective {p q : ℕ} (c : Fin (2*k)) :
    Function.Injective (negativeSlot (k:=k) (p:=p) (q:=q) c) := by
  intro a b h
  exact congrArg Prod.snd (Sum.inr.inj h)

def flagOrientationFactor {p q : ℕ}
    (cp : {f : FlagWord F // f.2.2=false}→Fin (2*k))
    (cq : {f : FlagWord F // f.2.2=true}→Fin (2*k))
    (L : Matrix (Fin p) Q ℂ) (N : Matrix (Fin q) Q ℂ) (f : FlagWord F) :
    Matrix (PaletteRows k p q) Q ℂ :=
  if h : f.2.2=false then coordinateFrame (positiveSlot (cp ⟨f,h⟩))*L
  else coordinateFrame (negativeSlot (cq ⟨f,Bool.eq_true_of_not_eq_false h⟩))*N

omit [Fintype Q] [DecidableEq Q] in
omit [Fintype F] [DecidableEq F] in
theorem orientation_factor_diag {p q : ℕ}
    (cp : {f : FlagWord F // f.2.2=false}→Fin (2*k))
    (cq : {f : FlagWord F // f.2.2=true}→Fin (2*k))
    (L : Matrix (Fin p) Q ℂ) (N : Matrix (Fin q) Q ℂ) (f : FlagWord F) :
    (flagOrientationFactor cp cq L N f)ᴴ*flagOrientationFactor cp cq L N f =
      if f.2.2=false then Lᴴ*L else Nᴴ*N := by
  unfold flagOrientationFactor
  split_ifs with h
  · rw [compose_gram,coordinate_isometry _ (positive_slot_injective (q:=q) _)]; simp
  · rw [compose_gram,coordinate_isometry _ (negative_slot_injective (p:=p) _)]; simp

omit [Fintype Q] [DecidableEq Q] in
theorem orientation_factor_cross {p q : ℕ}
    (cp : {f : FlagWord F // f.2.2=false}→Fin (2*k))
    (cq : {f : FlagWord F // f.2.2=true}→Fin (2*k))
    (hp : ∀ f g,f≠g→Shares (wordCell S f.val) (wordCell S g.val)→cp f≠cp g)
    (hq : ∀ f g,f≠g→Shares (wordCell S f.val) (wordCell S g.val)→cq f≠cq g)
    (L : Matrix (Fin p) Q ℂ) (N : Matrix (Fin q) Q ℂ)
    (f g : FlagWord F) (hne : f≠g) (hs : Shares (wordCell S f) (wordCell S g)) :
    (flagOrientationFactor cp cq L N f)ᴴ*flagOrientationFactor cp cq L N g=0 := by
  by_cases hf : f.2.2=false <;> by_cases hg : g.2.2=false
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
    have hf'  := Bool.eq_true_of_not_eq_false hf
    have hg' := Bool.eq_true_of_not_eq_false hg
    have hc := hq ⟨f,hf'⟩ ⟨g,hg'⟩ (fun he=>hne (congrArg Subtype.val he)) hs
    rw [compose_gram,coordinate_orthogonal]
    · simp
    · intro a b h
      exact hc (congrArg Prod.fst (Sum.inr.inj h))

/-- Full actual tensor factor from the permutation-indexed flag factors,
extended by zero to each invalid complete cell. -/
def extendFlagFactor {I : Type*} (H : FlagWord F→Matrix I Q ℂ) :
    Matrix I (SC S×Q) ℂ := by
  classical
  exact fun i x=>if h : Chain (SR S) x.1 then H ((flagEquiv S).symm ⟨x.1,h⟩) i x.2 else 0

omit [Fintype Q] [DecidableEq Q] in
theorem extend_flag_factor_at {I : Type*} (H : FlagWord F→Matrix I Q ℂ)
    (p : FlagWord F) : flagFactor S (extendFlagFactor S H) p=H p := by
  classical
  ext i a
  change (if hh : Chain (SR S) (wordCell S p) then
    H ((flagEquiv S).symm ⟨wordCell S p,hh⟩) i a else 0)=H p i a
  rw [dite_eq_left (wordCell_chain S p)]
  have he : (flagEquiv S).symm ⟨wordCell S p,wordCell_chain S p⟩=p := (flagEquiv S).symm_apply_apply p
  rw [he]

omit [Fintype Q] [DecidableEq Q] in
theorem extend_flag_support {I : Type*} [Fintype I] (H : FlagWord F→Matrix I Q ℂ) :
    BlockChainSupport (SR S) ((extendFlagFactor S H)ᴴ*extendFlagFactor S H) := by
  classical
  intro x y hs
  ext a b
  change (∑ i : I,star (extendFlagFactor S H i (x,a))*extendFlagFactor S H i (y,b))=0
  apply Finset.sum_eq_zero
  intro i _
  rcases hs with hx|hy
  · simp [extendFlagFactor,hx]
  · simp [extendFlagFactor,hy]

omit [Fintype Q] [DecidableEq Q] in
theorem extend_flag_gram {I : Type*} [Fintype I] (H : FlagWord F→Matrix I Q ℂ)
    (p q : FlagWord F) :
    blockAt ((extendFlagFactor S H)ᴴ*extendFlagFactor S H) (wordCell S p) (wordCell S q)=
      (H p)ᴴ*H q := by
  rw [←flag_factor_gram S,extend_flag_factor_at S,extend_flag_factor_at S]

/-- Exact upper rank, using the actual arbitrary-order orientation coloring
and complete side-register physical Gram factor on every actual full cell. -/
theorem surface_fixed_rank_upper (hk:3≤k) (hcap:∀ v,vertexDegree S v≤2*k) (A B : Matrix Q Q ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ M : FullDensity (SX S) Q,M.PosSemidef ∧
      M.rank≤(2*k)*(A.rank+B.rank) ∧ BlockChainSupport (SR S) M ∧ BlockSharedZero M ∧
      ∀ p : FlagWord F,blockAt M (wordCell S p) (wordCell S p)=if p.2.2=false then A else B := by
  classical
  obtain ⟨L,hL⟩:=psd_exact_rank_gram A hA
  obtain ⟨N,hN⟩:=psd_exact_rank_gram B hB
  obtain ⟨c,hc⟩:=checkerboard_flag_coloring S k hk hcap
  let cp : {p:FlagWord F//p.2.2=false}→Fin (2*k) := fun p=>c p.val
  let cq : {p:FlagWord F//p.2.2=true}→Fin (2*k) := fun p=>c p.val
  have hp (u v:{p:FlagWord F//p.2.2=false}) (hne:u≠v) (hs:Shares (wordCell S u.val) (wordCell S v.val)) :
      cp u≠cp v := hc u.val v.val (u.property.trans v.property.symm) (fun h=>hne (Subtype.ext h)) hs
  have hq (u v:{p:FlagWord F//p.2.2=true}) (hne:u≠v) (hs:Shares (wordCell S u.val) (wordCell S v.val)) :
      cq u≠cq v := hc u.val v.val (u.property.trans v.property.symm) (fun h=>hne (Subtype.ext h)) hs
  let H:=flagOrientationFactor cp cq L N
  let G:=extendFlagFactor S H
  let M:=Gᴴ*G
  have hM : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self G
  have hs : BlockChainSupport (SR S) M := extend_flag_support S H
  refine ⟨M,hM,?_,hs,?_,?_⟩
  · change (Gᴴ*G).rank≤_
    rw [Matrix.rank_conjTranspose_mul_self]
    exact G.rank_le_card_height.trans (by simp [PaletteRows,Nat.mul_add])
  · intro x y hne hshare
    by_cases hx : Chain (SR S) x
    · by_cases hy : Chain (SR S) y
      · let p:=(flagEquiv S).symm ⟨x,hx⟩
        let q:=(flagEquiv S).symm ⟨y,hy⟩
        have hpx : wordCell S p=x := congrArg Subtype.val ((flagEquiv S).apply_symm_apply ⟨x,hx⟩)
        have hqy : wordCell S q=y := congrArg Subtype.val ((flagEquiv S).apply_symm_apply ⟨y,hy⟩)
        have hneq : p≠q := fun h=>hne (hpx.symm.trans ((congrArg (wordCell S) h).trans hqy))
        have hsh : Shares (wordCell S p) (wordCell S q) := by rwa [hpx,hqy]
        rw [←hpx,←hqy]
        exact (extend_flag_gram S H p q).trans (orientation_factor_cross S cp cq hp hq L N p q hneq hsh)
      · exact hs x y (Or.inr hy)
    · exact hs x y (Or.inl hx)
  · intro p
    change blockAt (Gᴴ*G) (wordCell S p) (wordCell S p)=_
    rw [extend_flag_gram,orientation_factor_diag,hL,hN]

theorem actual_surface_fixed_rank_iff (k:ℕ) (hk:3≤k)
    (hcap:∀ v,vertexDegree S v≤2*k) (v:V) (hv:vertexDegree S v=2*k)
    (a:F) (A B:Matrix Q Q ℂ) (hA:A.PosSemidef) (hB:B.PosSemidef) (r:ℕ) :
    (∃ M:FullDensity (SX S) Q,M.PosSemidef ∧ M.rank≤r ∧
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (surfaceTarget S (A+B) j)) ∧
      blockAt M (wordCell S (a,0,false)) (wordCell S (a,0,false))=A)↔(2*k)*(A.rank+B.rank)≤r := by
  constructor
  · rintro ⟨M,hM,hr,hm,hA'⟩
    obtain ⟨_,hc,hd⟩:=(surface_block_fixed_iff S a M hM A B).1 ⟨hm,hA'⟩
    have hl:=surface_fixed_rank_lower S v M hM A B hA hB hc hd
    rw [hv] at hl
    exact hl.trans hr
  · intro h
    obtain ⟨M,hM,hr,hs,hc,hd⟩:=surface_fixed_rank_upper S hk hcap A B hA hB
    obtain ⟨hm,hA'⟩:=(surface_block_fixed_iff S a M hM A B).2 ⟨hs,hc,hd⟩
    exact ⟨M,hM,hr.trans h,hm,hA'⟩

def orientationClassEquiv (b:Bool) : {p:FlagWord F//p.2.2=b}≃F×Fin 3 where
  toFun p:=(p.val.1,p.val.2.1)
  invFun p:=⟨(p.1,p.2,b),rfl⟩
  left_inv p:=by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl p.property.symm)
  right_inv _:=rfl

omit [DecidableEq F] in
theorem orientation_class_card (b:Bool) :
    Fintype.card {p:FlagWord F//p.2.2=b}=3*Fintype.card F := by
  rw [Fintype.card_congr (orientationClassEquiv (F:=F) b),Fintype.card_prod,Fintype.card_fin]
  omega

omit [DecidableEq Q] in
theorem surface_trace_fixed (M:FullDensity (SX S) Q) (hs:BlockChainSupport (SR S) M)
    (A B:Matrix Q Q ℂ)
    (hd:∀ p:FlagWord F,blockAt M (wordCell S p) (wordCell S p)=if p.2.2=false then A else B) :
    M.trace=((3*Fintype.card F:ℕ):ℂ)*(A.trace+B.trace) := by
  classical
  have he:M.trace=∑ x:SC S,(blockAt M x x).trace := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply]
    rw [Fintype.sum_prod_type]
    rfl
  rw [he]
  let f:SC S→ℂ:=fun x=>(blockAt M x x).trace
  have hh:(∑ x:SC S,f x)=∑ x:TopCell (SR S),f x.val := by
    rw [←Finset.sum_subtype (Finset.univ.filter (Chain (SR S))) (by simp) f]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    have hh:¬Chain (SR S) x := by simpa using hx
    simp [f,hs x x (Or.inl hh)]
  rw [hh]
  have hh':(∑ x:TopCell (SR S),f x.val)=∑ p:FlagWord F,f (wordCell S p) :=
    (Fintype.sum_equiv (flagEquiv S) _ _ (fun p=>rfl)).symm
  rw [hh']
  calc
    _ = ∑ p:FlagWord F,if p.2.2=false then A.trace else B.trace := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp [f]
      rw [hd]
      split <;> rfl
    _ = _ := by
      rw [Finset.sum_ite]
      have hp:(Finset.univ.filter fun p:FlagWord F=>p.2.2=false).card=3*Fintype.card F := by
        rw [←Fintype.card_subtype]
        exact orientation_class_card (F:=F) false
      have hn:(Finset.univ.filter fun p:FlagWord F=>¬p.2.2=false).card=3*Fintype.card F := by
        have he:(Finset.univ.filter fun p:FlagWord F=>¬p.2.2=false)=
            Finset.univ.filter fun p:FlagWord F=>p.2.2=true := by
          ext p; cases h:p.2.2 <;> simp [h]
        rw [he,←Fintype.card_subtype]
        exact orientation_class_card (F:=F) true
      simp only [Finset.sum_const,hp,hn,nsmul_eq_mul]
      ring

theorem actual_surface_density_rank_iff (k:ℕ) (hk:3≤k)
    (hcap:∀ v,vertexDegree S v≤2*k) (v:V) (hv:vertexDegree S v=2*k)
    (a:F) (A B:Matrix Q Q ℂ) (hA:A.PosSemidef) (hB:B.PosSemidef)
    (ht:((3*Fintype.card F:ℕ):ℂ)*(A.trace+B.trace)=1) (r:ℕ) :
    (∃ M:FullDensity (SX S) Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤r ∧
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (surfaceTarget S (A+B) j)) ∧
      blockAt M (wordCell S (a,0,false)) (wordCell S (a,0,false))=A)↔(2*k)*(A.rank+B.rank)≤r := by
  constructor
  · rintro ⟨M,hM,_,hr,hm,hA'⟩
    exact (actual_surface_fixed_rank_iff S k hk hcap v hv a A B hA hB r).1 ⟨M,hM,hr,hm,hA'⟩
  · intro h
    obtain ⟨M,hM,hr,hm,hA'⟩:=(actual_surface_fixed_rank_iff S k hk hcap v hv a A B hA hB r).2 h
    obtain ⟨hs,_,hd⟩:=(surface_block_fixed_iff S a M hM A B).1 ⟨hm,hA'⟩
    have htr:=surface_trace_fixed S M hs A B hd
    rw [ht] at htr
    exact ⟨M,hM,htr,hr,hm,hA'⟩

theorem actual_surface_global_rank_iff (k:ℕ) (hk:3≤k)
    (hcap:∀ v,vertexDegree S v≤2*k) (v:V) (hv:vertexDegree S v=2*k)
    (a:F) (T:Matrix Q Q ℂ) (hT:T.PosSemidef) (ht:((3*Fintype.card F:ℕ):ℂ)*T.trace=1) (r:ℕ) :
    (∃ M:FullDensity (SX S) Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤r ∧
      ∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (surfaceTarget S T j))↔(2*k)*T.rank≤r := by
  constructor
  · rintro ⟨M,hM,_,hr,hm⟩
    let A:=blockAt M (wordCell S (a,0,false)) (wordCell S (a,0,false))
    let B:=T-A
    have hA:A.PosSemidef := hM.submatrix (fun q=>(wordCell S (a,0,false),q))
    obtain ⟨_,hc,hd⟩:=(surface_block_fibre_iff S a M hM T).1 hm
    have hb:blockAt M (wordCell S (a,0,true)) (wordCell S (a,0,true))=B := by rw [hd]; simp [B,A]
    have hB:B.PosSemidef := by
      rw [←hb]
      exact hM.submatrix (fun q=>(wordCell S (a,0,true),q))
    have hAB:A+B=T := by dsimp [B]; abel
    have hsum:=psd_sum_rank_le A B hA hB
    rw [hAB] at hsum
    have hl:=surface_fixed_rank_lower S v M hM A B hA hB hc hd
    rw [hv] at hl
    exact (Nat.mul_le_mul_left _ hsum).trans (hl.trans hr)
  · intro h
    have h0:(0:Matrix Q Q ℂ).PosSemidef:=Matrix.PosSemidef.zero
    have htrace:((3*Fintype.card F:ℕ):ℂ)*(T.trace+(0:Matrix Q Q ℂ).trace)=1 := by simpa using ht
    have hdim:(2*k)*(T.rank+(0:Matrix Q Q ℂ).rank)≤r := by simpa using h
    obtain ⟨M,hM,htr,hr,hm,_⟩:=(actual_surface_density_rank_iff S k hk hcap v hv a T 0 hT h0 htrace r).2 hdim
    exact ⟨M,hM,htr,hr,by simpa using hm⟩


end
end D5.S3.Combinatorics.Probability.Topology.CheckerboardTriangleBlockQuantumRank
