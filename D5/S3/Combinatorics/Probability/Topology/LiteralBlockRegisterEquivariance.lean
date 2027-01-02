/- GID: D5/S3/Combinatorics/Probability/Topology/LiteralBlockRegisterEquivariance
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/LiteralBlockRegisterEquivariance
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite full-register rank-label transport intertwines literal complete quantum partial traces, side blocks and PSD rank. -/
import D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
import Mathlib.Tactic

open scoped BigOperators ComplexOrder
open Equiv Matrix
namespace D5.S3.Combinatorics.Probability.Topology.LiteralBlockRegisterEquivariance
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
noncomputable section
set_option autoImplicit false
variable {n:ℕ} {X Y:Fin n→Type*} {Q:Type*}
variable (e:Equiv.Perm (Fin n)) (E:∀ i,X i≃Y (e i))

def cellEquiv : Cell X≃Cell Y := e.piCongr E

theorem cell_equiv_at (x:Cell X) (i:Fin n) :
    cellEquiv e E x (e i)=E i (x i) := Equiv.piCongr_apply_apply e E x i

def deletedRankEquiv (j:Fin n) : {i:Fin n//i≠j}≃{i:Fin n//i≠e j} :=
  e.subtypeEquiv fun _i=>not_congr e.injective.eq_iff.symm

def facetEquiv (j:Fin n) : Facet X j≃Facet Y (e j) :=
  (deletedRankEquiv e j).piCongr (fun i=>E i.val)

theorem facet_equiv_at (j:Fin n) (y:Facet X j) (i:{i:Fin n//i≠j}) :
    facetEquiv e E j y (deletedRankEquiv e j i)=E i.val (y i) :=
  Equiv.piCongr_apply_apply _ _ _ _

theorem delete_equiv (j:Fin n) (x:Cell X) :
    delete (e j) (cellEquiv e E x)=facetEquiv e E j (delete j x) := by
  funext i
  obtain ⟨k,rfl⟩:=(deletedRankEquiv e j).surjective i
  exact (cell_equiv_at e E x k.val).trans (facet_equiv_at e E j (delete j x) k).symm

theorem insert_equiv (j:Fin n) (y:Facet X j) (a:X j) :
    cellEquiv e E (insertCoord j y a)=insertCoord (e j) (facetEquiv e E j y) (E j a) := by
  funext i
  obtain ⟨k,rfl⟩:=e.surjective i
  rw [cell_equiv_at]
  by_cases h:k=j
  · subst k
    rw [insert_coord_at,insert_coord_at]
  · rw [insert_coord_away _ _ _ _ h,insert_coord_away _ _ _ _ (fun h'=>h (e.injective h'))]
    exact (facet_equiv_at e E j y ⟨k,h⟩).symm

def basisEquiv : (Cell X×Q)≃(Cell Y×Q) := Equiv.prodCongr (cellEquiv e E) (Equiv.refl Q)

def partialBasisEquiv (j:Fin n) : (Facet X j×Q)≃(Facet Y (e j)×Q) :=
  Equiv.prodCongr (facetEquiv e E j) (Equiv.refl Q)

def pushDensity (M:FullDensity X Q) : FullDensity Y Q :=
  Matrix.reindex (basisEquiv e E) (basisEquiv e E) M

def pullDensity (M:FullDensity Y Q) : FullDensity X Q :=
  Matrix.reindex (basisEquiv e E).symm (basisEquiv e E).symm M

theorem push_density_at (M:FullDensity X Q) (x y:Cell X×Q) :
    pushDensity e E M (basisEquiv e E x) (basisEquiv e E y)=M x y := by
  simp [pushDensity,Matrix.reindex_apply]

theorem pull_push_density (M:FullDensity X Q) :
    pullDensity e E (pushDensity e E M)=M := by
  ext x y
  simp [pushDensity,pullDensity,Matrix.reindex_apply]

theorem push_pull_density (M:FullDensity Y Q) :
    pushDensity e E (pullDensity e E M)=M := by
  ext x y
  simp [pushDensity,pullDensity,Matrix.reindex_apply]

theorem push_block_at (M:FullDensity X Q) (x y:Cell X) :
    blockAt (pushDensity e E M) (cellEquiv e E x) (cellEquiv e E y)=blockAt M x y := by
  ext a b
  exact push_density_at e E M (x,a) (y,b)

theorem pull_block_at (M:FullDensity Y Q) (x y:Cell X) :
    blockAt (pullDensity e E M) x y=blockAt M (cellEquiv e E x) (cellEquiv e E y) := by
  rfl

variable [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)] [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)] [Fintype Q] [DecidableEq Q]

omit [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)] [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)] [Fintype Q] [DecidableEq Q] in
theorem push_psd_iff (M:FullDensity X Q) : (pushDensity e E M).PosSemidef↔M.PosSemidef := by
  exact Matrix.posSemidef_submatrix_equiv (basisEquiv e E).symm

omit [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)] [DecidableEq Q] in
theorem push_rank (M:FullDensity X Q) : (pushDensity e E M).rank=M.rank :=
  Matrix.rank_reindex _ _ _

omit [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)] [DecidableEq Q] in
theorem push_trace (M:FullDensity X Q) : (pushDensity e E M).trace=M.trace := by
  unfold Matrix.trace
  exact Fintype.sum_equiv (basisEquiv e E).symm _ _ (fun _=>rfl)

omit [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)] [Fintype Q] [DecidableEq Q] in
theorem trace_block_equivariant (M:FullDensity X Q) (j:Fin n) :
    traceBlock (pushDensity e E M) (e j)=
      Matrix.reindex (partialBasisEquiv e E j) (partialBasisEquiv e E j) (traceBlock M j) := by
  ext u v
  obtain ⟨⟨x,a⟩,rfl⟩:=(partialBasisEquiv e E j).surjective u
  obtain ⟨⟨y,b⟩,rfl⟩:=(partialBasisEquiv e E j).surjective v
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  change (∑ z:Y (e j),pushDensity e E M
      (insertCoord (e j) (facetEquiv e E j x) z,a)
      (insertCoord (e j) (facetEquiv e E j y) z,b))=
    ∑ z:X j,M (insertCoord j x z,a) (insertCoord j y z,b)
  symm
  apply Fintype.sum_equiv (E j)
  intro z
  rw [←insert_equiv e E,←insert_equiv e E]
  exact (push_density_at e E M (insertCoord j x z,a) (insertCoord j y z,b)).symm

omit [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)] [Fintype Q] [DecidableEq Q] in
theorem block_diagonal_equivariant (j:Fin n) (T:Facet X j→Matrix Q Q ℂ)
    (U:Facet Y (e j)→Matrix Q Q ℂ) (h:∀ x,U (facetEquiv e E j x)=T x) :
    LiteralFlagBlockMarginal.blockDiagonal U=Matrix.reindex (partialBasisEquiv e E j) (partialBasisEquiv e E j) (LiteralFlagBlockMarginal.blockDiagonal T) := by
  classical
  ext u v
  obtain ⟨⟨x,a⟩,rfl⟩:=(partialBasisEquiv e E j).surjective u
  obtain ⟨⟨y,b⟩,rfl⟩:=(partialBasisEquiv e E j).surjective v
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  change (if facetEquiv e E j x=facetEquiv e E j y then U (facetEquiv e E j x) a b else 0)=
    if x=y then T x a b else 0
  by_cases he:x=y
  · subst y; simp [h]
  · have hh:(facetEquiv e E j) x≠(facetEquiv e E j) y := fun h=>he ((facetEquiv e E j).injective h)
    simp [he,hh]

omit [Fintype Q] [DecidableEq Q] in
theorem all_margins_equivariant (M:FullDensity X Q)
    (T:∀ j,Facet X j→Matrix Q Q ℂ) (U:∀ j,Facet Y j→Matrix Q Q ℂ)
    (h:∀ j x,U (e j) (facetEquiv e E j x)=T j x) :
    (∀ j,traceBlock (pushDensity e E M) j=LiteralFlagBlockMarginal.blockDiagonal (U j))↔
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (T j)) := by
  constructor
  · intro H j
    have he:=H (e j)
    rw [trace_block_equivariant,block_diagonal_equivariant e E j (T j) (U (e j)) (h j)] at he
    ext x y
    have hh:=congrFun (congrFun he (partialBasisEquiv e E j x)) (partialBasisEquiv e E j y)
    simpa only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply] using hh
  · intro H j
    obtain ⟨k,rfl⟩:=e.surjective j
    rw [trace_block_equivariant,H k,block_diagonal_equivariant e E k (T k) (U (e k)) (h k)]

omit [DecidableEq Q] in
theorem full_rank_fibre_equivariant (T:∀ j,Facet X j→Matrix Q Q ℂ)
    (U:∀ j,Facet Y j→Matrix Q Q ℂ) (h:∀ j x,U (e j) (facetEquiv e E j x)=T j x)
    (x:Cell X) (A:Matrix Q Q ℂ) (r:ℕ) (s:ℂ) :
    (∃ M:FullDensity X Q,M.PosSemidef ∧ M.trace=s ∧ M.rank≤r ∧
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (T j)) ∧ blockAt M x x=A) ↔
    (∃ N:FullDensity Y Q,N.PosSemidef ∧ N.trace=s ∧ N.rank≤r ∧
      (∀ j,traceBlock N j=LiteralFlagBlockMarginal.blockDiagonal (U j)) ∧
      blockAt N (cellEquiv e E x) (cellEquiv e E x)=A) := by
  constructor
  · rintro ⟨M,hM,ht,hr,hm,hA⟩
    exact ⟨pushDensity e E M,(push_psd_iff e E M).2 hM,(push_trace e E M).trans ht,
      (push_rank e E M).le.trans hr,(all_margins_equivariant e E M T U h).2 hm,
      (push_block_at e E M x x).trans hA⟩
  · rintro ⟨N,hN,ht,hr,hm,hA⟩
    let M:=pullDensity e E N
    have he:pushDensity e E M=N := push_pull_density e E N
    refine ⟨M,(push_psd_iff e E M).1 (he.symm ▸ hN),?_,?_,?_,?_⟩
    · rw [←push_trace e E M,he]; exact ht
    · rw [←push_rank e E M,he]; exact hr
    · apply (all_margins_equivariant e E M T U h).1
      rw [he]; exact hm
    · rw [←push_block_at e E M x x,he]; exact hA

omit [DecidableEq Q] in
theorem global_rank_fibre_equivariant (T:∀ j,Facet X j→Matrix Q Q ℂ)
    (U:∀ j,Facet Y j→Matrix Q Q ℂ) (h:∀ j x,U (e j) (facetEquiv e E j x)=T j x)
    (r:ℕ) (s:ℂ) :
    (∃ M:FullDensity X Q,M.PosSemidef ∧ M.trace=s ∧ M.rank≤r ∧
      ∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (T j)) ↔
    (∃ N:FullDensity Y Q,N.PosSemidef ∧ N.trace=s ∧ N.rank≤r ∧
      ∀ j,traceBlock N j=LiteralFlagBlockMarginal.blockDiagonal (U j)) := by
  constructor
  · rintro ⟨M,hM,ht,hr,hm⟩
    exact ⟨pushDensity e E M,(push_psd_iff e E M).2 hM,(push_trace e E M).trans ht,
      (push_rank e E M).le.trans hr,(all_margins_equivariant e E M T U h).2 hm⟩
  · rintro ⟨N,hN,ht,hr,hm⟩
    let M:=pullDensity e E N
    have he:pushDensity e E M=N := push_pull_density e E N
    refine ⟨M,(push_psd_iff e E M).1 (he.symm ▸ hN),?_,?_,?_⟩
    · rw [←push_trace e E M,he]; exact ht
    · rw [←push_rank e E M,he]; exact hr
    · apply (all_margins_equivariant e E M T U h).1
      rw [he]; exact hm

end
end D5.S3.Combinatorics.Probability.Topology.LiteralBlockRegisterEquivariance
