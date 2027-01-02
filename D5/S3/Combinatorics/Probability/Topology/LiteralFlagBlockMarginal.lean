/- GID: D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Full side-register quantum flag marginals, positivity support, and offdiagonal block isolation for actual full tensor traces. -/
import D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
import Mathlib.Tactic

open scoped BigOperators ComplexOrder
open Matrix
namespace D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
noncomputable section
set_option autoImplicit false

variable {n : ℕ} {X : Fin n→Type*} {Q : Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [Fintype Q] [DecidableEq Q]

/-- The full system tensor basis includes all classical cell labels and the
entire side register, without presupposing a flag restriction. -/
abbrev FullDensity (X : Fin n→Type*) (Q : Type*) :=
  Matrix (Cell X × Q) (Cell X × Q) ℂ

/-- The actual matrix block in its two full tensor basis flag labels. -/
def blockAt (M : FullDensity X Q) (x y : Cell X) : Matrix Q Q ℂ :=
  fun a b => M (x,a) (y,b)

/-- The scalar slice for fixed retained side-register input/output indices. -/
def blockSlice (M : FullDensity X Q) (a b : Q) :
    Matrix (Cell X) (Cell X) ℂ :=
  fun x y => M (x,a) (y,b)

/-- The full quantum partial trace over one flag coordinate, retaining both
the complete complement labels and all side-register rows and columns. -/
def traceBlock (M : FullDensity X Q) (j : Fin n) :
    Matrix (Facet X j × Q) (Facet X j × Q) ℂ :=
  fun x y => traceCoord (blockSlice M x.2 y.2) j x.1 y.1

def blockMarginal (M : FullDensity X Q) (j : Fin n) (y : Facet X j) : Matrix Q Q ℂ :=
  ∑ a : X j, blockAt M (insertCoord j y a) (insertCoord j y a)

omit [∀ i,DecidableEq (X i)] [Fintype Q] [DecidableEq Q] in
theorem trace_block_diag_entry (M : FullDensity X Q) (j : Fin n)
    (y : Facet X j) (a b : Q) :
    traceBlock M j (y,a) (y,b)=blockMarginal M j y a b := by
  simp [traceBlock,traceCoord,blockSlice,blockMarginal,blockAt,Matrix.sum_apply]

def blockDiagonal {j : Fin n} (T : Facet X j → Matrix Q Q ℂ) :
    Matrix (Facet X j × Q) (Facet X j × Q) ℂ :=
  fun x y=>if x.1=y.1 then T x.1 x.2 y.2 else 0

def BlockChainSupport (R : ∀ i k : Fin n,X i→X k→Prop) (M : FullDensity X Q) : Prop :=
  ∀ x y, ¬Chain R x ∨ ¬Chain R y → blockAt M x y=0

def BlockSharedZero (M : FullDensity X Q) : Prop :=
  ∀ x y,x≠y → Shares x y → blockAt M x y=0

private theorem psd_col_zero {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M.PosSemidef) (x : I) (hx : M x x=0) :
    ∀ y,M y x=0 := by
  classical
  let e : I→ℂ := Pi.single x 1
  have hm : M *ᵥ e=0 := hM.dotProduct_mulVec_zero_iff.mp (by
    simpa [e,Matrix.mulVec_single,Pi.star_single] using hx)
  intro y
  simpa [e,Matrix.mulVec_single] using congrFun hm y

omit [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [Fintype Q] [DecidableEq Q] in
theorem block_slice_psd (M : FullDensity X Q) (hM : M.PosSemidef) (a : Q) :
    (blockSlice M a a).PosSemidef :=
  hM.submatrix (fun x=>(x,a))

/-- Actual full side-register marginal target zero on an incompatible row
forces all entries outside the physical flag support to vanish. -/
theorem block_zero_mask_support (hn : 3≤n)
    (R : ∀ i k : Fin n,X i→X k→Prop) (M : FullDensity X Q) (hM : M.PosSemidef)
    (hz : ∀ j y,¬FacetChain R j y → blockMarginal M j y=0) :
    BlockChainSupport R M := by
  have hs (a : Q) : MatrixChainSupport R (blockSlice M a a) := by
    apply psd_zero_mask_matrix_support hn R (blockSlice M a a) (block_slice_psd M hM a)
    intro j y hy
    have hh := congrFun (congrFun (hz j y hy) a) a
    have he := trace_block_diag_entry M j y a a
    change traceCoord (blockSlice M a a) j y y = _ at he
    rw [hh,Matrix.zero_apply] at he
    rw [he,Complex.zero_re]
  intro x y h
  ext a b
  change M (x,a) (y,b)=0
  rcases h with hx|hy
  · have hd : M (x,a) (x,a)=0 := hs a x x (Or.inl hx)
    have he := congrFun (congrFun hM.isHermitian.eq (x,a)) (y,b)
    change star (M (y,b) (x,a))=M (x,a) (y,b) at he
    rw [psd_col_zero M hM (x,a) hd (y,b),star_zero] at he
    exact he.symm
  · have hd : M (y,b) (y,b)=0 := hs b y y (Or.inl hy)
    exact psd_col_zero M hM (y,b) hd (x,a)

omit [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [Fintype Q] [DecidableEq Q] in
theorem block_support_slice (R : ∀ i k : Fin n,X i→X k→Prop)
    (M : FullDensity X Q) (hs : BlockChainSupport R M) (a b : Q) :
    MatrixChainSupport R (blockSlice M a b) := by
  intro x y h
  exact congrFun (congrFun (hs x y h) a) b

omit [Fintype Q] [DecidableEq Q] in
/-- Shared-label coherences are isolated as whole Q matrix blocks, not only
their traces or diagonal entries. -/
theorem block_offdiag_trace_iff (R : ∀ i k : Fin n,X i→X k→Prop)
    (hR : LocalUnique R) (M : FullDensity X Q) (hs : BlockChainSupport R M) :
    (∀ j (y z : Facet X j), y≠z → ∀ a b,traceBlock M j (y,a) (z,b)=0) ↔
      BlockSharedZero M := by
  constructor
  · intro h x y hne hshare
    ext a b
    exact (offdiag_traces_iff_shared_zero R hR (blockSlice M a b) (block_support_slice R M hs a b)).1
      (fun j y z hne=>h j y z hne a b) x y hne hshare
  · intro h j y z hne a b
    exact (offdiag_traces_iff_shared_zero R hR (blockSlice M a b) (block_support_slice R M hs a b)).2
      (fun x y hn hs=>congrFun (congrFun (h x y hn hs) a) b) j y z hne

/-- Exact full block-diagonal quantum marginal criterion for every finite
local-unique flag relation, including arbitrary complex side coherences. -/
theorem block_marginal_iff (hn : 3≤n)
    (R : ∀ i k : Fin n,X i→X k→Prop) (hR : LocalUnique R)
    (M : FullDensity X Q) (hM : M.PosSemidef)
    (T : ∀ j : Fin n,Facet X j→Matrix Q Q ℂ)
    (hz : ∀ j y,¬FacetChain R j y → T j y=0) :
    (∀ j,traceBlock M j=blockDiagonal (T j)) ↔
      BlockChainSupport R M ∧ (∀ j y,blockMarginal M j y=T j y) ∧ BlockSharedZero M := by
  constructor
  · intro h
    have hd : ∀ j y,blockMarginal M j y=T j y := by
      intro j y
      ext a b
      rw [←trace_block_diag_entry,h j]
      simp [blockDiagonal]
    have hs := block_zero_mask_support hn R M hM (fun j y hy=>(hd j y).trans (hz j y hy))
    refine ⟨hs,hd,?_⟩
    apply (block_offdiag_trace_iff R hR M hs).1
    intro j y z hne a b
    rw [h j]
    simp [blockDiagonal,hne]
  · rintro ⟨hs,hd,hcross⟩ j
    ext x y
    rcases x with ⟨x,a⟩
    rcases y with ⟨y,b⟩
    by_cases he : x=y
    · subst y
      rw [trace_block_diag_entry,hd]
      simp [blockDiagonal]
    · have hh := (block_offdiag_trace_iff R hR M hs).2 hcross j x y he a b
      simp [hh,blockDiagonal,he]

/-- Fully literal specialization to original finite simplicial faces. -/
theorem actual_face_block_marginal_iff {A : Type*} [Fintype A] [DecidableEq A]
    (hn : 3≤n) (K : Finset (Finset A))
    (M : FullDensity (ColoredFace (n:=n) K) Q) (hM : M.PosSemidef)
    (T : ∀ j : Fin n,Facet (ColoredFace (n:=n) K) j→Matrix Q Q ℂ)
    (hz : ∀ j y,¬FacetChain (faceInclusion K) j y → T j y=0) :
    (∀ j,traceBlock M j=blockDiagonal (T j)) ↔
      BlockChainSupport (faceInclusion K) M ∧
        (∀ j y,blockMarginal M j y=T j y) ∧ BlockSharedZero M :=
  block_marginal_iff hn (faceInclusion K) (actual_face_local_unique K) M hM T hz

omit [Fintype Q] [DecidableEq Q] in
/-- Re-index the actual complement diagonal block as a sum over all full
tensor labels with the specified deleted-coordinate value. -/
theorem block_marginal_full_sum (M : FullDensity X Q) (j : Fin n) (y : Facet X j) :
    blockMarginal M j y =
      ∑ x : Cell X, if delete j x=y then blockAt M x x else 0 := by
  classical
  unfold blockMarginal
  symm
  calc
    _ = ∑ p : X j × Facet X j, if p.2=y then
        blockAt M (insertCoord j p.2 p.1) (insertCoord j p.2 p.1) else 0 := by
      apply Fintype.sum_equiv (splitCoord j)
      intro x
      change _ = if delete j x=y then
        blockAt M (insertCoord j (delete j x) (x j)) (insertCoord j (delete j x) (x j)) else 0
      rw [insert_delete_coord]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp

omit [Fintype Q] [DecidableEq Q] in
/-- On a supported state only literal top-chain indices contribute to a
retained side-register diagonal block. -/
theorem block_marginal_supported_sum (R : ∀ i k : Fin n,X i→X k→Prop)
    (M : FullDensity X Q) (hs : BlockChainSupport R M)
    (j : Fin n) (y : Facet X j) :
    blockMarginal M j y =
      ∑ x : TopCell R, if delete j x.val=y then blockAt M x.val x.val else 0 := by
  classical
  rw [block_marginal_full_sum]
  let f : Cell X→Matrix Q Q ℂ := fun x=>if delete j x=y then blockAt M x x else 0
  change (∑ x : Cell X,f x)=∑ x : TopCell R,f x.val
  rw [←Finset.sum_subtype (Finset.univ.filter (Chain R)) (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x _ hx
  have hh : ¬Chain R x := by simpa using hx
  simp [f,hs x x (Or.inl hh)]

end
end D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
