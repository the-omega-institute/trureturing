/- GID: D5/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/LiteralFlagQuantumMarginal
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual full complement quantum marginals on a flag complex isolate every shared-simplex coherence, with exact PSD support and Gram orthogonality. -/
import D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

open scoped BigOperators ComplexOrder
open Matrix
namespace D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
noncomputable section
set_option autoImplicit false

variable {n : ℕ} {X : Fin n → Type*}

/-- Actual insertion into a complete complement tensor basis. -/
def insertCoord (j : Fin n) (y : Facet X j) (a : X j) : Cell X :=
  fun i => if h : i = j then h.symm ▸ a else y ⟨i,h⟩

theorem insert_coord_at (j : Fin n) (y : Facet X j) (a : X j) :
    insertCoord j y a j = a := by simp [insertCoord]

theorem insert_coord_away (j : Fin n) (y : Facet X j) (a : X j)
    (i : Fin n) (h : i ≠ j) :
    insertCoord j y a i = y ⟨i,h⟩ := by simp [insertCoord,h]

theorem delete_insert_coord (j : Fin n) (y : Facet X j) (a : X j) :
    delete j (insertCoord j y a) = y := by
  funext i
  exact insert_coord_away j y a i.1 i.2

theorem insert_delete_coord (j : Fin n) (x : Cell X) :
    insertCoord j (delete j x) (x j) = x := by
  funext i
  by_cases h : i=j
  · subst i; exact insert_coord_at j _ _
  · exact insert_coord_away j _ _ i h

/-- Splitting one actual tensor index is an equivalence on the full basis. -/
def splitCoord (j : Fin n) : Cell X ≃ X j × Facet X j where
  toFun x := (x j,delete j x)
  invFun p := insertCoord j p.2 p.1
  left_inv := insert_delete_coord j
  right_inv _p := Prod.ext (insert_coord_at j _ _) (delete_insert_coord j _ _)

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Literal partial trace over one actual tensor coordinate, all complement basis
indices retained, with no sparsity or diagonalization assumption. -/
def traceCoord (M : Matrix (Cell X) (Cell X) ℂ) (j : Fin n) :
    Matrix (Facet X j) (Facet X j) ℂ :=
  fun y z => ∑ a : X j, M (insertCoord j y a) (insertCoord j z a)

def diagWeight (M : Matrix (Cell X) (Cell X) ℂ) : Cell X → ℝ :=
  fun x => (M x x).re

theorem trace_coord_diag (M : Matrix (Cell X) (Cell X) ℂ) (j : Fin n) (y : Facet X j) :
    (traceCoord M j y y).re = marginal (diagWeight M) j y := by
  classical
  unfold traceCoord marginal diagWeight
  rw [Complex.re_sum]
  symm
  calc
    _ = ∑ p : X j × Facet X j,
        if p.2 = y then (M (insertCoord j p.2 p.1) (insertCoord j p.2 p.1)).re else 0 := by
      apply Fintype.sum_equiv (splitCoord j)
      intro x
      change _ = if delete j x = y then
        (M (insertCoord j (delete j x) (x j)) (insertCoord j (delete j x) (x j))).re else 0
      rw [insert_delete_coord]
    _ = ∑ a : X j, (M (insertCoord j y a) (insertCoord j y a)).re := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem psd_diag_weight_nonneg (M : Matrix (Cell X) (Cell X) ℂ) (hM : M.PosSemidef) :
    ∀ x, 0 ≤ diagWeight M x := by
  intro x
  exact (Complex.nonneg_iff.mp (hM.diag_nonneg (i:=x))).1

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem psd_diag_eq_real (M : Matrix (Cell X) (Cell X) ℂ) (hM : M.PosSemidef)
    (x : Cell X) : M x x = (diagWeight M x : ℂ) := by
  have h := (Complex.nonneg_iff.mp (hM.diag_nonneg (i:=x))).2
  apply Complex.ext
  · rfl
  · simpa using h.symm

/-- PSD zero diagonal forces the whole corresponding column, and by Hermiticity
the row, to vanish. This is an actual matrix-support conclusion. -/
theorem psd_column_zero (M : Matrix (Cell X) (Cell X) ℂ) (hM : M.PosSemidef)
    (x : Cell X) (hx : M x x = 0) : ∀ y, M y x = 0 := by
  classical
  let e : Cell X → ℂ := Pi.single x 1
  have hm : M *ᵥ e = 0 := hM.dotProduct_mulVec_zero_iff.mp (by
    simpa [e, Matrix.mulVec_single, Pi.star_single] using hx)
  intro y
  simpa [e, Matrix.mulVec_single] using congrFun hm y

theorem psd_row_zero (M : Matrix (Cell X) (Cell X) ℂ) (hM : M.PosSemidef)
    (x : Cell X) (hx : M x x = 0) : ∀ y, M x y = 0 := by
  intro y
  have he := congrFun (congrFun hM.isHermitian.eq x) y
  change star (M y x) = M x y at he
  rw [psd_column_zero M hM x hx y,star_zero] at he
  exact he.symm

def MatrixChainSupport (R : ∀ i k : Fin n, X i → X k → Prop)
    (M : Matrix (Cell X) (Cell X) ℂ) : Prop :=
  ∀ x y, ¬ Chain R x ∨ ¬ Chain R y → M x y = 0

theorem psd_zero_mask_matrix_support (hn : 3 ≤ n)
    (R : ∀ i k : Fin n, X i → X k → Prop)
    (M : Matrix (Cell X) (Cell X) ℂ) (hM : M.PosSemidef)
    (hz : ∀ j y, ¬ FacetChain R j y → (traceCoord M j y y).re = 0) :
    MatrixChainSupport R M := by
  have hs := (zero_mask_iff_chain_support hn R (diagWeight M) (psd_diag_weight_nonneg M hM)).1
    (by intro j y hy; rw [←trace_coord_diag]; exact hz j y hy)
  intro x y h
  rcases h with hx|hy
  · apply psd_row_zero M hM x _ y
    rw [psd_diag_eq_real M hM x,hs x hx,Complex.ofReal_zero]
  · apply psd_column_zero M hM y _ x
    rw [psd_diag_eq_real M hM y,hs y hy,Complex.ofReal_zero]

/-- An ordinary shared-label conflict of two distinct full cells. -/
def Shares (x y : Cell X) : Prop := ∃ j, x j = y j

/-- A rank relation has unique adjacent common completion in both directions.
Actual original finite simplices and convex polyhedral cells satisfy this. -/
def LocalUnique (R : ∀ i k : Fin n, X i → X k → Prop) : Prop :=
  (∀ (i j : Fin n), j.val = i.val+1 → ∀ (a b : X i) (c e : X j),
    a ≠ b → R i j a c → R i j b c → R i j a e → R i j b e → c=e) ∧
  (∀ (i j : Fin n), j.val = i.val+1 → ∀ (a b : X j) (c e : X i),
    a ≠ b → R i j c a → R i j c b → R i j e a → R i j e b → c=e)

omit [∀ i, Fintype (X i)] in
theorem exists_shared_boundary (x y : Cell X) (hne : x ≠ y) (hshare : Shares x y) :
    ∃ i j : Fin n, x j = y j ∧ x i ≠ y i ∧
      (j.val = i.val+1 ∨ i.val = j.val+1) := by
  classical
  by_contra h
  push Not at h
  have step (i j : Fin n) (hij : j.val=i.val+1) : (x i=y i) ↔ (x j=y j) := by
    constructor
    · intro hi
      by_contra hj
      exact (h j i hi hj).2 hij
    · intro hj
      by_contra hi
      exact (h i j hj hi).1 hij
  obtain ⟨k,hk⟩ := hshare
  have hn : 0<n := by have := k.isLt; omega
  let z : Fin n := ⟨0,hn⟩
  have all (a : ℕ) (ha : a<n) : (x ⟨a,ha⟩=y ⟨a,ha⟩) ↔ x z=y z := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have hal : a<n := by omega
      exact (step ⟨a,hal⟩ ⟨a+1,ha⟩ rfl).symm.trans (ih hal)
  have hz : x z=y z := (all k.val k.isLt).1 hk
  apply hne
  funext i
  exact (all i.val i.isLt).2 hz

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
/-- The actual shared coordinate at a boundary is the unique simultaneous
completion of both complete complement tuples. -/
theorem unique_shared_completion
    (R : ∀ i k : Fin n, X i → X k → Prop) (hR : LocalUnique R)
    (x y : Cell X) (hx : Chain R x) (hy : Chain R y)
    (i j : Fin n) (hs : x j=y j) (hd : x i≠y i)
    (hij : j.val=i.val+1 ∨ i.val=j.val+1)
    (a : X j)
    (hxa : Chain R (insertCoord j (delete j x) a))
    (hya : Chain R (insertCoord j (delete j y) a)) : a=x j := by
  have hi : i≠j := by intro h; subst i; exact hd hs
  rcases hij with hij|hji
  · have hlt : i < j := by exact Fin.lt_def.mpr (by omega)
    apply hR.1 i j hij (x i) (y i) a (x j) hd
    · simpa [insert_coord_at,insert_coord_away j _ a i hi,delete] using hxa i j hlt
    · simpa [insert_coord_at,insert_coord_away j _ a i hi,delete] using hya i j hlt
    · exact hx i j hlt
    · rw [hs]; exact hy i j hlt
  · have hlt : j < i := by exact Fin.lt_def.mpr (by omega)
    apply hR.2 j i hji (x i) (y i) a (x j) hd
    · simpa [insert_coord_at,insert_coord_away j _ a i hi,delete] using hxa j i hlt
    · simpa [insert_coord_at,insert_coord_away j _ a i hi,delete] using hya j i hlt
    · exact hx j i hlt
    · rw [hs]; exact hy j i hlt

theorem trace_coord_isolates_shared
    (R : ∀ i k : Fin n, X i → X k → Prop) (hR : LocalUnique R)
    (M : Matrix (Cell X) (Cell X) ℂ) (hM : MatrixChainSupport R M)
    (x y : Cell X) (hx : Chain R x) (hy : Chain R y)
    (hne : x≠y) (hshare : Shares x y) :
    ∃ j : Fin n, delete j x ≠ delete j y ∧
      traceCoord M j (delete j x) (delete j y) = M x y := by
  classical
  obtain ⟨i,j,hs,hd,hij⟩ := exists_shared_boundary x y hne hshare
  refine ⟨j,?_,?_⟩
  · intro he
    have hi : i≠j := by intro h; subst i; exact hd hs
    exact hd (congrFun he ⟨i,hi⟩)
  · unfold traceCoord
    rw [Finset.sum_eq_single (x j)]
    · rw [insert_delete_coord,hs,insert_delete_coord]
    · intro a _ ha
      apply hM
      by_contra h
      push Not at h
      exact ha (unique_shared_completion R hR x y hx hy i j hs hd hij a h.1 h.2)
    · simp

/-- Full diagonal complement traces are exactly the shared-label
orthogonality constraint, once actual support is forced. -/
theorem offdiag_traces_iff_shared_zero
    (R : ∀ i k : Fin n, X i → X k → Prop) (hR : LocalUnique R)
    (M : Matrix (Cell X) (Cell X) ℂ) (hM : MatrixChainSupport R M) :
    (∀ j (y z : Facet X j), y≠z → traceCoord M j y z=0) ↔
    (∀ x y : Cell X, x≠y → Shares x y → M x y=0) := by
  constructor
  · intro h x y hne hs
    by_cases hx : Chain R x
    · by_cases hy : Chain R y
      · obtain ⟨j,hj,he⟩ := trace_coord_isolates_shared R hR M hM x y hx hy hne hs
        rw [←he]; exact h j _ _ hj
      · exact hM x y (Or.inr hy)
    · exact hM x y (Or.inl hx)
  · intro h j y z hne
    unfold traceCoord
    apply Finset.sum_eq_zero
    intro a _
    apply h
    · intro he
      apply hne
      have hh := congrArg (delete j) he
      simpa [delete_insert_coord] using hh
    · exact ⟨j,(insert_coord_at j y a).trans (insert_coord_at j z a).symm⟩

section ActualFaces
variable {A : Type*} [Fintype A] [DecidableEq A]

omit [Fintype A] in
/-- Two distinct same-cardinality faces determine a unique size-one-larger
face containing both: this is literal union, not a supplied sparsity axiom. -/
theorem adjacent_upper_unique (F G H J : Finset A) (k : ℕ)
    (hF : F.card = k) (hG : G.card = k) (hH : H.card=k+1) (hJ : J.card=k+1)
    (hne : F≠G) (hFH : F⊆H) (hGH : G⊆H) (hFJ : F⊆J) (hGJ : G⊆J) :
    H=J := by
  have hu : F ⊂ F∪G := by
    apply lt_of_le_of_ne Finset.subset_union_left
    intro he
    apply hne
    symm
    exact Finset.eq_of_subset_of_card_le (he ▸ Finset.subset_union_right) (by omega)
  have hcard := Finset.card_lt_card hu
  have heH : F∪G=H := Finset.eq_of_subset_of_card_le (Finset.union_subset hFH hGH) (by omega)
  have heJ : F∪G=J := Finset.eq_of_subset_of_card_le (Finset.union_subset hFJ hGJ) (by omega)
  exact heH.symm.trans heJ

omit [Fintype A] in
/-- Two distinct larger faces with a shared immediate lower face determine it
by intersection. -/
theorem adjacent_lower_unique (F G H J : Finset A) (k : ℕ)
    (hF : F.card=k+1) (hG : G.card=k+1) (hH : H.card=k) (hJ : J.card=k)
    (hne : F≠G) (hHF : H⊆F) (hHG : H⊆G) (hJF : J⊆F) (hJG : J⊆G) :
    H=J := by
  have hu : F∩G ⊂ F := by
    apply lt_of_le_of_ne Finset.inter_subset_left
    intro he
    apply hne
    exact Finset.eq_of_subset_of_card_le (he ▸ Finset.inter_subset_right) (by omega)
  have hcard := Finset.card_lt_card hu
  have heH : H=F∩G := Finset.eq_of_subset_of_card_le (Finset.subset_inter hHF hHG) (by omega)
  have heJ : J=F∩G := Finset.eq_of_subset_of_card_le (Finset.subset_inter hJF hJG) (by omega)
  exact heH.trans heJ.symm

omit [Fintype A] in
/-- The protected native colored face carrier satisfies the actual uniqueness
hypothesis, for arbitrary finite original complexes. -/
theorem actual_face_local_unique (K : Finset (Finset A)) :
    LocalUnique (faceInclusion (n:=n) K) := by
  constructor
  · intro i j hij a b c e hne hac hbc hae hbe
    apply Subtype.ext
    exact adjacent_upper_unique a.val b.val c.val e.val (i.val+1)
      a.property.2 b.property.2 (by have := c.property.2; omega)
      (by have := e.property.2; omega) (fun h=>hne (Subtype.ext h))
      hac hbc hae hbe
  · intro i j hij a b c e hne hca hcb hea heb
    apply Subtype.ext
    exact adjacent_lower_unique a.val b.val c.val e.val (i.val+1)
      (by have := a.property.2; omega) (by have := b.property.2; omega)
      c.property.2 e.property.2 (fun h=>hne (Subtype.ext h)) hca hcb hea heb

/-- The full quantum likelihood constraint is now exactly the classical
literal marginal fibre together with actual shared-flag coherence zeros. -/
theorem actual_flag_quantum_marginal_iff (hn : 3 ≤ n)
    (K : Finset (Finset A))
    (M : Matrix (Cell (ColoredFace (n:=n) K)) (Cell (ColoredFace (n:=n) K)) ℂ)
    (hM : M.PosSemidef)
    (w : Cell (ColoredFace (n:=n) K) → ℝ) (hw : ∀ x, 0≤w x)
    (hsw : ∀ x, ¬ Chain (faceInclusion K) x → w x=0) :
    (∀ j, traceCoord M j = Matrix.diagonal (fun y => (marginal w j y : ℂ))) ↔
    MatrixChainSupport (faceInclusion K) M ∧
      (∀ j y, marginal (diagWeight M) j y = marginal w j y) ∧
      (∀ x y, x≠y → Shares x y → M x y=0) := by
  constructor
  · intro h
    have hz : ∀ j y, ¬ FacetChain (faceInclusion K) j y →
        (traceCoord M j y y).re=0 := by
      intro j y hy
      rw [h j,Matrix.diagonal_apply_eq,Complex.ofReal_re]
      exact (zero_mask_iff_chain_support hn (faceInclusion K) w hw).2 hsw j y hy
    have hM' := psd_zero_mask_matrix_support hn (faceInclusion K) M hM hz
    refine ⟨hM',?_,?_⟩
    · intro j y
      rw [←trace_coord_diag,h j,Matrix.diagonal_apply_eq,Complex.ofReal_re]
    · apply (offdiag_traces_iff_shared_zero (faceInclusion K) (actual_face_local_unique K) M hM').1
      intro j y z hne
      rw [h j,Matrix.diagonal_apply_ne _ hne]
  · rintro ⟨hs,hm,hcross⟩ j
    ext y z
    by_cases he : y=z
    · subst z
      rw [Matrix.diagonal_apply_eq]
      have hre := trace_coord_diag M j y
      rw [hm j y] at hre
      have him : (traceCoord M j y y).im=0 := by
        unfold traceCoord
        rw [Complex.im_sum]
        apply Finset.sum_eq_zero
        intro a _
        rw [psd_diag_eq_real M hM]
        simp
      exact Complex.ext (by simpa using hre) (by simpa using him)
    · rw [Matrix.diagonal_apply_ne _ he]
      exact (offdiag_traces_iff_shared_zero (faceInclusion K) (actual_face_local_unique K) M hs).2 hcross j y z he
end ActualFaces

section GramRank
open Unitary

/-- Spectral factor compressed to precisely the nonzero Hermitian eigenvalues.
No assumed Gram representation is required of a positive semidefinite matrix. -/
theorem psd_exact_rank_gram {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M.PosSemidef) :
    ∃ B : Matrix (Fin M.rank) I ℂ, Bᴴ*B=M := by
  classical
  let H := hM.isHermitian
  let U : Matrix I I ℂ := H.eigenvectorUnitary
  let J := {i : I // H.eigenvalues i ≠ 0}
  let G : Matrix J I ℂ := fun i x => (Real.sqrt (H.eigenvalues i.val):ℂ)*star (U x i.val)
  have hG : Gᴴ*G=M := by
    ext x y
    have he (i : I) :
        star ((Real.sqrt (H.eigenvalues i):ℂ)*star (U x i)) *
          ((Real.sqrt (H.eigenvalues i):ℂ)*star (U y i)) =
        U x i*(H.eigenvalues i:ℂ)*star (U y i) := by
      have hsq : (Real.sqrt (H.eigenvalues i):ℂ)^2=(H.eigenvalues i:ℂ) := by
        exact_mod_cast Real.sq_sqrt (hM.eigenvalues_nonneg i)
      rw [star_mul',star_star]
      simp only [Complex.star_def,Complex.conj_ofReal]
      rw [←hsq]
      ring
    change (∑ i : J, star (G i x)*G i y)=M x y
    calc
      _ = ∑ i : J, U x i.val*(H.eigenvalues i.val:ℂ)*star (U y i.val) := by
        apply Finset.sum_congr rfl
        intro i _
        exact he i.val
      _ = ∑ i : I, U x i*(H.eigenvalues i:ℂ)*star (U y i) := by
        let f : I → ℂ := fun i => U x i*(H.eigenvalues i:ℂ)*star (U y i)
        have hh := Fintype.sum_subtype_add_sum_subtype (fun i : I => H.eigenvalues i≠0) f
        have hz : (∑ i : {i : I // ¬ H.eigenvalues i≠0}, f i.val)=0 := by
          apply Finset.sum_eq_zero
          intro i _
          have hi : H.eigenvalues i.val=0 := not_not.mp i.property
          simp [f,hi]
        rw [hz,add_zero] at hh
        exact hh
      _ = M x y := by
        have h := H.spectral_theorem
        rw [conjStarAlgAut_apply] at h
        have h' := congrFun (congrFun h x) y
        change M x y = (U * Matrix.diagonal (fun i => (H.eigenvalues i:ℂ)) * Uᴴ) x y at h'
        rw [Matrix.mul_apply] at h'
        simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply] at h'
        exact h'.symm
  have hJ : Fintype.card J = M.rank := H.rank_eq_card_non_zero_eigs.symm
  let e : Fin M.rank ≃ J := Fintype.equivOfCardEq (by simpa using hJ.symm)
  let B : Matrix (Fin M.rank) I ℂ := fun i x => G (e i) x
  refine ⟨B,?_⟩
  ext x y
  change (∑ i : Fin M.rank, star (B i x)*B i y)=M x y
  calc
    _ = ∑ i : J, star (G i x)*G i y := Fintype.sum_equiv e _ _ (fun i=>rfl)
    _ = M x y := congrFun (congrFun hG x) y

/-- Weighting actual Gram columns acts on their inner products by the
corresponding two scalar factors. -/
def scaleColumns {I J : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix J I ℂ) (f : I → ℝ) : Matrix J I ℂ :=
  fun i x => B i x*(f x:ℂ)

theorem scaled_gram_entry {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (B : Matrix J I ℂ) (f : I → ℝ) (x y : I) :
    ((scaleColumns B f)ᴴ * scaleColumns B f) x y =
      (f x:ℂ)* (Bᴴ*B) x y * (f y:ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,scaleColumns,star_mul',Complex.star_def,Complex.conj_ofReal]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Orthogonality representation of the actual active shared-label flag graph.
Inactive cells are unconstrained; norm-one conditions and conflicts apply only
where the fixed classical diagonal weight is positive. -/
def FlagOrthogonalRepresentation (w : Cell X → ℝ) (r : ℕ)
    (B : Matrix (Fin r) (Cell X) ℂ) : Prop :=
  (∀ x, 0<w x → (Bᴴ*B) x x=1) ∧
    ∀ x y, 0<w x → 0<w y → x≠y → Shares x y → (Bᴴ*B) x y=0

theorem normalize_weighted_gram (w : Cell X → ℝ) (r : ℕ)
    (B : Matrix (Fin r) (Cell X) ℂ)
    (hdiag : ∀ x,(Bᴴ*B) x x=(w x:ℂ))
    (hcross : ∀ x y,x≠y → Shares x y → (Bᴴ*B) x y=0) :
    FlagOrthogonalRepresentation w r (scaleColumns B (fun x => (Real.sqrt (w x))⁻¹)) := by
  constructor
  · intro x hx
    rw [scaled_gram_entry,hdiag]
    have hn : Real.sqrt (w x)≠0 := Real.sqrt_ne_zero'.2 hx
    have hnc : (Real.sqrt (w x):ℂ)≠0 := by exact_mod_cast hn
    have hsq : (Real.sqrt (w x):ℂ)^2=(w x:ℂ) := by exact_mod_cast Real.sq_sqrt hx.le
    push_cast
    rw [←hsq]
    field_simp
  · intro x y _ _ hne hs
    rw [scaled_gram_entry,hcross x y hne hs,mul_zero,zero_mul]

theorem weighted_representation_gram (w : Cell X → ℝ) (hw : ∀ x,0≤w x) (r : ℕ)
    (B : Matrix (Fin r) (Cell X) ℂ) (hB : FlagOrthogonalRepresentation w r B) :
    let G := scaleColumns B (fun x=> Real.sqrt (w x))
    (∀ x,(Gᴴ*G) x x=(w x:ℂ)) ∧
      (∀ x y,x≠y → Shares x y → (Gᴴ*G) x y=0) := by
  dsimp only
  constructor
  · intro x
    rw [scaled_gram_entry]
    by_cases h : 0<w x
    · rw [hB.1 x h,mul_one]
      have hsq : (Real.sqrt (w x):ℂ)^2=(w x:ℂ) := by exact_mod_cast Real.sq_sqrt (hw x)
      rw [←pow_two,hsq]
    · have hz : w x=0 := le_antisymm (le_of_not_gt h) (hw x)
      simp [hz]
  · intro x y hne hs
    rw [scaled_gram_entry]
    by_cases hx : 0<w x
    · by_cases hy : 0<w y
      · rw [hB.2 x y hx hy hne hs,mul_zero,zero_mul]
      · have hz : w y=0 := le_antisymm (le_of_not_gt hy) (hw y)
        simp [hz]
    · have hz : w x=0 := le_antisymm (le_of_not_gt hx) (hw x)
      simp [hz]

/-- Every fixed diagonal classical fibre point has a compatible full
quantum state of rank at most R exactly when its actual active overlap
graph has an orthogonal representation in at most R dimensions. -/
theorem actual_quantum_rank_iff {A : Type*} [Fintype A] [DecidableEq A]
    (hn : 3≤n) (K : Finset (Finset A))
    (w : Cell (ColoredFace (n:=n) K) → ℝ) (hw : ∀ x,0≤w x)
    (hs : ∀ x, ¬ Chain (faceInclusion K) x → w x=0)
    (htrace : ∑ x,w x=1) (R : ℕ) :
    (∃ M : Matrix (Cell (ColoredFace (n:=n) K)) (Cell (ColoredFace (n:=n) K)) ℂ,
      M.PosSemidef ∧ M.trace=1 ∧ M.rank≤R ∧ diagWeight M=w ∧
      ∀ j, traceCoord M j=Matrix.diagonal (fun y=>(marginal w j y:ℂ))) ↔
    ∃ r≤R, ∃ B : Matrix (Fin r) (Cell (ColoredFace (n:=n) K)) ℂ,
      FlagOrthogonalRepresentation w r B := by
  constructor
  · rintro ⟨M,hM,_,hr,hd,hm⟩
    obtain ⟨B,hB⟩ := psd_exact_rank_gram M hM
    obtain ⟨_,_,hcross⟩ := (actual_flag_quantum_marginal_iff hn K M hM w hw hs).1 hm
    refine ⟨M.rank,hr,scaleColumns B (fun x=>(Real.sqrt (w x))⁻¹),?_⟩
    apply normalize_weighted_gram w M.rank B
    · intro x
      rw [hB,psd_diag_eq_real M hM x,hd]
    · simpa [hB] using hcross
  · rintro ⟨r,hr,B,hB⟩
    let G := scaleColumns B (fun x=>Real.sqrt (w x))
    let M := Gᴴ*G
    have hM : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self G
    obtain ⟨hdiag,hcross⟩ := weighted_representation_gram w hw r B hB
    have hd : diagWeight M=w := by
      funext x
      unfold diagWeight
      change ( (Gᴴ*G) x x).re=w x
      rw [hdiag x,Complex.ofReal_re]
    have htr : M.trace=1 := by
      unfold Matrix.trace
      simp only [Matrix.diag_apply]
      change ∑ x,(Gᴴ*G) x x=1
      calc
        _ = ∑ x,(w x:ℂ) := Finset.sum_congr rfl (fun x _ => hdiag x)
        _ = 1 := by exact_mod_cast htrace
    have hrank : M.rank≤R := by
      change (Gᴴ*G).rank≤R
      rw [Matrix.rank_conjTranspose_mul_self]
      exact G.rank_le_card_height.trans (by simpa using hr)
    have hsM : MatrixChainSupport (faceInclusion K) M := by
      intro x y h
      rcases h with h|h
      · apply psd_row_zero M hM x _ y
        change (Gᴴ*G) x x=0
        rw [hdiag,hs x h,Complex.ofReal_zero]
      · apply psd_column_zero M hM y _ x
        change (Gᴴ*G) y y=0
        rw [hdiag,hs y h,Complex.ofReal_zero]
    exact ⟨M,hM,htr,hrank,hd,(actual_flag_quantum_marginal_iff hn K M hM w hw hs).2
      ⟨hsM,by rw [hd]; intro j y; rfl,hcross⟩⟩

end GramRank

end
end D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal

