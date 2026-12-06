/- GID: D5/S3/Combinatorics/MarkedBinaryFlows/CutRank
   generality: G
   mirror-B: D5/B/S3/Combinatorics/MarkedBinaryFlows/CutRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational rank of the signed two-replica character-block normal form. -/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic

public section

open scoped BigOperators
open Matrix

namespace D5.Combinatorics.SignedCutRank

abbrev F₂ := ZMod 2

/-- The rational sign of a binary exponent. -/
@[expose] def sign (a : F₂) : ℚ := if a = 0 then 1 else -1

@[simp] lemma sign_zero : sign 0 = 1 := rfl
@[simp] lemma sign_one : sign 1 = -1 := by decide

private lemma bit_cases (a : F₂) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma sign_add (a b : F₂) : sign (a + b) = sign a * sign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 : F₂) + 1 = 0 by decide]
    norm_num

@[simp] lemma sign_mul_self (a : F₂) : sign a * sign a = 1 := by
  rcases bit_cases a with rfl | rfl <;> norm_num

private lemma sum_sign {V : Type*} [AddCommGroup V] [Module F₂ V] [Fintype V]
    (f : V →ₗ[F₂] F₂) (hf : f ≠ 0) : ∑ v, sign (f v) = 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, f a = 1 := by
    by_contra! h
    apply hf
    ext x
    exact (bit_cases (f x)).resolve_right (h x)
  have htranslate : ∑ v, sign (f (v + a)) = ∑ v, sign (f v) :=
    Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  simp only [map_add, ha, sign_add, sign_one, mul_neg_one, Finset.sum_neg_distrib] at htranslate
  linarith

/-- Entries pulled back along partial maps, with zero padding and arbitrary side signs. -/
@[expose] noncomputable def padded {I J M N : Type*} (A : Matrix I J ℚ)
    (row : M → Option I) (col : N → Option J) (s : M → F₂) (t : N → F₂) :
    Matrix M N ℚ := fun i j =>
  match row i, col j with
  | some a, some b => sign (s i) * A a b * sign (t j)
  | _, _ => 0

/-- Adding proportional copies and zero rows or columns preserves rank, provided every
row and column of the original matrix occurs. -/
private theorem rank_padded {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    (A : Matrix I J ℚ) (row : M → Option I) (col : N → Option J) (s : M → F₂) (t : N → F₂)
    (r : I → M) (c : J → N) (hr : ∀ i, row (r i) = some i)
    (hc : ∀ j, col (c j) = some j) :
    (padded A row col s t).rank = A.rank := by
  classical
  let P : Matrix M I ℚ := fun i a => if row i = some a then sign (s i) else 0
  let Q : Matrix J N ℚ := fun b j => if col j = some b then sign (t j) else 0
  have hfactor : padded A row col s t = P * A * Q := by
    ext i j
    simp only [Matrix.mul_apply]
    cases hrow : row i <;> cases hcol : col j <;>
      simp [padded, P, Q, hrow, hcol]
  let S : Matrix I I ℚ := diagonal (fun i => sign (s (r i)))
  let T : Matrix J J ℚ := diagonal (fun j => sign (t (c j)))
  have hrecover : (padded A row col s t).submatrix r c = S * A * T := by
    ext i j
    simp [padded, hr i, hc j, S, T, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hS : S.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ h =>
      by
        have hs := sign_mul_self (s (r i))
        rw [h, zero_mul] at hs
        exact zero_ne_one hs
  have hT : T.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ h =>
      by
        have ht := sign_mul_self (t (c j))
        rw [h, zero_mul] at ht
        exact zero_ne_one ht
  apply le_antisymm
  · rw [hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · calc
      A.rank = (S * A * T).rank := by
        rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hT,
          Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hS]
      _ = ((padded A row col s t).submatrix r c).rank := by rw [hrecover]
      _ ≤ (padded A row col s t).rank := Matrix.rank_submatrix_le _ _ _

/-- Each diagonal block is the table of signs of distinct binary linear functionals. -/
noncomputable def characterBlocks {D V : Type*} [AddCommGroup V] [Module F₂ V]
    (W : Submodule F₂ (V →ₗ[F₂] F₂)) : Matrix (D × W) (D × V) ℚ := by
  classical
  exact fun i j => if i.1 = j.1 then sign (i.2.val j.2) else 0

private theorem rank_characterBlocks {D V : Type*} [Fintype D] [Fintype V]
    [AddCommGroup V] [Module F₂ V]
    (W : Submodule F₂ (V →ₗ[F₂] F₂)) [Fintype W] :
    (characterBlocks (D := D) W).rank = Fintype.card D * Fintype.card W := by
  classical
  let A := characterBlocks (D := D) W
  have hgram : A * Aᵀ = (Fintype.card V : ℚ) • (1 : Matrix (D × W) (D × W) ℚ) := by
    ext ⟨d, f⟩ ⟨e, g⟩
    by_cases hde : d = e
    · subst e
      simp only [A, Matrix.mul_apply, Matrix.transpose_apply, characterBlocks,
        Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
      by_cases hfg : f = g
      · subst g
        simp
      · have hsum : (f.val + g.val : V →ₗ[F₂] F₂) ≠ 0 := by
          intro h
          apply hfg
          apply Subtype.ext
          ext v
          have hv := LinearMap.congr_fun h v
          change f.val v + g.val v = 0 at hv
          rcases bit_cases (f.val v) with hf | hf <;>
            rcases bit_cases (g.val v) with hg | hg <;> simp_all
        simpa [Matrix.one_apply, hfg, sign_add] using sum_sign (f.val + g.val) hsum
    · have hp : (d, f) ≠ (e, g) := fun h => hde (congrArg Prod.fst h)
      simp only [A, Matrix.mul_apply, Matrix.transpose_apply, characterBlocks, Matrix.smul_apply,
        Matrix.one_apply, hp, ite_false, smul_zero]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hdj : d = j.1
      · simp [hdj, show e ≠ j.1 from fun he => hde (hdj.trans he.symm)]
      · simp [hdj]
  have hcard : (Fintype.card V : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  have hfull : (A * Aᵀ).rank = Fintype.card (D × W) := by
    rw [hgram, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hcard),
      Matrix.rank_one]
  rw [← Fintype.card_prod]
  apply le_antisymm
  · rw [← Matrix.rank_transpose]
    exact Matrix.rank_le_card_width _
  · rw [← hfull]
    exact Matrix.rank_mul_le_left _ _

/-- The two-replica pairing sends `(u₁,u₂)` to the character with exponent
`B(u₁,v₂) + B(u₂,v₁)`. -/
def replicaPairing {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module F₂ U] [Module F₂ V] (B : U →ₗ[F₂] V →ₗ[F₂] F₂) :
    (U × U) →ₗ[F₂] (V × V) →ₗ[F₂] F₂ :=
  (B.comp (LinearMap.fst F₂ U U)).compl₂ (LinearMap.snd F₂ V V) +
    (B.comp (LinearMap.snd F₂ U U)).compl₂ (LinearMap.fst F₂ V V)

@[simp] lemma replicaPairing_apply {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module F₂ U] [Module F₂ V] (B : U →ₗ[F₂] V →ₗ[F₂] F₂)
    (u : U × U) (v : V × V) :
    replicaPairing B u v = B u.1 v.2 + B u.2 v.1 := by
  simp [replicaPairing]

private def replicaRangeEquiv {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module F₂ U] [Module F₂ V] (B : U →ₗ[F₂] V →ₗ[F₂] F₂) :
    LinearMap.range (replicaPairing B) ≃ (LinearMap.range B × LinearMap.range B) where
  toFun f :=
    (⟨f.val.comp (LinearMap.inr F₂ V V), by
        obtain ⟨u, hu⟩ := f.property
        exact ⟨u.1, by rw [← hu]; ext v; simp⟩⟩,
     ⟨f.val.comp (LinearMap.inl F₂ V V), by
        obtain ⟨u, hu⟩ := f.property
        exact ⟨u.2, by rw [← hu]; ext v; simp⟩⟩)
  invFun f := ⟨f.2.val.coprod f.1.val, by
    obtain ⟨u₁, hu₁⟩ := f.1.property
    obtain ⟨u₂, hu₂⟩ := f.2.property
    refine ⟨(u₁, u₂), ?_⟩
    apply LinearMap.ext
    intro v
    simp [replicaPairing_apply, LinearMap.coprod_apply, hu₁, hu₂, add_comm]
    ⟩
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change f.val (v.1, 0) + f.val (0, v.2) = f.val v
    rw [← map_add]
    simp
  right_inv f := by ext <;> simp

/-- The unscaled matching-quotient blocks on the two shortened spaces. -/
@[expose] noncomputable def replicaBlocks {D U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module F₂ U] [Module F₂ V] (B : U →ₗ[F₂] V →ₗ[F₂] F₂) :
    Matrix ((D × D) × (U × U)) ((D × D) × (V × V)) ℚ := by
  classical
  exact fun i j => if i.1 = j.1 then sign (replicaPairing B i.2 j.2) else 0

private lemma card_square {V : Type*} [AddCommGroup V] [Module F₂ V] [Fintype V] :
    Fintype.card (V × V) = 4 ^ Module.finrank F₂ V := by
  rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := F₂), ZMod.card,
    ← mul_pow]
  rfl

/-- The rank formula for all bilinear character blocks, including degenerate pairings. -/
private theorem rank_replicaBlocks {D U V : Type*} [AddCommGroup D] [Module F₂ D] [Fintype D]
    [AddCommGroup U] [AddCommGroup V] [Module F₂ U] [Module F₂ V] [Fintype U] [Fintype V]
    (B : U →ₗ[F₂] V →ₗ[F₂] F₂) :
    (replicaBlocks (D := D) B).rank =
      4 ^ (Module.finrank F₂ D + Module.finrank F₂ (LinearMap.range B)) := by
  classical
  let f := replicaPairing B
  let _ : Fintype (LinearMap.range f) := Fintype.ofFinite _
  let _ : Fintype (LinearMap.range B) := Fintype.ofFinite _
  let row := fun (i : (D × D) × (U × U)) => some (i.1, f.rangeRestrict i.2)
  let A := characterBlocks (D := D × D) (LinearMap.range f)
  obtain ⟨r, hr⟩ := (LinearMap.surjective_rangeRestrict f).hasRightInverse
  have h : replicaBlocks (D := D) B = padded A row some (fun _ => 0) (fun _ => 0) := by
    ext i j
    simp [replicaBlocks, padded, A, characterBlocks, row, f]
  rw [h, rank_padded A row some _ _ (fun i => (i.1, r i.2)) id
    (fun i => congrArg (fun v => some (i.1, v)) (hr i.2)) (fun _ => rfl),
    rank_characterBlocks, Fintype.card_congr (replicaRangeEquiv B), card_square, card_square,
    pow_add]

/-!
The following definition is the raw four-state matrix form.  A row or column
that does not decode to a valid normal-form state is represented by `none` and
therefore contributes a zero entry.  The maps `s` and `t` retain the pure
left- and right-side signs, while `replicaBlocks` retains the cross-replica
character table.
-/
@[expose] noncomputable def rawFourState {D U V M N : Type*}
    [AddCommGroup D] [Module F₂ D] [AddCommGroup U] [AddCommGroup V]
    [Module F₂ U] [Module F₂ V]
    (B : U →ₗ[F₂] V →ₗ[F₂] F₂)
    (row : M → Option ((D × D) × (U × U)))
    (col : N → Option ((D × D) × (V × V)))
    (s : M → F₂) (t : N → F₂) : Matrix M N ℚ :=
  padded (replicaBlocks (D := D) B) row col s t

theorem rank_rawFourState {D U V M N : Type*}
    [AddCommGroup D] [Module F₂ D] [Fintype D]
    [AddCommGroup U] [AddCommGroup V] [Module F₂ U] [Module F₂ V]
    [Fintype U] [Fintype V] [Fintype M] [Fintype N]
    (B : U →ₗ[F₂] V →ₗ[F₂] F₂)
    (row : M → Option ((D × D) × (U × U)))
    (col : N → Option ((D × D) × (V × V)))
    (s : M → F₂) (t : N → F₂)
    (r : ((D × D) × (U × U)) → M)
    (c : ((D × D) × (V × V)) → N)
    (hr : ∀ i, row (r i) = some i)
    (hc : ∀ j, col (c j) = some j) :
    (rawFourState B row col s t).rank =
      4 ^ (Module.finrank F₂ D + Module.finrank F₂ (LinearMap.range B)) := by
  change (padded (replicaBlocks (D := D) B) row col s t).rank = _
  rw [rank_padded (replicaBlocks (D := D) B) row col s t r c hr hc]
  exact rank_replicaBlocks B

namespace SystematicCut
open LinearMap Module

variable {K X Y U V : Type*} [Field K]
  [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  (H : X →ₗ[K] U) (N : Y →ₗ[K] U) (M : X →ₗ[K] V)

def block : (X × Y) →ₗ[K] U × V :=
  (H.coprod N).prod (M.comp (LinearMap.fst K X Y))

def residual : M.ker →ₗ[K] U ⧸ N.range :=
  N.range.mkQ.comp (H.comp M.ker.subtype)

private lemma in_kernel (z : X × Y) : z ∈ (block H N M).ker ↔
    H z.1 + N z.2 = 0 ∧ M z.1 = 0 := by
  change (H z.1 + N z.2, M z.1) = (0,0) ↔ _
  simp only [Prod.mk.injEq]

private def project : (block H N M).ker →ₗ[K] (residual H N M).ker where
  toFun z :=
    ⟨⟨z.1.1, ((in_kernel H N M _).mp z.2).2⟩, by
      change N.range.mkQ (H z.1.1) = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨-z.1.2, ?_⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left ((in_kernel H N M _).mp z.2).1).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma project_onto : Function.Surjective (project H N M) := by
  rintro ⟨⟨x,hx⟩,h⟩
  change N.range.mkQ (H x) = 0 at h
  obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  refine ⟨⟨(x,-y), (in_kernel H N M _).mpr ⟨?_,hx⟩⟩, rfl⟩
  simp [hy]

private def kerEquiv : N.ker ≃ₗ[K] (project H N M).ker where
  toFun y := ⟨⟨(0,y.1), (in_kernel H N M _).mpr (by simp [mem_ker.mp y.2])⟩, rfl⟩
  invFun z := ⟨z.1.1.2, by
    have hx : z.1.1.1 = 0 := congrArg (fun w : (residual H N M).ker => w.val.val)
      (mem_ker.mp z.2)
    simpa [hx] using ((in_kernel H N M _).mp z.1.2).1⟩
  left_inv y := rfl
  right_inv z := by
    have hx : z.1.1.1 = 0 := congrArg (fun w : (residual H N M).ker => w.val.val)
      (mem_ker.mp z.2)
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hx.symm rfl
  map_add' _ _ := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (zero_add _).symm rfl
  map_smul' a y := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (smul_zero a).symm rfl

/-- The residual pairing after eliminating the two off-diagonal maps gives
the remaining contribution to the rank of a block matrix with zero southeast corner. -/
private theorem rank_block [FiniteDimensional K X] [FiniteDimensional K Y] : finrank K (block H N M).range =
    finrank K M.range + finrank K N.range + finrank K (residual H N M).range := by
  have hF := (block H N M).finrank_range_add_finrank_ker
  have hp := (project H N M).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (project_onto H N M), finrank_top] at hp
  have he := (kerEquiv H N M).finrank_eq
  have hM := M.finrank_range_add_finrank_ker
  have hN := N.finrank_range_add_finrank_ker
  have hT := (residual H N M).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hF
  omega

section Systematic

variable {T Z : Type*} [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  [FiniteDimensional K X]

/-- Rank of the graph cut in systematic coordinates.  The two supported
code spaces are the kernels of M and P. The final term is the rank of
the Gram pairing restricted to those two spaces. -/
theorem systematic_cut_rank (A : X →ₗ[K] Module.Dual K T) (P : T →ₗ[K] Z) :
    finrank K (block A P.dualMap M).range =
      (finrank K (X × T) - finrank K M.ker - finrank K P.ker) +
      finrank K ((P.ker.dualRestrict.comp A).comp M.ker.subtype).range := by
  let B := (P.ker.dualRestrict.comp A).comp M.ker.subtype
  have eqKer : (residual A P.dualMap M).ker = B.ker := by
    ext x
    change P.dualMap.range.mkQ (A x.val) = 0 ↔ P.ker.dualRestrict (A x.val) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    rfl
  have hr := (residual A P.dualMap M).finrank_range_add_finrank_ker
  have hb := B.finrank_range_add_finrank_ker
  rw [eqKer] at hr
  change _ = _ + finrank K B.range
  rw [rank_block, LinearMap.finrank_range_dualMap_eq_finrank_range, Module.finrank_prod]
  have hm := M.finrank_range_add_finrank_ker
  have hp := P.finrank_range_add_finrank_ker
  omega

end Systematic
end SystematicCut

end D5.Combinatorics.SignedCutRank
