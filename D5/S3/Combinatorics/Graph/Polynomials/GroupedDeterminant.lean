/- GID: D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.Hermitian, mathlib/module/Mathlib.Analysis.Complex.Polynomial.GaussLucas]
   utility: none
   digest: Grouped diagonal coefficients select principal minors and preserve upper-half-plane nonvanishing. -/

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.MvPolynomial.Eval

open scoped BigOperators Polynomial Topology
open Filter Polynomial

namespace D5.S3.Combinatorics.Graph.Polynomials.GroupedDeterminant

private theorem hermitian_add_diagonal_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (d : ι → ℂ)
    (hd : ∀ i, 0 < (d i).im) :
    (A + Matrix.diagonal d).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h := congrArg (fun w : ι → ℂ => (star v ⬝ᵥ w).im) hz
  have hzero : ∑ i, (d i).im * Complex.normSq (v i) = 0 := by
    simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_im, dotProduct_zero,
      Complex.zero_im] at h
    have hA0 : (star v ⬝ᵥ (A.mulVec v)).im = 0 := hA.im_star_dotProduct_mulVec_self v
    rw [hA0, zero_add] at h
    rw [← h]
    simp only [Matrix.mulVec_diagonal, dotProduct, Complex.im_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_comm (star (v i)) (d i), mul_assoc]
    change _ = (d i * (star (v i) * v i)).im
    rw [mul_comm (star (v i)) (v i)]
    change _ = (d i * (v i * starRingEnd ℂ (v i))).im
    rw [Complex.mul_conj]
    simp
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact hv (funext hh)
  have hpos : 0 < ∑ i, (d i).im * Complex.normSq (v i) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hd j).le (Complex.normSq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hd i) (Complex.normSq_pos.mpr hi)⟩
  exact hpos.ne' hzero

private theorem derivative_nonvanishing_above {p : ℂ[X]} {b : ℝ}
    (hp : 0 < p.degree) (h : ∀ z : ℂ, b < z.im → p.eval z ≠ 0) :
    ∀ z : ℂ, b < z.im → p.derivative.eval z ≠ 0 := by
  intro z hz hzero
  have hderiv : p.derivative ≠ 0 := by
    intro hd
    have hc := Polynomial.eq_C_of_derivative_eq_zero hd
    rw [hc] at hp
    exact (not_lt_of_ge Polynomial.degree_C_le) hp
  have hzmem : z ∈ p.derivative.rootSet ℂ := by
    rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval]
    exact ⟨hderiv, hzero⟩
  have hconv : Convex ℝ {w : ℂ | w.im ≤ b} :=
    (convex_Iic b).linear_preimage Complex.imLm
  have hroots : p.rootSet ℂ ⊆ {w : ℂ | w.im ≤ b} := by
    intro w hw
    rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval] at hw
    exact le_of_not_gt (fun hwb => h w hwb hw.2)
  have hbound := (convexHull_min hroots hconv)
    (Polynomial.rootSet_derivative_subset_convexHull_rootSet hp hzmem)
  exact (not_le_of_gt hz) hbound

private theorem eval_norm_ge_abs_im_pow {p : ℂ[X]} (hp : p.Monic)
    (hreal : ∀ z : ℂ, p.eval z = 0 → z.im = 0) (z : ℂ) :
    |z.im| ^ p.natDegree ≤ ‖p.eval z‖ := by
  have hs := IsAlgClosed.splits p
  rw [hs.eval_eq_prod_roots_of_monic hp, hs.natDegree_eq_card_roots]
  suffices aux : ∀ s : Multiset ℂ, (∀ w ∈ s, w.im = 0) →
      |z.im| ^ s.card ≤ ‖(s.map (z - ·)).prod‖ by
    exact aux _ (fun w hw => hreal w ((Polynomial.mem_roots hp.ne_zero).mp hw))
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    intro h
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
    have him := h w (Multiset.mem_cons_self _ _)
    have hwbound : |z.im| ≤ ‖z - w‖ := by
      simpa [Complex.sub_im, him] using Complex.abs_im_le_norm (z - w)
    exact mul_le_mul hwbound (ih (fun u hu => h u (Multiset.mem_cons_of_mem hu)))
      (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)


private theorem iterate_derivative_nonvanishing_above {p : ℂ[X]} {b : ℝ}
    (h : ∀ z : ℂ, b < z.im → p.eval z ≠ 0) {k : ℕ} (hk : k ≤ p.natDegree) :
    ∀ z : ℂ, b < z.im → (Polynomial.derivative^[k] p).eval z ≠ 0 := by
  induction k generalizing p with
  | zero => simpa
  | succ k ih =>
    have hp : 0 < p.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    have hk' : k ≤ p.derivative.natDegree := by
      rw [Polynomial.natDegree_derivative]
      omega
    rw [Function.iterate_succ]
    exact ih (derivative_nonvanishing_above hp h) hk'

theorem limit_real_rooted_of_eval_tendsto {P : ℂ[X]} {p : ℕ → ℂ[X]} {n : ℕ}
    (hm : ∀ m, (p m).Monic) (hd : ∀ m, (p m).natDegree = n)
    (hr : ∀ m z, (p m).eval z = 0 → z.im = 0)
    (ht : ∀ z : ℂ, Tendsto (fun m => (p m).eval z) atTop (𝓝 (P.eval z))) :
    ∀ z : ℂ, P.eval z = 0 → z.im = 0 := by
  intro z hz
  have hl : |z.im| ^ n ≤ ‖P.eval z‖ := by
    apply ge_of_tendsto (Filter.Tendsto.norm (ht z))
    exact Filter.Eventually.of_forall (fun m => by
      simpa only [hd m] using eval_norm_ge_abs_im_pow (hm m) (hr m) z)
  by_contra hne
  have hpos : 0 < |z.im| ^ n := pow_pos (abs_pos.mpr hne) n
  simp [hz, not_le_of_gt hpos] at hl


private theorem coeff_ne_zero_of_nonvanishing_above_neg {p : ℂ[X]} {b : ℝ}
    (hb : b < 0) (h : ∀ z : ℂ, b < z.im → p.eval z ≠ 0)
    {k : ℕ} (hk : k ≤ p.natDegree) : p.coeff k ≠ 0 := by
  intro hc
  apply iterate_derivative_nonvanishing_above h hk 0 (by simpa using hb)
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [hc]

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The principal minor on the finite subset of surviving indices. -/
noncomputable def principalDet {R : Type*} [CommRing R]
    (A : Matrix ι ι R) (s : Finset ι) : R :=
  (A.submatrix (Subtype.val : s → ι) Subtype.val).det

/-- Expanding the determinant row by row along the added diagonal. -/
private theorem det_add_diagonal_eq_sum_principal {R : Type*} [CommRing R]
    (A : Matrix ι ι R) (d : ι → R) :
    (A + Matrix.diagonal d).det =
      ∑ s : Finset ι, principalDet A s * ∏ i ∈ sᶜ, d i := by
  classical
  let D : (ι → R) [⋀^ι]→ₗ[R] R := Matrix.detRowAlternating
  change D (A.row + (Matrix.diagonal d).row) = _
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  rw [principalDet, ← Matrix.det_piecewise_one_eq_submatrix_det]
  have hscale :
      s.piecewise A.row (Matrix.diagonal d).row =
      fun i => (if i ∈ s then 1 else d i) •
        s.piecewise A.row (1 : Matrix ι ι R).row i := by
    funext i j
    by_cases hi : i ∈ s
    · simp [Finset.piecewise, Matrix.row, hi]
    · simp [Finset.piecewise, Matrix.row, hi, Matrix.diagonal_apply, Matrix.one_apply, mul_ite]
  rw [hscale, D.map_smul_univ]
  have hprod : (∏ i, if i ∈ s then 1 else d i) = ∏ i ∈ sᶜ, d i := by
    have he : sᶜ = Finset.univ.filter (fun i => i ∉ s) := by ext i; simp
    rw [he, Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ s <;> simp [hi]
  rw [hprod, smul_eq_mul, mul_comm]
  rfl

/-- The number of indices of `s` in block `v`. -/
def blockSize (b : ι → V) (s : Finset ι) (v : V) : ℕ :=
  (s.filter (fun i => b i = v)).card

omit [Fintype ι] [DecidableEq ι] [Fintype V] in
private theorem blockSize_mono (b : ι → V) {s t : Finset ι} (h : s ⊆ t) (v : V) :
    blockSize b s v ≤ blockSize b t v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

omit [Fintype ι] [Fintype V] in
theorem blockSize_sdiff (b : ι → V) {s t : Finset ι} (h : s ⊆ t) (v : V) :
    blockSize b (t \ s) v = blockSize b t v - blockSize b s v := by
  unfold blockSize
  rw [← Finset.card_sdiff_of_subset (Finset.filter_subset_filter (fun i => b i = v) h)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_blocks {R : Type*} [CommMonoid R] (b : ι → V) (s : Finset ι) (d : V → R) :
    ∏ i ∈ s, d (b i) = ∏ v, d v ^ blockSize b s v := by
  rw [← Finset.prod_fiberwise s b (fun i => d (b i))]
  apply Finset.prod_congr rfl
  intro v _
  rw [blockSize, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => congrArg d (Finset.mem_filter.mp hi).2

/-- Partially extracted block coefficients, with the other block variables evaluated at `t`.
The count `r v` is the number of indices that survive in a processed block. -/
noncomputable def blockSlice {R : Type*} [CommRing R] (A : Matrix ι ι R) (b : ι → V)
    (active : Finset ι) (processed : Finset V) (r : V → ℕ) (t : V → R) : R :=
  ∑ s ∈ active.powerset with (∀ v ∈ processed, blockSize b s v = r v),
    principalDet A s * ∏ v ∈ processedᶜ, t v ^ (blockSize b active v - blockSize b s v)


omit [Fintype ι] in
private theorem blockSlice_empty {R : Type*} [CommRing R]
    (A : Matrix ι ι R) (b : ι → V) (a : Finset ι) (r : V → ℕ) (t : V → R) :
    blockSlice A b a ∅ r t =
      (A.submatrix (Subtype.val : a → ι) Subtype.val +
        Matrix.diagonal (fun i : a => t (b i))).det := by
  classical
  let e : a ↪ ι := Function.Embedding.subtype _
  have ha : (Finset.univ : Finset a).map e = a := by
    ext i
    simp [e]
  have hsets : (Finset.univ : Finset (Finset a)).map (Finset.mapEmbedding e).toEmbedding = a.powerset := by
    ext s
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · rintro ⟨u, rfl⟩
      change u.map e ⊆ a
      exact fun i hi => Finset.property_of_mem_map_subtype u hi
    · intro hs
      exact ⟨s.subtype (fun i => i ∈ a), Finset.subtype_map_of_mem hs⟩
  rw [det_add_diagonal_eq_sum_principal, blockSlice]
  simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true_of_mem,
    Finset.compl_empty]
  rw [← hsets, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro s _
  change principalDet A (s.map e) * _ = principalDet _ s * _
  have hminor : principalDet A (s.map e) =
      principalDet (A.submatrix (Subtype.val : a → ι) Subtype.val) s := by
    symm
    unfold principalDet
    rw [← Matrix.det_submatrix_equiv_self (s.equivMap e)
      (A.submatrix (Subtype.val : s.map e → ι) Subtype.val)]
    rfl
  have hsub : s.map e ⊆ a := fun i hi => Finset.property_of_mem_map_subtype s hi
  have hsdiff : a \ s.map e = sᶜ.map e :=
    (congrArg (fun q : Finset ι => q \ s.map e) ha).symm.trans (Finset.map_sdiff _ _).symm
  rw [hminor]
  congr 1
  change (∏ v, t v ^ (blockSize b a v - blockSize b (s.map e) v)) =
    ∏ i ∈ sᶜ, t (b i)
  simp_rw [← blockSize_sdiff b hsub]
  rw [← prod_blocks b, hsdiff, Finset.prod_map]
  rfl

/-- One-variable slice in the next block variable. -/
private noncomputable def blockPolynomial (A : Matrix ι ι ℂ) (b : ι → V)
    (a : Finset ι) (u : Finset V) (r : V → ℕ) (t : V → ℂ) (v : V) : ℂ[X] :=
  ∑ s ∈ a.powerset with (∀ w ∈ u, blockSize b s w = r w),
    monomial (blockSize b a v - blockSize b s v)
      (principalDet A s * ∏ w ∈ (insert v u)ᶜ, t w ^ (blockSize b a w - blockSize b s w))

omit [Fintype ι] in
private theorem blockPolynomial_eval (A : Matrix ι ι ℂ) (b : ι → V)
    (a : Finset ι) (u : Finset V) (r : V → ℕ) (t : V → ℂ) {v : V} (hv : v ∉ u)
    (z : ℂ) :
    (blockPolynomial A b a u r t v).eval z = blockSlice A b a u r (Function.update t v z) := by
  classical
  rw [blockPolynomial, eval_finsetSum, blockSlice]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hv' : v ∈ uᶜ := Finset.mem_compl.mpr hv
  rw [eval_monomial, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hv']
  have he : uᶜ \ {v} = (insert v u)ᶜ := by
    ext w
    simp [and_comm]
  rw [he, Function.update_self]
  have hp : (∏ w ∈ (insert v u)ᶜ, (Function.update t v z) w ^
      (blockSize b a w - blockSize b s w)) =
      ∏ w ∈ (insert v u)ᶜ, t w ^ (blockSize b a w - blockSize b s w) := by
    refine Finset.prod_congr rfl fun w hw => ?_
    have hne : w ≠ v := fun h => (Finset.mem_compl.mp hw) (by subst w; exact Finset.mem_insert_self _ _)
    rw [Function.update_of_ne hne]
  rw [hp]
  ring

omit [Fintype ι] in
private theorem blockPolynomial_coeff (A : Matrix ι ι ℂ) (b : ι → V)
    (a : Finset ι) (u : Finset V) (r : V → ℕ) (t : V → ℂ) {v : V} (hv : v ∉ u)
    {k : ℕ} (hk : k ≤ blockSize b a v) :
    (blockPolynomial A b a u r t v).coeff (blockSize b a v - k) =
      blockSlice A b a (insert v u) (Function.update r v k) t := by
  classical
  rw [blockPolynomial, finsetSum_coeff, blockSlice, Finset.sum_filter]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  have hle := blockSize_mono b (Finset.mem_powerset.mp hs) v
  have htest : (∀ w ∈ insert v u, blockSize b s w = Function.update r v k w) ↔
      blockSize b s v = k ∧ ∀ w ∈ u, blockSize b s w = r w := by
    rw [Finset.forall_mem_insert, Function.update_self]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro w
    by_cases hw : w ∈ u
    · have hne : w ≠ v := fun h => hv (h ▸ hw)
      rw [Function.update_of_ne hne]
    · simp [hw]
  have heq : blockSize b a v - blockSize b s v = blockSize b a v - k ↔
      blockSize b s v = k := by omega
  by_cases hu : ∀ w ∈ u, blockSize b s w = r w
  · by_cases hsv : blockSize b s v = k
    · rw [ite_eq_left hu, ite_eq_left (htest.mpr ⟨hsv, hu⟩), coeff_monomial, ite_eq_left (heq.mpr hsv)]
    · rw [ite_eq_left hu, ite_eq_right (fun h => hsv (htest.mp h).1), coeff_monomial,
        ite_eq_right (fun h => hsv (heq.mp h))]
  · rw [ite_eq_right hu, ite_eq_right (fun h => hu (htest.mp h).2)]


omit [Fintype ι] [DecidableEq ι] [Fintype V] in
private theorem blockSize_filter_ne (b : ι → V) (a : Finset ι) {v w : V}
    (h : w ≠ v) : blockSize b (a.filter fun i => b i ≠ v) w = blockSize b a w := by
  unfold blockSize
  congr 1
  ext i
  simp only [Finset.mem_filter]
  exact ⟨fun hi => ⟨hi.1.1, hi.2⟩, fun hi => ⟨⟨hi.1, hi.2.trans_ne h⟩, hi.2⟩⟩

omit [Fintype ι] in
/-- The top coefficient is the same slice after deleting the entire next block. -/
private theorem blockPolynomial_top_coeff (A : Matrix ι ι ℂ) (b : ι → V)
    (a : Finset ι) (u : Finset V) (r : V → ℕ) (t : V → ℂ) {v : V} (hv : v ∉ u) :
    (blockPolynomial A b a u r t v).coeff (blockSize b a v) =
      blockSlice A b (a.filter fun i => b i ≠ v) u r t := by
  classical
  rw [← Nat.sub_zero (blockSize b a v), blockPolynomial_coeff A b a u r t hv (Nat.zero_le _)]
  unfold blockSlice
  have hsets :
      a.powerset.filter (fun s => ∀ w ∈ insert v u, blockSize b s w = Function.update r v 0 w) =
        (a.filter fun i => b i ≠ v).powerset.filter
          (fun s => ∀ w ∈ u, blockSize b s w = r w) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.forall_mem_insert,
      Function.update_self]
    have hzero : blockSize b s v = 0 ↔ ∀ i ∈ s, b i ≠ v := by
      unfold blockSize
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    have hrest : (∀ w ∈ u, blockSize b s w = Function.update r v 0 w) ↔
        (∀ w ∈ u, blockSize b s w = r w) := by
      refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
      · simpa only [Function.update_of_ne (show w ≠ v from fun he => hv (he ▸ hw))] using h w hw
      · simpa only [Function.update_of_ne (show w ≠ v from fun he => hv (he ▸ hw))] using h w hw
    rw [hzero, hrest]
    constructor
    · rintro ⟨ha, hz, hr⟩
      exact ⟨fun i hi => Finset.mem_filter.mpr ⟨ha hi, hz i hi⟩, hr⟩
    · rintro ⟨ha, hr⟩
      exact ⟨fun i hi => (Finset.mem_filter.mp (ha hi)).1,
        fun i hi => (Finset.mem_filter.mp (ha hi)).2, hr⟩
  rw [hsets]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hz : blockSize b (a.filter fun i => b i ≠ v) v = 0 := by
    simp [blockSize, Finset.filter_filter]
  congr 1
  have hv' : v ∈ uᶜ := Finset.mem_compl.mpr hv
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hv']
  simp only [hz, Nat.zero_sub, pow_zero, one_mul]
  have he : uᶜ \ {v} = (insert v u)ᶜ := by
    ext w
    simp [and_comm]
  rw [he]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hnmem : w ∉ insert v u := Finset.mem_compl.mp hw
  have hne : w ≠ v := fun heq => hnmem (by subst w; exact Finset.mem_insert_self _ _)
  rw [blockSize_filter_ne b a hne]

omit [Fintype ι] in
/-- Successive block extraction preserves nonvanishing on the same shifted half-plane.
At each step the degree is exactly the current block size, as the top coefficient is a
previous-stage slice on the smaller active set. -/
theorem blockSlice_ne_zero (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (b : ι → V)
    {x : ℂ} (hx : 0 < x.im) (a : Finset ι) (u : Finset V) (r : V → ℕ) (t : V → ℂ)
    (hr : ∀ v ∈ u, r v ≤ blockSize b a v)
    (ht : ∀ v ∉ u, -x.im < (t v).im) :
    blockSlice (H + Matrix.diagonal (fun _ => x)) b a u r t ≠ 0 := by
  classical
  let A := H + Matrix.diagonal (fun _ => x)
  change blockSlice A b a u r t ≠ 0
  induction u using Finset.induction_on generalizing a r t with
  | empty =>
      rw [blockSlice_empty]
      have he : A.submatrix (Subtype.val : a → ι) Subtype.val +
            Matrix.diagonal (fun i : a => t (b i)) =
          H.submatrix (Subtype.val : a → ι) Subtype.val +
            Matrix.diagonal (fun i : a => x + t (b i)) := by
        ext i j
        by_cases hij : i = j
        · subst j
          simp [A, add_assoc]
        · have hval : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
          simp [A, hij, hval]
      rw [he]
      exact hermitian_add_diagonal_det_ne_zero _ (hH.submatrix Subtype.val) _ fun i => by
        rw [Complex.add_im]
        have hh := ht (b i) (Finset.notMem_empty _)
        linarith
  | @insert v u hv ih =>
      let p := blockPolynomial A b a u r t v
      have hp : ∀ z : ℂ, -x.im < z.im → p.eval z ≠ 0 := by
        intro z hz
        rw [blockPolynomial_eval A b a u r t hv z]
        refine ih a r (Function.update t v z) (fun w hw => hr w (Finset.mem_insert_of_mem hw)) ?_
        intro w hw
        by_cases he : w = v
        · subst w
          simpa only [Function.update_self] using hz
        · rw [Function.update_of_ne he]
          exact ht w (by simp [he, hw])
      have htop : p.coeff (blockSize b a v) ≠ 0 := by
        rw [blockPolynomial_top_coeff A b a u r t hv]
        let a' := a.filter fun i => b i ≠ v
        have htr : blockSlice A b a' u r (Function.update t v 0) = blockSlice A b a' u r t := by
          unfold blockSlice
          refine Finset.sum_congr rfl fun s _ => congrArg (principalDet A s * ·) ?_
          refine Finset.prod_congr rfl fun w hw => ?_
          by_cases he : w = v
          · subst w
            have hz : blockSize b a' v = 0 := by simp [a', blockSize, Finset.filter_filter]
            simp [hz]
          · rw [Function.update_of_ne he]
        rw [← htr]
        refine ih a' r (Function.update t v 0) ?_ ?_
        · intro w hw
          have he : w ≠ v := fun he => hv (he ▸ hw)
          rw [blockSize_filter_ne b a he]
          exact hr w (Finset.mem_insert_of_mem hw)
        · intro w hw
          by_cases he : w = v
          · subst w
            simpa using hx
          · rw [Function.update_of_ne he]
            exact ht w (by simp [he, hw])
      have hdeg : p.natDegree = blockSize b a v := by
        apply le_antisymm _ (le_natDegree_of_ne_zero htop)
        unfold p blockPolynomial
        refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
        exact (natDegree_monomial_le _).trans (Nat.sub_le _ _)
      have hcoeff := coeff_ne_zero_of_nonvanishing_above_neg (p := p)
        (neg_neg_of_pos hx) hp
        (k := blockSize b a v - r v)
        (by rw [hdeg]; exact Nat.sub_le _ _)
      rw [blockPolynomial_coeff A b a u r t hv (hr v (Finset.mem_insert_self _ _)),
        Function.update_eq_self] at hcoeff
      exact hcoeff

/-- The monomial with the prescribed exponent on each block variable. -/
noncomputable def blockExponent (k : V → ℕ) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm k

/-- Extracting one multivariate diagonal coefficient selects exactly the principal minors whose
deleted indices have the required cardinality in every block. -/
theorem grouped_diag_coeff {R : Type*} [CommRing R] (A : Matrix ι ι R)
    (b : ι → V) (k : V → ℕ) :
    ((A.map MvPolynomial.C + Matrix.diagonal (fun i => MvPolynomial.X (b i))).det).coeff
      (blockExponent k) =
    ∑ s : Finset ι with (∀ v, blockSize b sᶜ v = k v), principalDet A s := by
  classical
  rw [det_add_diagonal_eq_sum_principal, MvPolynomial.coeff_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  have hm : principalDet (A.map (MvPolynomial.C : R →+* MvPolynomial V R)) s =
      MvPolynomial.C (principalDet A s) := by
    unfold principalDet
    rw [RingHom.map_det]
    rfl
  have he : Finsupp.indicator (Finset.univ : Finset V) (fun v _ => blockSize b sᶜ v) =
      blockExponent (fun v => blockSize b sᶜ v) := by
    ext v
    simp [blockExponent]
  rw [hm, prod_blocks b, MvPolynomial.prod_X_pow, he, MvPolynomial.C_mul_monomial,
    mul_one, MvPolynomial.coeff_monomial]
  have hh : blockExponent (fun v => blockSize b sᶜ v) = blockExponent k ↔
      ∀ v, blockSize b sᶜ v = k v :=
    Finsupp.equivFunOnFinite.symm.injective.eq_iff.trans ⟨congrFun, funext⟩
  by_cases h : ∀ v, blockSize b sᶜ v = k v
  · rw [ite_eq_left (hh.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hn => h (hh.mp hn)), ite_eq_right h]

end D5.S3.Combinatorics.Graph.Polynomials.GroupedDeterminant
