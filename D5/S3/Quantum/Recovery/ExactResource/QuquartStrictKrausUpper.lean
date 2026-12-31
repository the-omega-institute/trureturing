/- GID: D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Universal ququart strictly incoherent Kraus upper bound forty-eight via actual cyclic support transfer. -/

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
noncomputable section
namespace D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausUpper
abbrev Q := Fin 4
abbrev Coord := Q × Q
abbrev V := Coord → ℂ

def IO (u : V) : Prop := ∀ c r s, u (r,c) ≠ 0 → u (s,c) ≠ 0 → r = s
def SIO (u : V) : Prop := IO u ∧ ∀ r c d, u (r,c) ≠ 0 → u (r,d) ≠ 0 → c = d

def outer (u : V) : Matrix Coord Coord ℂ := Matrix.vecMulVec u (fun z => star (u z))
def choi {ι : Type*} [Fintype ι] (K : ι → V) : Matrix Coord Coord ℂ :=
  ∑ k, outer (K k)

def rankOuter (x : Q → ℂ) : Matrix Q Q ℂ := Matrix.vecMulVec x (star x)

theorem rankOuter_hermitian (x : Q → ℂ) : (rankOuter x)ᴴ = rankOuter x := by
  simp [rankOuter,Matrix.conjTranspose_vecMulVec]

theorem rankOuter_idempotent (x : Q → ℂ) (hx : star x ⬝ᵥ x = 1) :
    rankOuter x * rankOuter x = rankOuter x := by
  rw [rankOuter,Matrix.vecMulVec_mul_vecMulVec,hx,one_smul]

def orthProjection (x : Q → ℂ) : Matrix Q Q ℂ := 1 - rankOuter x

theorem orthProjection_hermitian (x : Q → ℂ) :
    (orthProjection x)ᴴ = orthProjection x := by
  simp [orthProjection,rankOuter_hermitian]

theorem orthProjection_idempotent (x : Q → ℂ) (hx : star x ⬝ᵥ x = 1) :
    orthProjection x * orthProjection x = orthProjection x := by
  rw [orthProjection, sub_mul, mul_sub, mul_sub, rankOuter_idempotent _ hx]
  simp

theorem outer_mulVec (W : Matrix Q Q ℂ) (x : Q → ℂ) :
    rankOuter (W *ᵥ x) = W * rankOuter x * Wᴴ := by
  rw [rankOuter,rankOuter,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.vecMul_conjTranspose,star_star]

/-- Genuine positive semidefinite rank-one removal from a Gram matrix with a
    unit preimage: the residual is a Gram matrix of the complementary projection. -/
theorem gram_sub_outer_psd (W : Matrix Q Q ℂ) (x : Q → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (W * Wᴴ - rankOuter (W *ᵥ x)).PosSemidef := by
  have he : (W * orthProjection x) * (W * orthProjection x)ᴴ =
      W * Wᴴ - rankOuter (W *ᵥ x) := by
    rw [Matrix.conjTranspose_mul, orthProjection_hermitian, Matrix.mul_assoc W,
      ← Matrix.mul_assoc (orthProjection x), orthProjection_idempotent _ hx,
      ← Matrix.mul_assoc W, orthProjection, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, ← outer_mulVec]
  rw [← he]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- A three-dimensional matrix range contains a nonzero vector vanishing
    on any two prescribed coordinates. -/
theorem range_zero_pair (W : Matrix Q Q ℂ)
    (h : 3 ≤ Module.finrank ℂ (LinearMap.range W.mulVecLin)) (d e : Q) :
    ∃ x : Q → ℂ, W *ᵥ x ≠ 0 ∧ (W *ᵥ x) d = 0 ∧ (W *ᵥ x) e = 0 := by
  let R := LinearMap.range W.mulVecLin
  let g : R →ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearMap.pi (fun i : Fin 2 => (LinearMap.proj (if i = 0 then d else e)).comp R.subtype)
  have hr := g.finrank_range_add_finrank_ker
  have hr2 : Module.finrank ℂ (LinearMap.range g) ≤ 2 := by
    simpa using (Submodule.finrank_le (LinearMap.range g))
  have hk : g.ker ≠ ⊥ := by
    intro he
    have hz : Module.finrank ℂ (LinearMap.ker g) = 0 :=
      Submodule.finrank_eq_zero.mpr he
    change 3 ≤ Module.finrank ℂ R at h
    omega
  have hv : ∃ v : R, v ∈ g.ker ∧ v ≠ 0 := by
    by_contra hn
    apply hk
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    by_contra hvn
    exact hn ⟨v,hv,hvn⟩
  obtain ⟨v,hvg,hvn⟩ := hv
  obtain ⟨x,hx⟩ := v.property
  refine ⟨x, ?_, ?_, ?_⟩
  · intro hz
    apply hvn
    apply Subtype.ext
    simpa [Matrix.mulVecLin_apply,hz] using hx.symm
  · have hg : (v : Q → ℂ) d = 0 := by
      have hvg' : g v = 0 := hvg
      have hh := congrFun hvg' (0 : Fin 2)
      simpa [g] using hh
    rw [← hx] at hg
    exact hg
  · have hg : (v : Q → ℂ) e = 0 := by
      have hvg' : g v = 0 := hvg
      have hh := congrFun hvg' (1 : Fin 2)
      simpa [g] using hh
    rw [← hx] at hg
    exact hg

theorem normalize_preimage (x : Q → ℂ) (hx : x ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ star (a • x) ⬝ᵥ (a • x) = 1 := by
  let N := ∑ i : Q, Complex.normSq (x i)
  have hp : 0 < N := by
    apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (x i))
    have hex : ∃ i, x i ≠ 0 := by
      by_contra h
      apply hx
      funext i
      by_contra hn
      exact h ⟨i,hn⟩
    obtain ⟨i,hi⟩ := hex
    exact ⟨i,Finset.mem_univ _,lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (fun hz => hi (Complex.normSq_eq_zero.mp hz)))⟩
  let t : ℝ := Real.sqrt N
  have ht : t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have htt : t*t=N := Real.mul_self_sqrt hp.le
  refine ⟨((t : ℂ)⁻¹), inv_ne_zero (by exact_mod_cast ht), ?_⟩
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  calc
    star ((t : ℂ)⁻¹ • x) ⬝ᵥ ((t : ℂ)⁻¹ • x) =
      (∑ i : Q, (((t : ℂ)⁻¹ * (t : ℂ)⁻¹) * (star (x i) * x i))) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_inv₀,
          Complex.star_def,Complex.conj_ofReal]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) * (N : ℂ) := by
      rw [← Finset.mul_sum]
      congr 1
      change _ = Complex.ofRealHom (∑ i : Q, Complex.normSq (x i))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (starRingEnd ℂ) (x i) * x i = (Complex.normSq (x i) : ℂ)
      rw [← Complex.mul_conj]
      ring
    _ = 1 := by
      rw [← htt, Complex.ofReal_mul]
      calc
        ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) * ((t : ℂ) * (t : ℂ)) =
          ((t : ℂ)⁻¹ * (t : ℂ)) * ((t : ℂ)⁻¹ * (t : ℂ)) := by ring
        _ = 1 := by simp [htc]

theorem actual_rank_three_pair_transfer (W : Matrix Q Q ℂ)
    (h : 3 ≤ Module.finrank ℂ (LinearMap.range W.mulVecLin)) (d e : Q) :
    ∃ v : Q → ℂ, v ≠ 0 ∧ v d = 0 ∧ v e = 0 ∧
      (W * Wᴴ - rankOuter v).PosSemidef := by
  obtain ⟨x,hx,hxd,hxe⟩ := range_zero_pair W h d e
  have hxne : x ≠ 0 := by
    intro he
    apply hx
    simp [he]
  obtain ⟨a,ha,hunit⟩ := normalize_preimage x hxne
  refine ⟨W *ᵥ (a • x), ?_, ?_, ?_, gram_sub_outer_psd W (a • x) hunit⟩
  · rw [Matrix.mulVec_smul]
    exact smul_ne_zero ha hx
  · rw [Matrix.mulVec_smul]
    simp [hxd]
  · rw [Matrix.mulVec_smul]
    simp [hxe]

/-- Spectral square-root factorization for the actual finite complex PSD block. -/
theorem psd_gram_factor (B : Matrix Q Q ℂ) (hB : B.PosSemidef) :
    ∃ W : Matrix Q Q ℂ, B = W * Wᴴ := by
  let U : Matrix Q Q ℂ := hB.1.eigenvectorUnitary
  let D : Matrix Q Q ℂ := Matrix.diagonal (fun i => (Real.sqrt (hB.1.eigenvalues i) : ℂ))
  have hD : Dᴴ = D := by
    simp [D,Matrix.diagonal_conjTranspose,Complex.conj_ofReal]
  have hDD : D*D = Matrix.diagonal (fun i => (hB.1.eigenvalues i : ℂ)) := by
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr
    funext i
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hB.eigenvalues_nonneg i)]
  refine ⟨U*D,?_⟩
  calc
    B = U * Matrix.diagonal (fun i => (hB.1.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U,Unitary.conjStarAlgAut_apply,Function.comp_def,Matrix.star_eq_conjTranspose] using hB.1.spectral_theorem
    _ = U * (D*D) * Uᴴ := by rw [hDD]
    _ = (U*D)*(U*D)ᴴ := by
      rw [Matrix.conjTranspose_mul,hD]
      simp [Matrix.mul_assoc]

theorem psd_rank_three_pair_transfer (B : Matrix Q Q ℂ) (hB : B.PosSemidef)
    (hr : 3 ≤ B.rank) (d e : Q) :
    ∃ v : Q → ℂ, v ≠ 0 ∧ v d = 0 ∧ v e = 0 ∧ (B - rankOuter v).PosSemidef := by
  obtain ⟨W,hW⟩ := psd_gram_factor B hB
  have hw : 3 ≤ W.rank := by
    rw [hW] at hr
    exact hr.trans (Matrix.rank_mul_le_left W Wᴴ)
  rw [hW]
  exact actual_rank_three_pair_transfer W hw d e

def embedBlock (p : Q → Q) (B : Matrix Q Q ℂ) : Matrix Coord Coord ℂ :=
  fun z w => if z.1 = p z.2 ∧ w.1 = p w.2 then B z.2 w.2 else 0

def blockSum {ι : Type*} [Fintype ι] (P : ι → Q → Q) (B : ι → Matrix Q Q ℂ) :
    Matrix Coord Coord ℂ := ∑ i, embedBlock (P i) (B i)

def gram (W : Matrix Q Q ℂ) : Matrix Q Q ℂ := W * Wᴴ

def gramFamily {ι : Type*} (W : ι → Matrix Q Q ℂ) : ι → Matrix Q Q ℂ :=
  fun i => gram (W i)

def feasible {ι : Type*} [Fintype ι] (P : ι → Q → Q) (J : Matrix Coord Coord ℂ) :
    Set (ι → Matrix Q Q ℂ) :=
  {B | (∀ i, (B i).PosSemidef) ∧ blockSum P B = J}

def factorFiber {ι : Type*} [Fintype ι] (P : ι → Q → Q) (J : Matrix Coord Coord ℂ) :
    Set (ι → Matrix Q Q ℂ) := {W | blockSum P (gramFamily W) = J}

theorem gram_diag (W : Matrix Q Q ℂ) (c : Q) :
    (gram W c c).re = ∑ k : Q, Complex.normSq (W c k) := by
  change Complex.reAddGroupHom ((W * Wᴴ) c c) = _
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (W c k * (starRingEnd ℂ) (W c k)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re]

theorem factor_coordinate_bound {ι : Type*} [Fintype ι]
    (P : ι → Q → Q) (J : Matrix Coord Coord ℂ) (W : ι → Matrix Q Q ℂ)
    (hW : W ∈ factorFiber P J) (i : ι) (c k : Q) :
    Complex.normSq (W i c k) ≤ (J (P i c,c) (P i c,c)).re := by
  have hJ : blockSum P (gramFamily W) = J := hW
  rw [← hJ]
  change _ ≤ Complex.reAddGroupHom ((∑ j, embedBlock (P j) (gram (W j))) (P i c,c) (P i c,c))
  simp only [Matrix.sum_apply,map_sum]
  have h₁ : Complex.normSq (W i c k) ≤ (gram (W i) c c).re := by
    rw [gram_diag]
    exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (W i c j)) (Finset.mem_univ k)
  have h₂ : (gram (W i) c c).re ≤
      ∑ j, Complex.reAddGroupHom (embedBlock (P j) (gram (W j)) (P i c,c) (P i c,c)) := by
    have he : Complex.reAddGroupHom (embedBlock (P i) (gram (W i)) (P i c,c) (P i c,c)) =
      (gram (W i) c c).re := by simp [embedBlock]
    rw [← he]
    apply Finset.single_le_sum (f := fun j => Complex.reAddGroupHom (embedBlock (P j) (gram (W j)) (P i c,c) (P i c,c))) _ (Finset.mem_univ i)
    intro j _
    by_cases h : P i c = P j c
    · simp [embedBlock,h,gram_diag,Finset.sum_nonneg,Complex.normSq_nonneg]
    · simp [embedBlock,h]
  exact h₁.trans h₂

theorem factorFiber_closed {ι : Type*} [Fintype ι]
    (P : ι → Q → Q) (J : Matrix Coord Coord ℂ) :
    IsClosed (factorFiber P J) := by
  apply isClosed_eq _ continuous_const
  unfold blockSum
  apply continuous_finsetSum _
  intro i _
  apply continuous_pi
  intro z
  apply continuous_pi
  intro w
  by_cases h : z.1 = P i z.2 ∧ w.1 = P i w.2
  · simp [embedBlock,h,gramFamily,gram]
    fun_prop
  · simp only [embedBlock,h,ite_false]
    exact continuous_const

theorem gramFamily_continuous {ι : Type*} [Fintype ι] :
    Continuous (gramFamily : (ι → Matrix Q Q ℂ) → (ι → Matrix Q Q ℂ)) := by
  unfold gramFamily gram
  fun_prop

theorem factorFiber_compact {ι : Type*} [Fintype ι]
    (P : ι → Q → Q) (J : Matrix Coord Coord ℂ) :
    IsCompact (factorFiber P J) := by
  let R : ℝ := ∑ z : Coord, ‖J z z‖
  have hR : 0 ≤ R := Finset.sum_nonneg (fun z _ => norm_nonneg _)
  let box : Set (ι → Matrix Q Q ℂ) :=
    Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.univ.pi
      (fun _ => Metric.closedBall (0:ℂ) (Real.sqrt R))))
  have hb : IsCompact box := isCompact_univ_pi (fun _ => isCompact_univ_pi
    (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _)))
  apply hb.of_isClosed_subset (factorFiber_closed P J)
  intro W hW i _ c _ k _
  rw [Metric.mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) hR,
    ← Complex.normSq_eq_norm_sq]
  exact (factor_coordinate_bound P J W hW i c k).trans
    ((Complex.re_le_norm _).trans (Finset.single_le_sum (f := fun z : Coord => ‖J z z‖)
      (fun z _ => norm_nonneg _) (Finset.mem_univ (P i c,c))))

theorem feasible_image {ι : Type*} [Fintype ι] (P : ι → Q → Q) (J : Matrix Coord Coord ℂ) :
    feasible P J = gramFamily '' factorFiber P J := by
  classical
  ext B
  constructor
  · intro hB
    have hB' : (∀ i,(B i).PosSemidef) ∧ blockSum P B = J := hB
    have hfac : ∀ i, ∃ W : Matrix Q Q ℂ, B i = W*Wᴴ := fun i => psd_gram_factor _ (hB'.1 i)
    choose W hW using hfac
    have he : B = gramFamily W := funext hW
    exact ⟨W, by change blockSum P (gramFamily W) = J; rw [← he]; exact hB'.2, he.symm⟩
  · rintro ⟨W,hW,rfl⟩
    exact ⟨fun i => Matrix.posSemidef_self_mul_conjTranspose (W i),hW⟩

theorem feasible_compact {ι : Type*} [Fintype ι] (P : ι → Q → Q) (J : Matrix Coord Coord ℂ) :
    IsCompact (feasible P J) := by
  rw [feasible_image]
  exact (factorFiber_compact P J).image gramFamily_continuous

def objective {ι : Type*} [Fintype ι] (w : ι → Q → ℝ) (B : ι → Matrix Q Q ℂ) : ℝ :=
  ∑ i, ∑ c, w i c * (B i c c).re

theorem objective_continuous {ι : Type*} [Fintype ι] (w : ι → Q → ℝ) :
    Continuous (objective w) := by
  unfold objective
  fun_prop

theorem exists_minimizer {ι : Type*} [Fintype ι] (P : ι → Q → Q) (J : Matrix Coord Coord ℂ)
    (w : ι → Q → ℝ) (hne : (feasible P J).Nonempty) :
    ∃ B ∈ feasible P J, IsMinOn (objective w) (feasible P J) B :=
  (feasible_compact P J).exists_isMinOn hne (objective_continuous w).continuousOn

theorem embed_add (p : Q → Q) (A B : Matrix Q Q ℂ) :
    embedBlock p (A+B) = embedBlock p A + embedBlock p B := by
  ext z w
  by_cases h : z.1=p z.2 ∧ w.1=p w.2 <;> simp [embedBlock,h,Matrix.add_apply]

theorem embed_sub (p : Q → Q) (A B : Matrix Q Q ℂ) :
    embedBlock p (A-B) = embedBlock p A - embedBlock p B := by
  ext z w
  by_cases h : z.1=p z.2 ∧ w.1=p w.2 <;> simp [embedBlock,h,Matrix.sub_apply]

theorem same_embedded_outer (p q : Q → Q) (v : Q → ℂ)
    (h : ∀ c, p c ≠ q c → v c = 0) :
    embedBlock p (rankOuter v) = embedBlock q (rankOuter v) := by
  ext z w
  by_cases hz : p z.2 = q z.2
  · by_cases hw : p w.2 = q w.2
    · simp [embedBlock,hz,hw]
    · simp [embedBlock,rankOuter,Matrix.vecMulVec_apply,h w.2 hw]
  · simp [embedBlock,rankOuter,Matrix.vecMulVec_apply,h z.2 hz]

def changedBlocks {ι : Type*} [DecidableEq ι] (B : ι → Matrix Q Q ℂ)
    (i j : ι) (v : Q → ℂ) : ι → Matrix Q Q ℂ :=
  fun k => if k=i then B k-rankOuter v else if k=j then B k+rankOuter v else B k

theorem changed_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Q → Q) (B : ι → Matrix Q Q ℂ) (i j : ι) (v : Q → ℂ) (hij : i ≠ j)
    (h : ∀ c, P i c ≠ P j c → v c = 0) :
    blockSum P (changedBlocks B i j v) = blockSum P B := by
  have he : ∀ k, embedBlock (P k) (changedBlocks B i j v k) =
      embedBlock (P k) (B k) + (if k=j then embedBlock (P j) (rankOuter v) else 0) -
        (if k=i then embedBlock (P i) (rankOuter v) else 0) := by
    intro k
    by_cases hi : k=i
    · subst k
      simp [changedBlocks,hij,embed_sub]
    · by_cases hj : k=j
      · subst k
        simp [changedBlocks,Ne.symm hij,embed_add]
      · simp [changedBlocks,hi,hj]
  simp only [blockSum,he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp [same_embedded_outer _ _ v h]

def rowCost (w : Q → ℝ) (B : Matrix Q Q ℂ) : ℝ :=
  ∑ c, w c * (B c c).re

theorem rowCost_add (w : Q → ℝ) (A B : Matrix Q Q ℂ) :
    rowCost w (A+B) = rowCost w A + rowCost w B := by
  simp [rowCost,Matrix.add_apply,Complex.add_re,mul_add,Finset.sum_add_distrib]

theorem rowCost_sub (w : Q → ℝ) (A B : Matrix Q Q ℂ) :
    rowCost w (A-B) = rowCost w A - rowCost w B := by
  simp [rowCost,Matrix.sub_apply,Complex.sub_re,mul_sub,Finset.sum_sub_distrib]

theorem rowCost_outer (w : Q → ℝ) (v : Q → ℂ) :
    rowCost w (rankOuter v) = ∑ c, w c * Complex.normSq (v c) := by
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  change (v c * (starRingEnd ℂ) (v c)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re]

theorem changed_cost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Q → ℝ) (B : ι → Matrix Q Q ℂ) (i j : ι) (v : Q → ℂ) (hij : i≠j) :
    objective w (changedBlocks B i j v) =
      objective w B - ∑ c, (w i c - w j c) * Complex.normSq (v c) := by
  have he : ∀ k, rowCost (w k) (changedBlocks B i j v k) =
      rowCost (w k) (B k) + (if k=j then rowCost (w j) (rankOuter v) else 0) -
        (if k=i then rowCost (w i) (rankOuter v) else 0) := by
    intro k
    by_cases hi : k=i
    · subst k
      simp [changedBlocks,hij,rowCost_sub]
    · by_cases hj : k=j
      · subst k
        simp [changedBlocks,Ne.symm hij,rowCost_add]
      · simp [changedBlocks,hi,hj]
  change (∑ k, rowCost (w k) (changedBlocks B i j v k)) = _
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,rowCost_outer,sub_mul,
    Finset.sum_sub_distrib]
  change objective w B + _ - _ = _
  ring

theorem changed_feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Q → Q) (J : Matrix Coord Coord ℂ) (B : ι → Matrix Q Q ℂ)
    (hB : B ∈ feasible P J) (i j : ι) (v : Q → ℂ) (hij : i≠j)
    (h : ∀ c, P i c ≠ P j c → v c = 0)
    (hsub : (B i-rankOuter v).PosSemidef) :
    changedBlocks B i j v ∈ feasible P J := by
  refine ⟨?_,(changed_sum P B i j v hij h).trans hB.2⟩
  intro k
  by_cases hi : k=i
  · subst k
    simpa [changedBlocks] using hsub
  · by_cases hj : k=j
    · subst k
      simp only [changedBlocks,Ne.symm hij,ite_false,ite_true]
      exact (hB.1 j).add (Matrix.posSemidef_vecMulVec_self_star v)
    · simpa [changedBlocks,hi,hj] using hB.1 k

/-- At the actual global minimum no nonzero PSD transfer supported on a shared
    neighborhood can strictly decrease the local diagonal prices. -/
theorem minimizer_forbids_transfer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Q → Q) (J : Matrix Coord Coord ℂ) (w : ι → Q → ℝ)
    (B : ι → Matrix Q Q ℂ) (hB : B ∈ feasible P J)
    (hmin : IsMinOn (objective w) (feasible P J) B)
    (i j : ι) (v : Q → ℂ) (hij : i≠j) (hv : v≠0)
    (h : ∀ c, P i c ≠ P j c → v c=0)
    (hcost : ∀ c, v c≠0 → w j c < w i c)
    (hsub : (B i-rankOuter v).PosSemidef) : False := by
  have hF := changed_feasible P J B hB i j v hij h hsub
  have hle : objective w B ≤ objective w (changedBlocks B i j v) := hmin hF
  rw [changed_cost w B i j v hij] at hle
  have hp : 0 < ∑ c, (w i c - w j c) * Complex.normSq (v c) := by
    apply Finset.sum_pos'
    · intro c _
      by_cases hc : v c=0
      · simp [hc]
      · exact mul_nonneg (sub_nonneg.mpr (hcost c hc).le) (Complex.normSq_nonneg _)
    · have he : ∃ c, v c ≠ 0 := by
        by_contra hn
        apply hv
        funext c
        by_contra hc
        exact hn ⟨c,hc⟩
      obtain ⟨c,hc⟩ := he
      exact ⟨c,Finset.mem_univ _, mul_pos (sub_pos.mpr (hcost c hc))
        (lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (fun hz => hc (Complex.normSq_eq_zero.mp hz))))⟩
  linarith

def perm (i : Fin 24) : Q → Q :=
  ![![0,1,2,3],![0,1,3,2],![0,3,1,2],![3,0,1,2],![3,0,2,1],![0,3,2,1],![0,2,3,1],![0,2,1,3],![2,0,1,3],![2,0,3,1],![2,3,0,1],![3,2,0,1],![3,2,1,0],![2,3,1,0],![2,1,3,0],![2,1,0,3],![1,2,0,3],![1,2,3,0],![1,3,2,0],![3,1,2,0],![3,1,0,2],![1,3,0,2],![1,0,3,2],![1,0,2,3]] i
def nextPerm (i : Fin 24) : Fin 24 := ⟨(i.val+1)%24, by omega⟩
def priceN (i : Fin 24) (c : Q) : ℕ :=
  (![![2,1,0,0],![1,0,0,2],![0,0,1,1],![1,1,0,0],![0,0,1,2],![2,0,0,1],![1,1,0,0],![0,0,1,1],![2,1,0,0],![1,0,0,2],![0,0,1,1],![1,1,0,0],![0,0,1,2],![2,0,0,1],![1,1,0,0],![0,0,1,1],![2,1,0,0],![1,0,0,2],![0,0,1,1],![1,1,0,0],![0,0,1,2],![2,0,0,1],![1,1,0,0],![0,0,1,1]] : Fin 24 → Q → ℕ) i c
def price (i : Fin 24) (c : Q) : ℝ := priceN i c

theorem perm_inj : ∀ i : Fin 24, ∀ c d : Q, perm i c = perm i d → c = d := by decide
theorem price_dropN :
    ∀ i : Fin 24, ∀ c : Q, perm i c = perm (nextPerm i) c →
      priceN (nextPerm i) c < priceN i c := by decide
theorem nextPerm_ne : ∀ i : Fin 24, i ≠ nextPerm i := by decide
theorem perm_cycle_pair : ∀ i : Fin 24, ∃ d e : Q,
    ∀ c : Q, perm i c ≠ perm (nextPerm i) c → c = d ∨ c = e := by decide

theorem sio_min_rank (J : Matrix Coord Coord ℂ)
    (B : Fin 24 → Matrix Q Q ℂ) (hB : B ∈ feasible perm J)
    (hm : IsMinOn (objective price) (feasible perm J) B) :
    ∀ i, (B i).rank ≤ 2 := by
  intro i
  by_contra hn
  have hr : 3 ≤ (B i).rank := by omega
  obtain ⟨d,e,hs⟩ := perm_cycle_pair i
  obtain ⟨v,hv,hvd,hve,hsub⟩ := psd_rank_three_pair_transfer (B i) (hB.1 i) hr d e
  have hz : ∀ c, perm i c ≠ perm (nextPerm i) c → v c = 0 := by
    intro c hc
    rcases hs c hc with h | h
    · simpa [h] using hvd
    · simpa [h] using hve
  apply minimizer_forbids_transfer perm J price B hB hm i (nextPerm i) v (nextPerm_ne i) hv
  · exact hz
  · intro c hc
    have he : perm i c = perm (nextPerm i) c := by
      by_contra h
      exact hc (hz c h)
    unfold price
    exact_mod_cast price_dropN i c he
  · exact hsub

theorem sio_low_rank_blocks (J : Matrix Coord Coord ℂ) (h : (feasible perm J).Nonempty) :
    ∃ B ∈ feasible perm J, ∀ i, (B i).rank ≤ 2 := by
  obtain ⟨B,hB,hm⟩ := exists_minimizer perm J price h
  exact ⟨B,hB,sio_min_rank J B hB hm⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem partial_perm_extend : ∀ m : Q → Option Q,
    (∀ c d r : Q, m c = some r → m d = some r → c=d) →
    ∃ p : Fin 24, ∀ r c : Q, m c = some r → r=perm p c := by decide

theorem sio_perm_support (u : V) (h : SIO u) :
    ∃ p : Fin 24, ∀ r c, r≠perm p c → u (r,c)=0 := by
  classical
  let m : Q → Option Q := fun c =>
    if h : ∃ r, u (r,c) ≠ 0 then some (Classical.choose h) else none
  have hsome : ∀ c r : Q, m c = some r → u (r,c) ≠ 0 := by
    intro c r hr
    by_cases he : ∃ r, u (r,c) ≠ 0
    · have heq : Classical.choose he = r := by simpa [m,he] using hr
      rw [← heq]
      exact Classical.choose_spec he
    · simp [m,he] at hr
  have hinj : ∀ c d r : Q, m c = some r → m d = some r → c=d := by
    intro c d r hc hd
    exact h.2 r c d (hsome c r hc) (hsome d r hd)
  obtain ⟨p,hp⟩ := partial_perm_extend m hinj
  refine ⟨p,?_⟩
  intro r c hr
  by_contra hn
  have he : ∃ r, u (r,c) ≠ 0 := ⟨r,hn⟩
  have heq : Classical.choose he = r := h.1 c _ _ (Classical.choose_spec he) hn
  have hm : m c = some r := by simp [m,he,heq]
  exact hr (hp r c hm)

def embeddedVec (p : Q → Q) (v : Q → ℂ) : V := fun z =>
  if z.1=p z.2 then v z.2 else 0

theorem embeddedVec_io (p : Q → Q) (v : Q → ℂ) : IO (embeddedVec p v) := by
  intro c r s hr hs
  have h1 : r=p c := by
    by_contra hn
    exact hr (by simp [embeddedVec,hn])
  have h2 : s=p c := by
    by_contra hn
    exact hs (by simp [embeddedVec,hn])
  exact h1.trans h2.symm

theorem embeddedVec_sio (p : Q → Q) (hp : Function.Injective p) (v : Q → ℂ) :
    SIO (embeddedVec p v) := by
  refine ⟨embeddedVec_io p v,?_⟩
  intro r c d hc hd
  have h1 : r=p c := by
    by_contra hn
    exact hc (by simp [embeddedVec,hn])
  have h2 : r=p d := by
    by_contra hn
    exact hd (by simp [embeddedVec,hn])
  exact hp (h1.symm.trans h2)

theorem embed_rankOuter (p : Q → Q) (v : Q → ℂ) :
    embedBlock p (rankOuter v) = outer (embeddedVec p v) := by
  ext z w
  by_cases hz : z.1=p z.2 <;> by_cases hw : w.1=p w.2 <;>
    simp [embedBlock,rankOuter,outer,embeddedVec,hz,hw,Matrix.vecMulVec_apply]

theorem embed_sum {κ : Type*} [Fintype κ] (p : Q → Q) (B : κ → Matrix Q Q ℂ) :
    embedBlock p (∑ k, B k) = ∑ k, embedBlock p (B k) := by
  ext z w
  by_cases h : z.1=p z.2 ∧ w.1=p w.2 <;> simp [embedBlock,h,Matrix.sum_apply]

theorem feasible_of_kraus {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → Q → Q) (K : κ → V)
    (hs : ∀ k, ∃ i, ∀ r c, r≠P i c → K k (r,c)=0) :
    (feasible P (choi K)).Nonempty := by
  classical
  choose idx hi using hs
  let u : κ → Q → ℂ := fun k c => K k (P (idx k) c,c)
  let B : ι → Matrix Q Q ℂ := fun i => ∑ k, if idx k=i then rankOuter (u k) else 0
  refine ⟨B,?_⟩
  constructor
  · intro i
    apply Matrix.posSemidef_sum
    intro k _
    by_cases h : idx k=i
    · simp [h,rankOuter,Matrix.posSemidef_vecMulVec_self_star]
    · simp [h,Matrix.PosSemidef.zero]
  · unfold blockSum choi
    simp only [B,embed_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single (idx k)]
    · simp only [ite_true,embed_rankOuter]
      congr 1
      funext z
      rcases z with ⟨r,c⟩
      by_cases h : r=P (idx k) c
      · simp [embeddedVec,h,u]
      · simp [embeddedVec,h,hi k r c h]
    · intro i _ h
      rw [ite_eq_right (Ne.symm h)]
      ext z w
      simp [embedBlock]
    · simp

def spectralVector (B : Matrix Q Q ℂ) (hB : B.PosSemidef) (k : Q) : Q → ℂ :=
  fun c => (hB.1.eigenvectorUnitary.val : Matrix Q Q ℂ) c k *
    (Real.sqrt (hB.1.eigenvalues k) : ℂ)

theorem spectralVector_zero (B : Matrix Q Q ℂ) (hB : B.PosSemidef) (k : Q)
    (hk : hB.1.eigenvalues k = 0) : spectralVector B hB k = 0 := by
  funext c
  simp [spectralVector,hk]

theorem spectral_expansion (B : Matrix Q Q ℂ) (hB : B.PosSemidef) :
    B = ∑ k : Q, rankOuter (spectralVector B hB k) := by
  let U : Matrix Q Q ℂ := hB.1.eigenvectorUnitary
  let D : Matrix Q Q ℂ := Matrix.diagonal (fun i => (Real.sqrt (hB.1.eigenvalues i) : ℂ))
  let W := U*D
  have hD : Dᴴ = D := by simp [D,Matrix.diagonal_conjTranspose,Complex.conj_ofReal]
  have hDD : D*D = Matrix.diagonal (fun i => (hB.1.eigenvalues i : ℂ)) := by
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr
    funext i
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hB.eigenvalues_nonneg i)]
  have hB' : B = W*Wᴴ := by
    calc
      B = U * Matrix.diagonal (fun i => (hB.1.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U,Unitary.conjStarAlgAut_apply,Function.comp_def,Matrix.star_eq_conjTranspose] using hB.1.spectral_theorem
      _ = U*(D*D)*Uᴴ := by rw [hDD]
      _ = W*Wᴴ := by dsimp [W]; rw [Matrix.conjTranspose_mul,hD]; simp [Matrix.mul_assoc]
  have hW : ∀ c k, W c k = spectralVector B hB k c := by
    intro c k
    simp [W,U,D,spectralVector,Matrix.mul_diagonal]
  calc
    B = W*Wᴴ := hB'
    _ = ∑ k : Q, rankOuter (spectralVector B hB k) := by
      ext c d
      simp [Matrix.mul_apply,Matrix.sum_apply,rankOuter,Matrix.vecMulVec_apply,
        Matrix.conjTranspose_apply,hW]

abbrev Active (B : Matrix Q Q ℂ) (hB : B.PosSemidef) := {k : Q // hB.1.eigenvalues k ≠ 0}
noncomputable instance (B : Matrix Q Q ℂ) (hB : B.PosSemidef) : Fintype (Active B hB) := by
  classical
  unfold Active
  infer_instance

theorem active_card (B : Matrix Q Q ℂ) (hB : B.PosSemidef) :
    Fintype.card (Active B hB) = B.rank := by
  classical
  exact hB.1.rank_eq_card_non_zero_eigs.symm

theorem spectral_active_expansion (B : Matrix Q Q ℂ) (hB : B.PosSemidef) :
    B = ∑ k : Active B hB, rankOuter (spectralVector B hB k.val) := by
  classical
  calc
    B = ∑ k : Q, rankOuter (spectralVector B hB k) := spectral_expansion B hB
    _ = ∑ k : Active B hB, rankOuter (spectralVector B hB k.val) := by
      symm
      rw [← Finset.sum_subtype (Finset.univ.filter (fun k : Q => hB.1.eigenvalues k ≠ 0))
        (fun k => by simp) (fun k => rankOuter (spectralVector B hB k))]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : hB.1.eigenvalues k = 0
      · simp [hk,spectralVector_zero _ _ _ hk,rankOuter]
      · simp [hk]

theorem block_rank_decomposition {ι : Type*} [Fintype ι]
    (P : ι → Q → Q) (B : ι → Matrix Q Q ℂ) (hB : ∀ i, (B i).PosSemidef) :
    ∃ K : ((i : ι) × Active (B i) (hB i)) → V,
      (∀ k, ∀ r c, r≠P k.1 c → K k (r,c)=0) ∧
      choi K = blockSum P B := by
  classical
  refine ⟨fun k => embeddedVec (P k.1) (spectralVector (B k.1) (hB k.1) k.2.val), ?_, ?_⟩
  · intro k r c h
    simp [embeddedVec,h]
  · rw [choi,blockSum,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ k : Active (B i) (hB i), outer (embeddedVec (P i) (spectralVector (B i) (hB i) k.val))) =
      embedBlock (P i) (B i)
    calc
      _ = ∑ k : Active (B i) (hB i), embedBlock (P i) (rankOuter (spectralVector (B i) (hB i) k.val)) := by
        simp [embed_rankOuter]
      _ = embedBlock (P i) (∑ k : Active (B i) (hB i), rankOuter (spectralVector (B i) (hB i) k.val)) :=
        (embed_sum (P i) _).symm
      _ = embedBlock (P i) (B i) := congrArg (embedBlock (P i)) (spectral_active_expansion (B i) (hB i)).symm

/-- Repack an arbitrary PSD support-block family into at most the summed rank
    bound, by retaining exactly the nonzero eigenvalue factors. -/
theorem bounded_support_repack {ι : Type*} [Fintype ι]
    (P : ι → Q → Q) (B : ι → Matrix Q Q ℂ) (hB : ∀ i, (B i).PosSemidef)
    (r : ℕ) (hr : ∀ i, (B i).rank ≤ r) :
    ∃ n : ℕ, n ≤ Fintype.card ι * r ∧
      ∃ K : Fin n → V,
        (∀ k, ∃ i, ∀ a c, a≠P i c → K k (a,c)=0) ∧
        choi K = blockSum P B := by
  obtain ⟨K,hs,hJ⟩ := block_rank_decomposition P B hB
  let T := (i : ι) × Active (B i) (hB i)
  let e := Fintype.equivFin T
  have hc : Fintype.card T ≤ Fintype.card ι * r := by
    change Fintype.card ((i : ι) × Active (B i) (hB i)) ≤ _
    rw [Fintype.card_sigma]
    simp only [active_card]
    calc
      (∑ i, (B i).rank) ≤ ∑ _i : ι, r := Finset.sum_le_sum (fun i _ => hr i)
      _ = _ := by simp
  refine ⟨Fintype.card T,hc,fun k => K (e.symm k),?_,?_⟩
  · intro k
    exact ⟨(e.symm k).1, hs (e.symm k)⟩
  · calc
      choi (fun k => K (e.symm k)) = choi K := by
        exact Equiv.sum_comp e.symm (fun k => outer (K k))
      _ = _ := hJ

theorem io_of_support (u : V) (p : Q → Q) (hs : ∀ r c, r≠p c → u (r,c)=0) : IO u := by
  intro c r s hr hs'
  have h1 : r=p c := by
    by_contra h
    exact hr (hs r c h)
  have h2 : s=p c := by
    by_contra h
    exact hs' (hs s c h)
  exact h1.trans h2.symm

theorem sio_of_support (u : V) (p : Q → Q) (hp : Function.Injective p)
    (hs : ∀ r c, r≠p c → u (r,c)=0) : SIO u := by
  refine ⟨io_of_support u p hs,?_⟩
  intro r c d hc hd
  have h1 : r=p c := by
    by_contra h
    exact hc (hs r c h)
  have h2 : r=p d := by
    by_contra h
    exact hd (hs r d h)
  exact hp (h1.symm.trans h2)

/-- Universal true finite ququart SIO upper bound: every actual finite strict
    Choi Gram representation admits another with at most forty-eight factors. -/
theorem sio_universal_upper {κ : Type*} [Fintype κ] (K : κ → V) (hK : ∀ k, SIO (K k)) :
    ∃ n : ℕ, n≤48 ∧ ∃ L : Fin n → V, (∀ k, SIO (L k)) ∧ choi L = choi K := by
  obtain ⟨B,hB,hr⟩ := sio_low_rank_blocks (choi K)
    (feasible_of_kraus perm K (fun k => sio_perm_support (K k) (hK k)))
  obtain ⟨n,hn,L,hs,hJ⟩ := bounded_support_repack perm B hB.1 2 hr
  refine ⟨n,by simpa using hn,L,?_,hJ.trans hB.2⟩
  intro k
  obtain ⟨i,hi⟩ := hs k
  exact sio_of_support (L k) (perm i) (perm_inj i) hi

end D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausUpper
