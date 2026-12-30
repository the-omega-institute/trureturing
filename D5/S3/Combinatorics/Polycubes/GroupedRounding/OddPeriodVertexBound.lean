/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddPeriodVertexBound
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed score vertices admit dimension-only denominators. -/
import D5.S3.Arith.AbsoluteValues.Heights.Hadamard
import D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.GCDMonoid.Finset

/-! Denominator bounds for signed score polytopes. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod

open Matrix Finset Set
open scoped Matrix Nat

private def divisorLcm (N : ℕ) : ℕ :=
  (Finset.range N).lcm (fun i => i + 1)

private theorem divisor_lcm_pos (N : ℕ) : 0 < divisorLcm N := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (by simp)

private theorem dvd_divisor_lcm {d N : ℕ} (pos : 0 < d) (le : d ≤ N) :
    d ∣ divisorLcm N := by
  have mem : d - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have d' : d - 1 + 1 = d := by omega
  obtain ⟨multiple, eq⟩ := Finset.dvd_lcm (f := fun i : ℕ => i + 1) mem
  exact ⟨multiple, by simpa only [divisorLcm, d'] using eq⟩

private def binaryMinorBound (d : ℕ) : ℕ :=
  Nat.sqrt ((d + 1) ^ (d + 1)) / 2 ^ d

private theorem binary_det_natAbs_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (binary : ∀ i j, A i j = 0 ∨ A i j = 1) :
    A.det.natAbs ≤ binaryMinorBound (Fintype.card n) := by
  classical
  let d := Fintype.card n
  let L : Matrix Unit n ℝ := fun _ _ => 1
  let C : Matrix n Unit ℝ := fun _ _ => 1
  let D : Matrix n n ℝ := fun i j => 1 - 2 * (A i j : ℝ)
  let H := Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) L C D
  have unit_entries (i j : Unit ⊕ n) : H i j * H i j = 1 := by
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp [H]
    · change (1 : ℝ) * 1 = 1
      norm_num
    · change (1 : ℝ) * 1 = 1
      norm_num
    · change (1 - 2 * (A i j : ℝ)) * (1 - 2 * (A i j : ℝ)) = 1
      obtain h|h := binary i j <;> norm_num [h]
  have block_eq : D - C * L = (-2 : ℝ) • A.map (Int.castRingHom ℝ) := by
    ext i j
    change D i j - (C * L) i j = -2 * (A i j : ℝ)
    rw [Matrix.mul_apply]
    simp [D, C, L]
  have det_transform : H.det = (-2 : ℝ) ^ d * (A.det : ℝ) := by
    dsimp [H]
    rw [Matrix.det_fromBlocks_one₁₁, block_eq, Matrix.det_smul]
    have cast_eq : (A.det : ℝ) = (A.map (Int.castRingHom ℝ)).det :=
      (Int.castRingHom ℝ).map_det A
    rw [cast_eq]
  let e := (Fintype.equivFin (Unit ⊕ n)).symm
  let T := H.submatrix e e
  have det_gram : (T * Tᵀ).det = H.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
    change (H.submatrix e e).det * (H.submatrix e e).det = H.det * H.det
    rw [Matrix.det_submatrix_equiv_self]
  have row_norm (i : Fin (Fintype.card (Unit ⊕ n))) :
      T.row i ⬝ᵥ T.row i = (d + 1 : ℕ) := by
    simp only [Matrix.row, dotProduct]
    have terms (j : Fin (Fintype.card (Unit ⊕ n))) : T i j * T i j = 1 :=
      unit_entries (e i) (e j)
    simp [terms, d, Nat.add_comm]
  have gram_bound := Matrix.det_mul_transpose_self_le_prod T
  simp only [det_gram, row_norm, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_sum, Fintype.card_unit] at gram_bound
  have score : H.det ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ (d + 1) := by
    simpa only [d, Nat.add_comm] using gram_bound
  have magnitude : |H.det| = (2 : ℝ) ^ d * (A.det.natAbs : ℝ) := by
    rw [det_transform, abs_mul, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have square : (2 ^ d * A.det.natAbs) ^ 2 ≤ (d + 1) ^ (d + 1) := by
    have castBound : ((2 : ℝ) ^ d * (A.det.natAbs : ℝ)) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ (d + 1) := by
      rw [← magnitude, sq_abs]
      exact score
    exact_mod_cast castBound
  unfold binaryMinorBound
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [mul_comm]
  exact Nat.le_sqrt'.mpr square



private def dimensionDenominatorBound (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup binaryMinorBound

namespace SquareMinorDenominatorExact

private theorem minor_lcm_clears {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (b : m → ℤ) (x : n → ℝ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hAx : A.map (Int.castRingHom ℝ) *ᵥ x = fun i => (b i : ℝ))
    (hinj : Function.Injective (A.map (Int.castRingHom ℝ)).mulVec)
    {N : ℕ} (cap : binaryMinorBound (Fintype.card n) ≤ N) :
    ∃ z : n → ℤ, ∀ i, ((divisorLcm N : ℕ) : ℝ) * x i = z i := by
  classical
  let cst := Int.castRingHom ℝ
  let H := A.map cst
  have full : H.rank = Fintype.card n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  have span_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range H.row)) = Fintype.card n :=
    H.rank_eq_finrank_span_row.symm.trans full
  obtain ⟨f, fromRows, _, independent⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range H.row)
  choose chooseRow chosen using fromRows
  let e : n ≃ Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range H.row))) :=
    Fintype.equivFinOfCardEq span_dim.symm
  let pick : n → m := chooseRow ∘ e
  let B : Matrix n n ℤ := A.submatrix pick id
  let c : n → ℤ := b ∘ pick
  have row_eq (i : n) : (B.map cst).row i = f (e i) := by
    exact chosen (e i)
  have li : LinearIndependent ℝ (B.map cst).row := by
    convert independent.comp e e.injective using 1
    funext i
    exact row_eq i
  have detR : (B.map cst).det ≠ 0 :=
    ((B.map cst).isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_row_iff_isUnit.mp li)).ne_zero
  have detZ : B.det ≠ 0 := by
    intro hz
    apply detR
    change (cst.mapMatrix B).det = 0
    rw [← cst.map_det, hz, map_zero]
  have detCap : B.det.natAbs ≤ binaryMinorBound (Fintype.card n) :=
    binary_det_natAbs_le B (fun i j => binary (pick i) j)
  have divides : B.det ∣ ((divisorLcm N : ℕ) : ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using dvd_divisor_lcm (Int.natAbs_pos.mpr detZ) (detCap.trans cap)
  obtain ⟨scale, scale_eq⟩ := divides
  have scaled : ((divisorLcm N : ℕ) : ℝ) = (B.det : ℝ) * (scale : ℝ) := by
    exact_mod_cast scale_eq
  let z : n → ℤ := B.adjugate *ᵥ c
  have hB : cst.mapMatrix B *ᵥ x = cst ∘ c := by
    funext i
    exact congrFun hAx (pick i)
  have h : ((cst.mapMatrix B).adjugate * cst.mapMatrix B) *ᵥ x = cst ∘ z := by
    rw [← Matrix.mulVec_mulVec, hB, ← RingHom.map_adjugate]
    ext i
    exact (RingHom.map_mulVec cst B.adjugate c i).symm
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, ← RingHom.map_det] at h
  refine ⟨fun i => z i * scale, fun i => ?_⟩
  have coordinate : (B.det : ℝ) * x i = (z i : ℝ) := congrFun h i
  rw [scaled, Int.cast_mul, mul_right_comm, coordinate]


private theorem signed_score_rows_lcm_clears {ι J : Type*} [Fintype ι] [Fintype J]
    [DecidableEq J] (A : Matrix ι J ℤ) (ref : ι)
    (sign : ∀ i j, A i j = 1 ∨ A i j = -1) (b : ι → ℤ)
    (parity : ∀ i, ∃ c : ℤ, b ref - b i = 2 * c)
    (x : J → ℝ) (objective : ℝ)
    (system : ∀ i, (∑ j, (A i j : ℝ) * x j) - objective = (b i : ℝ))
    (kernel : ∀ (v : J → ℝ) (s : ℝ), (∀ i, (∑ j, (A i j : ℝ) * v j) - s = 0) → v = 0) :
    ∃ z : J → ℤ, (∀ j, (divisorLcm (binaryMinorBound (Fintype.card J)) : ℝ) * x j = z j) ∧
      ∃ t : ℤ, (divisorLcm (binaryMinorBound (Fintype.card J)) : ℝ) * objective = t := by
  classical
  choose c hc using parity
  let B : Matrix ι J ℤ := fun i j => if A i j = A ref j then 0 else 1
  let cst := Int.castRingHom ℝ
  let flip (v : J → ℝ) : J → ℝ := fun j => (A ref j : ℝ) * v j
  have involution (v : J → ℝ) : flip (flip v) = v := by
    funext j
    obtain h|h := sign ref j <;> simp [flip, h]
  have identity (v : J → ℝ) (i : ι) :
      2 * ((B.map cst) *ᵥ flip v) i =
        (∑ j, (A ref j : ℝ) * v j) - ∑ j, (A i j : ℝ) * v j := by
    rw [← sum_sub_distrib, mulVec, dotProduct, mul_sum]
    apply sum_congr rfl
    intro j _
    change 2 * (((B i j : ℤ) : ℝ) * ((A ref j : ℝ) * v j)) =
      (A ref j : ℝ) * v j - (A i j : ℝ) * v j
    obtain left|left := sign i j <;> obtain right|right := sign ref j <;>
      simp [B, left, right] <;> ring
  have faithful : Function.Injective (B.map cst).mulVec := by
    intro u v eq
    let diff := flip (u - v)
    let s := ∑ j, (A ref j : ℝ) * diff j
    have zero : (B.map cst) *ᵥ flip diff = 0 := by
      change (B.map cst) *ᵥ flip (flip (u - v)) = 0
      rw [involution, mulVec_sub, eq, sub_self]
    have eliminated := kernel diff s (fun i => by
      have h := identity diff i
      rw [zero] at h
      change 2 * 0 = s - ∑ j, (A i j : ℝ) * diff j at h
      linarith)
    have flip_zero : flip 0 = 0 := by ext j; simp [flip]
    have unchanged := involution (u - v)
    change flip diff = u - v at unchanged
    rw [eliminated, flip_zero] at unchanged
    exact sub_eq_zero.mp unchanged.symm
  have represented : (B.map cst) *ᵥ flip x = fun i => (c i : ℝ) := by
    funext i
    have h := identity x i
    have rhs : (b ref : ℝ) - (b i : ℝ) = 2 * (c i : ℝ) := by exact_mod_cast hc i
    linarith only [h, system ref, system i, rhs]
  obtain ⟨w, units⟩ := minor_lcm_clears B c (flip x)
    (fun i j => by by_cases same : A i j = A ref j <;> simp [B, same])
    represented faithful (N := binaryMinorBound (Fintype.card J)) le_rfl
  let Q := divisorLcm (binaryMinorBound (Fintype.card J))
  let z (j : J) := A ref j * w j
  have zx (j : J) : (Q : ℝ) * x j = z j := by
    change (Q : ℝ) * x j = ((A ref j * w j : ℤ) : ℝ)
    rw [Int.cast_mul, ← units j]
    change (Q : ℝ) * x j = (A ref j : ℝ) * ((Q : ℝ) * ((A ref j : ℝ) * x j))
    obtain hj|hj := sign ref j <;> simp [hj]
  refine ⟨z, zx, (∑ j, A ref j * z j) - (Q : ℤ) * b ref, ?_⟩
  push_cast
  simp_rw [← zx, mul_left_comm (A ref _ : ℝ) (Q : ℝ)]
  rw [← mul_sum, ← mul_sub, ← system ref]
  ring


end SquareMinorDenominatorExact

open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open Matrix Set
open scoped Matrix

private theorem tight_rows_kernel {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℤ) (b : m → ℤ) (x v : n → ℝ)
    (hx : x ∈ (halfspaces M b).extremePoints ℝ)
    (kernel : ∀ i, (M.map (Int.castRingHom ℝ) *ᵥ x) i = (b i : ℝ) →
      (M.map (Int.castRingHom ℝ) *ᵥ v) i = 0) : v = 0 := by
  let R := M.map (Int.castRingHom ℝ)
  have extreme := mem_extremePoints_iff_left.mp hx
  have feasible : ∀ i, (R *ᵥ x) i ≤ b i := extreme.1
  let slack := {i : m // (R *ᵥ x) i < (b i : ℝ)}
  let interval : Set ℝ :=
    ⋂ i : slack, {a : ℝ | (R *ᵥ x) i.val + a * (R *ᵥ v) i.val < b i.val}
  have open_interval : IsOpen interval := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (by fun_prop) continuous_const
  have origin : (0 : ℝ) ∈ interval := by
    simpa [interval] using fun i : slack => i.property
  obtain ⟨ε, positive, inside⟩ := Metric.isOpen_iff.mp open_interval 0 origin
  have move (a : ℝ) (ha : a ∈ Metric.ball (0 : ℝ) ε) :
      x + a • v ∈ halfspaces M b := by
    have within := Set.mem_iInter.mp (inside ha)
    intro i
    change (R *ᵥ (x + a • v)) i ≤ b i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    change (R *ᵥ x) i + a * (R *ᵥ v) i ≤ b i
    by_cases tight : (R *ᵥ x) i = (b i : ℝ)
    · have zero : (R *ᵥ v) i = 0 := kernel i tight
      simp [tight, zero]
    · exact (within ⟨i, lt_of_le_of_ne (feasible i) tight⟩).le
  let a := ε/2
  have a_positive : 0 < a := half_pos positive
  have a_small : a < ε := by dsimp [a]; linarith
  have plus := move a (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos a_positive]
    exact a_small)
  have minus := move (-a) (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos a_positive]
    exact a_small)
  have mid : x ∈ openSegment ℝ (x + a•v) (x + (-a)•v) := by
    have eq : midpoint ℝ (x + a•v) (x + (-a)•v) = x := by
      ext j
      simp [midpoint_eq_smul_add, invOf_eq_inv]
      ring
    simpa only [eq] using midpoint_mem_openSegment (𝕜 := ℝ) (x + a•v) (x + (-a)•v)
  have eq := extreme.2 _ plus _ minus mid
  ext j
  have coord := congrFun eq j
  change x j + a * v j = x j at coord
  exact (mul_eq_zero.mp (show a * v j = 0 by linarith)).resolve_left a_positive.ne'


open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.RationalShift

private def integerBoxScoreRhs {I : Type*} (A : Finset (I → ℤ))
    (L U : I → ℤ) (B : ℤ) : ScoreConstraint A → ℤ
  | .inl (_, none) => B
  | .inl (true, some j) => U j
  | .inl (false, some j) => -L j
  | .inr _ => 0

private theorem free_labels_and_score_determined_by_tight_rows {I : Type*}
    [Fintype I] [DecidableEq I] (A : Finset (I → ℤ)) (L U : I → ℤ) (B : ℤ)
    (x : Option I → ℝ) (extreme : x ∈
      (halfspaces (scoreMatrix A) (integerBoxScoreRhs A L U B)).extremePoints ℝ)
    (interior : |x none| < (B : ℝ))
    (v : I → ℝ) (s : ℝ)
    (fixed : ∀ i, x (some i) = (L i : ℝ) ∨ x (some i) = (U i : ℝ) → v i = 0)
    (tight : ∀ σ ∈ A, x none = ∑ i, (σ i : ℝ) * x (some i) →
      s = ∑ i, (σ i : ℝ) * v i) :
    v = 0 ∧ s = 0 := by
  let move : Option I → ℝ := fun j => j.elim s v
  let M := (scoreMatrix A).map (Int.castRingHom ℝ)
  have box (sign : Bool) (coord : Option I) (w : Option I → ℝ) :
      (M *ᵥ w) (.inl (sign, coord)) = if sign then w coord else -w coord := by
    cases sign <;> simp [M, scoreMatrix, Matrix.mulVec, dotProduct]
  have score (σ : ↥A) (w : Option I → ℝ) :
      (M *ᵥ w) (.inr σ) = w none - ∑ j, (σ.val j : ℝ) * w (some j) := by
    simp [M, scoreMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option,
      Finset.sum_neg_distrib, neg_mul, sub_eq_add_neg]
  have zero : move = 0 := tight_rows_kernel _ _ x move extreme (by
    intro row h
    change (M *ᵥ x) row = (integerBoxScoreRhs A L U B row : ℝ) at h
    change (M *ᵥ move) row = 0
    rcases row with ⟨sign, coord⟩ | σ
    · rw [box] at h ⊢
      cases coord with
      | none =>
        obtain ⟨lo, hi⟩ := abs_lt.mp interior
        cases sign <;> simp [integerBoxScoreRhs] at h <;> linarith
      | some j =>
        cases sign
        · have lower : x (some j) = (L j : ℝ) := by
            simpa [integerBoxScoreRhs] using h
          simp [move, fixed j (Or.inl lower)]
        · have upper : x (some j) = (U j : ℝ) := by
            simpa [integerBoxScoreRhs] using h
          simp [move, fixed j (Or.inr upper)]
    · rw [score] at h ⊢
      have active : x none = ∑ j, (σ.val j : ℝ) * x (some j) := by
        apply sub_eq_zero.mp
        simpa [integerBoxScoreRhs] using h
      change s - ∑ j, (σ.val j : ℝ) * v j = 0
      exact sub_eq_zero.mpr (tight _ σ.property active))
  exact ⟨funext fun i => congrFun zero (some i), congrFun zero none⟩


private theorem exists_tight_score_row_at_interior_objective_vertex {I : Type*}
    [Fintype I] [DecidableEq I] (A : Finset (I → ℤ)) (L U : I → ℤ) (B : ℤ)
    (x : Option I → ℝ) (extreme : x ∈
      (halfspaces (scoreMatrix A) (integerBoxScoreRhs A L U B)).extremePoints ℝ)
    (interior : |x none| < (B : ℝ)) :
    ∃ σ ∈ A, x none = ∑ i, (σ i : ℝ) * x (some i) := by
  by_contra noneTight
  have impossible := free_labels_and_score_determined_by_tight_rows A L U B x extreme
    interior 0 1 (fun _ _ => rfl) (fun σ member eq => (noneTight ⟨σ, member, eq⟩).elim)
  exact one_ne_zero impossible.2


private theorem interior_score_vertex_lcm_clears {I : Type*}
    [Fintype I] [DecidableEq I] (A : Finset (I → ℤ))
    (sign : ∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1)
    (L U : I → ℤ) (B : ℤ) (x : Option I → ℝ)
    (extreme : x ∈ (halfspaces (scoreMatrix A) (integerBoxScoreRhs A L U B)).extremePoints ℝ)
    (interior : |x none| < (B : ℝ)) :
    ∃ z : Option I → ℤ, ∀ j, (divisorLcm (dimensionDenominatorBound (Fintype.card I)) : ℝ) * x j = z j := by
  classical
  let free (i : I) := ¬(x (some i) = (L i : ℝ) ∨ x (some i) = (U i : ℝ))
  let Free := {i // free i}
  let Fixed := {i // ¬ free i}
  let fixedLabel (i : I) : ℤ := if x (some i) = (L i : ℝ) then L i else U i
  have label_eq (i : I) (hi : ¬ free i) : x (some i) = (fixedLabel i : ℝ) := by
    have ends : x (some i) = (L i : ℝ) ∨ x (some i) = (U i : ℝ) := not_not.mp hi
    rcases ends with left | right
    · simp [fixedLabel, left]
    · by_cases left : x (some i) = (L i : ℝ)
      · simp [fixedLabel, left]
      · simp [fixedLabel, right]
  have split (f : I → ℝ) :
      (∑ i : Free, f i.val) + (∑ i : Fixed, f i.val) = ∑ i, f i :=
    Fintype.sum_subtype_add_sum_subtype free f
  let Tight := {σ : ↥A // x none = ∑ i, (σ.val i : ℝ) * x (some i)}
  obtain ⟨refRow, hrefRow, hrefScore⟩ := exists_tight_score_row_at_interior_objective_vertex
    A L U B x extreme interior
  let ref : Tight := ⟨⟨refRow, hrefRow⟩, hrefScore⟩
  let coefficients : Matrix Tight Free ℤ := fun σ i => σ.val.val i.val
  let rhs (σ : Tight) : ℤ := -(∑ i : Fixed, σ.val.val i.val * fixedLabel i.val)
  let freeLabels (i : Free) := x (some i.val)
  have rows (σ : Tight) :
      (∑ i, (coefficients σ i : ℝ) * freeLabels i) - x none = (rhs σ : ℝ) := by
    have equality := σ.property
    rw [← split (fun i => (σ.val.val i : ℝ) * x (some i))] at equality
    have pinned :
        (∑ i : Fixed, (σ.val.val i.val : ℝ) * x (some i.val)) = -(rhs σ : ℝ) := by
      unfold rhs
      push_cast
      rw [neg_neg]
      exact Finset.sum_congr rfl fun i _ => by rw [label_eq i.val i.property]
    unfold coefficients freeLabels
    linarith only [equality, pinned]
  have parity (σ : Tight) : ∃ c : ℤ, rhs ref - rhs σ = 2 * c := by
    have coordinate (i : Fixed) : ∃ t : ℤ, σ.val.val i.val - ref.val.val i.val = 2 * t := by
      obtain ha | ha := sign _ σ.val.property i.val <;>
        obtain hb | hb := sign _ ref.val.property i.val
      · exact ⟨0, by rw [ha, hb]; norm_num⟩
      · exact ⟨1, by rw [ha, hb]; norm_num⟩
      · exact ⟨-1, by rw [ha, hb]; norm_num⟩
      · exact ⟨0, by rw [ha, hb]; norm_num⟩
    choose t ht using coordinate
    refine ⟨∑ i : Fixed, t i * fixedLabel i.val, ?_⟩
    unfold rhs
    rw [mul_sum]
    calc
      _ = ∑ i : Fixed, (σ.val.val i.val - ref.val.val i.val) * fixedLabel i.val := by
        simp only [sub_mul, sum_sub_distrib]
        ring
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [ht i, mul_assoc]
  have kernel (v : Free → ℝ) (s : ℝ)
      (null : ∀ σ, (∑ i, (coefficients σ i : ℝ) * v i) - s = 0) : v = 0 := by
    let extend (i : I) : ℝ := if hi : free i then v ⟨i, hi⟩ else 0
    have fixed (i : I) (endpoint : x (some i) = (L i : ℝ) ∨ x (some i) = (U i : ℝ)) :
        extend i = 0 := by
      have hn : ¬ free i := fun h => h endpoint
      exact dite_eq_right hn
    have tight (σ : I → ℤ) (member : σ ∈ A)
        (active : x none = ∑ i, (σ i : ℝ) * x (some i)) :
        s = ∑ i, (σ i : ℝ) * extend i := by
      let index : Tight := ⟨⟨σ, member⟩, active⟩
      have zero := sub_eq_zero.mp (null index)
      change (∑ i : Free, (σ i.val : ℝ) * v i) = s at zero
      rw [← split (fun i => (σ i : ℝ) * extend i)]
      have part₀ : (∑ i : Fixed, (σ i.val : ℝ) * extend i.val) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [show extend i.val = 0 from dite_eq_right i.property, mul_zero]
      rw [part₀, add_zero, ← zero]
      exact Finset.sum_congr rfl fun i _ => by rw [show extend i.val = v i from dite_eq_left i.property]
    have isolated := free_labels_and_score_determined_by_tight_rows A L U B x extreme
      interior extend s fixed tight
    funext i
    simpa [extend, i.property] using congrFun isolated.1 i.val
  obtain ⟨labels, labelIntegral, value, scoreIntegral⟩ :=
    SquareMinorDenominatorExact.signed_score_rows_lcm_clears coefficients ref
      (fun σ i => sign _ σ.val.property i.val) rhs parity freeLabels (x none) rows kernel
  let q := divisorLcm (binaryMinorBound (Fintype.card Free))
  let Q := divisorLcm (dimensionDenominatorBound (Fintype.card I))
  have sizes : Fintype.card Free ≤ Fintype.card I :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have scale : q ∣ Q := by
    have bound : binaryMinorBound (Fintype.card Free) ≤ dimensionDenominatorBound (Fintype.card I) :=
      Finset.le_sup (f := binaryMinorBound) (Finset.mem_range.mpr (Nat.lt_succ_of_le sizes))
    have ranges : Finset.range (binaryMinorBound (Fintype.card Free)) ⊆
        Finset.range (dimensionDenominatorBound (Fintype.card I)) :=
      Finset.range_subset_range.mpr bound
    obtain ⟨a, ha⟩ := Finset.lcm_mono (f := fun i : ℕ => i + 1) ranges
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := scale
  have scaleReal : (Q : ℝ) = (q : ℝ) * (a : ℝ) := by exact_mod_cast ha
  refine ⟨fun j => j.elim (value * a) (fun i => if hi : free i then labels ⟨i, hi⟩ * a
    else (Q : ℤ) * fixedLabel i), ?_⟩
  intro j
  cases j with
  | none =>
    change (Q : ℝ) * x none = ((value * (a : ℤ) : ℤ) : ℝ)
    rw [scaleReal, mul_right_comm, scoreIntegral, Int.cast_mul, Int.cast_natCast]
  | some i =>
    change (Q : ℝ) * x (some i) =
      ((if hi : free i then labels ⟨i, hi⟩ * (a : ℤ) else (Q : ℤ) * fixedLabel i : ℤ) : ℝ)
    by_cases hi : free i
    · rw [dite_eq_left hi, scaleReal, mul_right_comm, labelIntegral ⟨i, hi⟩,
        Int.cast_mul, Int.cast_natCast]
    · rw [dite_eq_right hi, label_eq i hi, Int.cast_mul, Int.cast_natCast]


end D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
