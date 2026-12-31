/- GID: D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor
   generality: I
   mirror-B: D5/B/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual normalized witnesses, signed anchor-sum identity and near-clean orthostochastic lift. -/
import D5.S3.Quantum.Matrix.ChenDeyNaiveEquationsFive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Matrix Finset
namespace D5.S3.Quantum.Matrix.Orthostochastic.ChenDeyNaiveEquationsFourAnchor
open D5.S3.Quantum.Matrix.ChenDeyNaiveEquationsFive

/-- Normalize an actual column-naive witness to positive sign in row zero. -/
theorem normalizedColumnWitness {B : Matrix (Fin 4) (Fin 4) ℝ} {j : Fin 4}
    (h : ColumnNaive B 0 j) :
    ∃ ε : Fin 4 → ℝ, ε 0 = 1 ∧
      (∀ k, ε k = 1 ∨ ε k = -1) ∧
      ∑ k, ε k * Real.sqrt (B k 0 * B k j) = 0 := by
  obtain ⟨e,he,hs⟩ := h
  refine ⟨fun k => e 0 * e k, ?_, ?_, ?_⟩
  · rcases he 0 with h0 | h0 <;> simp [h0]
  · intro k
    rcases he 0 with h0 | h0 <;> rcases he k with hk | hk <;> simp [h0,hk]
  · calc
      _ = e 0 * (∑ k, e k * Real.sqrt (B k 0 * B k j)) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [hs,mul_zero]

/-- Normalize an actual row-naive witness to positive sign in column zero. -/
theorem normalizedRowWitness {B : Matrix (Fin 4) (Fin 4) ℝ} {i : Fin 4}
    (h : RowNaive B 0 i) :
    ∃ ε : Fin 4 → ℝ, ε 0 = 1 ∧
      (∀ k, ε k = 1 ∨ ε k = -1) ∧
      ∑ k, ε k * Real.sqrt (B 0 k * B i k) = 0 := by
  obtain ⟨e,he,hs⟩ := h
  refine ⟨fun k => e 0 * e k, ?_, ?_, ?_⟩
  · rcases he 0 with h0 | h0 <;> simp [h0]
  · intro k
    rcases he 0 with h0 | h0 <;> rcases he k with hk | hk <;> simp [h0,hk]
  · calc
      _ = e 0 * (∑ k, e k * Real.sqrt (B 0 k * B i k)) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [hs,mul_zero]

/-- The row Gram matrix applied to an actual orthogonal unit column returns
that column. -/
private theorem gramKernel (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hCol : ∀ j, ∑ k, A k 0 * A k j = if j = 0 then 1 else 0) :
    ∀ i, ∑ k, (∑ j, A i j * A k j) * A k 0 = A i 0 := by
  intro i
  calc
    _ = ∑ j, A i j * (∑ k, A k 0 * A k j) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      ring
    _ = A i 0 := by simp [hCol]

/-- The structural near-clean argument: if a fixed signed lift of the
magnitudes has first column orthogonal to all other columns and positive,
and row zero has a possible residual against at most one other row, it is
already orthogonal. -/
theorem nearCleanGram {B A : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4))
    (hA : ∀ i j, (A i j)^2 = B i j)
    (hpos : ∀ i, 0 < A i 0)
    (hCol : ∀ j ≠ 0, ∑ k, A k 0 * A k j = 0)
    (hNear : ∃ k : Fin 4, k ≠ 0 ∧
      ∀ i ≠ 0, i ≠ k → ∑ j, A 0 j * A i j = 0) :
    IsOrthostochastic B := by
  classical
  have hD := mem_doublyStochastic_iff_sum.mp hB
  let u : Fin 4 → ℝ := fun i => A i 0
  let G : Fin 4 → Fin 4 → ℝ := fun i k => ∑ j, A i j * A k j
  have hGsym : ∀ i k, G i k = G k i := by intro i k; simp [G,mul_comm]
  have hGdiag : ∀ i, G i i = 1 := by
    intro i
    simp only [G]
    simp_rw [← pow_two,hA]
    exact hD.2.1 i
  have hCol' : ∀ j, ∑ k, A k 0 * A k j = if j = 0 then 1 else 0 := by
    intro j
    by_cases hj : j = 0
    · subst j
      simp only [ite_true]
      simp_rw [← pow_two,hA]
      exact hD.2.2 0
    · simpa [hj] using hCol j hj
  have hKer : ∀ i, ∑ k, G i k * u k = u i := gramKernel A hCol'
  have e0 : G 0 1 * u 1 + G 0 2 * u 2 + G 0 3 * u 3 = 0 := by
    have h := hKer 0
    simp only [Fin.sum_univ_four,hGdiag,one_mul] at h
    linarith
  obtain ⟨k,hk,hk'⟩ := hNear
  have g0 : ∀ i ≠ 0, G 0 i = 0 := by
    intro i hi
    by_cases h : i = k
    · subst i
      fin_cases k
      · exact (hk rfl).elim
      · change G 0 1 = 0
        have h2 : G 0 2 = 0 := hk' 2 (by decide) (by decide)
        have h3 : G 0 3 = 0 := hk' 3 (by decide) (by decide)
        rw [h2,h3,zero_mul,zero_mul,add_zero,add_zero] at e0
        exact (mul_eq_zero.mp e0).resolve_right (ne_of_gt (hpos 1))
      · change G 0 2 = 0
        have h1 : G 0 1 = 0 := hk' 1 (by decide) (by decide)
        have h3 : G 0 3 = 0 := hk' 3 (by decide) (by decide)
        rw [h1,h3,zero_mul,zero_mul,zero_add,add_zero] at e0
        exact (mul_eq_zero.mp e0).resolve_right (ne_of_gt (hpos 2))
      · change G 0 3 = 0
        have h1 : G 0 1 = 0 := hk' 1 (by decide) (by decide)
        have h2 : G 0 2 = 0 := hk' 2 (by decide) (by decide)
        rw [h1,h2,zero_mul,zero_mul,add_zero,zero_add] at e0
        exact (mul_eq_zero.mp e0).resolve_right (ne_of_gt (hpos 3))
    · exact hk' i hi h
  have g10 := (hGsym 1 0).trans (g0 1 (by decide))
  have g20 := (hGsym 2 0).trans (g0 2 (by decide))
  have g30 := (hGsym 3 0).trans (g0 3 (by decide))
  have e1 : G 1 2 * u 2 + G 1 3 * u 3 = 0 := by
    have h := hKer 1
    simp only [Fin.sum_univ_four,g10,zero_mul,zero_add,hGdiag,one_mul] at h
    linarith
  have e2 : G 1 2 * u 1 + G 2 3 * u 3 = 0 := by
    have h := hKer 2
    simp only [Fin.sum_univ_four,g20,zero_mul,zero_add,hGdiag,one_mul] at h
    rw [hGsym 2 1] at h
    linarith
  have e3 : G 1 3 * u 1 + G 2 3 * u 2 = 0 := by
    have h := hKer 3
    simp only [Fin.sum_univ_four,g30,zero_mul,zero_add,hGdiag,one_mul] at h
    rw [hGsym 3 1,hGsym 3 2] at h
    linarith
  have f1 := congrArg (fun z : ℝ => z * u 1) e1
  have f2 := congrArg (fun z : ℝ => z * u 2) e2
  have f3 := congrArg (fun z : ℝ => z * u 3) e3
  have g12 : G 1 2 = 0 := by
    have h : G 1 2 * (u 1 * u 2) = 0 := by nlinarith [f1,f2,f3]
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (mul_pos (hpos 1) (hpos 2)))
  have g13 : G 1 3 = 0 := by
    have h : G 1 3 * (u 1 * u 3) = 0 := by nlinarith [f1,f2,f3]
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (mul_pos (hpos 1) (hpos 3)))
  have g23 : G 2 3 = 0 := by
    have h : G 2 3 * (u 2 * u 3) = 0 := by nlinarith [f1,f2,f3]
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (mul_pos (hpos 2) (hpos 3)))
  have g21 := (hGsym 2 1).trans g12
  have g31 := (hGsym 3 1).trans g13
  have g32 := (hGsym 3 2).trans g23
  have hU : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    change G i k = _
    fin_cases i <;> fin_cases k <;> simp_all
  refine ⟨A,hU,?_⟩
  ext i j
  simpa [RHLinalg.normSqMatrix, Real.norm_eq_abs, sq_abs] using (hA i j).symm


/-- A system of actual first-column witnesses, normalized at row zero. -/
structure ColumnAnchorSigns (B : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → Fin 4 → ℝ) : Prop where
  firstColumn : ∀ i, c 0 i = 1
  firstRow : ∀ j, c j 0 = 1
  signs : ∀ j i, c j i = 1 ∨ c j i = -1
  balance : ∀ j ≠ 0, ∑ i, c j i * Real.sqrt (B i 0 * B i j) = 0

/-- A system of actual first-row witnesses, normalized at column zero. -/
structure RowAnchorSigns (B : Matrix (Fin 4) (Fin 4) ℝ) (r : Fin 4 → Fin 4 → ℝ) : Prop where
  firstColumn : ∀ i, r i 0 = 1
  signs : ∀ i j, r i j = 1 ∨ r i j = -1
  balance : ∀ i ≠ 0, ∑ j, r i j * Real.sqrt (B 0 j * B i j) = 0

/-- The actual twelve naive equations supply normalized anchor witness
systems independently, without any global consistency assumption. -/
theorem existsAnchorSigns {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hN : SatisfiesNaive B) :
    ∃ c r : Fin 4 → Fin 4 → ℝ, ColumnAnchorSigns B c ∧ RowAnchorSigns B r := by
  classical
  have hC : ∀ j : {j : Fin 4 // j ≠ 0}, ∃ ε : Fin 4 → ℝ, ε 0 = 1 ∧
      (∀ k, ε k = 1 ∨ ε k = -1) ∧ ∑ k, ε k * Real.sqrt (B k 0 * B k j) = 0 := by
    intro j
    exact normalizedColumnWitness (hN 0 j (Fin.pos_iff_ne_zero.mpr j.property)).1
  have hR : ∀ i : {i : Fin 4 // i ≠ 0}, ∃ ε : Fin 4 → ℝ, ε 0 = 1 ∧
      (∀ k, ε k = 1 ∨ ε k = -1) ∧ ∑ k, ε k * Real.sqrt (B 0 k * B i k) = 0 := by
    intro i
    exact normalizedRowWitness (hN 0 i (Fin.pos_iff_ne_zero.mpr i.property)).2
  choose c hc0 hcs hcb using hC
  choose r hr0 hrs hrb using hR
  let C : Fin 4 → Fin 4 → ℝ := fun j i => if h : j = 0 then 1 else c ⟨j,h⟩ i
  let R : Fin 4 → Fin 4 → ℝ := fun i j => if h : i = 0 then 1 else r ⟨i,h⟩ j
  refine ⟨C,R,?_,?_⟩
  · constructor
    · intro i; simp [C]
    · intro j; by_cases hj : j=0 <;> simp [C,hj,hc0]
    · intro j i
      by_cases hj : j=0
      · simp [C,hj]
      · simpa [C,hj] using hcs ⟨j,hj⟩ i
    · intro j hj
      simpa [C,hj] using hcb ⟨j,hj⟩
  · constructor
    · intro i; by_cases hi : i=0 <;> simp [R,hi,hr0]
    · intro i j
      by_cases hi : i=0
      · simp [R,hi]
      · simpa [R,hi] using hrs ⟨i,hi⟩ j
    · intro i hi
      simpa [R,hi] using hrb ⟨i,hi⟩

/-- The anchored signed magnitude matrix determined by column witnesses. -/
def anchorGauge (B : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j => c j i * Real.sqrt (B i j)

private theorem gaugeFirstColumn {B : Matrix (Fin 4) (Fin 4) ℝ} {c}
    (hc : ColumnAnchorSigns B c) (i : Fin 4) :
    anchorGauge B c i 0 = Real.sqrt (B i 0) := by simp [anchorGauge,hc.firstColumn]

private theorem gaugeFirstRow {B : Matrix (Fin 4) (Fin 4) ℝ} {c}
    (hc : ColumnAnchorSigns B c) (j : Fin 4) :
    anchorGauge B c 0 j = Real.sqrt (B 0 j) := by simp [anchorGauge,hc.firstRow]

private theorem gaugeSquare {B : Matrix (Fin 4) (Fin 4) ℝ} {c}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (hc : ColumnAnchorSigns B c) (i j : Fin 4) :
    (anchorGauge B c i j)^2 = B i j := by
  have hD := mem_doublyStochastic_iff_sum.mp hB
  rcases hc.signs j i with hs | hs <;>
    simp [anchorGauge,hs,Real.sq_sqrt (hD.1 i j)]

private theorem gaugeCol {B : Matrix (Fin 4) (Fin 4) ℝ} {c}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (hc : ColumnAnchorSigns B c) :
    ∀ j, ∑ k, anchorGauge B c k 0 * anchorGauge B c k j = if j = 0 then 1 else 0 := by
  intro j
  have hD := mem_doublyStochastic_iff_sum.mp hB
  by_cases hj : j = 0
  · subst j
    simp only [ite_true]
    simp_rw [← pow_two,gaugeSquare hB hc]
    exact hD.2.2 0
  · simp only [hj,ite_false]
    have hs := hc.balance j hj
    convert hs using 1
    apply sum_congr rfl
    intro k _
    rw [gaugeFirstColumn hc, anchorGauge, Real.sqrt_mul (hD.1 k 0)]
    ring

/-- Near-clean anchored witnesses give an actual orthostochastic lift.
A single row pair may fail sign compatibility; all other anchored row pairs
use their true local witnesses. -/
theorem nearCleanAnchor {B : Matrix (Fin 4) (Fin 4) ℝ} {c r}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (hpos : ∀ i, 0 < B i 0)
    (hc : ColumnAnchorSigns B c) (hr : RowAnchorSigns B r)
    (hNear : ∃ k : Fin 4, k ≠ 0 ∧
      ∀ i ≠ 0, i ≠ k → ∀ j, c j i = r i j) :
    IsOrthostochastic B := by
  have hD := mem_doublyStochastic_iff_sum.mp hB
  apply nearCleanGram (A:=anchorGauge B c) hB (gaugeSquare hB hc)
  · intro i
    rw [gaugeFirstColumn hc]
    exact Real.sqrt_pos.2 (hpos i)
  · intro j hj
    simpa [hj] using gaugeCol hB hc j
  · obtain ⟨k,hk,hk'⟩ := hNear
    refine ⟨k,hk,?_⟩
    intro i hi hik
    have hs := hr.balance i hi
    convert hs using 1
    apply sum_congr rfl
    intro j _
    rw [gaugeFirstRow hc, anchorGauge, hk' i hi hik j, Real.sqrt_mul (hD.1 0 j)]
    ring

/-- A clean anchor is the special case in which every anchored row pair
agrees with the actual row witness. -/
theorem cleanAnchor {B : Matrix (Fin 4) (Fin 4) ℝ} {c r}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (hpos : ∀ i, 0 < B i 0)
    (hc : ColumnAnchorSigns B c) (hr : RowAnchorSigns B r)
    (hClean : ∀ i ≠ 0, ∀ j, c j i = r i j) :
    IsOrthostochastic B :=
  nearCleanAnchor hB hpos hc hr ⟨1,by decide,fun i hi _ j => hClean i hi j⟩

/-- Signed rectangle defect at anchor (0,0), using the true normalized
row and column witness parities. -/
def anchorDefect (B : Matrix (Fin 4) (Fin 4) ℝ) (c r : Fin 4 → Fin 4 → ℝ)
    (k j : Fin 4) : ℝ :=
  2 * (c j k - r k j) * Real.sqrt (B 0 0) * Real.sqrt (B k 0) *
    Real.sqrt (B 0 j) * Real.sqrt (B k j)

/-- The sum of all nine actual signed defects meeting an anchor vanishes.
No uniqueness or positivity hypothesis is needed beyond doubly stochastic
nonnegativity; the signs are actual naive witnesses. -/
theorem anchorSignedDefectSum {B : Matrix (Fin 4) (Fin 4) ℝ} {c r}
    (hB : B ∈ doublyStochastic ℝ (Fin 4))
    (hc : ColumnAnchorSigns B c) (hr : RowAnchorSigns B r) :
    ∑ k ∈ (univ.erase 0 : Finset (Fin 4)),
      ∑ j ∈ (univ.erase 0 : Finset (Fin 4)), anchorDefect B c r k j = 0 := by
  classical
  let A := anchorGauge B c
  let G : Fin 4 → Fin 4 → ℝ := fun i k => ∑ j, A i j * A k j
  have hD := mem_doublyStochastic_iff_sum.mp hB
  have hKer : ∀ i, ∑ k, G i k * A k 0 = A i 0 := gramKernel A (gaugeCol hB hc)
  have hG0 : G 0 0 = 1 := by
    simp only [G]
    simp_rw [← pow_two]
    change (∑ j, (anchorGauge B c 0 j)^2) = 1
    simp_rw [gaugeSquare hB hc]
    exact hD.2.1 0
  have hRest : ∑ k ∈ (univ.erase 0 : Finset (Fin 4)), G 0 k * A k 0 = 0 := by
    have h := sum_erase_add (s:=univ) (f:=fun k : Fin 4 => G 0 k * A k 0)
      (mem_univ (0 : Fin 4))
    rw [hG0,one_mul,hKer 0] at h
    linarith
  have hDef0 : ∀ k, anchorDefect B c r k 0 = 0 := by
    intro k
    simp [anchorDefect,hc.firstColumn,hr.firstColumn]
  have hDef : ∀ k ≠ 0, ∑ j, anchorDefect B c r k j =
      2 * Real.sqrt (B 0 0) * Real.sqrt (B k 0) * G 0 k := by
    intro k hk
    have hs : ∑ j, r k j * Real.sqrt (B 0 j) * Real.sqrt (B k j) = 0 := by
      simpa [Real.sqrt_mul (hD.1 0 _),mul_assoc] using hr.balance k hk
    have hg : ∑ j, c j k * Real.sqrt (B 0 j) * Real.sqrt (B k j) = G 0 k := by
      apply sum_congr rfl
      intro j _
      change _ = anchorGauge B c 0 j * anchorGauge B c k j
      rw [gaugeFirstRow hc, anchorGauge]
      ring
    calc
      _ = (2 * Real.sqrt (B 0 0) * Real.sqrt (B k 0)) *
        (∑ j, (c j k * Real.sqrt (B 0 j) * Real.sqrt (B k j) -
          r k j * Real.sqrt (B 0 j) * Real.sqrt (B k j))) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        unfold anchorDefect
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,hg,hs,sub_zero]
  have hDefRest : ∀ k ≠ 0,
      ∑ j ∈ (univ.erase 0 : Finset (Fin 4)), anchorDefect B c r k j =
        2 * Real.sqrt (B 0 0) * Real.sqrt (B k 0) * G 0 k := by
    intro k hk
    have h := sum_erase_add (s:=univ) (f:=fun j => anchorDefect B c r k j)
      (mem_univ (0 : Fin 4))
    rw [hDef0,add_zero,hDef k hk] at h
    exact h
  calc
    _ = ∑ k ∈ (univ.erase 0 : Finset (Fin 4)),
         2 * Real.sqrt (B 0 0) * Real.sqrt (B k 0) * G 0 k := by
      apply sum_congr rfl
      intro k hk
      exact hDefRest k (ne_of_mem_erase hk)
    _ = (2 * Real.sqrt (B 0 0)) *
        (∑ k ∈ (univ.erase 0 : Finset (Fin 4)), G 0 k * A k 0) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      change _ = _ * (G 0 k * anchorGauge B c k 0)
      rw [gaugeFirstColumn hc]
      ring
    _ = 0 := by rw [hRest,mul_zero]


end D5.S3.Quantum.Matrix.Orthostochastic.ChenDeyNaiveEquationsFourAnchor
