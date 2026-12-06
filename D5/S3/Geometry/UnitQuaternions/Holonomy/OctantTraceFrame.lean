/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/OctantTraceFrame
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/OctantTraceFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Trace]
   utility: none
   digest: The 24 proper signed axis permutations admit exactly the mixtures of the two parity trace frames. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame

abbrev Axis := Fin 3
abbrev Position := Axis × Axis
abbrev Signs := Bool × Bool
abbrev Panel := Axis × Signs
abbrev Reference := Bool × Panel

/-- The shift and the parity list all six unsigned axis permutations. -/
def column (odd : Bool) (shift i : Axis) : Axis :=
  if odd then shift - i else shift + i

def sign (b : Bool) : ℤ := if b then -1 else 1

def rowSign (odd : Bool) (s : Signs) (i : Axis) : ℤ :=
  ![sign s.1, sign s.2, sign odd * sign s.1 * sign s.2] i

/-- The coefficient of the input matrix entry indexed by `j` in the trace readout. -/
def coefficient (r : Reference) (j : Position) : ℤ :=
  if j.1 = column r.1 r.2.1 j.2 then rowSign r.1 r.2.2 j.2 else 0

def rotation (r : Reference) : Matrix Axis Axis ℤ := fun i j => coefficient r (j, i)

def readout (r : Reference) (A : Matrix Axis Axis ℝ) : ℝ :=
  ((rotation r).map (Int.castRingHom ℝ) * A).trace

private theorem proper (r : Reference) :
    (rotation r).transpose * rotation r = 1 ∧ (rotation r).det = 1 := by
  rcases r with ⟨odd, shift, s, t⟩
  cases odd <;> fin_cases shift <;> cases s <;> cases t <;>
    rw [Matrix.det_fin_three] <;> decide +kernel


def signedRows (p : Axis → Axis) (s : Axis → Bool) : Matrix Axis Axis ℤ :=
  fun i j => if j = p i then sign (s i) else 0

/-- The labeled reference set is exactly the 24 proper signed axis permutations. -/
theorem signed_axis_references :
    (∀ r : Reference, (rotation r).transpose * rotation r = 1 ∧ (rotation r).det = 1) ∧
    Function.Injective rotation ∧
    (∀ (p : Axis → Axis) (s : Axis → Bool), Function.Injective p →
      (signedRows p s).det = 1 → ∃ r : Reference, rotation r = signedRows p s) := by
  refine ⟨proper, ?_, ?_⟩
  · change ∀ (a b : Reference), rotation a = rotation b → a = b
    decide +kernel
  · classical
    suffices h : ∀ p s, (∀ i j, p i = p j → i = j) →
        (signedRows p s).det = 1 → ∃ r : Reference, rotation r = signedRows p s from h
    simp_rw [Matrix.det_fin_three]
    decide +kernel

private theorem panel_gram_int (odd : Bool) (j k : Position) :
    ∑ r : Panel, coefficient (odd, r) j * coefficient (odd, r) k =
      if j = k then 4 else 0 := by
  rcases j with ⟨a, b⟩
  rcases k with ⟨c, d⟩
  cases odd <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    decide +kernel

private theorem panel_row_products (odd : Bool) (a b : Panel) :
    ∑ j : Position, coefficient (odd, a) j * coefficient (odd, b) j =
      if a = b then 3 else if a.1 = b.1 then -1 else 0 := by
  rcases a with ⟨a, s, t⟩
  rcases b with ⟨b, u, v⟩
  cases odd <;> fin_cases a <;> fin_cases b <;>
    cases s <;> cases t <;> cases u <;> cases v <;> decide +kernel

private theorem readout_sum (r : Reference) (A : Matrix Axis Axis ℝ) :
    readout r A = ∑ j : Position, (coefficient r j : ℝ) * A j.1 j.2 := by
  simp only [readout, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    rotation, Int.coe_castRingHom, Fintype.sum_prod_type_right]

private theorem panel_gram (odd : Bool) (j k : Position) :
    ∑ r : Panel, (coefficient (odd, r) j : ℝ) * (coefficient (odd, r) k : ℝ) =
      if j = k then 4 else 0 := by
  have h := congrArg (fun x : ℤ => (x : ℝ)) (panel_gram_int odd j k)
  split_ifs at h ⊢ <;> push_cast at h <;> exact h


private theorem recover_coordinate (odd : Bool) (A : Matrix Axis Axis ℝ) (j : Position) :
    ∑ r : Panel, (coefficient (odd, r) j : ℝ) * readout (odd, r) A =
      4 * A j.1 j.2 := by
  simp_rw [readout_sum, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, panel_gram]
  simp [ite_mul]

/-- Both parity panels give the same explicit reconstruction of the entire tangent map. -/
theorem reconstruct (odd : Bool) (A : Matrix Axis Axis ℝ) :
    A = (1 / 4 : ℝ) • ∑ r : Panel,
      readout (odd, r) A • ((rotation (odd, r)).transpose.map (Int.castRingHom ℝ)) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.transpose_apply,
    Matrix.map_apply, Int.coe_castRingHom, rotation]
  simp_rw [mul_comm (readout (odd, _ ) A)]
  rw [recover_coordinate odd A (i, j)]
  ring

/-- Each of the parity panels has frame operator four times the identity. -/
theorem panel_energy (odd : Bool) (A B : Matrix Axis Axis ℝ) :
    ∑ r : Panel, readout (odd, r) A * readout (odd, r) B =
      4 * ∑ j : Position, A j.1 j.2 * B j.1 j.2 := by
  calc
    _ = ∑ j : Position, (∑ r : Panel, (coefficient (odd, r) j : ℝ) *
          readout (odd, r) A) * B j.1 j.2 := by
      simp_rw [readout_sum _ B, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by
      simp_rw [recover_coordinate, mul_assoc, Finset.mul_sum]


def gram (w : Reference → ℝ) (j k : Position) : ℝ :=
  ∑ r, w r * ((coefficient r j : ℝ) * (coefficient r k : ℝ))

private theorem cross_coeff (odd : Bool) (shift i j : Axis) (h : i ≠ j) (r : Reference) :
    coefficient r (column odd shift i, i) * coefficient r (column odd shift j, j) =
      if r.1 = odd ∧ r.2.1 = shift then rowSign odd r.2.2 i * rowSign odd r.2.2 j else 0 := by
  rcases r with ⟨parity, offset, s, t⟩
  cases odd <;> cases parity <;> fin_cases shift <;> fin_cases offset <;>
    fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    first | contradiction | decide +kernel

private theorem cross_sum (w : Reference → ℝ) (odd : Bool) (shift i j : Axis)
    (h : i ≠ j) :
    gram w (column odd shift i, i) (column odd shift j, j) =
      ∑ s : Signs, w (odd, shift, s) *
        ((rowSign odd s i : ℝ) * (rowSign odd s j : ℝ)) := by
  have term (r : Reference) :
      (coefficient r (column odd shift i, i) : ℝ) * (coefficient r (column odd shift j, j) : ℝ) =
        if r.1 = odd ∧ r.2.1 = shift then (rowSign odd r.2.2 i : ℝ) *
          (rowSign odd r.2.2 j : ℝ) else 0 := by
    have h' := congrArg (fun x : ℤ => (x : ℝ)) (cross_coeff odd shift i j h r)
    split_ifs at h' ⊢ <;> push_cast at h' <;> exact h'
  simp_rw [gram, term, mul_ite, mul_zero, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.sum_univ_three]
  cases odd <;> fin_cases shift <;> simp

private theorem equal_sign_weights (w : Reference → ℝ) (odd : Bool) (shift : Axis)
    (h : ∀ j k, gram w j k = if j = k then 1 / 3 else 0) (s : Signs) :
    w (odd, shift, s) = w (odd, shift, false, false) := by
  have cross (i j : Axis) (hne : i ≠ j) :
      ∑ t : Signs, w (odd, shift, t) * ((rowSign odd t i : ℝ) * (rowSign odd t j : ℝ)) = 0 := by
    rw [← cross_sum w odd shift i j hne, h, ite_eq_right]
    intro heq
    exact hne (congrArg Prod.snd heq)
  have h01 := cross 0 1 (by decide)
  have h02 := cross 0 2 (by decide)
  have h12 := cross 1 2 (by decide)
  rcases s with ⟨s, t⟩
  cases odd <;> cases s <;> cases t <;>
    simp [Fintype.sum_prod_type, rowSign, sign] at h01 h02 h12 <;>
    linarith


private def intersection (even odd : Axis) : Position :=
  let i := (odd - even) + (odd - even)
  (column false even i, i)

private theorem intersection_coeff (even odd : Axis) (r : Reference) :
    coefficient r (intersection even odd) * coefficient r (intersection even odd) =
      if r.2.1 = (if r.1 then odd else even) then 1 else 0 := by
  rcases r with ⟨parity, offset, s, t⟩
  cases parity <;> fin_cases even <;> fin_cases odd <;> fin_cases offset <;>
    cases s <;> cases t <;> decide +kernel

private theorem intersection_sum (w : Reference → ℝ) (even odd : Axis) :
    gram w (intersection even odd) (intersection even odd) =
      (∑ s : Signs, w (false, even, s)) + ∑ s : Signs, w (true, odd, s) := by
  have term (r : Reference) :
      (coefficient r (intersection even odd) : ℝ) * (coefficient r (intersection even odd) : ℝ) =
        if r.2.1 = (if r.1 then odd else even) then 1 else 0 := by
    have h := congrArg (fun x : ℤ => (x : ℝ)) (intersection_coeff even odd r)
    split_ifs at h ⊢ <;> push_cast at h <;> exact h
  have keep (parity : Bool) (shift : Axis) :
      (∑ i : Axis, ∑ s : Signs, if i = shift then w (parity, i, s) else 0) =
        ∑ s : Signs, w (parity, shift, s) := by
    rw [Finset.sum_eq_single shift]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  unfold gram
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [term, mul_ite, mul_zero, mul_one]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [ite_true, Bool.false_eq_true, ite_false, keep]
  exact add_comm _ _

/-- The nonnegative isotropic weights comprise the segment between the two parity uniforms. -/
private theorem isotropic_weights (w : Reference → ℝ) (hw : ∀ r, 0 ≤ w r) :
    (∀ j k, gram w j k = if j = k then 1 / 3 else 0) ↔
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
        ∀ r, w r = if r.1 then (1 - α) / 12 else α / 12 := by
  constructor
  · intro h
    have block (parity : Bool) (shift : Axis) :
        (∑ s : Signs, w (parity, shift, s)) = 4 * w (parity, shift, false, false) := by
      simp_rw [equal_sign_weights w parity shift h]
      simp
    have diagonal (even odd : Axis) :
        4 * w (false, even, false, false) + 4 * w (true, odd, false, false) = 1 / 3 := by
      rw [← block false even, ← block true odd, ← intersection_sum w even odd, h, ite_eq_left rfl]
    let α := 12 * w (false, 0, false, false)
    refine ⟨α, mul_nonneg (by norm_num) (hw _), ?_, ?_⟩
    · have h0 := diagonal 0 0
      have h1 := hw (true, 0, false, false)
      dsimp only [α]
      linarith
    · rintro ⟨parity, shift, s⟩
      rw [equal_sign_weights w parity shift h s]
      cases parity <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · have h0 := diagonal shift 0
        have h1 := diagonal 0 0
        dsimp only [α]
        linarith
      · have h0 := diagonal 0 shift
        dsimp only [α]
        linarith
  · rintro ⟨α, _, _, hα⟩ j k
    unfold gram
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [hα]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← Finset.mul_sum, ← Finset.mul_sum, panel_gram, panel_gram]
    split_ifs <;> ring


def normSquared (A : Matrix Axis Axis ℝ) : ℝ :=
  ∑ j : Position, A j.1 j.2 ^ 2

private def pairTerm (w : Reference → ℝ) (A B : Matrix Axis Axis ℝ) : ℝ :=
  ∑ r, w r * (readout r A * readout r B)

private theorem pairTerm_gram (w : Reference → ℝ) (A B : Matrix Axis Axis ℝ) :
    pairTerm w A B =
      ∑ j : Position, ∑ k : Position, gram w j k * (A j.1 j.2 * B k.1 k.2) := by
  unfold pairTerm gram
  calc
    _ = ∑ r : Reference, ∑ j : Position, ∑ k : Position,
        (w r * ((coefficient r j : ℝ) * (coefficient r k : ℝ))) * (A j.1 j.2 * B k.1 k.2) := by
      simp only [readout_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]

private theorem gram_iff_energy (w : Reference → ℝ) :
    (∀ j k, gram w j k = if j = k then 1 / 3 else 0) ↔
      ∀ A, (∑ r, w r * readout r A ^ 2) = normSquared A / 3 := by
  have expand (A B : Matrix Axis Axis ℝ) :
      (∑ j : Position, ∑ k : Position,
        (if j = k then (1 / 3 : ℝ) else 0) * (A j.1 j.2 * B k.1 k.2)) =
          (∑ j : Position, A j.1 j.2 * B j.1 j.2) / 3 := by
    simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  constructor
  · intro h A
    simpa only [pairTerm, normSquared, pow_two] using
      (pairTerm_gram w A A).trans (by simp_rw [h]; exact expand A A)
  · intro h j k
    let unit (p : Position) : Matrix Axis Axis ℝ := fun i l => if (i, l) = p then 1 else 0
    have bilinear (A B : Matrix Axis Axis ℝ) :
        pairTerm w A B = (∑ n : Position, A n.1 n.2 * B n.1 n.2) / 3 := by
      have add_read (r : Reference) : readout r (A + B) = readout r A + readout r B := by
        simp_rw [readout_sum, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      have lhs : (∑ r, w r * readout r (A + B) ^ 2) =
          (∑ r, w r * readout r A ^ 2) + 2 * pairTerm w A B +
            (∑ r, w r * readout r B ^ 2) := by
        unfold pairTerm
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        rw [add_read]
        ring
      have rhs : normSquared (A + B) = normSquared A +
          2 * (∑ n : Position, A n.1 n.2 * B n.1 n.2) + normSquared B := by
        unfold normSquared
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n _
        simp only [Matrix.add_apply]
        ring
      have energy := h (A + B)
      rw [lhs, rhs, h A, h B] at energy
      linarith only [energy]
    have eval (p n : Position) : unit p n.1 n.2 = if n = p then 1 else 0 := by
      cases n
      rfl
    have hcoefficient : pairTerm w (unit j) (unit k) = gram w j k := by
      rw [pairTerm_gram]
      simp only [eval, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hcoefficient, bilinear]
    simp only [eval, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs <;> norm_num

/-- Isotropy of the actual trace measurement on all real responses classifies the weights. -/
theorem trace_energy_iff (w : Reference → ℝ) (hw : ∀ r, 0 ≤ w r) :
    (∀ A, (∑ r, w r * readout r A ^ 2) = normSquared A / 3) ↔
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
        ∀ r, w r = if r.1 then (1 - α) / 12 else α / 12 :=
  (gram_iff_energy w).symm.trans (isotropic_weights w hw)


private def parityPanel (odd : Bool) : Finset Reference :=
  Finset.univ.map ⟨Prod.mk odd, fun _ _ h => congrArg Prod.snd h⟩

private theorem mem_parityPanel (odd : Bool) (r : Reference) :
    r ∈ parityPanel odd ↔ r.1 = odd := by
  unfold parityPanel
  rw [Finset.mem_map]
  change (∃ a : Panel, a ∈ Finset.univ ∧ (odd, a) = r) ↔ r.1 = odd
  constructor
  · rintro ⟨a, _, heq⟩
    exact (congrArg Prod.fst heq).symm
  · intro heq
    exact ⟨r.2, Finset.mem_univ _, Prod.ext heq.symm rfl⟩

private theorem parityPanel_card (odd : Bool) : (parityPanel odd).card = 12 := by
  rw [parityPanel, Finset.card_map]
  decide +kernel

noncomputable def supportSize (w : Reference → ℝ) : ℕ := (Finset.univ.filter fun r => w r ≠ 0).card

theorem twelve_references :
    (∀ w : Reference → ℝ, (∀ r, 0 ≤ w r) →
      (∀ A, (∑ r, w r * readout r A ^ 2) = normSquared A / 3) →
      12 ≤ supportSize w) ∧
    ∃ w : Reference → ℝ, (∀ r, 0 ≤ w r) ∧
      (∀ A, (∑ r, w r * readout r A ^ 2) = normSquared A / 3) ∧ supportSize w = 12 := by
  classical
  constructor
  · intro w hw h
    obtain ⟨α, _, _, formula⟩ := (trace_energy_iff w hw).mp h
    have panel (p : Bool) (hp : (if p then (1 - α) / 12 else α / 12) ≠ 0) :
        12 ≤ supportSize w := by
      rw [← parityPanel_card p]
      apply Finset.card_le_card
      intro r hr
      have eq := (mem_parityPanel p r).mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [formula, eq]; exact hp⟩
    by_cases hα : α = 0
    · exact panel true (by simp [hα])
    · exact panel false (by simp [hα])
  · let w (r : Reference) : ℝ := if r.1 then 0 else 1 / 12
    have hw : ∀ r, 0 ≤ w r := by intro r; simp only [w]; split_ifs <;> norm_num
    refine ⟨w, hw, (trace_energy_iff w hw).mpr ⟨1, by norm_num, le_rfl, ?_⟩, ?_⟩
    · intro r
      simp [w]
    · unfold supportSize
      rw [show (Finset.univ.filter fun r => w r ≠ 0) = parityPanel false by
        ext r
        rw [Finset.mem_filter, mem_parityPanel]
        cases r with
        | mk b s => cases b <;> norm_num [w]]
      exact parityPanel_card false


def dual (odd : Bool) (r : Panel) : Matrix Axis Axis ℝ :=
  (rotation (odd, r)).transpose.map (Int.castRingHom ℝ)

private theorem readout_dual (odd : Bool) (a b : Panel) :
    readout (odd, a) (dual odd b) = if a = b then 3 else if a.1 = b.1 then -1 else 0 := by
  rw [readout_sum]
  change (∑ j : Position, (coefficient (odd, a) j : ℝ) * (coefficient (odd, b) j : ℝ)) = _
  have h := congrArg (fun x : ℤ => (x : ℝ)) (panel_row_products odd a b)
  split_ifs at h ⊢ <;> push_cast at h <;> exact h

private theorem normSquared_dual (odd : Bool) (r : Panel) : normSquared (dual odd r) = 3 := by
  calc
    normSquared (dual odd r) = readout (odd, r) (dual odd r) := by
      rw [readout_sum]
      unfold normSquared
      apply Finset.sum_congr rfl
      rintro ⟨i, j⟩ _
      simp only [dual, rotation, Matrix.map_apply, Matrix.transpose_apply, Int.coe_castRingHom, pow_two]
    _ = 3 := by rw [readout_dual, ite_eq_left rfl]

def remainingEnergy (odd : Bool) (dropped : Finset Panel) (A : Matrix Axis Axis ℝ) : ℝ :=
  ∑ r ∈ Finset.univ \ dropped, readout (odd, r) A ^ 2

private theorem one_loss_energy (odd : Bool) (r : Panel) (A : Matrix Axis Axis ℝ) :
    remainingEnergy odd {r} A = 4 * normSquared A - readout (odd, r) A ^ 2 := by
  have h := Finset.sum_erase_add (s := (Finset.univ : Finset Panel))
    (f := fun a => readout (odd, a) A ^ 2) (Finset.mem_univ r)
  rw [show (∑ a : Panel, readout (odd, a) A ^ 2) = 4 * normSquared A by
    simpa only [pow_two, normSquared] using panel_energy odd A A] at h
  simpa [remainingEnergy, Finset.sdiff_singleton_eq_erase] using eq_sub_of_add_eq h

/-- The remaining analysis map after losing one reading has squared gains 1 and 4 at its extrema. -/
theorem one_erasure_sharp (odd : Bool) (r : Panel) :
    (∀ A, normSquared A ≤ remainingEnergy odd {r} A ∧
      remainingEnergy odd {r} A ≤ 4 * normSquared A) ∧
    (∃ A, A ≠ 0 ∧ remainingEnergy odd {r} A = normSquared A) ∧
    (∃ A, A ≠ 0 ∧ remainingEnergy odd {r} A = 4 * normSquared A) := by
  have dual_nonzero (a : Panel) : dual odd a ≠ 0 := by
    intro heq
    have h := normSquared_dual odd a
    rw [heq] at h
    norm_num [normSquared] at h
  refine ⟨?_, ⟨dual odd r, dual_nonzero r, ?_⟩, ?_⟩
  · intro A
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset Position) (fun j => (coefficient (odd, r) j : ℝ))
      (fun j => A j.1 j.2)
    change _ ≤ normSquared (dual odd r) * normSquared A at h
    rw [normSquared_dual, ← readout_sum] at h
    rw [one_loss_energy]
    constructor <;> linarith only [h, sq_nonneg (readout (odd, r) A)]
  · rw [one_loss_energy, readout_dual, normSquared_dual, ite_eq_left rfl]
    norm_num
  · let a : Panel := (r.1 + 1, r.2)
    have hne : r.1 ≠ a.1 := by
      have h : ∀ i : Axis, i ≠ i + 1 := by decide +kernel
      exact h r.1
    have hne' : r ≠ a := fun h => hne (congrArg Prod.fst h)
    refine ⟨dual odd a, dual_nonzero a, ?_⟩
    rw [one_loss_energy, readout_dual, ite_eq_right hne', ite_eq_right hne]
    ring


private theorem readout_add (r : Reference) (A B : Matrix Axis Axis ℝ) :
    readout r (A + B) = readout r A + readout r B := by
  simp_rw [readout_sum, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private theorem readout_sub (r : Reference) (A B : Matrix Axis Axis ℝ) :
    readout r (A - B) = readout r A - readout r B := by
  simp_rw [readout_sum, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem readout_smul (r : Reference) (c : ℝ) (A : Matrix Axis Axis ℝ) :
    readout r (c • A) = c * readout r A := by
  simp_rw [readout_sum, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]

private theorem two_term_reconstruction (odd : Bool) (a b : Panel) (hab : a ≠ b)
    (A : Matrix Axis Axis ℝ)
    (survival : ∀ r, r ≠ a → r ≠ b → readout (odd, r) A = 0) :
    A = (1 / 4 : ℝ) • (readout (odd, a) A • dual odd a + readout (odd, b) A • dual odd b) := by
  have hb : b ∈ (Finset.univ : Finset Panel).erase a := by
    exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  let term (r : Panel) := readout (odd, r) A • dual odd r
  have sum0 : ∑ r ∈ ((Finset.univ : Finset Panel).erase a).erase b, term r = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hb' := Finset.mem_erase.mp hr
    have ha' := Finset.mem_erase.mp hb'.2
    simp only [term, survival r ha'.1 hb'.1, zero_smul]
  calc
    A = (1 / 4 : ℝ) • ∑ r, term r := reconstruct odd A
    _ = _ := by
      rw [← Finset.sum_erase_add (s := (Finset.univ : Finset Panel)) (f := term) (Finset.mem_univ a),
        ← Finset.sum_erase_add (s := (Finset.univ : Finset Panel).erase a) (f := term) hb, sum0]
      simp only [zero_add, term, add_comm]

/-- Dropping two distinct rows has a one-dimensional kernel precisely for one unsigned support. -/
theorem two_erasure_kernel (odd : Bool) (a b : Panel) (hab : a ≠ b) :
    (a.1 = b.1 → dual odd a - dual odd b ≠ 0) ∧
    ∀ A : Matrix Axis Axis ℝ,
      (∀ r, r ≠ a → r ≠ b → readout (odd, r) A = 0) ↔
        if a.1 = b.1 then ∃ c : ℝ, A = c • (dual odd a - dual odd b) else A = 0 := by
  have cross (h : a.1 = b.1) :
      readout (odd, a) (dual odd b) = -1 ∧ readout (odd, b) (dual odd a) = -1 := by
    constructor
    · rw [readout_dual, ite_eq_right hab, ite_eq_left h]
    · rw [readout_dual, ite_eq_right hab.symm, ite_eq_left h.symm]
  constructor
  · intro hs hzero
    have h := congrArg (readout (odd, a)) hzero
    rw [readout_sub, (cross hs).1, readout_dual, ite_eq_left rfl] at h
    norm_num [readout] at h
  · intro A
    constructor
    · intro hz
      have e := two_term_reconstruction odd a b hab A hz
      have ea := congrArg (readout (odd, a)) e
      have eb := congrArg (readout (odd, b)) e
      by_cases hs : a.1 = b.1
      · rw [ite_eq_left hs]
        rw [readout_smul, readout_add, readout_smul, readout_smul, (cross hs).1,
          readout_dual, ite_eq_left rfl] at ea
        have rel : readout (odd, b) A = -readout (odd, a) A := by linarith only [ea]
        refine ⟨(1 / 4 : ℝ) * readout (odd, a) A, ?_⟩
        calc
          A = _ := e
          _ = _ := by rw [rel, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_smul]
      · rw [ite_eq_right hs]
        have zero1 : readout (odd, a) A = 0 := by
          simp only [readout_smul, readout_add, readout_dual, ite_eq_right hab, ite_eq_right hs,
            ite_true] at ea
          linarith only [ea]
        have zero2 : readout (odd, b) A = 0 := by
          simp only [readout_smul, readout_add, readout_dual, ite_eq_right hab.symm,
            ite_eq_right (Ne.symm hs), ite_true] at eb
          linarith only [eb]
        simpa only [zero1, zero2, zero_smul, add_zero, smul_zero] using e
    · by_cases hs : a.1 = b.1
      · rw [ite_eq_left hs]
        rintro ⟨c, rfl⟩ r hra hrb
        simp only [readout_smul, readout_sub, readout_dual, ite_eq_right hra,
          ite_eq_right hrb, hs, sub_self, mul_zero]
      · rw [ite_eq_right hs]
        rintro rfl r _ _
        simp [readout]

end D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame
