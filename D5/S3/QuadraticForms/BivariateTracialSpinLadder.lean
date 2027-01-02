/- GID: D5/S3/QuadraticForms/BivariateTracialSpinLadder
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/BivariateTracialSpinLadder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Real matrix spin commutator ladder, exact lowering norms, and highest weight dimension bound. -/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

open Matrix
open scoped BigOperators
noncomputable section
set_option autoImplicit false

namespace D5.S3.QuadraticForms.BivariateTracialSpinLadder

variable {n : Type*} [Fintype n]

/-- Actual commutator of two matrices. -/
def bracket (A B : Matrix n n ℝ) : Matrix n n ℝ := A * B - B * A

/-- The real raising operator of a symmetric spin pair. -/
def raising (A B : Matrix n n ℝ) : Matrix n n ℝ := B + bracket A B

lemma raising_transpose (A B : Matrix n n ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B) :
    (raising A B)ᵀ = B - bracket A B := by
  simp only [raising, bracket, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_mul, hA, hB]
  abel

lemma bracket_raising (A B : Matrix n n ℝ)
    (h : bracket A (bracket A B) = B) :
    bracket A (raising A B) = raising A B := by
  classical
  calc
    bracket A (raising A B) = bracket A B + bracket A (bracket A B) := by
      unfold raising bracket
      noncomm_ring
    _ = raising A B := by rw [h, raising, add_comm]

lemma bracket_lowering (A B : Matrix n n ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : bracket A (bracket A B) = B) :
    bracket A (raising A B)ᵀ = -(raising A B)ᵀ := by
  classical
  rw [raising_transpose A B hA hB]
  calc
    bracket A (B - bracket A B) = bracket A B - bracket A (bracket A B) := by
      unfold bracket
      noncomm_ring
    _ = -(B - bracket A B) := by rw [h]; abel

lemma bracket_raising_lowering (A B : Matrix n n ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : bracket B (bracket B A) = A) :
    bracket (raising A B) (raising A B)ᵀ = A + A := by
  classical
  rw [raising_transpose A B hA hB]
  calc
    bracket (raising A B) (B - bracket A B) =
        bracket B (bracket B A) + bracket B (bracket B A) := by
      unfold raising bracket
      noncomm_ring
    _ = A + A := by rw [h]

/-- Repeated lowering by the actual transpose of the raising matrix. -/
def chain (L : Matrix n n ℝ) (v : n → ℝ) : ℕ → (n → ℝ)
  | 0 => v
  | k + 1 => Lᵀ *ᵥ chain L v k

@[simp] lemma chain_zero (L : Matrix n n ℝ) (v : n → ℝ) : chain L v 0 = v := rfl

@[simp] lemma chain_succ (L : Matrix n n ℝ) (v : n → ℝ) (k : ℕ) :
    chain L v (k+1) = Lᵀ *ᵥ chain L v k := rfl

/-- Lowering an eigenvector shifts its eigenvalue by minus one. -/
theorem chain_eigen (A L : Matrix n n ℝ) (v : n → ℝ) (a : ℝ)
    (h : bracket A Lᵀ = -Lᵀ) (hv : A *ᵥ v = a • v) (k : ℕ) :
    A *ᵥ chain L v k = (a - (k : ℝ)) • chain L v k := by
  have hc : A * Lᵀ = Lᵀ * A - Lᵀ := by
    unfold bracket at h
    have h' := congrArg (fun P : Matrix n n ℝ => P + Lᵀ * A) h
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h'
  induction k with
  | zero => simpa using hv
  | succ k ih =>
      rw [chain_succ, mulVec_mulVec, hc, sub_mulVec, ← mulVec_mulVec, ih, mulVec_smul]
      ext i
      simp [Pi.smul_apply, Nat.cast_succ]
      ring

/-- Raising after lowering gives the exact highest-weight coefficient. -/
theorem chain_raise (A L : Matrix n n ℝ) (v : n → ℝ) (a : ℝ)
    (hminus : bracket A Lᵀ = -Lᵀ) (hbr : bracket L Lᵀ = A+A)
    (hv : A *ᵥ v = a • v) (htop : L *ᵥ v = 0) (k : ℕ) :
    L *ᵥ chain L v (k+1) = (((k:ℝ)+1) * (2*a-(k:ℝ))) • chain L v k := by
  have hc : L * Lᵀ = Lᵀ * L + A + A := by
    unfold bracket at hbr
    have h' := congrArg (fun P : Matrix n n ℝ => P + Lᵀ * L) hbr
    simpa [add_assoc, add_comm, add_left_comm] using h'
  induction k with
  | zero =>
      rw [chain_succ, chain_zero, mulVec_mulVec, hc, add_mulVec, add_mulVec,
        ← mulVec_mulVec, htop, mulVec_zero, hv]
      ext i
      simp [Pi.smul_apply]
      ring
  | succ k ih =>
      conv_lhs => rw [chain_succ, mulVec_mulVec, hc, add_mulVec, add_mulVec, ← mulVec_mulVec]
      rw [ih, mulVec_smul, chain_eigen A L v a hminus hv (k+1)]
      rw [← chain_succ L v k]
      ext i
      simp [Pi.smul_apply, Nat.cast_succ]
      ring

/-- Squared Euclidean norm of a lowered vector, with its exact coefficient. -/
theorem chain_norm_sq (A L : Matrix n n ℝ) (v : n → ℝ) (a : ℝ)
    (hminus : bracket A Lᵀ = -Lᵀ) (hbr : bracket L Lᵀ = A+A)
    (hv : A *ᵥ v = a • v) (htop : L *ᵥ v = 0) (k : ℕ) :
    dotProduct (chain L v (k+1)) (chain L v (k+1)) =
      (((k:ℝ)+1) * (2*a-(k:ℝ))) * dotProduct (chain L v k) (chain L v k) := by
  calc
    _ = dotProduct (chain L v k) (L *ᵥ chain L v (k+1)) := by
      rw [show chain L v (k+1) = Lᵀ *ᵥ chain L v k from rfl]
      exact Matrix.dotProduct_transpose_mulVec L _ _
    _ = _ := by rw [chain_raise A L v a hminus hbr hv htop k, dotProduct_smul]; rfl

/-- The chain must terminate at or before the actual matrix dimension. -/
theorem chain_zero_by_dimension (A L : Matrix n n ℝ) (v : n → ℝ) (a : ℝ)
    (hminus : bracket A Lᵀ = -Lᵀ) (hv : A *ᵥ v = a • v) :
    ∃ k ≤ Fintype.card n, chain L v k = 0 := by
  classical
  by_contra h
  push Not at h
  let μ : Fin (Fintype.card n + 1) → ℝ := fun i => a - (i.val : ℝ)
  let u : Fin (Fintype.card n + 1) → n → ℝ := fun i => chain L v i.val
  have hi : Function.Injective μ := by
    intro i j hij
    have hval : (i.val : ℝ) = (j.val : ℝ) := by
      change a - (i.val : ℝ) = a - (j.val : ℝ) at hij
      linarith
    apply Fin.ext
    exact_mod_cast hval
  let f : Module.End ℝ (n → ℝ) := A.mulVecLin
  have he : ∀ i, Module.End.HasEigenvector f (μ i) (u i) := by
    intro i
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · exact chain_eigen A L v a hminus hv i.val
    · exact h i.val (Nat.le_of_lt_succ i.isLt)
  have hli := Module.End.eigenvectors_linearIndependent' f μ hi u he
  have hdim := hli.fintype_card_le_finrank
  simp at hdim

/-- An actual nonzero highest weight yields a positive integer ladder length at most
the matrix dimension, and the highest eigenvalue is half of length minus one. -/
theorem highest_weight (A L : Matrix n n ℝ) (v : n → ℝ) (a : ℝ)
    (hminus : bracket A Lᵀ = -Lᵀ) (hbr : bracket L Lᵀ = A+A)
    (hv : A *ᵥ v = a • v) (hn : v ≠ 0) (htop : L *ᵥ v = 0) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card n ∧
      2*a = (d:ℝ)-1 ∧ chain L v d = 0 ∧ ∀ k < d, chain L v k ≠ 0 := by
  classical
  obtain ⟨k,hk,hzero⟩ := chain_zero_by_dimension A L v a hminus hv
  let h : ∃ t, chain L v t = 0 := ⟨k,hzero⟩
  let d := Nat.find h
  have hd : chain L v d = 0 := Nat.find_spec h
  have hmin : ∀ i < d, chain L v i ≠ 0 := fun i hi => Nat.find_min h hi
  have hdle : d ≤ Fintype.card n := (Nat.find_min' h hzero).trans hk
  have hdpos : 0 < d := by
    refine Nat.pos_of_ne_zero ?_
    intro hz
    apply hn
    simpa [hz] using hd
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
  have hr := chain_norm_sq A L v a hminus hbr hv htop t
  have ht' : d = t+1 := ht
  rw [← ht', hd, dotProduct_zero] at hr
  have hp : dotProduct (chain L v t) (chain L v t) ≠ 0 := by
    intro hz
    apply hmin t (by omega)
    exact dotProduct_self_eq_zero.mp hz
  have hc : ((t:ℝ)+1) * (2*a-(t:ℝ)) = 0 := (mul_eq_zero.mp hr.symm).resolve_right hp
  have htpos : (t:ℝ)+1 ≠ 0 := by positivity
  have ha := (mul_eq_zero.mp hc).resolve_left htpos
  refine ⟨d,hdpos,hdle,?_,hd,hmin⟩
  rw [ht', Nat.cast_add, Nat.cast_one]
  linarith

/-- Every nonzero eigenvector raises to a nonzero highest-weight vector after
finitely many actual matrix steps. -/
theorem raises_to_top (A L : Matrix n n ℝ) (v : n → ℝ) (a : ℝ)
    (hplus : bracket A L = L) (hv : A *ᵥ v = a • v) (hn : v ≠ 0) :
    ∃ t : ℕ, ∃ w : n → ℝ, w ≠ 0 ∧ L *ᵥ w = 0 ∧
      A *ᵥ w = (a + (t:ℝ)) • w := by
  classical
  let P := Lᵀ
  have hminus : bracket (-A) Pᵀ = -Pᵀ := by
    dsimp [P]
    rw [transpose_transpose]
    calc
      bracket (-A) L = - bracket A L := by unfold bracket; noncomm_ring
      _ = -L := by rw [hplus]
  have hvneg : (-A) *ᵥ v = (-a) • v := by rw [neg_mulVec, hv, neg_smul]
  obtain ⟨k,hk,hzero⟩ := chain_zero_by_dimension (-A) P v (-a) hminus hvneg
  let h : ∃ t : ℕ, chain P v t = 0 := ⟨k,hzero⟩
  let d := Nat.find h
  have hd : chain P v d = 0 := Nat.find_spec h
  have hmin : ∀ i < d, chain P v i ≠ 0 := fun i hi => Nat.find_min h hi
  have hdpos : d ≠ 0 := by
    intro hz
    apply hn
    simpa [hz] using hd
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hdpos
  let w := chain P v t
  have hwn : w ≠ 0 := hmin t (by omega)
  have hwtop : L *ᵥ w = 0 := by
    have hh : chain P v (t+1) = 0 := by simpa [ht] using hd
    simpa [P,w] using hh
  have he := chain_eigen (-A) P v (-a) hminus hvneg t
  change (-A) *ᵥ w = (-a-(t:ℝ)) • w at he
  rw [neg_mulVec] at he
  refine ⟨t,w,hwn,hwtop,?_⟩
  ext i
  have he_i := congrFun he i
  simp [Pi.neg_apply, Pi.smul_apply] at he_i ⊢
  nlinarith

/-- Upper bound on every eigenvalue from the actual finite highest-weight chain. -/
theorem eigenvalue_upper (A L : Matrix n n ℝ) (v : n → ℝ) (a : ℝ)
    (hplus : bracket A L = L) (hminus : bracket A Lᵀ = -Lᵀ)
    (hbr : bracket L Lᵀ = A+A) (hv : A *ᵥ v = a • v) (hn : v ≠ 0) :
    2*a ≤ (Fintype.card n : ℝ)-1 := by
  obtain ⟨t,w,hwn,hwt,hwe⟩ := raises_to_top A L v a hplus hv hn
  obtain ⟨d,hdpos,hdle,ha,hzero,hmin⟩ :=
    highest_weight A L w (a+(t:ℝ)) hminus hbr hwe hwn hwt
  have hd : (d:ℝ) ≤ (Fintype.card n:ℝ) := by exact_mod_cast hdle
  have ht : 0 ≤ (t:ℝ) := by positivity
  linarith

/-- Both spectral endpoints of a real spin ladder lie inside the dimension bound. -/
theorem eigenvalue_abs_bound (A L : Matrix n n ℝ) (v : n → ℝ) (a : ℝ)
    (hplus : bracket A L = L) (hminus : bracket A Lᵀ = -Lᵀ)
    (hbr : bracket L Lᵀ = A+A) (hv : A *ᵥ v = a • v) (hn : v ≠ 0) :
    2*|a| ≤ (Fintype.card n : ℝ)-1 := by
  classical
  have hu := eigenvalue_upper A L v a hplus hminus hbr hv hn
  have hplus' : bracket (-A) Lᵀ = Lᵀ := by
    calc
      bracket (-A) Lᵀ = -bracket A Lᵀ := by unfold bracket; noncomm_ring
      _ = Lᵀ := by rw [hminus, neg_neg]
  have hminus' : bracket (-A) (Lᵀ)ᵀ = -(Lᵀ)ᵀ := by
    rw [transpose_transpose]
    calc
      bracket (-A) L = -bracket A L := by unfold bracket; noncomm_ring
      _ = -L := by rw [hplus]
  have hbr' : bracket Lᵀ (Lᵀ)ᵀ = -A + -A := by
    rw [transpose_transpose]
    calc
      bracket Lᵀ L = -bracket L Lᵀ := by unfold bracket; noncomm_ring
      _ = -A + -A := by rw [hbr, neg_add]
  have hv' : (-A) *ᵥ v = (-a) • v := by rw [neg_mulVec,hv,neg_smul]
  have hl := eigenvalue_upper (-A) Lᵀ v (-a) hplus' hminus' hbr' hv' hn
  by_cases ha : 0 ≤ a
  · simpa [abs_of_nonneg ha] using hu
  · simpa [abs_of_neg (lt_of_not_ge ha)] using hl

/-- Cubic spin relations imply the actual real highest-weight statement. -/
theorem cubic_spin_highest_weight (A B : Matrix n n ℝ) (v : n → ℝ) (a : ℝ)
    (hA : Aᵀ=A) (hB : Bᵀ=B) (hX : bracket A (bracket A B)=B)
    (hY : bracket B (bracket B A)=A)
    (hv : A *ᵥ v = a • v) (hn : v ≠ 0) (htop : raising A B *ᵥ v = 0) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card n ∧
      2*a=(d:ℝ)-1 ∧ chain (raising A B) v d=0 ∧
        ∀ k < d, chain (raising A B) v k ≠ 0 :=
  highest_weight A (raising A B) v a
    (bracket_lowering A B hA hB hX) (bracket_raising_lowering A B hA hB hY)
    hv hn htop

end D5.S3.QuadraticForms.BivariateTracialSpinLadder
