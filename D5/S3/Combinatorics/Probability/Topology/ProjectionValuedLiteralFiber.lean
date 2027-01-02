/- GID: D5/S3/Combinatorics/Probability/Topology/ProjectionValuedLiteralFiber
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/ProjectionValuedLiteralFiber
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Actual complete literal matrix pair marginals at half-height force projection-valued full flag tables into exact affine relative projection coordinates, including zero support and reverse extension. -/
import D5.S3.Combinatorics.Probability.Topology.MultigradedLiteralFiber
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.Topology.ProjectionValuedLiteralFiber
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.MultigradedLiteralFiber
noncomputable section
set_option autoImplicit false
variable {X : Fin 3 → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable {R : ∀ i j : Fin 3, X i → X j → Prop} {k r : ℕ}
variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev Mat (D : Type*) := Matrix D D ℝ

def Projection (P : Mat D) : Prop := P.transpose = P ∧ P*P=P

theorem projection_zero : Projection (0 : Mat D) := by simp [Projection]

theorem projection_complement (P : Mat D) (h : Projection P) : Projection (1-P) := by
  constructor
  · simp [Matrix.transpose_sub,h.1]
  · rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, h.2]
    abel

omit [DecidableEq D] in
theorem projection_diag_nonneg (P : Mat D) (h : Projection P) (i : D) : 0 ≤ P i i := by
  have hp := congrFun (congrFun h.2 i) i
  rw [Matrix.mul_apply] at hp
  have hs (j : D) : P j i = P i j := congrFun (congrFun h.1 i) j
  simp_rw [hs] at hp
  rw [← hp]
  exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _)

omit [DecidableEq D] in
theorem projection_diag_zero (P : Mat D) (h : Projection P)
    (hz : ∀ i, P i i = 0) : P = 0 := by
  ext i j
  have hp := congrFun (congrFun h.2 i) i
  rw [Matrix.mul_apply] at hp
  have hs (a : D) : P a i = P i a := congrFun (congrFun h.1 i) a
  simp_rw [hs] at hp
  have hr : P i j * P i j ≤ ∑ a : D, P i a * P i a :=
    Finset.single_le_sum (fun a _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [hp,hz i] at hr
  change P i j = 0
  nlinarith

def matMarginal (w : Cell X → Mat D) (e : Row X) : Mat D :=
  ∑ x : Cell X, if delete e.1 x = e.2 then w x else 0

omit [Fintype D] [DecidableEq D] in
theorem marginal_entry (w : Cell X → Mat D) (e : Row X) (a b : D) :
    matMarginal w e a b = marginal (fun x => w x a b) e.1 e.2 := by
  classical
  unfold matMarginal marginal
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

variable (C : Chart R k r)

def matGrade (u : Fin r → Mat D) (j : Fin k) : Mat D :=
  ∑ i, (C.degree j i : ℝ) • u i

def matEncode (u : Fin r → Mat D) (x : Cell X) : Mat D := by
  classical
  exact if h : Chain R x then
    if C.sign ⟨x,h⟩ then u (C.piece ⟨x,h⟩) else 1-u (C.piece ⟨x,h⟩)
    else 0

theorem matencode_projection (u : Fin r → Mat D) (hu : ∀ i, Projection (u i))
    (x : Cell X) : Projection (matEncode C u x) := by
  classical
  unfold matEncode
  split
  · split
    · exact hu _
    · exact projection_complement _ (hu _)
  · exact projection_zero

omit [Fintype D] in
theorem matencode_entry (u : Fin r → Mat D) (x : Cell X) (a b : D) :
    matEncode C u x a b = extendSupported R
      (encode C (if a=b then 1/2 else 0) (fun i => u i a b)) x := by
  classical
  by_cases hx : Chain R x
  · unfold matEncode extendSupported encode
    simp only [dite_eq_left hx]
    split <;> by_cases hab : a=b <;> simp [hab]
  · simp [matEncode,extend_supported_zero R _ x hx,hx]

private theorem zero_target (e : Row X) :
    target C 0 (fun _ => 0) e = 0 := by
  simp [target,rowSum,baseline,encode]

theorem matrix_support (m : Fin k → ℝ) (w : Cell X → Mat D)
    (hp : ∀ x, Projection (w x))
    (hm : ∀ e : Row X, matMarginal w e = target C (1/2) m e • (1 : Mat D)) :
    ∀ x, ¬ Chain R x → w x = 0 := by
  intro x hx
  apply projection_diag_zero _ (hp x)
  intro a
  have hd (e : Row X) : marginal (fun x => w x a a) e.1 e.2 = target C (1/2) m e := by
    have h := congrFun (congrFun (hm e) a) a
    rw [marginal_entry] at h
    simpa using h
  exact (zero_mask_iff_chain_support (by decide : 3 ≤ 3) R _
    (fun y => projection_diag_nonneg _ (hp y) a)).1
    (fun j y hy => (hd ⟨j,y⟩).trans (target_forbidden C _ _ ⟨j,y⟩ hy)) x hx

/-- Whole full matrix table decoding. Each entry is the actual signed chart
coordinate; no entrywise nonnegativity assumption on offdiagonal entries. -/
theorem matrix_decode (m : Fin k → ℝ) (w : Cell X → Mat D)
    (hp : ∀ x, Projection (w x))
    (hm : ∀ e : Row X, matMarginal w e = target C (1/2) m e • (1 : Mat D)) :
    ∃ u : Fin r → Mat D, (∀ i, Projection (u i)) ∧
      (∀ j, matGrade C u j = m j • (1 : Mat D)) ∧
      w = matEncode C u := by
  let u : Fin r → Mat D := fun i => w (C.pos i).val
  have hs := matrix_support C m w hp hm
  have hd (a b : D) : ∃ v : Fin r → ℝ,
      (fun x : TopCell R => w x.val a b) =
        encode C (if a=b then 1/2 else 0) v ∧
      grade C v = fun j => if a=b then m j else 0 := by
    apply decode_rows C
    intro e
    have h := congrFun (congrFun (hm e) a) b
    rw [marginal_entry,
      marginal_eq_supported_incidence R _ (fun x hx => by rw [hs x hx]; rfl)] at h
    change rowSum R (fun x : TopCell R => w x.val a b) e = _
    by_cases hab : a=b
    · simpa [hab,rowSum,rows,Matrix.one_apply] using h
    · simpa [hab,rowSum,rows,Matrix.one_apply,zero_target C] using h
  have he (a b : D) :
      (fun x : TopCell R => w x.val a b) =
        encode C (if a=b then 1/2 else 0) (fun i => u i a b) ∧
      grade C (fun i => u i a b) = fun j => if a=b then m j else 0 := by
    obtain ⟨v,hv,hg⟩ := hd a b
    have hvu : v = fun i => u i a b := by
      funext i
      have h := congrFun hv (C.pos i)
      rw [encode_pos] at h
      exact h.symm
    rw [← hvu]
    exact ⟨hv,hg⟩
  refine ⟨u,fun i => hp _,?_,?_⟩
  · intro j
    ext a b
    simp only [matGrade,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    have h := congrFun (he a b).2 j
    unfold grade at h
    simpa [Matrix.one_apply] using h
  · funext x
    ext a b
    rw [matencode_entry]
    by_cases hx : Chain R x
    · let y : TopCell R := ⟨x,hx⟩
      have h := congrFun (he a b).1 y
      exact h.trans (extend_supported_at R _ y).symm
    · rw [hs x hx,extend_supported_zero R _ x hx]
      rfl

omit [Fintype D] in
theorem matrix_encode_marginal (m : Fin k → ℝ) (u : Fin r → Mat D)
    (hg : ∀ j, matGrade C u j = m j • (1 : Mat D)) (e : Row X) :
    matMarginal (matEncode C u) e = target C (1/2) m e • (1 : Mat D) := by
  ext a b
  rw [marginal_entry]
  simp_rw [matencode_entry]
  rw [extend_supported_marginal]
  change rowSum R (encode C (if a=b then 1/2 else 0) (fun i => u i a b)) e = _
  rw [encoded_rows]
  have h : grade C (fun i => u i a b) = fun j => if a=b then m j else 0 := by
    funext j
    have hh := congrFun (congrFun (hg j) a) b
    simpa [matGrade,grade,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] using hh
  rw [h]
  by_cases hab : a=b <;> simp [hab,zero_target C]

omit [Fintype D] in
theorem matencode_pos (u : Fin r → Mat D) (i : Fin r) :
    matEncode C u (C.pos i).val = u i := by
  classical
  simp [matEncode,(C.pos i).property,C.pos_sign,C.pos_piece]

omit [Fintype D] in
theorem matencode_injective : Function.Injective (matEncode C : (Fin r → Mat D) → Cell X → Mat D) := by
  intro u v h
  funext i
  have hh := congrFun h (C.pos i).val
  simpa only [matencode_pos] using hh

/-- Existence equivalence on the actual literal full table. -/
theorem projection_fibre_iff (m : Fin k → ℝ) :
    (∃ w : Cell X → Mat D, (∀ x, Projection (w x)) ∧
      (∀ e : Row X, matMarginal w e = target C (1/2) m e • (1 : Mat D))) ↔
    ∃ u : Fin r → Mat D, (∀ i, Projection (u i)) ∧
      (∀ j, matGrade C u j = m j • (1 : Mat D)) := by
  constructor
  · rintro ⟨w,hp,hm⟩
    obtain ⟨u,hu,hg,_⟩ := matrix_decode C m w hp hm
    exact ⟨u,hu,hg⟩
  · rintro ⟨u,hu,hg⟩
    exact ⟨matEncode C u,matencode_projection C u hu,matrix_encode_marginal C m u hg⟩

omit [DecidableEq D] in
theorem projection_psd (P : Mat D) (h : Projection P) : P.PosSemidef := by
  have hs : P.conjTranspose = P := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h.1 i) j
  simpa only [hs,h.2] using Matrix.posSemidef_conjTranspose_mul_self P

omit [DecidableEq D] in
/-- The cross trace of two actual orthogonal projections is nonnegative,
without requiring them to commute. -/
theorem projection_cross_trace_nonneg (P Q : Mat D) (hP : Projection P) (hQ : Projection Q) :
    0 ≤ Matrix.trace (P*Q) := by
  have hp : P.conjTranspose = P := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP.1 i) j
  have hq : Q.conjTranspose = Q := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.1 i) j
  have h := (Matrix.posSemidef_conjTranspose_mul_self (Q*P)).trace_nonneg
  rw [Matrix.conjTranspose_mul,hp,hq] at h
  have hh : (P*Q)*(Q*P) = (P*Q)*P := by
    calc
      _ = P*(Q*Q)*P := by noncomm_ring
      _ = _ := by rw [hQ.2]
  rw [hh,Matrix.trace_mul_comm (P*Q) P,← Matrix.mul_assoc,hP.2] at h
  exact h

omit [DecidableEq D] in
theorem projection_trace_zero (P : Mat D) (hP : Projection P)
    (ht : Matrix.trace P = 0) : P = 0 := by
  apply projection_diag_zero P hP
  intro i
  have h := Finset.single_le_sum (fun j _ => projection_diag_nonneg P hP j) (Finset.mem_univ i)
  change P i i ≤ Matrix.trace P at h
  rw [ht] at h
  exact le_antisymm h (projection_diag_nonneg P hP i)

/-- A weighted unit gate annihilates the three gated projections; no
commuting hypotheses are required. -/
theorem projection_gate_zero (P Q V G : Mat D) (hP : Projection P)
    (hQ : Projection Q) (hV : Projection V) (hG : Projection G)
    (h : (2:ℝ) • (P+Q+V)+G=1) :
    P=0 ∧ Q=0 ∧ V=0 ∧ G=1 := by
  have kill (A B E : Mat D) (ha : Projection A) (hb : Projection B)
      (he : Projection E) (hg : (2:ℝ) • (A+B+E)+G=1) : A=0 := by
    have ht := congrArg (fun M : Mat D => Matrix.trace (A*M)) hg
    simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,
      smul_eq_mul,ha.2,mul_one] at ht
    have h0 := (projection_psd A ha).trace_nonneg
    have h1 := projection_cross_trace_nonneg A B ha hb
    have h2 := projection_cross_trace_nonneg A E ha he
    have h3 := projection_cross_trace_nonneg A G ha hG
    exact projection_trace_zero A ha (by linarith)
  have hp := kill P Q V hP hQ hV h
  have hq := kill Q P V hQ hP hV (by simpa [add_comm Q P] using h)
  have hv := kill V P Q hV hP hQ (by simpa [add_comm,add_left_comm,add_assoc] using h)
  exact ⟨hp,hq,hv,by simpa [hp,hq,hv] using h⟩

end
