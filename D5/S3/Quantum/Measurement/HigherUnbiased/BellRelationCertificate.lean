/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/BellRelationCertificate
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/BellRelationCertificate
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Analysis.InnerProductSpace.Symmetric, mathlib/module/Mathlib.Algebra.Order.BigOperators.Ring.Finset, mathlib/module/Mathlib.Tactic.NoncommRing]
   utility: none
   digest: Actual finite affine Bell Born-functional SOS, exact synchronization and labelled spectral constraints on reducing cyclic support, robust word transport and anchored pair operator errors. -/

import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace D5.S3.Quantum.Measurement.HigherUnbiased.BellRelationCertificate

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The literal vector relation for a finite coefficient row. -/
def relation (r : ι → ℝ) (x : ι → E) : E := ∑ e, r e • x e

/-- Total synchronization defect of the two event-vector families. -/
def syncDefect (x y : ι → E) : ℝ := ∑ e, ‖x e - y e‖ ^ 2

/-- A finite coefficient row's squared Euclidean norm. -/
def rowSquare (r : ι → ℝ) : ℝ := ∑ e, (r e)^2

/-- The Bell coefficient margin is chosen with a unit residual synchronization weight. -/
def margin (r : κ → ι → ℝ) : ℝ := 1 + (∑ s, rowSquare (r s))/2

/-- Literal linear functional of marginal and pair-event probabilities. -/
def bellLinear (r : κ → ι → ℝ) (pa pb : ι → ℝ) (pab : ι → ι → ℝ) : ℝ :=
  margin r * (∑ e, (pa e + pb e - 2 * pab e e)) +
    ∑ s, ∑ e, ∑ f, r s e * r s f * pab e f

/-- Real event-vector Bell functional, using their actual cross inner products. -/
def bellVector (r : κ → ι → ℝ) (x y : ι → E) : ℝ :=
  bellLinear r (fun e => ‖x e‖^2) (fun e => ‖y e‖^2) (fun e f => ⟪x e, y f⟫)

theorem relation_sub (r : ι → ℝ) (x y : ι → E) :
    relation r (fun e => x e-y e)=relation r x-relation r y := by
  simp only [relation,smul_sub,Finset.sum_sub_distrib]

theorem weighted_cauchy (r : ι → ℝ) (x : ι → E) :
    ‖relation r x‖^2 ≤ rowSquare r * ∑ e, ‖x e‖^2 := by
  have h := norm_sum_le Finset.univ (fun e => r e • x e)
  simp only [norm_smul,Real.norm_eq_abs] at h
  have h0 : 0 ≤ ∑ e, |r e| * ‖x e‖ :=
    Finset.sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have h1 := (sq_le_sq₀ (norm_nonneg _) h0).2 h
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e => |r e|) (fun e => ‖x e‖)
  simp only [sq_abs] at h2
  exact h1.trans h2

theorem relation_inner (r : ι → ℝ) (x y : ι → E) :
    ⟪relation r x, relation r y⟫ = ∑ e, ∑ f, r e * r f * ⟪x e,y f⟫ := by
  unfold relation
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro e _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [real_inner_smul_left,real_inner_smul_right]
  ring

theorem bell_vector_expansion (r : κ → ι → ℝ) (x y : ι → E) :
    bellVector r x y = margin r * syncDefect x y +
      ∑ s, ⟪relation (r s) x,relation (r s) y⟫ := by
  unfold bellVector bellLinear syncDefect
  simp only [norm_sub_sq_real, relation_inner]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring

theorem row_polarization (r : ι → ℝ) (x y : ι → E) :
    2 * ⟪relation r x,relation r y⟫ =
      ‖relation r x‖^2+‖relation r y‖^2-‖relation r (fun e => x e-y e)‖^2 := by
  rw [relation_sub,norm_sub_sq_real]
  ring

/-- Exact strict SOS form of the Bell lower bound, without dimension assumptions. -/
theorem bell_sos_bound (r : κ → ι → ℝ) (x y : ι → E) :
    syncDefect x y + (∑ s, (‖relation (r s) x‖^2+‖relation (r s) y‖^2))/2
      ≤ bellVector r x y := by
  have hs (s : κ) :
      ‖relation (r s) x‖^2+‖relation (r s) y‖^2
        ≤ 2*⟪relation (r s) x,relation (r s) y⟫ + rowSquare (r s)*syncDefect x y := by
    have hc := weighted_cauchy (r s) (fun e => x e-y e)
    change ‖relation (r s) (fun e => x e-y e)‖^2 ≤
      rowSquare (r s) * syncDefect x y at hc
    linarith [row_polarization (r s) x y]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => hs s)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul] at hsum
  rw [bell_vector_expansion,margin]
  simp only [Finset.sum_add_distrib]
  linarith

omit [InnerProductSpace ℝ E] in
theorem sync_nonnegative (x y : ι → E) : 0 ≤ syncDefect x y :=
  Finset.sum_nonneg fun _e _ => sq_nonneg _

theorem relation_square_sum_nonnegative (r : κ → ι → ℝ) (x y : ι → E) :
    0 ≤ ∑ s, (‖relation (r s) x‖^2 + ‖relation (r s) y‖^2) :=
  Finset.sum_nonneg fun _s _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Actual finite cross-correlation functional cannot be negative on event vectors. -/
theorem bell_nonnegative (r : κ → ι → ℝ) (x y : ι → E) : 0 ≤ bellVector r x y := by
  linarith [bell_sos_bound r x y,sync_nonnegative x y,relation_square_sum_nonnegative r x y]

/-- Every synchronized outcome has a direct dimension-free squared vector bound. -/
theorem event_error (r : κ → ι → ℝ) (x y : ι → E) (e : ι) :
    ‖x e-y e‖^2 ≤ bellVector r x y := by
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun e => ‖x e-y e‖^2)
    (fun e _ => sq_nonneg _) (Finset.mem_univ e)
  change ‖x e-y e‖^2 ≤ syncDefect x y at h
  linarith [bell_sos_bound r x y,relation_square_sum_nonnegative r x y]

/-- Every tested relation on both parties obeys a direct squared residual bound. -/
theorem relation_error (r : κ → ι → ℝ) (x y : ι → E) (s : κ) :
    ‖relation (r s) x‖^2+‖relation (r s) y‖^2 ≤ 2 * bellVector r x y := by
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun s => ‖relation (r s) x‖^2+‖relation (r s) y‖^2)
    (fun s _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ s)
  linarith [bell_sos_bound r x y,sync_nonnegative x y]

/-- Saturation is exactly synchronization together with all tested vector relations. -/
theorem bell_zero_iff (r : κ → ι → ℝ) (x y : ι → E) :
    bellVector r x y=0 ↔
      (∀ e, x e=y e) ∧ (∀ s, relation (r s) x=0 ∧ relation (r s) y=0) := by
  constructor
  · intro h
    constructor
    · intro e
      have he := event_error r x y e
      rw [h] at he
      have hn : ‖x e-y e‖=0 := by nlinarith [norm_nonneg (x e-y e)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hn)
    · intro s
      have hs := relation_error r x y s
      rw [h] at hs
      constructor
      · apply norm_eq_zero.mp
        nlinarith [norm_nonneg (relation (r s) x),sq_nonneg ‖relation (r s) y‖]
      · apply norm_eq_zero.mp
        nlinarith [norm_nonneg (relation (r s) y),sq_nonneg ‖relation (r s) x‖]
  · rintro ⟨hxy,hr⟩
    rw [bell_vector_expansion]
    have hsync : syncDefect x y=0 := by simp [syncDefect,hxy]
    rw [hsync,mul_zero,zero_add]
    simp [fun s => (hr s).1]


/-- Literal Born marginal of a realified symmetric idempotent effect. -/
theorem projective_marginal (P : Module.End ℝ E) (hP : P.IsSymmetric)
    (hi : P*P=P) (ψ : E) : ⟪ψ,P ψ⟫=‖P ψ‖^2 := by
  have h := hP ψ (P ψ)
  have hh : P (P ψ)=P ψ := congrArg (fun T : Module.End ℝ E => T ψ) hi
  rw [hh,real_inner_self_eq_norm_sq] at h
  exact h.symm

/-- The literal joint Born expression equals the cross-event inner product. -/
theorem projective_cross (P Q : Module.End ℝ E) (hP : P.IsSymmetric)
    (ψ : E) : ⟪ψ,(P*Q) ψ⟫=⟪P ψ,Q ψ⟫ := by
  exact (hP ψ (Q ψ)).symm

/-- The Bell functional on actual projective measurement operators and a state vector.
    Cross-party commuting hypotheses are handled by the transport relation below. -/
def projectiveBell (r : κ → ι → ℝ) (A B : ι → Module.End ℝ E) (ψ : E) : ℝ :=
  bellLinear r (fun e => ⟪ψ,A e ψ⟫) (fun e => ⟪ψ,B e ψ⟫)
    (fun e f => ⟪ψ,(A e * B f) ψ⟫)

theorem projective_bell_eq_vector (r : κ → ι → ℝ) (A B : ι → Module.End ℝ E)
    (ha : ∀ e, (A e).IsSymmetric) (hb : ∀ e, (B e).IsSymmetric)
    (hia : ∀ e, A e*A e=A e) (hib : ∀ e, B e*B e=B e) (ψ : E) :
    projectiveBell r A B ψ = bellVector r (fun e => A e ψ) (fun e => B e ψ) := by
  unfold projectiveBell bellVector
  simp only [fun e => projective_marginal _ (ha e) (hia e) ψ,
    fun e => projective_marginal _ (hb e) (hib e) ψ,
    fun e f => projective_cross (A e) (B f) (ha e) ψ]

/-- Evaluating a linear relation of operators really is the event-vector relation. -/
theorem relation_operator_apply (r : ι → ℝ) (A : ι → Module.End ℝ E) (ψ : E) :
    (∑ e, r e • A e) ψ = relation r (fun e => A e ψ) := by
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,relation]

/-- Actual projective Bell inequality with explicit saturation conditions. -/
theorem projective_bell_zero_iff (r : κ → ι → ℝ) (A B : ι → Module.End ℝ E)
    (ha : ∀ e, (A e).IsSymmetric) (hb : ∀ e, (B e).IsSymmetric)
    (hia : ∀ e, A e*A e=A e) (hib : ∀ e, B e*B e=B e) (ψ : E) :
    projectiveBell r A B ψ=0 ↔
      (∀ e, A e ψ=B e ψ) ∧
      (∀ s, (∑ e, r s e • A e) ψ=0 ∧ (∑ e, r s e • B e) ψ=0) := by
  rw [projective_bell_eq_vector r A B ha hb hia hib ψ, bell_zero_iff]
  simp only [relation_operator_apply]

/-- Commuting affine operators with equal action on the state have equal powers
    on that state. This is the spectral relation transport, not a scalar identity. -/
theorem commuting_power_transport (S H : Module.End ℝ E) (h : Commute S H)
    (ψ : E) (hs : S ψ=H ψ) (m : ℕ) : (S^m) ψ=(H^m) ψ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,ih]
    have hc : S*H^m=H^m*S := (h.pow_right m).eq
    rw [←Module.End.mul_apply,hc,Module.End.mul_apply,hs,←Module.End.mul_apply,←pow_succ]

/-- Transport a finite scalar polynomial relation on commuting actual operators. -/
theorem finite_polynomial_transport {τ : Type*} [Fintype τ]
    (S H : Module.End ℝ E) (h : Commute S H) (ψ : E) (hs : S ψ=H ψ)
    (a : τ → ℝ) (m : τ → ℕ) :
    (∑ j, a j • S^(m j)) ψ=(∑ j, a j • H^(m j)) ψ := by
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,commuting_power_transport S H h ψ hs]

/-- The word in actual Bob operators, read in list order. -/
def orderedWord (B : ι → Module.End ℝ E) : List ι → Module.End ℝ E
  | [] => 1
  | e::es => B e * orderedWord B es

/-- Reversed word in the commuting mirror operators. -/
def mirrorWord (A : ι → Module.End ℝ E) : List ι → Module.End ℝ E
  | [] => 1
  | e::es => mirrorWord A es * A e

omit [Fintype ι] in
theorem commute_mirror_word (F : Module.End ℝ E) (A : ι → Module.End ℝ E)
    (h : ∀ e, Commute F (A e)) (w : List ι) : Commute F (mirrorWord A w) := by
  induction w with
  | nil => exact Commute.one_right F
  | cons e es ih => exact ih.mul_right (h e)

omit [Fintype ι] in
/-- Synchrony transports actual ordered words to reversed opposite-party words. -/
theorem synchronized_word_transport (A B : ι → Module.End ℝ E) (ψ : E)
    (hc : ∀ e f, Commute (B e) (A f)) (hs : ∀ e, B e ψ=A e ψ)
    (w : List ι) : orderedWord B w ψ=mirrorWord A w ψ := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    rw [orderedWord,mirrorWord,Module.End.mul_apply,ih]
    have h := (commute_mirror_word (B e) A (hc e) es).eq
    rw [←Module.End.mul_apply,h,Module.End.mul_apply,hs,←Module.End.mul_apply]

omit [Fintype ι] in
/-- Actual cyclic support: a Bob constraint commuting with every mirror event
    and annihilating the state vanishes on the entire Bob word-generated span. -/
theorem cyclic_constraint_zero (A B : ι → Module.End ℝ E) (ψ : E)
    (hc : ∀ e f, Commute (B e) (A f)) (hs : ∀ e, B e ψ=A e ψ)
    (F : Module.End ℝ E) (hf : ∀ e, Commute F (A e)) (hz : F ψ=0) :
    Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ) ≤ LinearMap.ker F := by
  apply Submodule.span_le.mpr
  rintro v ⟨w,rfl⟩
  change orderedWord B w ψ ∈ LinearMap.ker F
  rw [LinearMap.mem_ker,synchronized_word_transport A B ψ hc hs]
  have h := (commute_mirror_word F A hf w).eq
  rw [←Module.End.mul_apply,h,Module.End.mul_apply,hz,map_zero]


/-- Bell error in the actual projective Born model. -/
theorem projective_event_error (r : κ → ι → ℝ) (A B : ι → Module.End ℝ E)
    (ha : ∀ e, (A e).IsSymmetric) (hb : ∀ e, (B e).IsSymmetric)
    (hia : ∀ e, A e*A e=A e) (hib : ∀ e, B e*B e=B e) (ψ : E) (e : ι) :
    ‖A e ψ-B e ψ‖^2 ≤ projectiveBell r A B ψ := by
  rw [projective_bell_eq_vector r A B ha hb hia hib ψ]
  exact event_error r (fun e => A e ψ) (fun e => B e ψ) e

/-- Commutation of actual finite linear combinations with a fixed opposite event. -/
theorem commute_linear_combination (F : Module.End ℝ E) (B : ι → Module.End ℝ E)
    (h : ∀ e, Commute (B e) F) (r : ι → ℝ) :
    Commute (∑ e, r e • B e) F := by
  show (∑ e, r e • B e)*F=F*(∑ e, r e • B e)
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [smul_mul_assoc,mul_smul_comm,(h e).eq]

/-- Each tested operator relation at an exact projective Bell saturation
    annihilates the entire actual Bob word-generated cyclic subspace. -/
theorem projective_saturated_cyclic (r : κ → ι → ℝ) (A B : ι → Module.End ℝ E)
    (ha : ∀ e, (A e).IsSymmetric) (hb : ∀ e, (B e).IsSymmetric)
    (hia : ∀ e, A e*A e=A e) (hib : ∀ e, B e*B e=B e) (ψ : E)
    (hc : ∀ e f, Commute (B e) (A f)) (hz : projectiveBell r A B ψ=0) (s : κ) :
    Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ)
      ≤ LinearMap.ker (∑ e, r s e • B e) := by
  obtain ⟨hs,hr⟩ := (projective_bell_zero_iff r A B ha hb hia hib ψ).mp hz
  exact cyclic_constraint_zero A B ψ hc (fun e => (hs e).symm)
    (∑ e, r s e • B e) (fun f => commute_linear_combination (A f) B (fun e => hc e f) (r s))
    (hr s).2

omit [Fintype ι] in
/-- A mirror word is a contraction if every constituent opposite-party map is. -/
theorem mirror_word_contraction (A : ι → Module.End ℝ E)
    (ha : ∀ e v, ‖A e v‖≤‖v‖) (w : List ι) (v : E) :
    ‖mirrorWord A w v‖≤‖v‖ := by
  induction w generalizing v with
  | nil => simp [mirrorWord]
  | cons e es ih =>
    rw [mirrorWord,Module.End.mul_apply]
    exact (ih (A e v)).trans (ha e v)

omit [Fintype ι] in
/-- Word transport is robust with error linear in the actual word length. -/
theorem word_transport_error (A B : ι → Module.End ℝ E) (ψ : E)
    (hc : ∀ e f, Commute (B e) (A f))
    (ha : ∀ e v, ‖A e v‖≤‖v‖) (hb : ∀ e v, ‖B e v‖≤‖v‖)
    (δ : ℝ) (hs : ∀ e, ‖B e ψ-A e ψ‖≤δ) (w : List ι) :
    ‖orderedWord B w ψ-mirrorWord A w ψ‖ ≤ (w.length:ℝ)*δ := by
  induction w with
  | nil => simp [orderedWord,mirrorWord]
  | cons e es ih =>
    rw [orderedWord,mirrorWord,Module.End.mul_apply,Module.End.mul_apply]
    have hcomm : B e * mirrorWord A es=mirrorWord A es * B e :=
      (commute_mirror_word (B e) A (hc e) es).eq
    have heq : B e (mirrorWord A es ψ)=mirrorWord A es (B e ψ) :=
      congrArg (fun F : Module.End ℝ E => F ψ) hcomm
    have hsplit : B e (orderedWord B es ψ)-mirrorWord A es (A e ψ)=
        B e (orderedWord B es ψ-mirrorWord A es ψ)+
          mirrorWord A es (B e ψ-A e ψ) := by
      rw [map_sub,map_sub,heq]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖B e (orderedWord B es ψ-mirrorWord A es ψ)‖+
          ‖mirrorWord A es (B e ψ-A e ψ)‖ := norm_add_le _ _
      _ ≤ (es.length:ℝ)*δ+δ := add_le_add
        ((hb e _).trans ih) ((mirror_word_contraction A ha es _).trans (hs e))
      _ = _ := by simp [List.length_cons,Nat.cast_add,add_mul]

section PairAlgebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Pair selected-sum vanishing polynomial on a literal noncommutative algebra. -/
def pairPolynomial (t : ℝ) (S : R) : R := S^3-2*S^2+(1-t) • S

/-- Exact pair spectral polynomial equals the two oriented compression defects. -/
theorem pair_polynomial_expansion (P Q : R) (hP : P*P=P) (hQ : Q*Q=Q) (t : ℝ) :
    pairPolynomial t (P+Q)=P*Q*P+Q*P*Q-t • (P+Q) := by
  unfold pairPolynomial
  have hPPQ : P*P*Q=P*Q := by rw [hP]
  have hPQQ : P*Q*Q=P*Q := by rw [mul_assoc,hQ]
  have hQQP : Q*Q*P=Q*P := by rw [hQ]
  have hQPP : Q*P*P=Q*P := by rw [mul_assoc,hP]
  have hPPP : P*P*P=P := by rw [hP,hP]
  have hQQQ : Q*Q*Q=Q := by rw [hQ,hQ]
  rw [sub_smul,one_smul]
  noncomm_ring [←mul_assoc,hP,hQ,hPPQ,hPQQ,hQQP,hQPP,hPPP,hQQQ]

/-- Factored anchored pair compression, without assuming the target relation. -/
theorem pair_polynomial_compressed (P Q : R) (hP : P*P=P) (hQ : Q*Q=Q) (t : ℝ) :
    P*pairPolynomial t (P+Q)*P =
      (P*Q*P-t • P)*(P*Q*P+P) := by
  rw [pair_polynomial_expansion P Q hP hQ]
  simp only [mul_sub,sub_mul,mul_add,add_mul,smul_mul_assoc,mul_smul_comm]
  have hPQP : P*(P*Q*P)*P=P*Q*P := by
    calc
      _ = (P*P)*Q*(P*P) := by noncomm_ring
      _ = _ := by rw [hP]
  have hlong : P*Q*P*(P*Q*P)=P*(Q*P*Q)*P := by
    calc
      _ = P*Q*(P*P)*Q*P := by noncomm_ring
      _ = _ := by rw [hP]; noncomm_ring
  rw [hPQP,hlong]
  have hh : P*Q*P*P=P*Q*P := by rw [mul_assoc (P*Q),hP]
  rw [hh]
  simp only [smul_add]
  noncomm_ring [←mul_assoc,hP]

end PairAlgebra


/-- A symmetric idempotent is a contraction on the actual state space. -/
theorem projective_contraction (P : Module.End ℝ E) (hP : P.IsSymmetric)
    (hi : P*P=P) (v : E) : ‖P v‖≤‖v‖ := by
  have hh := real_inner_le_norm v (P v)
  rw [projective_marginal P hP hi v] at hh
  by_cases hz : ‖P v‖=0
  · rw [hz]
    positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    nlinarith

/-- The positive shifted compression expands the exact quadratic form on the
    anchored range, with no minimal-eigenvalue or rank hypothesis. -/
theorem anchored_quadratic (P Q : Module.End ℝ E) (hP : P.IsSymmetric)
    (hQ : Q.IsSymmetric) (hiQ : Q*Q=Q) (v : E) (hv : P v=v) :
    ⟪(P*Q*P+P) v,v⟫=‖Q v‖^2+‖v‖^2 := by
  simp only [LinearMap.add_apply,Module.End.mul_apply,hv,inner_add_left,
    hP (Q v) v,real_inner_self_eq_norm_sq]
  rw [←real_inner_comm,projective_marginal Q hQ hiQ v]

/-- Norm domination on the actual anchored range. -/
theorem anchored_norm_domination (P Q : Module.End ℝ E) (hP : P.IsSymmetric)
    (hQ : Q.IsSymmetric) (hiQ : Q*Q=Q) (v : E) (hv : P v=v) :
    ‖v‖≤‖(P*Q*P+P) v‖ := by
  have hh := real_inner_le_norm ((P*Q*P+P) v) v
  rw [anchored_quadratic P Q hP hQ hiQ v hv] at hh
  by_cases hz : ‖v‖=0
  · rw [hz]
    positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    nlinarith [sq_nonneg ‖Q v‖]

/-- Exact spectral polynomial norm controls the genuinely anchored pair defect. -/
theorem anchored_pair_norm (P Q : Module.End ℝ E) (hP : P.IsSymmetric)
    (hQ : Q.IsSymmetric) (hiP : P*P=P) (hiQ : Q*Q=Q) (t : ℝ) (ψ : E) :
    ‖(P*Q*P-t • P) ψ‖ ≤ ‖(P*pairPolynomial t (P+Q)*P) ψ‖ := by
  have hv : P*(P*Q*P-t • P)=P*Q*P-t • P := by
    rw [mul_sub,mul_smul_comm,hiP]
    noncomm_ring [←mul_assoc,hiP]
  have hc : (P*Q*P+P)*(P*Q*P-t • P)=(P*Q*P-t • P)*(P*Q*P+P) := by
    simp only [add_mul,mul_add,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm]
    have hpp : P*Q*P*P=P*Q*P := by rw [mul_assoc (P*Q),hiP]
    rw [hpp]
    simp only [smul_add]
    noncomm_ring [←mul_assoc,hiP]
  have hv' : P ((P*Q*P-t • P) ψ)=(P*Q*P-t • P) ψ :=
    congrArg (fun T : Module.End ℝ E => T ψ) hv
  have h := anchored_norm_domination P Q hP hQ hiQ _ hv'
  rw [←Module.End.mul_apply,hc,←pair_polynomial_compressed P Q hiP hiQ t] at h
  exact h

/-- Pair spectral transport error through a synchronized commuting opposite event,
    followed by the actual anchored positive compression estimate. -/
theorem anchored_pair_robust (P Q M : Module.End ℝ E) (hP : P.IsSymmetric)
    (hQ : Q.IsSymmetric) (hiP : P*P=P) (hiQ : Q*Q=Q)
    (t : ℝ) (ψ : E) (δ C err : ℝ)
    (hc : Commute (pairPolynomial t (P+Q)) M)
    (hm : ∀ v, ‖M v‖≤‖v‖)
    (hpoly : ∀ v, ‖(pairPolynomial t (P+Q)) v‖≤C*‖v‖)
    (hC : 0≤C)
    (hs : ‖P ψ-M ψ‖≤δ)
    (he : ‖(pairPolynomial t (P+Q)) ψ‖≤err) :
    ‖(P*Q*P-t • P) ψ‖ ≤ err+C*δ := by
  let F := pairPolynomial t (P+Q)
  have hcomm : F (M ψ)=M (F ψ) :=
    congrArg (fun T : Module.End ℝ E => T ψ) hc.eq
  have hsplit : F (P ψ)=F (P ψ-M ψ)+M (F ψ) := by
    rw [map_sub,hcomm]
    abel
  calc
    _ ≤ ‖(P*F*P) ψ‖ := anchored_pair_norm P Q hP hQ hiP hiQ t ψ
    _ ≤ ‖F (P ψ)‖ := by simp only [Module.End.mul_apply]; exact projective_contraction P hP hiP _
    _ ≤ err+C*δ := by
      rw [hsplit]
      calc
        _ ≤ ‖F (P ψ-M ψ)‖+‖M (F ψ)‖ := norm_add_le _ _
        _ ≤ C*δ+err := add_le_add ((hpoly _).trans (mul_le_mul_of_nonneg_left hs hC))
          ((hm _).trans he)
        _ = _ := add_comm _ _


section SpectralPVM

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- A literal orthogonal complete projector sum with prescribed real labels. -/
def spectralSum {τ : Type*} [Fintype τ] (labels : τ → ℝ) (P : τ → R) : R :=
  ∑ j, labels j • P j

/-- Finite orthogonal-projector spectral calculus, including unused zero outcomes. -/
theorem spectral_sum_pow {τ : Type*} [Fintype τ] (labels : τ → ℝ) (P : τ → R)
    (hcomplete : ∑ j, P j=1) (hidem : ∀ j, P j*P j=P j)
    (horth : ∀ j k, j≠k → P j*P k=0) (m : ℕ) :
    spectralSum labels P^m = ∑ j, (labels j)^m • P j := by
  classical
  induction m with
  | zero => simpa using hcomplete.symm
  | succ m ih =>
    rw [pow_succ,ih,spectralSum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum,Finset.sum_eq_single j]
    · rw [smul_mul_smul_comm,hidem,pow_succ]
    · intro k _ hkj
      rw [smul_mul_smul_comm,horth j k hkj.symm,smul_zero]
    · simp

/-- Every polynomial vanishing on the prescribed labels annihilates the entire
    actual spectral operator, not just its expectation. -/
theorem spectral_polynomial_zero {τ ν : Type*} [Fintype τ] [Fintype ν]
    (labels : τ → ℝ) (P : τ → R)
    (hcomplete : ∑ j, P j=1) (hidem : ∀ j, P j*P j=P j)
    (horth : ∀ j k, j≠k → P j*P k=0)
    (a : ν → ℝ) (m : ν → ℕ) (hroot : ∀ j, ∑ k, a k*(labels j)^(m k)=0) :
    (∑ k, a k • (spectralSum labels P)^(m k))=0 := by
  simp only [spectral_sum_pow labels P hcomplete hidem horth,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [←Finset.sum_smul,hroot,zero_smul]

end SpectralPVM

/-- An opposite-party linear combination agrees on the state by synchronization. -/
theorem synchronized_linear_combination (A B : ι → Module.End ℝ E) (ψ : E)
    (hs : ∀ e, B e ψ=A e ψ) (r : ι → ℝ) :
    (∑ e,r e • B e) ψ=(∑ e,r e • A e) ψ := by
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,hs]

/-- A tested difference coefficient row transports the selected sum to the
    auxiliary spectral sum on the opposite party on the actual state. -/
theorem selected_auxiliary_contact (A B : ι → Module.End ℝ E) (ψ : E)
    (hs : ∀ e,B e ψ=A e ψ) (a b : ι → ℝ)
    (hr : (∑ e,(a e-b e) • B e) ψ=0) :
    (∑ e,a e • B e) ψ=(∑ e,b e • A e) ψ := by
  simp only [sub_smul,Finset.sum_sub_distrib,LinearMap.sub_apply] at hr
  exact (sub_eq_zero.mp hr).trans (synchronized_linear_combination A B ψ hs b)

/-- Transport every tested spectral polynomial to the actual cyclic subspace. -/
theorem selected_spectral_cyclic {ν : Type*} [Fintype ν]
    (A B : ι → Module.End ℝ E) (ψ : E)
    (hc : ∀ e f, Commute (B e) (A f)) (hs : ∀ e,B e ψ=A e ψ)
    (a b : ι → ℝ) (hr : (∑ e,(a e-b e) • B e) ψ=0)
    (coef : ν → ℝ) (m : ν → ℕ)
    (hpoly : ∑ j,coef j • (∑ e,b e • A e)^(m j)=0) :
    Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ)
      ≤ LinearMap.ker (∑ j, coef j • (∑ e,a e • B e)^(m j)) := by
  let S : Module.End ℝ E := ∑ e,a e • B e
  let H : Module.End ℝ E := ∑ e,b e • A e
  have hSA : ∀ e, Commute S (A e) :=
    fun e => commute_linear_combination (A e) B (fun f => hc f e) a
  have hSH : Commute S H :=
    (commute_linear_combination S A (fun e => (hSA e).symm) b).symm
  have hSHψ : S ψ=H ψ := selected_auxiliary_contact A B ψ hs a b hr
  have hz : (∑ j,coef j • S^(m j)) ψ=0 := by
    rw [finite_polynomial_transport S H hSH ψ hSHψ coef m]
    change (∑ j,coef j • (∑ e,b e • A e)^(m j)) ψ=0
    rw [hpoly,LinearMap.zero_apply]
  exact cyclic_constraint_zero A B ψ hc hs _ (fun e =>
    commute_linear_combination (A e) (fun j => S^(m j))
      (fun j => (hSA e).pow_left (m j)) coef) hz

/-- The spectral relation endpoint is directly forced by zero actual Bell value
    for the selected-minus-auxiliary coefficient row, on the whole cyclic span. -/
theorem projective_bell_spectral_cyclic {ν : Type*} [Fintype ν]
    (r : κ → ι → ℝ) (A B : ι → Module.End ℝ E) (ψ : E)
    (ha : ∀ e, (A e).IsSymmetric) (hb : ∀ e, (B e).IsSymmetric)
    (hia : ∀ e, A e*A e=A e) (hib : ∀ e, B e*B e=B e)
    (hc : ∀ e f, Commute (B e) (A f)) (hz : projectiveBell r A B ψ=0)
    (s : κ) (a b : ι → ℝ) (hr : ∀ e,r s e=a e-b e)
    (coef : ν → ℝ) (m : ν → ℕ)
    (hpoly : ∑ j,coef j • (∑ e,b e • A e)^(m j)=0) :
    Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ)
      ≤ LinearMap.ker (∑ j,coef j • (∑ e,a e • B e)^(m j)) := by
  obtain ⟨hs,hrel⟩ := (projective_bell_zero_iff r A B ha hb hia hib ψ).mp hz
  have hrow := (hrel s).2
  simp only [hr] at hrow
  exact selected_spectral_cyclic A B ψ hc (fun e => (hs e).symm) a b hrow coef m hpoly


/-- Full projective Bell spectral endpoint with actual orthogonal auxiliary PVM,
    prescribed labels, and scalar root checks. -/
theorem projective_bell_labelled_spectral_cyclic {τ ν : Type*}
    [Fintype τ] [Fintype ν]
    (r : κ → ι → ℝ) (A B : ι → Module.End ℝ E) (ψ : E)
    (ha : ∀ e, (A e).IsSymmetric) (hb : ∀ e, (B e).IsSymmetric)
    (hia : ∀ e, A e*A e=A e) (hib : ∀ e, B e*B e=B e)
    (hc : ∀ e f, Commute (B e) (A f)) (hz : projectiveBell r A B ψ=0)
    (s : κ) (a b : ι → ℝ) (hr : ∀ e,r s e=a e-b e)
    (labels : τ → ℝ) (P : τ → Module.End ℝ E)
    (hcomplete : ∑ j,P j=1) (hidem : ∀ j,P j*P j=P j)
    (horth : ∀ j k,j≠k → P j*P k=0)
    (haux : ∑ e,b e • A e=spectralSum labels P)
    (coef : ν → ℝ) (m : ν → ℕ)
    (hroot : ∀ j, ∑ k,coef k*(labels j)^(m k)=0) :
    Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ)
      ≤ LinearMap.ker (∑ j,coef j • (∑ e,a e • B e)^(m j)) := by
  apply projective_bell_spectral_cyclic r A B ψ ha hb hia hib hc hz s a b hr coef m
  simp only [haux]
  exact spectral_polynomial_zero labels P hcomplete hidem horth coef m hroot

omit [Fintype ι] in
/-- Actual cyclic state support contains the state (empty word). -/
theorem cyclic_state_member (B : ι → Module.End ℝ E) (ψ : E) :
    ψ ∈ Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ) := by
  apply Submodule.subset_span
  exact ⟨[],rfl⟩

omit [Fintype ι] in
/-- The actual word-generated subspace is invariant under every Bob event. -/
theorem cyclic_invariant (B : ι → Module.End ℝ E) (ψ v : E) (e : ι)
    (hv : v ∈ Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ)) :
    B e v ∈ Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ) := by
  let K := Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ)
  refine Submodule.span_induction (p:=fun v _ => B e v ∈ K) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w,rfl⟩
    apply Submodule.subset_span
    exact ⟨e::w,rfl⟩
  · rw [map_zero]
    exact K.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact K.add_mem hx hy
  · intro c x _ hx
    rw [map_smul]
    exact K.smul_mem c hx

omit [Fintype ι] in
/-- Self-adjoint events reduce the word-generated support, including its
    orthogonal complement. Nonzero state gives a nonzero reducing carrier. -/
theorem cyclic_orthogonal_invariant (B : ι → Module.End ℝ E) (ψ v : E) (e : ι)
    (hb : (B e).IsSymmetric)
    (hv : v ∈ (Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ)).orthogonal) :
    B e v ∈ (Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ)).orthogonal := by
  let K := Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ)
  change B e v ∈ K.orthogonal
  apply (Submodule.mem_orthogonal K _).mpr
  intro u hu
  rw [←hb u v]
  exact (Submodule.mem_orthogonal K v).mp hv (B e u) (cyclic_invariant B ψ u e hu)

omit [Fintype ι] in
theorem cyclic_nonzero (B : ι → Module.End ℝ E) (ψ : E) (hψ : ψ≠0) :
    Submodule.span ℝ (Set.range fun w : List ι => orderedWord B w ψ) ≠ ⊥ := by
  intro h
  have hv := cyclic_state_member B ψ
  rw [h,Submodule.mem_bot] at hv
  exact hψ hv

end D5.S3.Quantum.Measurement.HigherUnbiased.BellRelationCertificate
