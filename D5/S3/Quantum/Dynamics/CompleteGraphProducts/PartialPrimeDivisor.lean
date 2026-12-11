/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/PartialPrimeDivisor
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/PartialPrimeDivisor
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A partial prime divisor gives a uniform return floor for complete graph products. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.CommonDivisor
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorPolynomial
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorReduction
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.GraphSpectra
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.PointwiseClassification
import Mathlib.Algebra.Polynomial.Expand

/-! A reciprocal polynomial criterion for the return amplitude of any nonempty
direct product of complete graphs. -/

set_option autoImplicit false
open Polynomial

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts.PartialPrimeDivisor

private noncomputable def listNumerator : List ℕ → ℤ[X]
  | [] => X ^ 2
  | b :: l =>
    expand ℤ b (listNumerator l) +
      C (b : ℤ) * X ^ ((b - 1) * l.prod) * (listNumerator l).reverse

private theorem listNumerator_monic_degree (l : List ℕ) (hl : ∀ b ∈ l, 2 ≤ b) :
    (listNumerator l).Monic ∧ (listNumerator l).natDegree = 2 * l.prod := by
  induction l with
  | nil => simp [listNumerator, monic_X_pow]
  | cons b l ih =>
    have hb : 2 ≤ b := hl b (by simp)
    have ht : ∀ c ∈ l, 2 ≤ c := fun c hc => hl c (List.mem_cons_of_mem _ hc)
    obtain ⟨hm, hd⟩ := ih ht
    let P := listNumerator l
    let Q := expand ℤ b P
    let S := C (b : ℤ) * X ^ ((b - 1) * l.prod) * P.reverse
    have hpos : 0 < l.prod := List.prod_pos (fun c hc => by have := ht c hc; omega)
    have hQ : Q.natDegree = (2 * l.prod) * b := by
      dsimp only [Q, P]
      rw [natDegree_expand, hd]
    have hS : S.natDegree ≤ (b - 1) * l.prod + 2 * l.prod := by
      calc
        _ ≤ (C (b : ℤ) * X ^ ((b - 1) * l.prod) : ℤ[X]).natDegree +
              P.reverse.natDegree := natDegree_mul_le
        _ ≤ (C (b : ℤ)).natDegree + (X ^ ((b - 1) * l.prod) : ℤ[X]).natDegree +
              P.natDegree := Nat.add_le_add natDegree_mul_le (reverse_natDegree_le _)
        _ = _ := by simp [P, hd]
    have hlt : S.natDegree < Q.natDegree := by
      rw [hQ]
      refine hS.trans_lt ?_
      rw [← Nat.add_mul, show 2 * l.prod * b = (2 * b) * l.prod by ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
    change (Q + S).Monic ∧ (Q + S).natDegree = 2 * (b * l.prod)
    exact ⟨(hm.expand (by omega : 0 < b)).add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans (hQ.trans (by ring))⟩

private theorem reverse_X_pow_int (n : ℕ) : ((X : ℤ[X]) ^ n).reverse = 1 := by
  have hOne : (1 : ℤ[X]).reverse = 1 := by
    rw [← C_1, reverse_C]
  simpa only [mul_one, hOne] using reverse_X_pow_mul (1 : ℤ[X]) n

private theorem listNumerator_singleton {a : ℕ} (ha : 2 ≤ a) :
    listNumerator [a] = X ^ (a - 1) * (X ^ (a + 1) + C (a : ℤ)) ∧
    (listNumerator [a]).reverse = 1 + C (a : ℤ) * X ^ (a + 1) := by
  have hp : listNumerator [a] = X ^ (a - 1) * (X ^ (a + 1) + C (a : ℤ)) := by
    simp only [listNumerator, List.prod_nil, mul_one, map_pow, expand_X]
    rw [← pow_mul, mul_add, ← pow_add, show a - 1 + (a + 1) = a * 2 by omega]
    simp [mul_comm, reverse_X_pow_int]
  refine ⟨hp, ?_⟩
  rw [hp, reverse_X_pow_mul, reverse_add_C, natDegree_X_pow]
  rw [reverse_X_pow_int]

private theorem singleton_coprime {a p : ℕ} [Fact p.Prime] (ha : 2 ≤ a)
    (hres : (a : ZMod p) ^ 2 ≠ 1) :
    IsCoprime ((listNumerator [a]).map (Int.castRingHom (ZMod p)))
      ((listNumerator [a]).reverse.map (Int.castRingHom (ZMod p))) := by
  obtain ⟨hP, hR⟩ := listNumerator_singleton ha
  rw [hR, hP]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one, Int.coe_castRingHom, Int.cast_natCast]
  let c : ZMod p := a
  let T : (ZMod p)[X] := X ^ (a + 1)
  let R : (ZMod p)[X] := 1 + C c * T
  change IsCoprime (X ^ (a - 1) * (T + C c)) R
  have hx : IsCoprime X R := by
    refine ⟨-C c * X ^ a, 1, ?_⟩
    dsimp [R, T]
    rw [pow_succ]
    ring
  refine (hx.pow_left).mul_left ?_
  let u : ZMod p := (1 - c ^ 2)⁻¹
  have hu : u * (1 - c ^ 2) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hres))
  refine ⟨-C u * C c, C u, ?_⟩
  calc
    _ = C u * C (1 - c ^ 2) := by
      simp only [R, map_sub, map_one, map_pow]
      ring
    _ = 1 := by rw [← C_mul, hu, C_1]

private theorem listNumerator_reduction_cons {b p : ℕ} {l : List ℕ} [Fact p.Prime]
    (hb : 2 ≤ b) (hl : ∀ c ∈ l, 2 ≤ c) (hpb : p ∣ b) :
    let f : ℤ →+* ZMod p := Int.castRingHom _
    (listNumerator (b :: l)).map f = expand (ZMod p) b ((listNumerator l).map f) ∧
    (listNumerator (b :: l)).reverse.map f =
      expand (ZMod p) b ((listNumerator l).reverse.map f) := by
  dsimp only
  let f : ℤ →+* ZMod p := Int.castRingHom _
  have hz : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).2 hpb
  have hzb : f (b : ℤ) = 0 := by
    change ((b : ℤ) : ZMod p) = 0
    exact_mod_cast hz
  have hmap : (listNumerator (b :: l)).map f = expand (ZMod p) b ((listNumerator l).map f) := by
    rw [listNumerator]
    simp only [Polynomial.map_add, Polynomial.map_expand, Polynomial.map_mul, Polynomial.map_C,
      hzb, C_0, zero_mul, add_zero]
  have hrev {P : ℤ[X]} (hP : P.Monic) : P.reverse.map f = (P.map f).reverse := by
    rw [reverse, ← reflect_map, ← hP.natDegree_map f, ← reverse]
  have hm := (listNumerator_monic_degree l hl).1
  have hmc := (listNumerator_monic_degree (b :: l) (by simpa using And.intro hb hl)).1
  refine ⟨hmap, ?_⟩
  rw [hrev hmc, hmap, reverse_expand _ b (by omega), hrev hm]

private theorem listNumerator_coprime_partial_prime {a p : ℕ} [Fact p.Prime] (l : List ℕ)
    (ha : 2 ≤ a) (hl : ∀ b ∈ l, 2 ≤ b) (hp : ∀ b ∈ l, p ∣ b)
    (hres : (a : ZMod p) ^ 2 ≠ 1) :
    IsCoprime ((listNumerator (l ++ [a])).map (Int.castRingHom (ZMod p)))
      ((listNumerator (l ++ [a])).reverse.map (Int.castRingHom (ZMod p))) := by
  induction l with
  | nil => exact singleton_coprime ha hres
  | cons b l ih =>
    have hb : 2 ≤ b := hl b (List.mem_cons_self ..)
    have ht : ∀ c ∈ l, 2 ≤ c := fun c hc => hl c (List.mem_cons_of_mem _ hc)
    have hpt : ∀ c ∈ l, p ∣ c := fun c hc => hp c (List.mem_cons_of_mem _ hc)
    have ha' : ∀ c ∈ l ++ [a], 2 ≤ c :=
      List.forall_mem_append.mpr ⟨ht, by simpa using ha⟩
    obtain ⟨hmap, hrev⟩ :=
      listNumerator_reduction_cons (p := p) hb ha' (hp b (List.mem_cons_self ..))
    change IsCoprime ((listNumerator (b :: (l ++ [a]))).map (Int.castRingHom (ZMod p)))
      ((listNumerator (b :: (l ++ [a]))).reverse.map (Int.castRingHom (ZMod p)))
    rw [hmap, hrev]
    exact (ih ht hpt).map (expand (ZMod p) b).toRingHom

private theorem listNumerator_no_unit_root_partial_prime {a p : ℕ} [Fact p.Prime] (l : List ℕ)
    (ha : 2 ≤ a) (hl : ∀ b ∈ l, 2 ≤ b) (hp : ∀ b ∈ l, p ∣ b)
    (hres : (a : ZMod p) ^ 2 ≠ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    aeval z (listNumerator (l ++ [a])) ≠ 0 := by
  have ha' : ∀ c ∈ l ++ [a], 2 ≤ c :=
    List.forall_mem_append.mpr ⟨hl, by simpa using ha⟩
  exact no_unit_root_of_coprime_reduction (Int.castRingHom (ZMod p))
    (listNumerator_monic_degree _ ha').1 (listNumerator_coprime_partial_prime l ha hl hp hres) hz

private theorem phase_one_scale (b : ℕ) (t : ℝ) :
    phase ((b : ℝ) * t) 1 = phase t 1 ^ b := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem phase_one_neg (t : ℝ) : phase (-t) 1 = (phase t 1)⁻¹ := by
  unfold phase
  rw [← Complex.exp_neg]
  push_cast
  congr 1
  ring

private def listDenominator (l : List ℕ) : ℂ := (l.map fun b => (b : ℂ) + 1).prod

private theorem listNumerator_eval_eq_shift (l : List ℕ) (hl : ∀ b ∈ l, 2 ≤ b) (t : ℝ) :
    aeval (phase t 1) (listNumerator l) =
      phase t 1 ^ l.prod * listDenominator l * listSpectrum l t := by
  induction l generalizing t with
  | nil => simp [listNumerator, listDenominator, listSpectrum, pow_two]
  | cons b l ih =>
    have hb : 2 ≤ b := hl b (by simp)
    have ht : ∀ c ∈ l, 2 ≤ c := fun c hc => hl c (List.mem_cons_of_mem _ hc)
    let z := phase t 1
    let P := listNumerator l
    let A := l.prod
    let W := listDenominator l
    let F := listSpectrum l
    have hz : z ≠ 0 := Complex.exp_ne_zero _
    have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
    have hd : P.natDegree = 2 * A := (listNumerator_monic_degree l ht).2
    have hp : aeval (z ^ b) P = z ^ (b * A) * W * F ((b : ℝ) * t) := by
      have h := ih ht ((b : ℝ) * t)
      rw [phase_one_scale, ← pow_mul] at h
      exact h
    let : Invertible z⁻¹ := invertibleOfNonzero hzi
    have hr := eval₂_reverse_mul_pow (algebraMap ℤ ℂ) z⁻¹ P
    rw [invOf_eq_inv, inv_inv, ← aeval_def, ← aeval_def, hd] at hr
    have hneg := ih ht (-t)
    rw [phase_one_neg] at hneg
    have hrev : aeval z P.reverse = z ^ A * W * F (-t) := by
      apply (mul_left_inj' (pow_ne_zero (2 * A) hzi)).mp
      rw [hr]
      change aeval (z⁻¹) P = _
      rw [hneg, two_mul, pow_add]
      have hcancel : z ^ A * (z⁻¹) ^ A = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
      linear_combination -((z⁻¹) ^ A * W * F (-t)) * hcancel
    have hexp : (b - 1) * A + A = b * A := by
      rw [← Nat.succ_mul, show (b - 1).succ = b by omega]
    have hden : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
    change aeval z (expand ℤ b P + C (b : ℤ) * X ^ ((b - 1) * A) * P.reverse) =
      z ^ (b * A) * (((b : ℂ) + 1) * W) *
        ((F ((b : ℝ) * t) + (b : ℂ) * F (-t)) / ((b : ℂ) + 1))
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, expand_aeval, algebraMap_int_eq,
      Int.coe_castRingHom, Int.cast_natCast]
    rw [hp, hrev]
    have hzpow : z ^ ((b - 1) * A) * z ^ A = z ^ (b * A) := by rw [← pow_add, hexp]
    rw [show (b : ℂ) * z ^ ((b - 1) * A) * (z ^ A * W * F (-t)) =
      (b : ℂ) * (z ^ ((b - 1) * A) * z ^ A) * W * F (-t) by ring, hzpow]
    field_simp

private theorem listSpectrum_nonzero_partial_prime {a p : ℕ} [Fact p.Prime] (l : List ℕ)
    (ha : 2 ≤ a) (hl : ∀ b ∈ l, 2 ≤ b) (hp : ∀ b ∈ l, p ∣ b)
    (hres : (a : ZMod p) ^ 2 ≠ 1) (t : ℝ) :
    listSpectrum (l ++ [a]) t ≠ 0 := by
  intro hzero
  have ha' : ∀ c ∈ l ++ [a], 2 ≤ c :=
    List.forall_mem_append.mpr ⟨hl, by simpa using ha⟩
  apply listNumerator_no_unit_root_partial_prime l ha hl hp hres (z := phase t 1) (phase_norm t 1)
  rw [listNumerator_eval_eq_shift _ ha', hzero, mul_zero]

private theorem spectrum_continuous (l : List ℕ) : Continuous (listSpectrum l) := by
  induction l with
  | nil =>
    simp only [listSpectrum, phase]
    fun_prop
  | cons a l ih =>
    change Continuous (fun t => spectralStep a (listSpectrum l) t)
    unfold spectralStep
    fun_prop

private theorem spectrum_periodic (l : List ℕ) : Function.Periodic (listSpectrum l) (2 * Real.pi) := by
  induction l with
  | nil =>
    intro t
    simp only [listSpectrum, phase]
    have h : Complex.I * (↑(t + 2 * Real.pi) : ℂ) * 1 =
        Complex.I * (t : ℂ) * 1 + 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  | cons a l ih =>
    intro t
    simp only [listSpectrum, spectralStep, mul_add, neg_add]
    rw [ih.nat_mul a ((a : ℝ) * t), ih.neg (-t)]

private theorem listSpectrum_floor_partial_prime {a p : ℕ} [Fact p.Prime] (l : List ℕ)
    (ha : 2 ≤ a) (hl : ∀ b ∈ l, 2 ≤ b) (hp : ∀ b ∈ l, p ∣ b)
    (hres : (a : ZMod p) ^ 2 ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, C ≤ ‖listSpectrum (l ++ [a]) t‖ :=
  positive_floor_of_periodic_nonzero _ (by positivity) (spectrum_continuous _)
    (spectrum_periodic _) (listSpectrum_nonzero_partial_prime l ha hl hp hres)

open scoped Classical Matrix Kronecker
open Matrix

/-- The vertices of the direct product on the nonempty list `l ++ [a]`. -/
def productVertex (a : ℕ) : List ℕ → Type
  | [] => Fin (a + 1)
  | b :: l => productVertex a l × Fin (b + 1)

instance productVertexFintype (a : ℕ) (l : List ℕ) : Fintype (productVertex a l) := by
  induction l with
  | nil =>
    change Fintype (Fin (a + 1))
    infer_instance
  | cons b l ih =>
    letI := ih
    change Fintype (productVertex a l × Fin (b + 1))
    infer_instance

instance productVertexDecidableEq (a : ℕ) (l : List ℕ) : DecidableEq (productVertex a l) := by
  induction l with
  | nil =>
    change DecidableEq (Fin (a + 1))
    infer_instance
  | cons b l ih =>
    letI := ih
    change DecidableEq (productVertex a l × Fin (b + 1))
    infer_instance

def productGraph (a : ℕ) : (l : List ℕ) → SimpleGraph (productVertex a l)
  | [] => complete a
  | b :: l => tensorGraph (productGraph a l) (complete b)

private def productIndex : List ℕ → Type
  | [] => Bool
  | _ :: l => productIndex l × Bool

private instance productIndexFintype (l : List ℕ) : Fintype (productIndex l) := by
  induction l with
  | nil =>
    change Fintype Bool
    infer_instance
  | cons b l ih =>
    letI := ih
    change Fintype (productIndex l × Bool)
    infer_instance

private noncomputable def productProjector (a : ℕ) :
    (l : List ℕ) → productIndex l → Matrix (productVertex a l) (productVertex a l) ℂ
  | [], s => proj a s
  | b :: l, s => productProjector a l s.1 ⊗ₖ proj b s.2

private def productEigenvalue (a : ℕ) : (l : List ℕ) → productIndex l → ℂ
  | [], s => eig a s
  | b :: l, s => productEigenvalue a l s.1 * eig b s.2

private theorem productProjector_sum (a : ℕ) (l : List ℕ) :
    ∑ s, productProjector a l s = 1 := by
  induction l with
  | nil => exact projector_sum a
  | cons b l ih => exact tensor_sum _ _ ih (projector_sum b)

private theorem productProjector_eigen (a : ℕ) (l : List ℕ) (s : productIndex l) :
    (productGraph a l).adjMatrix ℂ * productProjector a l s =
      productEigenvalue a l s • productProjector a l s := by
  induction l with
  | nil =>
    change (complete a).adjMatrix ℂ * proj a s = eig a s • proj a s
    rw [complete_adjMatrix]
    exact clique_mul_proj a s
  | cons b l ih =>
    change (tensorGraph (productGraph a l) (complete b)).adjMatrix ℂ *
        (productProjector a l s.1 ⊗ₖ proj b s.2) =
      (productEigenvalue a l s.1 * eig b s.2) • (productProjector a l s.1 ⊗ₖ proj b s.2)
    rw [tensorGraph_adjMatrix, complete_adjMatrix]
    exact tensor_eigen _ _ _ _ _ _ (ih s.1) (clique_mul_proj b s.2)

private theorem productGraph_amplitude_eq_listSpectrum (a : ℕ) (l : List ℕ)
    (u : productVertex a l) (t : ℝ) :
    amplitude (productGraph a l) u t = listSpectrum (l ++ [a]) t := by
  induction l generalizing t with
  | nil => exact congrFun (complete_eq_listSpectrum a u) t
  | cons b l ih =>
    change productVertex a l × Fin (b + 1) at u
    have hstep := tensor_complete_step (productGraph a l) (productProjector a l)
      (productEigenvalue a l) (productProjector_sum a l) (productProjector_eigen a l) b u t
    refine hstep.trans ?_
    change spectralStep b (amplitude (productGraph a l) u.1) t =
      spectralStep b (listSpectrum (l ++ [a])) t
    simp only [spectralStep, ih u.1]

/-- A prime dividing all shifted orders except possibly `a` gives a return floor
when the square of `a` is distinct from one in the residue field. The same
floor works for every vertex and real time in any ordering of the factors. -/
theorem productGraph_floor_of_perm_partial_prime {a c p : ℕ} [Fact p.Prime]
    (l bs : List ℕ) (hperm : (l ++ [c]).Perm (bs ++ [a]))
    (ha : 2 ≤ a) (hbs : ∀ b ∈ bs, 2 ≤ b) (hp : ∀ b ∈ bs, p ∣ b)
    (hres : (a : ZMod p) ^ 2 ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : productVertex c l) (t : ℝ),
      C ≤ ‖amplitude (productGraph c l) u t‖ := by
  obtain ⟨C, hC, hfloor⟩ := listSpectrum_floor_partial_prime bs ha hbs hp hres
  refine ⟨C, hC, fun u t => ?_⟩
  rw [productGraph_amplitude_eq_listSpectrum, listSpectrum_perm hperm]
  exact hfloor t

end D5.S3.Quantum.Dynamics.CompleteGraphProducts.PartialPrimeDivisor
