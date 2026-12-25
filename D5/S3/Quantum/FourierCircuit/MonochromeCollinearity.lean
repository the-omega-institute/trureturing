/- GID: D5/S3/Quantum/FourierCircuit/MonochromeCollinearity
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/MonochromeCollinearity
   mirror-E: none(waiver:exact-symbolic-matrix-proof)
   anchors: []
   utility: none
   digest: Actual SU(2) cyclic autocorrelation forces adjacent sector Born profiles to be collinear. -/

import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Trace identity adapted from Robert R. MacGregor, AI proof note 9 Dec 2026,
   At most four mutually unbiased bases in quaternionic dimension three,
   https://hexagonmath.org/pdf/2612.01010v1, Lemma 1. Independent derivation
   specialized to the literal complex SU(2) sector matrices; no claim of
   the external unrestricted quaternionic bound. All local identities below
   are consumed by the final exact adjacent-edge theorem. -/

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.FourierCircuit.MonochromeCollinearity

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev S := Fin 3 → M
private def D : M := !![1,0;0,-1]
private def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1
private def cm (A : M) : M := fun i j => conj (A i j)
private def frame (a b : ℂ) : M := !![a,b;-conj b,conj a]
private def profile (a : ℂ) : ℝ := 2 * Complex.normSq a - 1
private def E (P : S) (s : Fin 3) : M := P s ⊙ cm (P (s+1))
private def rel (P Q : S) : S := fun s => (P s)ᴴ * Q s
private def rt (A : M) : ℝ := A.trace.re
private def Phi (P Q : S) : ℝ :=
  ∑ s : Fin 3, rt (D * E (rel P Q) s * D * (E Q s)ᴴ * E P (s+1))

private theorem dstar : Dᴴ = D := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.conjTranspose_apply, Complex.star_def]

private theorem frame_unit (a b : ℂ)
    (h : Complex.normSq a + Complex.normSq b = 1) :
    frame a b * (frame a b)ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, Matrix.one_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.normSq_apply] at h ⊢ <;> first | linarith | ring

private theorem frame_weight (a b : ℂ)
    (h : Complex.normSq a + Complex.normSq b = 1)
    (l k : Fin 2) :
    2 * sign k * Complex.normSq (frame a b l k) =
      sign k + sign l * profile a := by
  fin_cases l <;> fin_cases k <;> simp [sign, frame, profile, Complex.normSq_conj] <;> linarith

private theorem rt_add (A B : M) : rt (A+B) = rt A + rt B := by
  simp [rt, Matrix.trace_add]
private theorem rt_sub (A B : M) : rt (A-B) = rt A - rt B := by
  simp [rt, Matrix.trace_sub]
private theorem rt_adj (A : M) : rt Aᴴ = rt A := by
  simp [rt, Matrix.trace_conjTranspose, Complex.star_def]
private theorem rt_comm (A B : M) : rt (A*B) = rt (B*A) := by
  exact congrArg Complex.re (Matrix.trace_mul_comm A B)

private theorem rel_swap (P Q : S) (s : Fin 3) :
    E (rel Q P) s = (E (rel P Q) s)ᴴ := by
  have h (t : Fin 3) : rel Q P t = (rel P Q t)ᴴ := by
    simp [rel, Matrix.conjTranspose_mul]
  ext i j
  simp [E, cm, h, Matrix.hadamard_apply, Matrix.conjTranspose_apply,
    Complex.star_def, mul_comm]

private theorem tr_swap (R A B : M) :
    rt (D * Rᴴ * D * Aᴴ * B) = rt (D * R * D * Bᴴ * A) := by
  calc
    _ = rt ((D * Rᴴ * D * Aᴴ * B)ᴴ) := (rt_adj _).symm
    _ = rt (Bᴴ * A * D * R * D) := by
      simp [Matrix.conjTranspose_mul, dstar, mul_assoc]
    _ = rt ((Bᴴ * A) * (D * R * D)) := by rw [show Bᴴ * A * D * R * D =
        (Bᴴ * A) * (D * R * D) by noncomm_ring]
    _ = rt ((D * R * D) * (Bᴴ * A)) := rt_comm _ _
    _ = _ := by rw [show (D * R * D) * (Bᴴ * A) = D * R * D * Bᴴ * A by noncomm_ring]

private theorem cyc_cross (A B : S) (ha : A 0 + A 1 + A 2 = 0)
    (hb : B 0 + B 1 + B 2 = 0) (s : Fin 3) :
    (B s)ᴴ * A (s+1) - (B (s+1))ᴴ * A s =
      (B 0)ᴴ * A 1 - (B 1)ᴴ * A 0 := by
  have ha2 : A 2 = -(A 0 + A 1) := by
    calc
      A 2 = (A 0 + A 1 + A 2) - (A 0 + A 1) := by abel
      _ = _ := by rw [ha]; simp
  have hb2 : B 2 = -(B 0 + B 1) := by
    calc
      B 2 = (B 0 + B 1 + B 2) - (B 0 + B 1) := by abel
      _ = _ := by rw [hb]; simp
  fin_cases s <;> norm_num <;>
    simp only [ha2, hb2, Matrix.conjTranspose_neg, Matrix.conjTranspose_add] <;>
    noncomm_ring

private theorem phi_zero_difference (P Q : S)
    (hp : E P 0 + E P 1 + E P 2 = 0)
    (hq : E Q 0 + E Q 1 + E Q 2 = 0)
    (hr : E (rel P Q) 0 + E (rel P Q) 1 + E (rel P Q) 2 = 0) :
    Phi P Q - Phi Q P = 0 := by
  let C := (E Q 0)ᴴ * E P 1 - (E Q 1)ᴴ * E P 0
  unfold Phi
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ s : Fin 3, rt (D * E (rel P Q) s * D * C) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [rel_swap P Q s, tr_swap]
      rw [← rt_sub]
      rw [show D * E (rel P Q) s * D * (E Q s)ᴴ * E P (s+1) -
        D * E (rel P Q) s * D * (E Q (s+1))ᴴ * E P s =
        D * E (rel P Q) s * D * ((E Q s)ᴴ * E P (s+1) -
          (E Q (s+1))ᴴ * E P s) by noncomm_ring]
      rw [cyc_cross (E P) (E Q) hp hq s]
    _ = rt (D * (E (rel P Q) 0 + E (rel P Q) 1 + E (rel P Q) 2) * D * C) := by
      rw [Fin.sum_univ_three, ← rt_add, ← rt_add]
      congr 1
      noncomm_ring
    _ = 0 := by simp [hr, rt]

private theorem split_hadamard (U V Z L : M) :
    (2 : ℂ) • ((U ⊙ V) * D * (Z ⊙ L)) =
      ((U*D*Z) ⊙ (V*L)) + ((U*Z) ⊙ (V*D*L)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.hadamard_apply,
      Matrix.add_apply, Matrix.smul_apply] <;> ring

private theorem entry_expansion (P Q : S) (s : Fin 3) (k l : Fin 2)
    (hQ : ∀ t, Q t * (Q t)ᴴ = 1) :
    2 * (E (rel P Q) s * D * (E Q s)ᴴ) k l =
      conj ((Q s * D * (Q s)ᴴ * P s) l k) * P (s+1) l k +
      conj (P s l k) *
        (Q (s+1) * D * (Q (s+1))ᴴ * P (s+1)) l k := by
  -- The general split identity, with U=P*Q, V=conj(Pnext*Qnext),
  -- Z=Q*, L=conj(Qnext*), followed by Q Q*=I.
  let U := (P s)ᴴ * Q s
  let V := cm ((P (s+1))ᴴ * Q (s+1))
  let Z := (Q s)ᴴ
  let L := cm ((Q (s+1))ᴴ)
  have hB : (E Q s)ᴴ = Z ⊙ L := by
    ext i j
    simp [E, Z, L, cm, Matrix.hadamard_apply, Matrix.conjTranspose_apply,
      Complex.star_def]
  have hUZ : U*Z = (P s)ᴴ := by
    dsimp [U,Z]
    rw [mul_assoc, hQ s, mul_one]
  have hUDZ : U*D*Z = (P s)ᴴ * (Q s * D * (Q s)ᴴ) := by
    dsimp [U,Z]
    noncomm_ring
  have hVL : V*L = cm ((P (s+1))ᴴ) := by
    ext i j
    have hg : (P (s+1))ᴴ * Q (s+1) * (Q (s+1))ᴴ = (P (s+1))ᴴ := by
      rw [mul_assoc,hQ (s+1),mul_one]
    have hc := congrArg (fun X : M => conj (X i j)) hg
    simpa [V,L,cm,Matrix.mul_apply,map_add,map_mul,Fin.sum_univ_two] using hc
  have hVDL : V*D*L = cm ((P (s+1))ᴴ *
      (Q (s+1)*D*(Q (s+1))ᴴ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V,L,cm,D,Matrix.mul_apply,Fin.sum_univ_two,map_add,map_mul] <;> ring
  have hH (t : Fin 3) :
      (Q t * D * (Q t)ᴴ)ᴴ = Q t * D * (Q t)ᴴ := by
    simp [Matrix.conjTranspose_mul,dstar,mul_assoc]
  have h := congrArg (fun X : M => X k l) (split_hadamard U V Z L)
  have hUV : U ⊙ V = E (rel P Q) s := rfl
  rw [hUDZ,hUZ,hVL,hVDL,hUV,← hB] at h
  have h1 (t : Fin 3) :
      ((P t)ᴴ * (Q t * D * (Q t)ᴴ)) k l =
        conj ((Q t * D * (Q t)ᴴ * P t) l k) := by
    have hh : (Q t * D * (Q t)ᴴ * P t)ᴴ =
        (P t)ᴴ * (Q t * D * (Q t)ᴴ) := by
      rw [Matrix.conjTranspose_mul,hH]
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using
      (congrArg (fun X : M => X k l) hh).symm
  rw [Matrix.add_apply, Matrix.hadamard_apply, Matrix.hadamard_apply,
    h1 s] at h
  simp [Matrix.smul_apply, cm, Matrix.conjTranspose_apply, Complex.star_def,
    h1 (s+1)] at h
  simpa [mul_assoc] using h

private theorem scalar_reindex (z e : Fin 3 → ℂ)
    (hz : z 0 * conj (z 1) + z 1 * conj (z 2) + z 2 * conj (z 0) = 0) :
    (∑ s : Fin 3,
      ((conj (e s) * z (s+1) + conj (z s) * e (s+1)) *
        z (s+1) * conj (z (s+2))).re) =
      -(∑ s : Fin 3, Complex.normSq (z (s+1)) * (conj (e s) * z s).re) := by
  have hg (s : Fin 3) : z (s+1) * conj (z (s+2)) +
      z (s+2) * conj (z s) = -(z s * conj (z (s+1))) := by
    fin_cases s <;> norm_num <;> linear_combination hz
  calc
    _ = ∑ s : Fin 3, (conj (e s) * z (s+1) *
        (z (s+1) * conj (z (s+2)) + z (s+2) * conj (z s))).re := by
      norm_num [Fin.sum_univ_three,Complex.mul_re,Complex.mul_im,
        Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im] <;> ring
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro s _
      rw [hg s]
      simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
        Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im]
      ring

private theorem trace_entries (X Y : M) :
    rt (D*X*Y) =
      ∑ k : Fin 2, ∑ l : Fin 2, sign k * (X k l * Y l k).re := by
  simp only [rt,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  norm_num [D,sign,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;> ring

private theorem phi_value (a b c d : Fin 3 → ℂ)
    (ha : ∀ s, Complex.normSq (a s) + Complex.normSq (b s) = 1)
    (hc : ∀ s, Complex.normSq (c s) + Complex.normSq (d s) = 1)
    (hp : E (fun s => frame (a s) (b s)) 0 +
      E (fun s => frame (a s) (b s)) 1 +
      E (fun s => frame (a s) (b s)) 2 = 0) :
    let P : S := fun s => frame (a s) (b s)
    let Q : S := fun s => frame (c s) (d s)
    4 * Phi P Q = -(∑ s : Fin 3,
      (rt ((Q s * D * (Q s)ᴴ) * (P s * D * (P s)ᴴ)) +
      2 * profile (a (s+1)) * profile (c s))) := by
  dsimp only
  let P : S := fun s => frame (a s) (b s)
  let Q : S := fun s => frame (c s) (d s)
  let H : S := fun s => Q s * D * (Q s)ᴴ
  have hQ (s : Fin 3) : Q s * (Q s)ᴴ = 1 := frame_unit _ _ (hc s)
  have hz (l k : Fin 2) :
      P 0 l k * conj (P 1 l k) + P 1 l k * conj (P 2 l k) +
        P 2 l k * conj (P 0 l k) = 0 := by
    have h := congrArg (fun X : M => X l k) hp
    simpa [P,E,cm,Matrix.hadamard_apply,Matrix.add_apply] using h
  let Z := fun (s : Fin 3) (l k : Fin 2) => P s l k
  let N := fun (s : Fin 3) (l k : Fin 2) => (H s * P s) l k
  have hscalar (l k : Fin 2) := scalar_reindex (fun s => Z s l k)
    (fun s => N s l k) (hz l k)
  have hpart : 2 * Phi P Q =
      ∑ k : Fin 2, ∑ l : Fin 2, sign k *
        (∑ s : Fin 3, ((conj (N s l k) * Z (s+1) l k +
          conj (Z s l k) * N (s+1) l k) * Z (s+1) l k *
          conj (Z (s+2) l k)).re) := by
    unfold Phi
    rw [Finset.mul_sum]
    have hterm (s : Fin 3) :
        2 * rt (D * E (rel P Q) s * D * (E Q s)ᴴ * E P (s+1)) =
          ∑ k : Fin 2, ∑ l : Fin 2, sign k *
            ((conj (N s l k) * Z (s+1) l k +
              conj (Z s l k) * N (s+1) l k) * Z (s+1) l k *
              conj (Z (s+2) l k)).re := by
      rw [show D * E (rel P Q) s * D * (E Q s)ᴴ * E P (s+1) =
        D * (E (rel P Q) s * D * (E Q s)ᴴ) * E P (s+1) by noncomm_ring]
      rw [trace_entries,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have he := entry_expansion P Q s k l hQ
      have hh : 2 * ((E (rel P Q) s * D * (E Q s)ᴴ) k l *
          E P (s+1) l k).re =
          ((conj (N s l k) * Z (s+1) l k +
              conj (Z s l k) * N (s+1) l k) * Z (s+1) l k *
              conj (Z (s+2) l k)).re := by
        calc
          _ = ((2 * (E (rel P Q) s * D * (E Q s)ᴴ) k l) *
              E P (s+1) l k).re := by simp [Complex.mul_re,Complex.mul_im]; ring
          _ = _ := by
            rw [he]
            simp only [E,cm,Matrix.hadamard_apply,Z,N,H,add_assoc,mul_assoc,
              show (1 + 1 : Fin 3) = 2 by decide]
      rw [show 2 * (sign k * ((E (rel P Q) s * D * (E Q s)ᴴ) k l *
          E P (s+1) l k).re) =
          sign k * (2 * ((E (rel P Q) s * D * (E Q s)ᴴ) k l *
            E P (s+1) l k).re) by ring, hh]
    simp_rw [hterm]
    norm_num [Fin.sum_univ_three,Fin.sum_univ_two] <;> ring
  simp_rw [hscalar] at hpart
  have hw (s : Fin 3) (l k : Fin 2) :
      2 * sign k * Complex.normSq (Z (s+1) l k) =
        sign k + sign l * profile (a (s+1)) :=
    frame_weight _ _ (ha (s+1)) l k
  have hK (s : Fin 3) :
      (∑ k : Fin 2, ∑ l : Fin 2, sign k * (conj (N s l k) * Z s l k).re) =
        rt (H s * (P s * D * (P s)ᴴ)) := by
    -- This is tr((HP)* P D)=tr(H P D P*); use Hermitian H and real trace cycle.
    have hH : (H s)ᴴ = H s := by simp [H,Matrix.conjTranspose_mul,dstar,mul_assoc]
    have h' : rt ((H s * P s)ᴴ * P s * D) = rt (H s * (P s * D * (P s)ᴴ)) := by
      rw [Matrix.conjTranspose_mul,hH]
      rw [show (P s)ᴴ * H s * P s * D = (P s)ᴴ * (H s * P s * D) by noncomm_ring,
        rt_comm]
      congr 1
      noncomm_ring
    rw [← h']
    norm_num [rt,N,Z,D,sign,Matrix.trace_fin_two,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Complex.star_def,Fin.sum_univ_two,
      Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im] <;> ring
  have hD (s : Fin 3) :
      (∑ k : Fin 2, ∑ l : Fin 2, sign l * (conj (N s l k) * Z s l k).re) =
        2 * profile (c s) := by
    have hH : (H s)ᴴ = H s := by simp [H,Matrix.conjTranspose_mul,dstar,mul_assoc]
    have hP : P s * (P s)ᴴ = 1 := frame_unit _ _ (ha s)
    have h' : rt ((H s * P s)ᴴ * D * P s) = rt (H s * D) := by
      rw [Matrix.conjTranspose_mul,hH]
      rw [show (P s)ᴴ * H s * D * P s = (P s)ᴴ * (H s * D * P s) by noncomm_ring,
        rt_comm]
      rw [show H s * D * P s * (P s)ᴴ = H s * D * (P s * (P s)ᴴ) by noncomm_ring,
        hP,mul_one]
    have h'' : rt (H s * D) = 2 * profile (c s) := by
      have hcs := hc s
      simp only [H,Q,rt,Matrix.trace_fin_two,Matrix.mul_apply,
        Matrix.conjTranspose_apply,Fin.sum_univ_two]
      norm_num [frame,D,profile,Complex.star_def,Complex.mul_re,Complex.mul_im,
        Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
        Complex.normSq_apply] at hcs ⊢ <;> linarith
    rw [← h'',← h']
    norm_num [rt,N,Z,D,sign,Matrix.trace_fin_two,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Complex.star_def,Fin.sum_univ_two,
      Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im] <;> ring
  -- Finite distributivity, using actual modulus weight then the two trace evaluations.
  have hcomb : 4 * Phi P Q =
      -(∑ s : Fin 3, (∑ k : Fin 2, ∑ l : Fin 2,
        (sign k + sign l * profile (a (s+1))) *
          (conj (N s l k) * Z s l k).re)) := by
    rw [show 4 * Phi P Q = 2 * (2 * Phi P Q) by ring,hpart]
    calc
      _ = -(∑ s : Fin 3, (∑ k : Fin 2, ∑ l : Fin 2,
          (2 * sign k * Complex.normSq (Z (s+1) l k)) *
            (conj (N s l k) * Z s l k).re)) := by
        norm_num [Fin.sum_univ_three,Fin.sum_univ_two] <;> ring
      _ = _ := by simp_rw [hw]
  rw [hcomb]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [← hK s, show 2 * profile (a (s+1)) * profile (c s) =
    profile (a (s+1)) * (2 * profile (c s)) by ring, ← hD s]
  norm_num [Fin.sum_univ_two] <;> ring

/-- Adjacent actual SU(2) packet overlap profiles obey the signed-area
    obstruction whenever all three literal entrywise cyclic closures hold. -/
private theorem adjacent_profile_core
    (a b c d : Fin 3 → ℂ)
    (ha : ∀ s, Complex.normSq (a s) + Complex.normSq (b s) = 1)
    (hc : ∀ s, Complex.normSq (c s) + Complex.normSq (d s) = 1)
    (hp : E (fun s => frame (a s) (b s)) 0 +
      E (fun s => frame (a s) (b s)) 1 +
      E (fun s => frame (a s) (b s)) 2 = 0)
    (hq : E (fun s => frame (c s) (d s)) 0 +
      E (fun s => frame (c s) (d s)) 1 +
      E (fun s => frame (c s) (d s)) 2 = 0)
    (hr : E (rel (fun s => frame (a s) (b s)) (fun s => frame (c s) (d s))) 0 +
      E (rel (fun s => frame (a s) (b s)) (fun s => frame (c s) (d s))) 1 +
      E (rel (fun s => frame (a s) (b s)) (fun s => frame (c s) (d s))) 2 = 0) :
    ∑ s : Fin 3, (profile (a s) * profile (c (s+1)) -
      profile (a (s+1)) * profile (c s)) = 0 := by
  let P : S := fun s => frame (a s) (b s)
  let Q : S := fun s => frame (c s) (d s)
  have h0 := phi_zero_difference P Q hp hq hr
  have h1 := phi_value a b c d ha hc hp
  have h2 := phi_value c d a b hc ha hq
  dsimp only at h1 h2
  change 4 * Phi P Q = -(∑ s : Fin 3,
    (rt ((Q s * D * (Q s)ᴴ) * (P s * D * (P s)ᴴ)) +
      2 * profile (a (s+1)) * profile (c s))) at h1
  change 4 * Phi Q P = -(∑ s : Fin 3,
    (rt ((P s * D * (P s)ᴴ) * (Q s * D * (Q s)ᴴ)) +
      2 * profile (c (s+1)) * profile (a s))) at h2
  have htr (s : Fin 3) : rt ((Q s * D * (Q s)ᴴ) * (P s * D * (P s)ᴴ)) =
      rt ((P s * D * (P s)ᴴ) * (Q s * D * (Q s)ᴴ)) := rt_comm _ _
  simp only [Fin.sum_univ_three] at h1 h2 ⊢
  rw [htr 0,htr 1,htr 2] at h1
  linarith [h0,h1,h2]

/-- Literal sector-matrix version, suitable for composing with actual
    four-basis Bloch Gram and physical cyclic closure suppliers. -/
theorem adjacent_profile_collinear
    (P Q : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hP : ∀ s, P s = !![P s 0 0, P s 0 1; -conj (P s 0 1),conj (P s 0 0)])
    (hQ : ∀ s, Q s = !![Q s 0 0, Q s 0 1; -conj (Q s 0 1),conj (Q s 0 0)])
    (hnP : ∀ s, Complex.normSq (P s 0 0) + Complex.normSq (P s 0 1) = 1)
    (hnQ : ∀ s, Complex.normSq (Q s 0 0) + Complex.normSq (Q s 0 1) = 1)
    (hcP : ∀ l k, ∑ s : Fin 3, P s l k * conj (P (s+1) l k) = 0)
    (hcQ : ∀ l k, ∑ s : Fin 3, Q s l k * conj (Q (s+1) l k) = 0)
    (hcR : ∀ l k, ∑ s : Fin 3, ((P s)ᴴ * Q s) l k *
      conj (((P (s+1))ᴴ * Q (s+1)) l k) = 0) :
    ∑ s : Fin 3,
      ((2 * Complex.normSq (P s 0 0) - 1) *
        (2 * Complex.normSq (Q (s+1) 0 0) - 1) -
       (2 * Complex.normSq (P (s+1) 0 0) - 1) *
        (2 * Complex.normSq (Q s 0 0) - 1)) = 0 := by
  let a : Fin 3 → ℂ := fun s => P s 0 0
  let b : Fin 3 → ℂ := fun s => P s 0 1
  let c : Fin 3 → ℂ := fun s => Q s 0 0
  let d : Fin 3 → ℂ := fun s => Q s 0 1
  have hpf : P = fun s => frame (a s) (b s) := by
    funext s
    exact hP s
  have hqf : Q = fun s => frame (c s) (d s) := by
    funext s
    exact hQ s
  have hpc : E P 0 + E P 1 + E P 2 = 0 := by
    ext l k
    simpa [E,cm,Matrix.hadamard_apply,Matrix.add_apply, Fin.sum_univ_three] using hcP l k
  have hqc : E Q 0 + E Q 1 + E Q 2 = 0 := by
    ext l k
    simpa [E,cm,Matrix.hadamard_apply,Matrix.add_apply, Fin.sum_univ_three] using hcQ l k
  have hrc : E (rel P Q) 0 + E (rel P Q) 1 + E (rel P Q) 2 = 0 := by
    ext l k
    simpa [rel,E,cm,Matrix.hadamard_apply,Matrix.add_apply, Fin.sum_univ_three] using hcR l k
  rw [hpf] at hpc
  rw [hqf] at hqc
  rw [hpf,hqf] at hrc
  simpa [a,c,profile] using adjacent_profile_core a b c d hnP hnQ hpc hqc hrc

#print axioms adjacent_profile_collinear

end D5.S3.Quantum.FourierCircuit.MonochromeCollinearity
