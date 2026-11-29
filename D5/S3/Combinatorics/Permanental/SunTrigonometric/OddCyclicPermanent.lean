/- GID: D5/S3/Combinatorics/Permanental/SunTrigonometric/OddCyclicPermanent
   generality: G
   mirror-B: none(waiver:covered-by-sun-trigonometric-permanents-blueprint)
   mirror-E: none(waiver:direct-lean-proof-component)
   anchors: []
   utility: none
   digest: Character orthogonality compares an odd cyclic permanent with its augmentation. -/

module

public import D5.S3.Combinatorics.Permanental.SunTrigonometric.PermanentCycles
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
Inversion-invariant integer coefficients on an odd cyclic group give integral
half-character sums. The cycle expansion transfers the comparison with the
augmentation to permanents.
-/

@[expose] public section

open Finset

namespace Omega.OddCyclic

/-- The representative of the positive half with index `i`, starting at one. -/
abbrev positive (m : ℕ) (i : Fin m) : ZMod (m + m + 1) :=
  ((i.val + 1 : ℕ) : ZMod (m + m + 1))

/-- Evaluation at the additive character of frequency `j`. -/
noncomputable def evaluate {n : ℕ} [NeZero n] (j : ZMod n) :
    AddMonoidAlgebra ℤ (ZMod n) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (ZMod n) (ZMod.stdAddChar.mulShift j).toMonoidHom

/-- The integral augmentation sends each group element to one. -/
noncomputable def augmentation {n : ℕ} : AddMonoidAlgebra ℤ (ZMod n) →ₐ[ℤ] ℤ :=
  AddMonoidAlgebra.lift ℤ ℤ (ZMod n) 1

@[simp] theorem augmentation_single {n : ℕ} (k : ZMod n) (c : ℤ) :
    augmentation (AddMonoidAlgebra.single k c) = c := by
  simp [augmentation]

/-- The automorphism induced by negation on the underlying additive group. -/
noncomputable def invert {n : ℕ} : AddMonoidAlgebra ℤ (ZMod n) →+* AddMonoidAlgebra ℤ (ZMod n) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddEquiv.neg (ZMod n)).toAddMonoidHom

@[simp] theorem evaluate_single {n : ℕ} [NeZero n] (j k : ZMod n) (c : ℤ) :
    evaluate j (AddMonoidAlgebra.single k c) = (c : ℂ) * ZMod.stdAddChar (j * k) := by
  simp [evaluate, zsmul_eq_mul]

@[simp] theorem invert_single {n : ℕ} (k : ZMod n) (c : ℤ) :
    invert (AddMonoidAlgebra.single k c) = AddMonoidAlgebra.single (-k) c := by
  simp [invert]

@[simp] theorem evaluate_zero {n : ℕ} [NeZero n] (f : AddMonoidAlgebra ℤ (ZMod n)) :
    evaluate 0 f = (augmentation f : ℂ) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single a b => simp
  | add x y hx hy => simp [hx, hy]

private theorem sum_pair (m : ℕ) {A : Type*} [AddCommMonoid A]
    (f : ZMod (m + m + 1) → A) (hf : ∀ j, f (-j) = f j) :
    ∑ j, f j = f 0 + (∑ i : Fin m, f (positive m i)) + ∑ i : Fin m, f (positive m i) := by
  rw [← (ZMod.finEquiv (m + m + 1)).toEquiv.sum_comp f]
  have hval (i : Fin (m + m + 1)) :
      (ZMod.finEquiv (m + m + 1)).toEquiv i = (i.val : ZMod (m + m + 1)) :=
    (ZMod.natCast_zmod_val ((ZMod.finEquiv (m + m + 1)) i)).symm
  simp only [hval, Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero]
  rw [Fin.sum_univ_add, ← add_assoc]
  change f 0 + (∑ i : Fin m, f (positive m i)) +
    (∑ i : Fin m, f ((m + i.val + 1 : ℕ) : ZMod (m + m + 1))) = _
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  change f ((m + i.val + 1 : ℕ) : ZMod (m + m + 1)) = f (positive m i.rev)
  rw [← hf (positive m i.rev)]
  congr 1
  apply eq_neg_of_add_eq_zero_left
  simp only [positive, ← Nat.cast_add]
  have hv : (m + i.val + 1) + (i.rev.val + 1) = m + m + 1 := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  rw [hv, ZMod.natCast_self]

private theorem evaluate_neg {n : ℕ} [NeZero n] (j : ZMod n)
    (f : AddMonoidAlgebra ℤ (ZMod n)) : evaluate (-j) f = evaluate j (invert f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single k c => simp
  | add x y hx hy => simp [hx, hy]

private theorem sum_evaluate {n : ℕ} [NeZero n] (f : AddMonoidAlgebra ℤ (ZMod n)) :
    ∑ j : ZMod n, evaluate j f = (n : ℂ) * (f.coeff 0 : ℂ) := by
  classical
  have h (j : ZMod n) :
      evaluate j f = ∑ k : ZMod n, (f.coeff k : ℂ) * ZMod.stdAddChar (j * k) := by
    unfold evaluate
    rw [AddMonoidAlgebra.lift_apply']
    change (f.coeff.sum fun k c => (c : ℂ) * ZMod.stdAddChar (j * k)) = _
    exact Finsupp.sum_fintype _ _ (fun _ => by simp)
  simp_rw [h]
  rw [Finset.sum_comm]
  have horth (k : ZMod n) :
      ∑ j : ZMod n, (ZMod.stdAddChar (N := n)) (j * k) =
        if k = 0 then (n : ℂ) else 0 := by
    simpa only [ZMod.card, apply_ite, Nat.cast_zero] using
      AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar n)
  simp_rw [← Finset.mul_sum, horth]
  rw [Finset.sum_eq_single 0]
  · simp [mul_comm]
  · intro b _ hb
    simp [hb]
  · simp

private theorem coeff_neg {n : ℕ} (f : AddMonoidAlgebra ℤ (ZMod n)) (hf : invert f = f)
    (j : ZMod n) : f.coeff (-j) = f.coeff j := by
  have h := congrArg (fun g : AddMonoidAlgebra ℤ (ZMod n) => g.coeff j) hf
  change Finsupp.mapDomain (fun x : ZMod n => -x) f.coeff j = f.coeff j at h
  have hinj : Function.Injective (fun x : ZMod n => -x) := neg_injective
  have he := Finsupp.mapDomain_apply_of_injective hinj f.coeff (-j)
  rw [neg_neg, h] at he
  exact he.symm

private theorem augmentation_eq_sum {n : ℕ} [NeZero n]
    (f : AddMonoidAlgebra ℤ (ZMod n)) :
    augmentation f = ∑ j, f.coeff j := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single k c => simp [AddMonoidAlgebra.coeff_single]
  | add x y hx hy => simp [Finset.sum_add_distrib, hx, hy]

/-- Half the nontrivial evaluations of an inversion-invariant integral group
algebra element sum to `m` times its augmentation minus the order times the
positive-half coefficient sum. -/
theorem sum_evaluate_positive (m : ℕ)
    (f : AddMonoidAlgebra ℤ (ZMod (m + m + 1))) (hf : invert f = f) :
    ∑ j : Fin m, evaluate (positive m j) f =
      ((m * augmentation f -
        (m + m + 1 : ℤ) * ∑ j : Fin m, f.coeff (positive m j) : ℤ) : ℂ) := by
  have hc := (sum_pair m (fun j => f.coeff j) (coeff_neg f hf))
  rw [← augmentation_eq_sum] at hc
  have hs := sum_pair m (fun j => evaluate j f) (fun j => by rw [evaluate_neg, hf])
  rw [sum_evaluate, evaluate_zero] at hs
  have hcc : (augmentation f : ℂ) =
      (f.coeff 0 : ℂ) + (∑ i : Fin m, (f.coeff (positive m i) : ℂ)) +
        ∑ i : Fin m, (f.coeff (positive m i) : ℂ) := by
    exact_mod_cast hc
  push_cast at hs ⊢
  rw [hcc] at hs ⊢
  simp only [positive, Nat.cast_add, Nat.cast_one] at hs ⊢
  linear_combination (-1 / 2 : ℂ) * hs

open Classical in
/-- The permanent of the positive-half evaluation matrix is an integer.
Modulo the odd group order, it agrees with the permanent of the constant-row
matrix of augmentations. -/
theorem permanent_evaluate_positive (m : ℕ)
    (f : Fin m → AddMonoidAlgebra ℤ (ZMod (m + m + 1)))
    (hf : ∀ k, invert (f k) = f k) :
    ∃ p : ℤ,
      (Matrix.of fun j k => evaluate (positive m j) (f k)).permanent = (p : ℂ) ∧
      ((m + m + 1 : ℕ) : ℤ) ∣ p - (m.factorial : ℤ) * ∏ k, augmentation (f k) := by
  let n : ℕ := m + m + 1
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j k => evaluate (positive m j) (f k)
  let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun _ k => augmentation (f k)
  let F (σ : Equiv.Perm (Fin m)) (c : Permanent.Cycles σ) :=
    ∏ k with Permanent.cycle σ k = c, f k
  let q (σ : Equiv.Perm (Fin m)) (c : Permanent.Cycles σ) : ℤ :=
    (m : ℤ) * augmentation (F σ c) -
      (n : ℤ) * ∑ j : Fin m, (F σ c).coeff (positive m j)
  let p : ℤ := ∑ σ : Equiv.Perm (Fin m), (σ.sign : ℤ) * ∏ c, q σ c
  have hA (σ : Equiv.Perm (Fin m)) (c : Permanent.Cycles σ) :
      (∑ j, ∏ k with Permanent.cycle σ k = c, A j k) = (q σ c : ℂ) := by
    change (∑ j : Fin m, ∏ k with Permanent.cycle σ k = c,
      evaluate (positive m j) (f k)) = _
    simp_rw [← map_prod]
    change (∑ j : Fin m, evaluate (positive m j) (F σ c)) = _
    apply sum_evaluate_positive
    simp only [F, map_prod, hf]
  have hB (σ : Equiv.Perm (Fin m)) (c : Permanent.Cycles σ) :
      (∑ j, ∏ k with Permanent.cycle σ k = c, B j k) = (m : ℤ) * augmentation (F σ c) := by
    simp [B, F, map_prod, nsmul_eq_mul]
  have hBperm : B.permanent = (m.factorial : ℤ) * ∏ k, augmentation (f k) := by
    simp [Matrix.permanent, B, Fintype.card_perm, nsmul_eq_mul]
  refine ⟨p, ?_, ?_⟩
  · change A.permanent = (p : ℂ)
    rw [Permanent.permanent_eq_sum_sign_cycles]
    simp only [hA, p, Int.cast_sum, Int.cast_mul, Int.cast_prod]
  · change (n : ℤ) ∣ p - _
    rw [← hBperm, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    rw [Permanent.permanent_eq_sum_sign_cycles]
    simp [p, q, hB]

end Omega.OddCyclic
