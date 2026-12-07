/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prime-order matrix lifting through reduction on prime-power residue rings. -/

import D5.S3.FiniteGroups.NormalSubgroupOrders.Construction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.ZMod.LocalRing

namespace D5.S3.FiniteGroups.NormalSubgroupOrders

open Matrix

set_option autoImplicit false

section Lift

variable {p k f : ℕ} [Fact p.Prime] [NeZero (p ^ k)] (hk : 0 < k)

private abbrev reduction : ZMod (p ^ k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)

abbrev reduceGL : GL (Fin f) (ZMod (p ^ k)) →* GL (Fin f) (ZMod p) :=
  GeneralLinearGroup.map (reduction (p := p) hk)

omit [NeZero (p ^ k)] in
private theorem lift_det {M : Matrix (Fin f) (Fin f) (ZMod (p ^ k))}
    (h : IsUnit (M.map (reduction (p := p) hk))) : IsUnit M.det := by
  let := ZMod.isLocalHom_castHom_pow (n := p) hk.ne'
  apply isUnit_of_map_unit (reduction (p := p) hk) M.det
  rw [RingHom.map_det]
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

omit [NeZero (p ^ k)] in
private theorem reduceGL_surjective : Function.Surjective (reduceGL (p := p) (f := f) hk) := by
  intro A
  choose x hx using fun (i j : Fin f) => ZMod.castHom_surjective (dvd_pow_self p hk.ne') (A.val i j)
  let M : Matrix (Fin f) (Fin f) (ZMod (p ^ k)) := Matrix.of x
  have hM : M.map (reduction (p := p) hk) = A.val := Matrix.ext hx
  refine ⟨GeneralLinearGroup.mk'' M (lift_det hk (hM ▸ A.isUnit)), Units.ext ?_⟩
  exact hM

omit [NeZero (p ^ k)] in
private theorem scalar_kernel_card :
    Nat.card (reduction (p := p) hk).toAddMonoidHom.ker = p ^ (k - 1) := by
  have hp := (Fact.out : p.Prime)
  have h := Subgroup.card_ker_mul_card_of_surjective
    (f := (reduction (p := p) hk).toAddMonoidHom.toMultiplicative)
    (ZMod.castHom_surjective (dvd_pow_self p hk.ne'))
  change Nat.card (reduction (p := p) hk).toAddMonoidHom.ker *
    Nat.card (ZMod p) = Nat.card (ZMod (p ^ k)) at h
  rw [Nat.card_zmod, Nat.card_zmod] at h
  exact Nat.eq_of_mul_eq_mul_right hp.pos (h.trans (by
    rw [← pow_succ, Nat.sub_add_cancel hk]))

private noncomputable def kernelMatrixEquiv :
    (reduceGL (p := p) (f := f) hk).ker ≃ (Fin f → Fin f → (reduction (p := p) hk).toAddMonoidHom.ker) where
  toFun A i j :=
    ⟨A.val.val i j - (1 : Matrix (Fin f) (Fin f) (ZMod (p ^ k))) i j, by
      have h := congrArg (fun B : GL (Fin f) (ZMod p) => B.val i j)
        (show reduceGL hk A.val = 1 from A.property)
      change reduction (p := p) hk (A.val.val i j) =
        (1 : Matrix (Fin f) (Fin f) (ZMod p)) i j at h
      change reduction (p := p) hk (_ - _) = 0
      rw [map_sub, h]
      have hone := congrArg (fun X : Matrix (Fin f) (Fin f) (ZMod p) => X i j)
        ((reduction (p := p) hk).mapMatrix.map_one)
      change reduction (p := p) hk ((1 : Matrix (Fin f) (Fin f) (ZMod (p ^ k))) i j) = _ at hone
      rw [hone, sub_self]⟩
  invFun X := by
    let M := 1 + Matrix.of fun i j => (X i j).val
    have hM : M.map (reduction (p := p) hk) = 1 := by
      change (reduction (p := p) hk).mapMatrix M = 1
      rw [map_add, map_one]
      have hz : (reduction (p := p) hk).mapMatrix (Matrix.of fun i j => (X i j).val) = 0 :=
        Matrix.ext fun i j => (X i j).property
      rw [hz, add_zero]
    refine ⟨GeneralLinearGroup.mk'' M (lift_det hk (hM.symm ▸ isUnit_one)), Units.ext hM⟩
  left_inv A := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    change (1 : Matrix (Fin f) (Fin f) (ZMod (p ^ k))) i j +
      (A.val.val i j - (1 : Matrix (Fin f) (Fin f) (ZMod (p ^ k))) i j) = A.val.val i j
    abel
  right_inv X := by
    funext i j
    apply Subtype.ext
    change (1 : Matrix (Fin f) (Fin f) (ZMod (p ^ k))) i j +
      (X i j).val - (1 : Matrix (Fin f) (Fin f) (ZMod (p ^ k))) i j = (X i j).val
    abel

omit [NeZero (p ^ k)] in
/-- The entire reduction kernel has p-power order, including characteristic two. -/
theorem card_reduceGL_kernel :
    Nat.card (reduceGL (p := p) (f := f) hk).ker = p ^ ((k - 1) * f * f) := by
  rw [Nat.card_congr (kernelMatrixEquiv (p := p) (f := f) hk), Nat.card_fun, Nat.card_fun, Nat.card_fin,
    scalar_kernel_card (p := p) hk, ← pow_mul, ← pow_mul, Nat.mul_assoc]

omit [NeZero (p ^ k)] in
/-- Every order-q residue matrix has a lift of the same order if p and q are distinct.
Its reduction is a power with exponent coprime to q. -/
theorem lift_prime_order {q : ℕ} (hq : q.Prime) (hpq : p ≠ q)
    (A : GL (Fin f) (ZMod p)) (hA : orderOf A = q) :
    ∃ (T : GL (Fin f) (ZMod (p ^ k))) (e : ℕ),
      orderOf T = q ∧ e.Coprime q ∧ reduceGL hk T = A ^ e := by
  obtain ⟨M, hM⟩ := reduceGL_surjective (p := p) hk A
  let s := (k - 1) * f * f
  have hker : M ^ q ∈ (reduceGL (p := p) (f := f) hk).ker := by
    change reduceGL hk (M ^ q) = 1
    rw [map_pow, hM, ← hA, pow_orderOf_eq_one]
  have hpow : (M ^ q) ^ p ^ s = 1 := by
    have h := pow_card_eq_one' (x := (⟨M ^ q, hker⟩ : (reduceGL (p := p) (f := f) hk).ker))
    rw [card_reduceGL_kernel (p := p) (f := f) hk] at h
    exact congrArg Subtype.val h
  have hcop := ((Nat.coprime_primes (Fact.out : p.Prime) hq).2 hpq).pow_left s
  have hT : reduceGL hk (M ^ p ^ s) = A ^ p ^ s := by rw [map_pow, hM]
  have hA' : orderOf (A ^ p ^ s) = q :=
    (Nat.Coprime.orderOf_pow (hA.symm ▸ hcop.symm)).trans hA
  refine ⟨M ^ p ^ s, p ^ s, ?_, hcop, hT⟩
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rwa [← pow_mul, Nat.mul_comm, pow_mul]
  · have h := orderOf_map_dvd (reduceGL hk) (M ^ p ^ s)
    rwa [hT, hA'] at h

end Lift

end D5.S3.FiniteGroups.NormalSubgroupOrders
