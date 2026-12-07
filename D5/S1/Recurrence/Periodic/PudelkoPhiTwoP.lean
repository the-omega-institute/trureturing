/- GID: D5/S1/Recurrence/Periodic/PudelkoPhiTwoP
   generality: G
   mirror-B: D5/B/S1/Recurrence/Periodic/PudelkoPhiTwoP
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Exact alternating cyclotomic period counts for every odd prime and positive modulus. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
For an odd prime p the coefficients of the cyclotomic polynomial Φ₂ₚ are
the alternating signs (-1)^i for 0 ≤ i < p. Multiplying terms by
(-1)^n identifies the actual recurrence with a zero-sum cyclic word.
Advancing one index negates and rotates the word. The Chinese remainder
equivalence identifies actual shifts with the action of ZMod 2 × ZMod p.
The least-period block criterion links the quotient to the paper's
notion of distinct periods over every initial vector. Counting fixed
words and applying the finite-action orbit formula proves the uniform
count and the four divisibility cases of equation (5).
-/

set_option autoImplicit false

namespace D5.S1.Recurrence.Periodic.PudelkoPhiTwoP

open Function
open scoped BigOperators

section WordsConstruction

/-- The word indexed by residues modulo the rotation length. -/
private abbrev Words (p : ℕ) (A : Type*) [NeZero p] [AddCommGroup A] :=
  {w : ZMod p → A // ∑ i, w i = 0}

private instance {p : ℕ} {A : Type*} [AddCommGroup A] [NeZero p] [Finite A] :
    Finite (Words p A) := by
  infer_instance

variable {p : ℕ} {A : Type*} [AddCommGroup A] [NeZero p]

private theorem sum_residues {B : Type*} [AddCommMonoid B] (f : ZMod p → B) :
    (∑ i : ZMod p, f i) = ∑ i ∈ Finset.range p, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  have hcast (i : Fin p) : (ZMod.finEquiv p) i = (i.val : ZMod p) := by
    cases p with
    | zero => exact i.elim0
    | succ k => exact (ZMod.natCast_zmod_val ((ZMod.finEquiv (k + 1)) i)).symm
  simpa only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hcast] using
    (ZMod.finEquiv p).toEquiv.sum_comp f

/-- An indexed zero-sum word has one dependent coordinate. -/
private def finWordsEquiv (k : ℕ) :
    {w : Fin (k + 1) → A // ∑ i, w i = 0} ≃ (Fin k → A) where
  toFun w i := w.val i.castSucc
  invFun v := ⟨Fin.snoc v (-∑ i, v i), by rw [Fin.sum_univ_castSucc]; simp⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun _ => by simp) i
    have hw := w.property
    rw [Fin.sum_univ_castSucc] at hw
    simpa using (eq_neg_of_add_eq_zero_right hw).symm
  right_inv v := by
    funext i
    simp

/-- The first `p - 1` coordinates, in the ordinary residue order. -/
private def wordInitial : Words p A ≃ (Fin (p - 1) → A) := by
  have hp : p ≠ 0 := NeZero.ne p
  cases p with
  | zero => contradiction
  | succ k =>
    let e := Equiv.arrowCongr (ZMod.finEquiv (k + 1)).toEquiv.symm (Equiv.refl A)
    exact (e.subtypeEquiv (p := fun w => ∑ i, w i = 0) (q := fun w => ∑ i, w i = 0)
      (fun w => by
        change (∑ i, w i = 0) ↔ (∑ i, w ((ZMod.finEquiv (k + 1)) i) = 0)
        rw [show (∑ i, w ((ZMod.finEquiv (k + 1)) i)) = ∑ i, w i from
          (ZMod.finEquiv (k + 1)).toEquiv.sum_comp w])).trans (finWordsEquiv k)

private theorem wordInitial_apply (w : Words p A) (i : Fin (p - 1)) :
    wordInitial w i = w.val (i.val : ZMod p) := by
  have hp : p ≠ 0 := NeZero.ne p
  cases p with
  | zero => contradiction
  | succ k =>
    change w.val ((ZMod.finEquiv (k + 1)) i.castSucc) = w.val _
    rw [← ZMod.natCast_zmod_val ((ZMod.finEquiv (k + 1)) i.castSucc)]
    rfl

/-- The sign of a residue modulo two. -/
private def sign (e : ZMod 2) : ℤ := if e = 0 then 1 else -1

@[simp] private theorem sign_zero : sign 0 = 1 := rfl
@[simp] private theorem sign_one : sign 1 = -1 := rfl

private theorem sign_add (e f : ZMod 2) : sign (e + f) = sign e * sign f := by
  fin_cases e <;> fin_cases f <;> decide

private theorem sign_natCast (n : ℕ) : sign (n : ZMod 2) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, sign_add, ih, sign_one, pow_succ]

/-- The first component controls negation and the second controls translation. -/
private abbrev ShiftGroup (p : ℕ) := ZMod 2 × ZMod p

private instance wordAction : AddAction (ShiftGroup p) (Words p A) where
  vadd g w := ⟨fun i => sign g.1 • w.val (i + g.2), by
    have hs : (∑ i, w.val (i + g.2)) = 0 :=
      (Equiv.sum_comp (Equiv.addRight g.2) w.val).trans w.property
    rw [← Finset.smul_sum, hs, smul_zero]⟩
  zero_vadd w := by
    apply Subtype.ext
    funext i
    change sign 0 • w.val (i + 0) = w.val i
    simp
  add_vadd g h w := by
    apply Subtype.ext
    funext i
    change sign (g.1 + h.1) • w.val (i + (g.2 + h.2)) =
      sign g.1 • (sign h.1 • w.val (i + g.2 + h.2))
    rw [sign_add, mul_smul, add_assoc]

/-- Advancing the original recurrence by (k) shifts both sign and position. -/
private def shiftResidue (p k : ℕ) : ShiftGroup p := (k, k)

private theorem shiftResidue_vadd_apply (k : ℕ) (w : Words p A) (i : ZMod p) :
    ((shiftResidue p k +ᵥ w : Words p A)).val i =
      ((-1 : ℤ) ^ k) • w.val (i + (k : ZMod p)) := by
  change sign (k : ZMod 2) • w.val (i + (k : ZMod p)) = _
  rw [sign_natCast]

private theorem shiftResidue_surjective (h : Nat.Coprime 2 p) :
    Function.Surjective (shiftResidue p) := by
  intro g
  let e := ZMod.chineseRemainder h
  let x := e.symm g
  let : NeZero (2 * p) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne p)⟩
  refine ⟨x.val, ?_⟩
  calc
    shiftResidue p x.val = e (x.val : ZMod (2 * p)) := by
      rw [map_natCast]
      rfl
    _ = g := by rw [ZMod.natCast_zmod_val]; exact e.apply_symm_apply g

end WordsConstruction

section RecurrenceConstruction

variable {p : ℕ} {A : Type*} [AddCommGroup A]

/-- The coefficients of `Φ₂ₚ` are `(-1)^i` for `0 ≤ i < p`. -/
def IsSolution (p : ℕ) (a : ℕ → A) : Prop :=
  ∀ n, (∑ i ∈ Finset.range p, ((-1 : ℤ) ^ i) • a (n + i)) = 0

abbrev Solutions (p : ℕ) (A : Type*) [AddCommGroup A] :=
  {a : ℕ → A // IsSolution p a}

/-- Multiply coordinate `n` by `(-1)^n`. -/
private def twist (a : ℕ → A) (n : ℕ) : A := ((-1 : ℤ) ^ n) • a n

private theorem sign_cancel (n : ℕ) : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem twist_involutive : Involutive (twist (A := A)) := by
  intro a
  funext n
  simp only [twist, ← mul_smul, sign_cancel, one_smul]

private theorem sum_twist (a : ℕ → A) (n : ℕ) :
    (∑ i ∈ Finset.range p, twist a (n + i)) =
      ((-1 : ℤ) ^ n) • (∑ i ∈ Finset.range p, ((-1 : ℤ) ^ i) • a (n + i)) := by
  rw [Finset.smul_sum]
  simp only [twist, pow_add, mul_smul]

private theorem isSolution_iff_twist (a : ℕ → A) :
    IsSolution p a ↔ ∀ n, (∑ i ∈ Finset.range p, twist a (n + i)) = 0 := by
  simp only [IsSolution, sum_twist]
  apply forall_congr'
  intro n
  constructor
  · intro h
    rw [h, smul_zero]
  · intro h
    have h' := congrArg (((-1 : ℤ) ^ n) • ·) h
    simpa only [← mul_smul, sign_cancel, one_smul, smul_zero] using h'

private theorem sumWindow_step {b : ℕ → A} (hp : 0 < p) (n : ℕ) :
    (∑ i ∈ Finset.range p, b (n + 1 + i)) =
      (∑ i ∈ Finset.range p, b (n + i)) ↔ b (n + p) = b n := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  conv_lhs =>
    rw [Finset.sum_range_succ]
    rhs
    rw [Finset.sum_range_succ']
  simp only [Nat.add_zero, Nat.add_right_comm n 1, Nat.add_assoc,
    add_right_inj]

private theorem twist_periodic [NeZero p] (a : Solutions p A) : Periodic (twist a.val) p := by
  intro n
  have h := (isSolution_iff_twist a.val).mp a.property
  exact (sumWindow_step (Nat.pos_of_ne_zero (NeZero.ne p)) n).mp ((h (n + 1)).trans (h n).symm)

variable [NeZero p]

/-- Sign-twisted recurrence solutions are exactly the zero-sum cyclic words. -/
private def solutionWords : Solutions p A ≃ Words p A where
  toFun a := ⟨fun i => twist a.val i.val, by
    rw [sum_residues]
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      (∑ i : Fin p, twist a.val (i.val : ZMod p).val) = ∑ i : Fin p, twist a.val i.val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ZMod.val_natCast_of_lt i.isLt]
      _ = 0 := by
        rw [Fin.sum_univ_eq_sum_range]
        simpa using (isSolution_iff_twist a.val).mp a.property 0⟩
  invFun w := ⟨twist (fun n => w.val n), by
    apply (isSolution_iff_twist _).mpr
    rw [twist_involutive _]
    intro n
    calc
      (∑ i ∈ Finset.range p, w.val ((n + i : ℕ) : ZMod p)) =
          ∑ i : ZMod p, w.val (i + n) := by
        rw [sum_residues]
        simp only [Nat.cast_add, add_comm (n : ZMod p)]
      _ = 0 := (Equiv.sum_comp (Equiv.addRight (n : ZMod p)) w.val).trans w.property⟩
  left_inv a := by
    apply Subtype.ext
    change twist (fun n => twist a.val (n : ZMod p).val) = a.val
    have h : (fun n : ℕ => twist a.val (n : ZMod p).val) = twist a.val := by
      funext n
      rw [ZMod.val_natCast, (twist_periodic a).map_mod_nat]
    rw [h, twist_involutive]
  right_inv w := by
    apply Subtype.ext
    funext i
    change twist (twist (fun n => w.val n)) i.val = w.val i
    rw [twist_involutive, ZMod.natCast_zmod_val]

/-- Restriction to the `p - 1` freely specifiable original initial terms. -/
def initialValues : Solutions p A ≃ (Fin (p - 1) → A) :=
  solutionWords.trans (wordInitial.trans
    { toFun := fun v i => ((-1 : ℤ) ^ i.val) • v i
      invFun := fun v i => ((-1 : ℤ) ^ i.val) • v i
      left_inv := fun v => funext fun i => by simp only [← mul_smul, sign_cancel, one_smul]
      right_inv := fun v => funext fun i => by simp only [← mul_smul, sign_cancel, one_smul] })

theorem initialValues_apply (a : Solutions p A) (i : Fin (p - 1)) :
    initialValues a i = a.val i.val := by
  change ((-1 : ℤ) ^ i.val) • wordInitial (solutionWords a) i = _
  rw [wordInitial_apply]
  change ((-1 : ℤ) ^ i.val) • twist a.val (i.val : ZMod p).val = _
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt (Nat.sub_le _ _)), twist, ← mul_smul,
    sign_cancel, one_smul]

/-- Advance a solution by `k` actual time steps. -/
def shift (k : ℕ) (a : Solutions p A) : Solutions p A :=
  ⟨fun n => a.val (n + k), by
    intro n
    change (∑ i ∈ Finset.range p, ((-1 : ℤ) ^ i) • a.val (n + i + k)) = 0
    simp_rw [Nat.add_right_comm n _ k]
    exact a.property (n + k)⟩

/-- The action of any original shift on the transformed word. -/
private theorem solutionWords_shift (k : ℕ) (a : Solutions p A) :
    solutionWords (shift k a) = shiftResidue p k +ᵥ solutionWords a := by
  apply Subtype.ext
  funext i
  change twist (shift k a).val i.val = ((shiftResidue p k +ᵥ solutionWords a : Words p A)).val i
  rw [shiftResidue_vadd_apply]
  change ((-1 : ℤ) ^ i.val) • a.val (i.val + k) =
    ((-1 : ℤ) ^ k) • twist a.val (i + (k : ZMod p)).val
  have hidx : (i + (k : ZMod p)).val = (i.val + k) % p := by
    calc
      (i + (k : ZMod p)).val = (((i.val : ZMod p) + (k : ZMod p))).val := by
        rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [← Nat.cast_add, ZMod.val_natCast]
  rw [hidx, (twist_periodic a).map_mod_nat, twist, pow_add, ← mul_smul, ← mul_assoc,
    mul_comm ((-1 : ℤ) ^ k) ((-1 : ℤ) ^ i.val), mul_assoc, sign_cancel, mul_one]

/-- Every original solution is periodic from index zero. -/
theorem solution_periodic (a : Solutions p A) : Periodic a.val (2 * p) := by
  have hshift : shift (2 * p) a = a := by
    apply solutionWords.injective
    rw [solutionWords_shift]
    have hzero : shiftResidue p (2 * p) = 0 := by
      apply Prod.ext
      · change (((2 * p : ℕ) : ZMod 2)) = 0
        rw [Nat.cast_mul]
        have htwo := ZMod.natCast_self 2
        exact mul_eq_zero_of_left htwo _
      · change (((2 * p : ℕ) : ZMod p)) = 0
        rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rw [hzero, zero_vadd]
  intro n
  exact congrArg (fun s : Solutions p A => s.val n) hshift

/-- The relation on full solutions induced by cyclic shifts of their period words. -/
def periodSetoid : Setoid (Solutions p A) :=
  (AddAction.orbitRel (ShiftGroup p) (Words p A)).comap solutionWords

theorem periodSetoid_iff (h : Nat.Coprime 2 p) (a b : Solutions p A) :
    periodSetoid.r a b ↔ ∃ k : ℕ, shift k a = b := by
  let r := AddAction.orbitRel (ShiftGroup p) (Words p A)
  change r.r (solutionWords a) (solutionWords b) ↔ _
  rw [show r.r (solutionWords a) (solutionWords b) ↔ r.r (solutionWords b) (solutionWords a)
    from ⟨r.symm, r.symm⟩]
  change (AddAction.orbitRel (ShiftGroup p) (Words p A)) (solutionWords b) (solutionWords a) ↔ _
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨k, rfl⟩ := shiftResidue_surjective h g
    exact ⟨k, solutionWords.injective ((solutionWords_shift k a).trans hg)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨shiftResidue p k, (solutionWords_shift k a).symm⟩

/-- Distinct periods of the recurrence, with cyclically shifted solutions identified. -/
abbrev Periods (p : ℕ) (A : Type*) [AddCommGroup A] [NeZero p] :=
  Quotient (periodSetoid (p := p) (A := A))

/-- The recurrence period classes are precisely the orbits of the word action. -/
private def periodsEquivOrbits :
    Periods p A ≃ AddAction.orbitRel.Quotient (ShiftGroup p) (Words p A) :=
  Quotient.congr solutionWords (fun {_ _} => Iff.rfl)

omit [NeZero p] in
/-- Advancing repeatedly by one step agrees with shifting by the corresponding offset. -/
private theorem iterate_shift (k : ℕ) (a : Solutions p A) : (shift 1)^[k] a = shift k a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Subtype.ext
    funext n
    change a.val (n + 1 + k) = a.val (n + (k + 1))
    rw [Nat.add_right_comm, Nat.add_assoc]

omit [NeZero p] in
private theorem isPeriodicPt_shift_iff (a : Solutions p A) (k : ℕ) :
    IsPeriodicPt (shift 1) k a ↔ Periodic a.val k := by
  unfold IsPeriodicPt IsFixedPt
  rw [iterate_shift]
  constructor
  · intro h n
    exact congrArg (fun b : Solutions p A => b.val n) h
  · intro h
    exact Subtype.ext (funext h)

/-- The least positive period of the original sequence. -/
noncomputable def leastPeriod (a : Solutions p A) : ℕ := minimalPeriod (shift 1) a

omit [NeZero p] in
theorem leastPeriod_dvd_iff (a : Solutions p A) (k : ℕ) :
    leastPeriod a ∣ k ↔ Periodic a.val k :=
  isPeriodicPt_iff_minimalPeriod_dvd.symm.trans (isPeriodicPt_shift_iff a k)

theorem leastPeriod_pos (a : Solutions p A) : 0 < leastPeriod a :=
  ((isPeriodicPt_shift_iff a _).mpr (solution_periodic a)).minimalPeriod_pos
    (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne p)))

/-- A sequence shift preserves the least period because the sequence is purely periodic. -/
private theorem leastPeriod_shift (a : Solutions p A) (k : ℕ) :
    leastPeriod (shift k a) = leastPeriod a := by
  have hper := solution_periodic a
  have he (j : ℕ) : Periodic (shift k a).val j ↔ Periodic a.val j := by
    constructor
    · intro h n
      have h' := h (n + (2 * p - k % (2 * p)))
      change a.val (n + (2 * p - k % (2 * p)) + j + k) =
        a.val (n + (2 * p - k % (2 * p)) + k) at h'
      have hmod (l : ℕ) :
          (l + (2 * p - k % (2 * p)) + k) % (2 * p) = l % (2 * p) := by
        have hk := Nat.mod_le k (2 * p)
        have hlt := Nat.mod_lt k (by have := NeZero.ne p; omega : 0 < 2 * p)
        calc
          (l + (2 * p - k % (2 * p)) + k) % (2 * p) =
              (l + (2 * p - k % (2 * p)) + k % (2 * p)) % (2 * p) := by
            rw [Nat.add_mod_mod]
          _ = l % (2 * p) := by
            rw [show l + (2 * p - k % (2 * p)) + k % (2 * p) = l + 2 * p by omega,
              Nat.add_mod_right]
      rw [Nat.add_right_comm n _ j, ← hper.map_mod_nat ((n + j) + _ + k),
        ← hper.map_mod_nat (n + _ + k), hmod, hmod, hper.map_mod_nat,
        hper.map_mod_nat] at h'
      exact h'
    · intro h n
      change a.val (n + j + k) = a.val (n + k)
      rw [Nat.add_right_comm]
      exact h (n + k)
  apply Nat.dvd_antisymm
  · exact (leastPeriod_dvd_iff (shift k a) _).mpr
      ((he _).mpr ((leastPeriod_dvd_iff a _).mp dvd_rfl))
  · exact (leastPeriod_dvd_iff a _).mpr
      ((he _).mp ((leastPeriod_dvd_iff (shift k a) _).mp dvd_rfl))

/-- Two least period blocks represent one period if one is a cyclic shift of the other. -/
theorem periodSetoid_iff_cyclicBlock (h : Nat.Coprime 2 p) (a b : Solutions p A) :
    periodSetoid.r a b ↔
      leastPeriod a = leastPeriod b ∧
      ∃ k < leastPeriod a, ∀ n < leastPeriod a,
        b.val n = a.val ((n + k) % leastPeriod a) := by
  rw [periodSetoid_iff h]
  have ha := (leastPeriod_dvd_iff a (leastPeriod a)).mp dvd_rfl
  have hb := (leastPeriod_dvd_iff b (leastPeriod b)).mp dvd_rfl
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨(leastPeriod_shift a k).symm, k % leastPeriod a,
      Nat.mod_lt _ (leastPeriod_pos a), ?_⟩
    intro n _
    change a.val (n + k) = a.val ((n + k % leastPeriod a) % leastPeriod a)
    rw [Nat.add_mod_mod, ha.map_mod_nat]
  · rintro ⟨hperiod, k, _, hblock⟩
    refine ⟨k, Subtype.ext (funext fun n => ?_)⟩
    change a.val (n + k) = b.val n
    have hmod := Nat.mod_lt n (leastPeriod_pos a)
    rw [← hperiod] at hb
    rw [← ha.map_mod_nat (n + k), ← hb.map_mod_nat n, hblock _ hmod, Nat.mod_add_mod]

end RecurrenceConstruction

section CountConstruction

variable {p m : ℕ} [NeZero p] [NeZero m]

private abbrev Torsion (q : ℕ) (A : Type*) [AddCommGroup A] :=
  (nsmulAddMonoidHom q : A →+ A).ker

-- Apply Mathlib's cyclic-group kernel count directly to the additive group of ZMod.
private theorem torsion_card (q : ℕ) :
    Nat.card (Torsion q (ZMod m)) = q.gcd m := by
  rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_comm]

private theorem words_card (p m : ℕ) [NeZero p] [NeZero m] :
    Nat.card (Words p (ZMod m)) = m ^ (p - 1) := by
  rw [Nat.card_congr wordInitial, Nat.card_fun, Nat.card_fin, Nat.card_zmod]

omit [NeZero m] in
/-- An unsigned nonidentity rotation at prime length fixes precisely the constant words. -/
private theorem fixed_rotation_iff_constant {t : ZMod p} (hp : p.Prime) (ht : t ≠ 0)
    (w : Words p (ZMod m)) :
    ((0, t) : ShiftGroup p) +ᵥ w = w ↔ ∀ i, w.val i = w.val 0 := by
  constructor
  · intro h i
    have hstep (j : ZMod p) : w.val (j + t) = w.val j := by
      have hj := congrArg (fun v : Words p (ZMod m) => v.val j) h
      change sign 0 • w.val (j + t) = w.val j at hj
      simpa only [sign_zero, one_smul] using hj
    let : Fact p.Prime := ⟨hp⟩
    have hgen : addOrderOf t = p :=
      addOrderOf_eq_prime (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]) ht
    have he : Function.Surjective (fun j : ZMod p => j.val • t) := by
      apply (Finite.injective_iff_surjective).mp
      intro j k hjk
      apply ZMod.val_injective p
      exact (nsmul_injOn_Iio_addOrderOf (x := t)) (by simpa [hgen] using ZMod.val_lt j)
        (by simpa [hgen] using ZMod.val_lt k) hjk
    obtain ⟨j, rfl⟩ := he i
    change w.val (j.val • t) = w.val 0
    generalize j.val = n
    induction n with
    | zero => rw [zero_nsmul]
    | succ n ih => rw [succ_nsmul, hstep, ih]
  · intro h
    apply Subtype.ext
    funext j
    change sign 0 • w.val (j + t) = w.val j
    rw [sign_zero, one_smul, h (j + t), h j]

private def zeroWord : Words p (ZMod m) := ⟨fun _ => 0, by simp⟩

omit [NeZero m] in
private theorem zeroWord_vadd (g : ShiftGroup p) :
    g +ᵥ (zeroWord : Words p (ZMod m)) = zeroWord := by
  apply Subtype.ext
  funext i
  exact smul_zero _

omit [NeZero m] in
/-- The common fixed word for a nonzero rotation combined with negation is zero. -/
private theorem fixed_negRotation_iff_zero {t : ZMod p} (hp : p.Prime) (ho : Odd p)
    (ht : t ≠ 0) (w : Words p (ZMod m)) :
    ((1, t) : ShiftGroup p) +ᵥ w = w ↔ w = zeroWord := by
  constructor
  · intro h
    have hpow (n : ℕ) : (n • ((1, t) : ShiftGroup p)) +ᵥ w = w := by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul, add_vadd, h, ih]
    have htwo : (2 • ((1, t) : ShiftGroup p)) = (0, 2 • t) := by
      apply Prod.ext
      · change 2 • (1 : ZMod 2) = 0
        decide
      · rfl
    have hne : 2 • t ≠ 0 := by
      intro ht'
      let : Fact p.Prime := ⟨hp⟩
      have horder := addOrderOf_eq_prime (p := p) (x := t)
        (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]) ht
      have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht'
      rw [horder] at hd
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
      · exact hp.ne_one h1
      · obtain ⟨k, hk⟩ := ho
        omega
    have hconst := (fixed_rotation_iff_constant hp hne w).mp (htwo ▸ hpow 2)
    have hneg : (p • ((1, t) : ShiftGroup p)) = (1, 0) := by
      apply Prod.ext
      · change p • (1 : ZMod 2) = 1
        rw [nsmul_one]; exact ho.natCast_zmod_two
      · change p • t = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hpz : p • w.val 0 = 0 := by
      simpa [hconst, ZMod.card p] using w.property
    have h2z : 2 • w.val 0 = 0 := by
      have hh := congrArg (fun v : Words p (ZMod m) => v.val 0) (hneg ▸ hpow p)
      change sign 1 • w.val (0 + 0) = w.val 0 at hh
      rw [sign_one, neg_one_zsmul, add_zero] at hh
      rw [two_nsmul, ← neg_eq_iff_add_eq_zero]
      exact hh
    have hz : w.val 0 = 0 := by
      obtain ⟨k, hk⟩ := ho
      calc
        w.val 0 = (2 * k + 1) • w.val 0 := by
          rw [add_nsmul, mul_nsmul, h2z, smul_zero, zero_add, one_nsmul]
        _ = p • w.val 0 := congrArg (fun q : ℕ => q • w.val 0) hk.symm
        _ = 0 := hpz
    apply Subtype.ext
    funext i
    exact (hconst i).trans hz
  · rintro rfl
    exact zeroWord_vadd _

private def fixedEquivTorsion {t : ZMod p} (hp : p.Prime) (ht : t ≠ 0) :
    AddAction.fixedBy (Words p (ZMod m)) ((0, t) : ShiftGroup p) ≃ Torsion p (ZMod m) where
  toFun w := ⟨w.val.val 0, by
    have h := (fixed_rotation_iff_constant hp ht w.val).mp w.property
    change p • w.val.val 0 = 0
    simpa [h, ZMod.card p] using w.val.property⟩
  invFun x := ⟨⟨fun _ => x.val, by
    have hx : p • x.val = 0 := x.property
    simpa [ZMod.card p] using hx⟩,
    (fixed_rotation_iff_constant hp ht _).mpr fun _ => rfl⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact ((fixed_rotation_iff_constant hp ht w.val).mp w.property i).symm
  right_inv _ := rfl

omit [NeZero m] in
private theorem fixed_negation_iff (w : Words p (ZMod m)) :
    ((1, 0) : ShiftGroup p) +ᵥ w = w ↔ ∀ i, 2 • w.val i = 0 := by
  constructor
  · intro h i
    have hi := congrArg (fun v : Words p (ZMod m) => v.val i) h
    change sign 1 • w.val (i + 0) = w.val i at hi
    rw [sign_one, neg_one_zsmul, add_zero] at hi
    rw [two_nsmul, ← neg_eq_iff_add_eq_zero]
    exact hi
  · intro h
    apply Subtype.ext
    funext i
    change sign 1 • w.val (i + 0) = w.val i
    rw [sign_one, neg_one_zsmul, add_zero, neg_eq_iff_add_eq_zero]
    simpa only [two_nsmul] using h i

private def fixedNegEquivWords :
    AddAction.fixedBy (Words p (ZMod m)) ((1, 0) : ShiftGroup p) ≃
      Words p (Torsion 2 (ZMod m)) where
  toFun w := ⟨fun i => ⟨w.val.val i, (fixed_negation_iff w.val).mp w.property i⟩, by
    apply Subtype.ext
    exact (map_sum (AddSubgroupClass.subtype (Torsion 2 (ZMod m))) _ _).trans w.val.property⟩
  invFun w := ⟨⟨fun i => (w.val i).val, by
    have h := congrArg (AddSubgroupClass.subtype (Torsion 2 (ZMod m))) w.property
    rw [map_sum, map_zero] at h
    exact h⟩,
    (fixed_negation_iff _).mpr fun i => (w.val i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fixed-set cardinality for each element of the sign and rotation group. -/
private theorem fixed_card (hp : p.Prime) (ho : Odd p) (e : ZMod 2) (t : ZMod p) :
    Nat.card (AddAction.fixedBy (Words p (ZMod m)) ((e, t) : ShiftGroup p)) =
      if t = 0 then (if e = 0 then m ^ (p - 1) else (Nat.gcd 2 m) ^ (p - 1))
      else (if e = 0 then p.gcd m else 1) := by
  have he : e = 0 ∨ e = 1 := by
    fin_cases e
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases he with rfl | rfl <;> by_cases ht : t = 0
  · subst t
    rw [ite_eq_left rfl, ite_eq_left rfl]
    let e := Equiv.subtypeUnivEquiv (fun w : Words p (ZMod m) => zero_vadd (M := ShiftGroup p) w)
    exact (Nat.card_congr e).trans (words_card p m)
  · rw [ite_eq_right ht, ite_eq_left rfl, Nat.card_congr (fixedEquivTorsion hp ht), torsion_card]
  · subst t
    rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0),
      Nat.card_congr fixedNegEquivWords,
      Nat.card_congr wordInitial, Nat.card_fun, Nat.card_fin, torsion_card]
  · rw [ite_eq_right ht, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
    let f := Equiv.subtypeEquivRight (fun w : Words p (ZMod m) =>
      fixed_negRotation_iff_zero hp ho ht w)
    change Nat.card {w : Words p (ZMod m) // ((1, t) : ShiftGroup p) +ᵥ w = w} = 1
    rw [Nat.card_congr f]
    let e : {w : Words p (ZMod m) // w = zeroWord} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨zeroWord, rfl⟩
        left_inv := fun w => Subtype.ext w.property.symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]

/-- Burnside's lemma for the signed rotation, with the denominator cleared. -/
private theorem word_orbit_count (hp : p.Prime) (ho : Odd p) :
    2 * p * Nat.card (AddAction.orbitRel.Quotient (ShiftGroup p) (Words p (ZMod m))) =
      m ^ (p - 1) + (p - 1) * (1 + p.gcd m) + (Nat.gcd 2 m) ^ (p - 1) := by
  classical
  let (g : ShiftGroup p) := Fintype.ofFinite (AddAction.fixedBy (Words p (ZMod m)) g)
  let := Fintype.ofFinite (AddAction.orbitRel.Quotient (ShiftGroup p) (Words p (ZMod m)))
  have hb := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup
    (ShiftGroup p) (Words p (ZMod m))
  simp only [← Nat.card_eq_fintype_card] at hb
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, mul_comm (Nat.card _)] at hb
  rw [← hb]
  have hsum (a b : ℕ) :
      (∑ t : ZMod p, if t = 0 then a else b) = a + (p - 1) * b := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
    rw [ite_eq_left rfl]
    congr 1
    rw [Finset.sum_const_nat (fun t ht => ite_eq_right (Finset.ne_of_mem_erase ht)),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [Fintype.sum_prod_type]
  simp_rw [fixed_card hp ho, hsum]
  let f : ZMod 2 → ℕ := fun e =>
    (if e = 0 then m ^ (p - 1) else (Nat.gcd 2 m) ^ (p - 1)) +
      (p - 1) * (if e = 0 then p.gcd m else 1)
  change (∑ e : ZMod 2, f e) = _
  rw [sum_residues f, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [f, Nat.cast_zero, Nat.cast_one, ite_true, ite_eq_right h1, zero_add, mul_one]
  ring

end CountConstruction

section ConjectureConstruction

/-- The number of distinct recurrence periods modulo cyclic shift over all initial vectors. -/
noncomputable def periodCount (p m : ℕ) (hp : p.Prime) : ℕ :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  Nat.card (Periods p (ZMod m))

/-- Uniform period count for every odd prime and every positive modulus. -/
theorem conjecture_two {p m : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m) :
    2 * p * periodCount p m hp =
      m ^ (p - 1) + (p - 1) * (1 + p.gcd m) + (Nat.gcd 2 m) ^ (p - 1) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero m := ⟨hm.ne'⟩
  unfold periodCount
  rw [Nat.card_congr periodsEquivOrbits]
  exact word_orbit_count hp ho

/-- The first two rows of equation (5) apply exclusively, as in the paper's worked example.
The last row below completes the formula for moduli coprime to both primes. -/
theorem equation_five {p m : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m) :
    (periodCount p m hp : ℚ) =
      if p ∣ m then
        if 2 ∣ m then
          ((m : ℚ) ^ (p - 1) - 2 ^ (p - 1) - p + 1) / (2 * p) + 1 + ((p : ℚ) - 1) / 2 +
            (2 ^ (p - 1) - 1) / p
        else ((m : ℚ) ^ (p - 1) - p) / (2 * p) + 1 + ((p : ℚ) - 1) / 2
      else
        if 2 ∣ m then
          ((m : ℚ) ^ (p - 1) - 2 ^ (p - 1)) / (2 * p) + 1 + (2 ^ (p - 1) - 1) / p
        else ((m : ℚ) ^ (p - 1) - 1) / (2 * p) + 1 := by
  have h := congrArg (fun n : ℕ => (n : ℚ)) (conjecture_two hp ho hm)
  push_cast [Nat.cast_sub hp.one_le] at h
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he := (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hp')).mpr
    ((mul_comm _ _).trans h)
  rw [he]
  by_cases hpm : p ∣ m <;> by_cases h2m : 2 ∣ m
  · rw [ite_eq_left hpm, ite_eq_left h2m, Nat.gcd_eq_left hpm, Nat.gcd_eq_left h2m]
    push_cast
    field_simp
    ring
  · rw [ite_eq_left hpm, ite_eq_right h2m, Nat.gcd_eq_left hpm,
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2m).gcd_eq_one]
    norm_num
    field_simp
    ring
  · rw [ite_eq_right hpm, ite_eq_left h2m, (hp.coprime_iff_not_dvd.mpr hpm).gcd_eq_one,
      Nat.gcd_eq_left h2m]
    norm_num
    field_simp
    ring
  · rw [ite_eq_right hpm, ite_eq_right h2m, (hp.coprime_iff_not_dvd.mpr hpm).gcd_eq_one,
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2m).gcd_eq_one]
    norm_num
    field_simp
    ring

end ConjectureConstruction

end D5.S1.Recurrence.Periodic.PudelkoPhiTwoP
