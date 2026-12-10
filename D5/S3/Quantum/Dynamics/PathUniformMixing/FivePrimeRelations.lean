/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations
   mirror-E: none(waiver:symbolic-arithmetic-no-numerical-evidence)
   anchors: [mathlib/module/Mathlib.RingTheory.Polynomial.Cyclotomic.Expand]
   utility: none
   digest: Folded residue cells and integer relations at five times a distinct odd prime. -/

module

public import D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Folded rows, columns and frequency relations for the path at modulus `5 * p`. -/

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeRelations

open PrimePowerRelations Polynomial
open scoped BigOperators

private theorem index_bounds {q : ℕ} (i : PathIndex q) : 1 ≤ i.val ∧ i.val ≤ q / 2 :=
  Finset.mem_Icc.mp i.property

private theorem oddPrime {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) : Odd p :=
  hp.eq_two_or_odd'.resolve_left (by omega)

private def crt {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    ZMod (5 * p) ≃+* ZMod 5 × ZMod p :=
  ZMod.chineseRemainder ((hp.coprime_iff_not_dvd.mpr fun hd =>
    (not_le_of_gt hp5) (Nat.le_of_dvd (by decide) hd)).symm)

private def fold {n : ℕ} (x : ZMod n) : ℕ := min x.val (n - x.val)

private theorem fold_cast (n j : ℕ) : fold (j : ZMod n) = foldedResidue n j := by
  rw [fold, ZMod.val_natCast, foldedResidue]

private theorem fold_bounds {n : ℕ} [NeZero n] {x : ZMod n} (hx : x ≠ 0) :
    1 ≤ fold x ∧ fold x ≤ n / 2 := by
  have hval := ZMod.val_pos.mpr hx
  have hlt := x.val_lt
  unfold fold
  omega

private theorem fold_zero {n : ℕ} : fold (0 : ZMod n) = 0 := by simp [fold]

private theorem fold_neg {n : ℕ} [NeZero n] (x : ZMod n) : fold (-x) = fold x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hle := x.val_le
    unfold fold
    rw [ZMod.neg_val, ite_eq_right hx, Nat.sub_sub_self hle, min_comm]

private theorem fold_eq_iff {n : ℕ} [NeZero n] (x y : ZMod n) :
    fold x = fold y ↔ x = y ∨ x = -y := by
  refine ⟨fun h => ?_, fun h => h.elim (congrArg fold) (fun h => by rw [h, fold_neg])⟩
  have hx := x.val_lt
  have hy := y.val_lt
  have hv : x.val = y.val ∨ x.val = n - y.val := by
    unfold fold at h
    omega
  rcases hv with hv | hv
  · exact Or.inl (ZMod.val_injective n hv)
  · have hy0 : y ≠ 0 := by
      intro he
      rw [he, ZMod.val_zero, Nat.sub_zero] at hv
      omega
    exact Or.inr (ZMod.val_injective n (by rw [ZMod.neg_val, ite_eq_right hy0, hv]))

private theorem fold_eq_zero_iff {n : ℕ} [NeZero n] (x : ZMod n) :
    fold x = 0 ↔ x = 0 := by
  rw [← fold_zero (n := n), fold_eq_iff, neg_zero, or_self]

private theorem fold_index {n : ℕ} (i : PathIndex n) : fold (i.val : ZMod n) = i.val := by
  have hi := index_bounds i
  unfold fold
  rw [ZMod.val_natCast_of_lt (by omega), min_eq_left (by omega)]

private theorem index_cast_ne_zero {n : ℕ} (i : PathIndex n) : (i.val : ZMod n) ≠ 0 := by
  intro h
  have hi := index_bounds i
  have hfold := fold_index i
  rw [h, fold_zero] at hfold
  omega

private def indexOf {n : ℕ} [NeZero n] (x : ZMod n) (hx : x ≠ 0) : PathIndex n :=
  ⟨fold x, Finset.mem_Icc.mpr (fold_bounds hx)⟩

private theorem cast_indexOf {n : ℕ} [NeZero n] {x : ZMod n} (hx : x ≠ 0) :
    ((indexOf x hx).val : ZMod n) = x ∨ ((indexOf x hx).val : ZMod n) = -x := by
  apply (fold_eq_iff _ _).mp
  exact fold_index _

private theorem crt_fold {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (i : PathIndex (5 * p)) :
    fold ((crt hp hp5 (i.val : ZMod (5 * p))).1) = foldedResidue 5 i.val ∧
    fold ((crt hp hp5 (i.val : ZMod (5 * p))).2) = foldedResidue p i.val := by
  rw [map_natCast]
  exact ⟨fold_cast 5 i.val, fold_cast p i.val⟩

private theorem indexOf_crt {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    {x : ZMod (5 * p)} (hx : x ≠ 0) :
    letI : NeZero (5 * p) := ⟨by omega⟩
    foldedResidue 5 (indexOf x hx).val = fold ((crt hp hp5 x).1) ∧
    foldedResidue p (indexOf x hx).val = fold ((crt hp hp5 x).2) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (5 * p) := ⟨by omega⟩
  have h := crt_fold hp hp5 (indexOf x hx)
  rcases cast_indexOf hx with hcast | hcast
  · rw [hcast] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [hcast, map_neg] at h
    exact ⟨(fold_neg _).symm.trans h.1 |>.symm, (fold_neg _).symm.trans h.2 |>.symm⟩

/-- The sole index in a row whose folded residue modulo five is zero. -/
public def rowPivot {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (r : PathIndex p) : PathIndex (5 * p) :=
  letI : NeZero (5 * p) := ⟨by omega⟩
  indexOf ((crt hp hp5).symm (0, (r.val : ZMod p))) (by
    intro h
    have he := congrArg (crt hp hp5) h
    rw [RingEquiv.apply_symm_apply, map_zero] at he
    exact index_cast_ne_zero r (congrArg Prod.snd he))

/-- The sole index in a column whose folded residue modulo `p` is zero. -/
public def columnPivot {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (s : PathIndex 5) : PathIndex (5 * p) :=
  letI : NeZero (5 * p) := ⟨by omega⟩
  indexOf ((crt hp hp5).symm ((s.val : ZMod 5), 0)) (by
    intro h
    have he := congrArg (crt hp hp5) h
    rw [RingEquiv.apply_symm_apply, map_zero] at he
    exact index_cast_ne_zero s (congrArg Prod.fst he))

private theorem rowPivot_residues {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (r : PathIndex p) :
    foldedResidue 5 (rowPivot hp hp5 r).val = 0 ∧
    foldedResidue p (rowPivot hp hp5 r).val = r.val := by
  unfold rowPivot
  simpa only [RingEquiv.apply_symm_apply, fold_zero, fold_index] using
    indexOf_crt hp hp5 (x := (crt hp hp5).symm (0, (r.val : ZMod p))) _

private theorem columnPivot_residues {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (s : PathIndex 5) :
    foldedResidue 5 (columnPivot hp hp5 s).val = s.val ∧
    foldedResidue p (columnPivot hp hp5 s).val = 0 := by
  unfold columnPivot
  simpa only [RingEquiv.apply_symm_apply, fold_zero, fold_index] using
    indexOf_crt hp hp5 (x := (crt hp hp5).symm ((s.val : ZMod 5), 0)) _

private theorem index_eq_of_cast_eq_or_neg {p : ℕ} (hp5 : 5 < p) (i j : PathIndex (5 * p))
    (h : (i.val : ZMod (5 * p)) = j.val ∨ (i.val : ZMod (5 * p)) = -(j.val : ZMod (5 * p))) :
    i = j := by
  let : NeZero (5 * p) := ⟨by omega⟩
  exact Subtype.ext ((fold_index i).symm.trans (((fold_eq_iff _ _).mpr h).trans (fold_index j)))

/-- Each row and each column have exactly one index on their private axis. -/
public theorem private_pivots {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    (∀ (r : PathIndex p) (i : PathIndex (5 * p)), i = rowPivot hp hp5 r ↔
      foldedResidue 5 i.val = 0 ∧ foldedResidue p i.val = r.val) ∧
    (∀ (s : PathIndex 5) (i : PathIndex (5 * p)), i = columnPivot hp hp5 s ↔
      foldedResidue 5 i.val = s.val ∧ foldedResidue p i.val = 0) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro r i
    refine ⟨fun h => h.symm ▸ rowPivot_residues hp hp5 r, fun h => ?_⟩
    have hi := crt_fold hp hp5 i
    have hj := crt_fold hp hp5 (rowPivot hp hp5 r)
    rw [h.1, h.2] at hi
    rw [(rowPivot_residues hp hp5 r).1, (rowPivot_residues hp hp5 r).2] at hj
    have hi0 := (fold_eq_zero_iff _).mp hi.1
    have hj0 := (fold_eq_zero_iff _).mp hj.1
    apply index_eq_of_cast_eq_or_neg hp5
    rcases (fold_eq_iff _ _).mp (hi.2.trans hj.2.symm) with he | he
    · exact Or.inl ((crt hp hp5).injective (Prod.ext (hi0.trans hj0.symm) he))
    · right
      apply (crt hp hp5).injective
      rw [map_neg]
      exact Prod.ext (show _ = -_ by rw [hi0, hj0, neg_zero]) he
  · intro s i
    refine ⟨fun h => h.symm ▸ columnPivot_residues hp hp5 s, fun h => ?_⟩
    have hi := crt_fold hp hp5 i
    have hj := crt_fold hp hp5 (columnPivot hp hp5 s)
    rw [h.1, h.2] at hi
    rw [(columnPivot_residues hp hp5 s).1, (columnPivot_residues hp hp5 s).2] at hj
    have hi0 := (fold_eq_zero_iff _).mp hi.2
    have hj0 := (fold_eq_zero_iff _).mp hj.2
    apply index_eq_of_cast_eq_or_neg hp5
    rcases (fold_eq_iff _ _).mp (hi.1.trans hj.1.symm) with he | he
    · exact Or.inl ((crt hp hp5).injective (Prod.ext he (hi0.trans hj0.symm)))
    · right
      apply (crt hp hp5).injective
      rw [map_neg]
      exact Prod.ext he (show _ = -_ by rw [hi0, hj0, neg_zero])

private noncomputable def cyclicEval (q : ℕ) :
    ℚ[X] →ₐ[ℚ] AddMonoidAlgebra ℚ (ZMod q) :=
  aeval (AddMonoidAlgebra.single 1 1)

private theorem cyclicEval_X_pow (q j : ℕ) :
    cyclicEval q (X ^ j) = AddMonoidAlgebra.single (j : ZMod q) 1 := by
  simp [cyclicEval]

private theorem cyclicEval_monomial (q j : ℕ) (a : ℚ) :
    cyclicEval q (monomial j a) = AddMonoidAlgebra.single (j : ZMod q) a := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, cyclicEval_X_pow]
  rw [show cyclicEval q (C a) = algebraMap ℚ (AddMonoidAlgebra ℚ (ZMod q)) a from aeval_C _ _]
  rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private theorem cyclotomic_identity {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    cyclotomic (5 * p) ℚ * ((X ^ 5 - 1) * (X ^ p - 1)) =
      (X ^ (5 * p) - 1) * (X - 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 := cyclotomic_prime_mul_X_sub_one ℚ 5
  have h := congrArg (expand ℚ p) h5
  simp only [map_mul, map_sub, map_pow, expand_X, map_one,
    cyclotomic_expand_eq_cyclotomic_mul hp (show ¬p ∣ 5 by
      exact fun hd => (not_le_of_gt hp5) (Nat.le_of_dvd (by decide) hd)),
    ← pow_mul, Nat.mul_comm p 5] at h
  calc
    _ = (cyclotomic (5 * p) ℚ * cyclotomic 5 ℚ * (X ^ p - 1)) * (X - 1) := by
      rw [← h5]
      ring
    _ = _ := by rw [h]

private noncomputable def rootCharacter {q : ℕ} [NeZero q] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ q) : AddMonoidAlgebra ℚ (ZMod q) →ₐ[ℚ] ℂ :=
  AddMonoidAlgebra.lift ℚ ℂ (ZMod q)
    { toFun := fun x => ζ ^ x.toAdd.val
      map_one' := by simp
      map_mul' := fun x y => by
        change ζ ^ (x.toAdd + y.toAdd).val = _
        rw [ZMod.val_add, ← pow_add]
        simpa only [← hζ.eq_orderOf] using pow_mod_orderOf ζ (x.toAdd.val + y.toAdd.val) }

private theorem rootCharacter_cyclicEval {q : ℕ} [NeZero q] (hq : 1 < q)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) :
    (rootCharacter hζ).comp (cyclicEval q) = aeval ζ := by
  apply Polynomial.algHom_ext
  simp [cyclicEval, rootCharacter, ZMod.val_one'' (by omega : q ≠ 1)]

private theorem eval_zero_iff_cyclic_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (5 * p)) (P : ℚ[X]) :
    aeval ζ P = 0 ↔
      cyclicEval (5 * p) (P * ((X ^ 5 - 1) * (X ^ p - 1))) = 0 := by
  constructor
  · intro hzero
    have hd : cyclotomic (5 * p) ℚ ∣ P := by
      rw [cyclotomic_eq_minpoly_rat hζ (by omega)]
      exact minpoly.dvd ℚ ζ hzero
    obtain ⟨Q, rfl⟩ := hd
    rw [show cyclotomic (5 * p) ℚ * Q * ((X ^ 5 - 1) * (X ^ p - 1)) =
      (cyclotomic (5 * p) ℚ * ((X ^ 5 - 1) * (X ^ p - 1))) * Q by ring,
      cyclotomic_identity hp hp5, map_mul, map_mul, map_sub, cyclicEval_X_pow, map_one]
    simp [← AddMonoidAlgebra.one_def]
  · intro h
    let : NeZero (5 * p) := ⟨by omega⟩
    have hz := congrArg (rootCharacter hζ) h
    change ((rootCharacter hζ).comp (cyclicEval (5 * p))) _ = _ at hz
    rw [rootCharacter_cyclicEval (by omega), map_zero, map_mul, map_mul,
      map_sub, map_sub, map_pow, map_pow, aeval_X, map_one] at hz
    have hne (j : ℕ) (hj : 0 < j) (hlt : j < 5 * p) : ζ ^ j - 1 ≠ 0 := by
      intro hjzero
      exact (not_le_of_gt hlt) (Nat.le_of_dvd hj
        ((hζ.pow_eq_one_iff_dvd j).mp (sub_eq_zero.mp hjzero)))
    exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero (hne 5 (by omega) (by omega))
      (hne p hp.pos (by omega)))

private theorem periodic_zmod {n : ℕ} [Fact (Nat.Prime n)] (f : ZMod n → ℚ)
    {u : ZMod n} (hu : u ≠ 0) (hstep : ∀ a, f (a + u) = f a) (a : ZMod n) :
    f a = f 0 := by
  have hmul (k : ℕ) : f ((k : ZMod n) * u) = f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, hstep, ih]
  simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hu] using hmul (a / u).val

private theorem grid_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (f : ZMod 5 → ZMod p → ℚ) :
    (∀ a b, f a b - f a (b - 5) - (f (a - (p : ZMod 5)) b -
      f (a - (p : ZMod 5)) (b - 5)) = 0) ↔
    (∀ a b, f a b = f a 0 + f 0 b - f 0 0) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp0 : (p : ZMod 5) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff p 5).mp h
    exact (hp.eq_one_or_self_of_dvd 5 hd).elim (by decide) (by omega)
  have h50 : (5 : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hp5) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 5 p).mp h))
  constructor
  · intro h a b
    have hfirst (y : ZMod p) :
        f a y - f a (y - 5) = f 0 y - f 0 (y - 5) :=
      periodic_zmod (fun x => f x y - f x (y - 5)) (neg_ne_zero.mpr hp0)
        (fun x => by simpa only [sub_eq_add_neg] using (sub_eq_zero.mp (h x y)).symm) a
    have hsecond := periodic_zmod (fun y => f a y - f 0 y) (neg_ne_zero.mpr h50)
      (fun y => by
        rw [← sub_eq_add_neg]
        linarith [hfirst y]) b
    linarith
  · intro h a b
    rw [h a b, h a (b - 5), h (a - (p : ZMod 5)) b, h (a - (p : ZMod 5)) (b - 5)]
    ring

private theorem mixed_coeff {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (P : ℚ[X]) :
    let f := fun a b => (cyclicEval (5 * p) P).coeff ((crt hp hp5).symm (a, b))
    cyclicEval (5 * p) (P * ((X ^ 5 - 1) * (X ^ p - 1))) = 0 ↔
      ∀ a b, f a b = f a 0 + f 0 b - f 0 0 := by
  let e := crt hp hp5
  let f := fun a b => (cyclicEval (5 * p) P).coeff (e.symm (a, b))
  change _ ↔ ∀ a b, f a b = f a 0 + f 0 b - f 0 0
  rw [← grid_iff hp hp5 f]
  have h5 : e ((5 : ℕ) : ZMod (5 * p)) = (0, 5) := by
    rw [map_natCast]
    exact Prod.ext (ZMod.natCast_self 5) rfl
  have hp' : e (p : ZMod (5 * p)) = ((p : ZMod 5), 0) := by
    rw [map_natCast]
    exact Prod.ext rfl (ZMod.natCast_self p)
  have shift5 (a : ZMod 5) (b : ZMod p) :
      e.symm (a, b) - ((5 : ℕ) : ZMod (5 * p)) = e.symm (a, b - 5) := by
    apply e.injective
    rw [map_sub, e.apply_symm_apply, e.apply_symm_apply, h5]
    exact Prod.ext (sub_zero _) rfl
  have shiftp (a : ZMod 5) (b : ZMod p) :
      e.symm (a, b) - (p : ZMod (5 * p)) = e.symm (a - (p : ZMod 5), b) := by
    apply e.injective
    rw [map_sub, e.apply_symm_apply, e.apply_symm_apply, hp']
    exact Prod.ext rfl (sub_zero _)
  let R := cyclicEval (5 * p) (P * ((X ^ 5 - 1) * (X ^ p - 1)))
  have hcoeff (a : ZMod 5) (b : ZMod p) :
      R.coeff (e.symm (a, b)) =
        f a b - f a (b - 5) - (f (a - (p : ZMod 5)) b - f (a - (p : ZMod 5)) (b - 5)) := by
    unfold R
    rw [← mul_assoc, map_mul, map_mul, map_sub, map_sub, cyclicEval_X_pow, cyclicEval_X_pow,
      map_one]
    simp only [sub_mul, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_mul_single_apply, ← sub_eq_add_neg, shiftp, shift5, f]
    ring
  change R = 0 ↔ _
  constructor
  · intro h a b
    rw [← hcoeff, h]
    rfl
  · intro h
    ext x
    have hx := (hcoeff (e x).1 (e x).2).trans (h (e x).1 (e x).2)
    change R.coeff x = 0
    simpa only [Prod.mk.eta, RingEquiv.symm_apply_apply] using hx

private noncomputable def relationPoly {q : ℕ} (c : PathIndex q → ℤ) : ℚ[X] :=
  ∑ i, (monomial i.val (c i : ℚ) + monomial (q - i.val) (c i : ℚ))

private theorem cyclicEval_relationPoly {q : ℕ} [NeZero q] (hq : Odd q)
    (c : PathIndex q → ℤ) (x : ZMod q) :
    ((cyclicEval q (relationPoly c)).coeff x) =
      if hx : x = 0 then 0 else (c (indexOf x hx) : ℚ) := by
  classical
  have hcast (i : PathIndex q) : ((q - i.val : ℕ) : ZMod q) = -(i.val : ZMod q) := by
    have hi := index_bounds i
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have hn (i : PathIndex q) : -(i.val : ZMod q) ≠ (i.val : ZMod q) := by
    rw [ne_eq, ZMod.neg_eq_self_iff, ZMod.val_natCast_of_lt (by have := index_bounds i; omega)]
    have hi := index_bounds i
    obtain ⟨k, hk⟩ := hq
    exact fun h => h.elim (index_cast_ne_zero i) (by omega)
  simp only [relationPoly, map_sum, map_add, cyclicEval_monomial, hcast,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : x = 0
  · subst x
    simp [index_cast_ne_zero]
  · rw [dite_eq_right hx, Finset.sum_eq_single (indexOf x hx)]
    · rcases cast_indexOf hx with he | he
      · have hne : -x ≠ x := fun hh => hn (indexOf x hx) (by rw [he, hh])
        simp [he, hne]
      · have he' : -((indexOf x hx).val : ZMod q) = x := by rw [he, neg_neg]
        have hne : ((indexOf x hx).val : ZMod q) ≠ x :=
          fun h => hn (indexOf x hx) (he'.trans h.symm)
        simp [he', hne]
    · intro i _ hi
      have hleft : (i.val : ZMod q) ≠ x := fun he =>
        hi (Subtype.ext ((fold_index i).symm.trans (congrArg fold he)))
      have hright : -(i.val : ZMod q) ≠ x := fun he =>
        hi (Subtype.ext ((fold_index i).symm.trans ((fold_neg _).symm.trans (congrArg fold he))))
      simp [hleft, hright]
    · simp

private theorem aeval_relationPoly {q : ℕ} (hq : q ≠ 0) (c : PathIndex q → ℤ) :
    aeval (Complex.exp (2 * Real.pi * Complex.I / q)) (relationPoly c) =
      ((∑ i, (c i : ℝ) * frequency q i : ℝ) : ℂ) := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / q)
  simp only [relationPoly, map_sum, map_add, aeval_monomial,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, ← mul_add]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hi := index_bounds i
  have hqi : i.val ≤ q := by omega
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  let θ := 2 * Real.pi * (i.val : ℝ) / q
  have hpos : ζ ^ i.val = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    push_cast [θ]
    congr 1
    ring
  have hneg : ζ ^ (q - i.val) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    have he : ((q - i.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I / q) =
        2 * Real.pi * Complex.I + (-(θ : ℂ) * Complex.I) := by
      push_cast [Nat.cast_sub hqi, θ]
      field_simp
      ring
    change Complex.exp _ = _
    rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  change ζ ^ i.val + ζ ^ (q - i.val) = _
  rw [hpos, hneg, ← Complex.two_cos]
  simp [frequency, θ, Complex.ofReal_cos]

private theorem sum_fold {n : ℕ} [NeZero n] (w : PathIndex n → ℤ) (x : ZMod n) :
    (∑ r : PathIndex n, if r.val = fold x then w r else 0) =
      if hx : x = 0 then 0 else w (indexOf x hx) := by
  by_cases hx : x = 0
  · rw [dite_eq_left hx, hx, fold_zero]
    exact Finset.sum_eq_zero fun r _ => ite_eq_right (by have := index_bounds r; omega)
  · rw [dite_eq_right hx, Finset.sum_eq_single (indexOf x hx)]
    · simp [indexOf]
    · intro r _ hr
      exact ite_eq_right (fun he => hr (Subtype.ext he))
    · simp

private theorem sum_index {n : ℕ} (w : PathIndex n → ℤ) (i : PathIndex n) :
    (∑ r : PathIndex n, if r.val = i.val then w r else 0) = w i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr
    exact ite_eq_right (fun he => hr (Subtype.ext he))
  · simp

private theorem sum_fold_zero {n : ℕ} [NeZero n] (w : PathIndex n → ℤ) :
    (∑ r : PathIndex n, if r.val = 0 then w r else 0) = 0 := by
  simpa only [fold_zero, dite_true] using sum_fold w (0 : ZMod n)

/-- The integer relations have a unique expression in the row and column indicators.
The row and column coefficients are the relation's values at their private pivots. -/
public theorem sum_frequencies_eq_zero_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (c : PathIndex (5 * p) → ℤ) :
    (∑ i, (c i : ℝ) * frequency (5 * p) i) = 0 ↔
      ∃! w : (PathIndex p → ℤ) × (PathIndex 5 → ℤ), ∀ i,
        c i = (∑ r : PathIndex p, if r.val = foldedResidue p i.val then w.1 r else 0) +
          (∑ s : PathIndex 5, if s.val = foldedResidue 5 i.val then w.2 s else 0) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (5 * p) := ⟨by omega⟩
  let e := crt hp hp5
  let P := relationPoly c
  let f := fun a b => (cyclicEval (5 * p) P).coeff (e.symm (a, b))
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (5 * p : ℕ))
  have hζ : IsPrimitiveRoot ζ (5 * p) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hodd : Odd (5 * p) := (by decide : Odd 5).mul (oddPrime hp hp5)
  have heval := eval_zero_iff_cyclic_zero hp hp5 hζ P
  have hmixed := mixed_coeff hp hp5 P
  change _ ↔ ∀ a b, f a b = f a 0 + f 0 b - f 0 0 at hmixed
  rw [show aeval ζ P = ((∑ i, (c i : ℝ) * frequency (5 * p) i : ℝ) : ℂ) from
    aeval_relationPoly (by omega) c, Complex.ofReal_eq_zero, hmixed] at heval
  change _ ↔ ∀ a b, f a b = f a 0 + f 0 b - f 0 0 at heval
  rw [heval]
  have horigin : f 0 0 = 0 := by
    simp only [f, P, ← Prod.zero_eq_mk, map_zero, cyclicEval_relationPoly hodd, dite_true]
  have hindex (i : PathIndex (5 * p)) :
      f (e (i.val : ZMod (5 * p))).1 (e (i.val : ZMod (5 * p))).2 = (c i : ℚ) := by
    rw [show f _ _ = (cyclicEval (5 * p) P).coeff (i.val : ZMod (5 * p)) by
      simp only [f, Prod.mk.eta, RingEquiv.symm_apply_apply],
      cyclicEval_relationPoly hodd, dite_eq_right (index_cast_ne_zero i)]
    exact congrArg (fun j => (c j : ℚ)) (Subtype.ext (fold_index i))
  have haxes (a : ZMod 5) (b : ZMod p) :
      f a 0 = ↑(∑ s : PathIndex 5, if s.val = fold a then c (columnPivot hp hp5 s) else 0) ∧
      f 0 b = ↑(∑ r : PathIndex p, if r.val = fold b then c (rowPivot hp hp5 r) else 0) := by
    constructor
    · rw [sum_fold]
      by_cases ha : a = 0
      · simp [ha, horigin]
      · have hx : e.symm (a, 0) ≠ 0 := fun h => ha (by
          have hh := congrArg e h
          simpa using congrArg Prod.fst hh)
        simp only [f, P, cyclicEval_relationPoly hodd, dite_eq_right hx, dite_eq_right ha]
        congr 2
        apply ((private_pivots hp hp5).2 _ _).mpr
        have h := indexOf_crt hp hp5 hx
        simpa only [e, RingEquiv.apply_symm_apply, fold_zero, indexOf] using h
    · rw [sum_fold]
      by_cases hb : b = 0
      · simp [hb, horigin]
      · have hx : e.symm (0, b) ≠ 0 := fun h => hb (by
          have hh := congrArg e h
          simpa using congrArg Prod.snd hh)
        simp only [f, P, cyclicEval_relationPoly hodd, dite_eq_right hx, dite_eq_right hb]
        congr 2
        apply ((private_pivots hp hp5).1 _ _).mpr
        have h := indexOf_crt hp hp5 hx
        simpa only [e, RingEquiv.apply_symm_apply, fold_zero, indexOf] using h
  constructor
  · intro hgrid
    refine ⟨⟨fun r => c (rowPivot hp hp5 r), fun s => c (columnPivot hp hp5 s)⟩, ?_, ?_⟩
    · intro i
      let a := (e (i.val : ZMod (5 * p))).1
      let b := (e (i.val : ZMod (5 * p))).2
      have h := hgrid a b
      rw [hindex i, (haxes a b).1, (haxes a b).2, horigin, sub_zero, add_comm] at h
      rw [(crt_fold hp hp5 i).1, (crt_fold hp hp5 i).2] at h
      exact_mod_cast h
    · intro w hw
      apply Prod.ext
      · funext r
        have h := hw (rowPivot hp hp5 r)
        rw [(rowPivot_residues hp hp5 r).1, (rowPivot_residues hp hp5 r).2] at h
        simpa only [sum_index, sum_fold_zero, add_zero, zero_add] using h.symm
      · funext s
        have h := hw (columnPivot hp hp5 s)
        rw [(columnPivot_residues hp hp5 s).1, (columnPivot_residues hp hp5 s).2] at h
        simpa only [sum_index, sum_fold_zero, add_zero, zero_add] using h.symm
  · rintro ⟨w, hw, -⟩ a b
    have hread (a : ZMod 5) (b : ZMod p) :
        f a b = (↑(∑ r : PathIndex p, if r.val = fold b then w.1 r else 0) : ℚ) +
          ↑(∑ s : PathIndex 5, if s.val = fold a then w.2 s else 0) := by
      by_cases hx : e.symm (a, b) = 0
      · have h := congrArg e hx
        rw [RingEquiv.apply_symm_apply, map_zero] at h
        have ha : a = 0 := congrArg Prod.fst h
        have hb : b = 0 := congrArg Prod.snd h
        simp only [ha, hb, horigin, fold_zero, sum_fold_zero, Int.cast_zero, zero_add]
      · have h := indexOf_crt hp hp5 hx
        rw [show crt hp hp5 (e.symm (a, b)) = (a, b) from e.apply_symm_apply _] at h
        simp only [f, P, cyclicEval_relationPoly hodd, dite_eq_right hx, hw, h.1, h.2, Int.cast_add]
    rw [hread a b, hread a 0, hread 0 b, horigin, sub_zero]
    simp only [fold_zero, sum_fold_zero, Int.cast_zero, zero_add, add_zero]
    exact add_comm _ _

/-- A nonzero folded row has five indices, a nonzero folded column has `p`
indices, and each of their intersections has two indices. -/
public theorem block_cardinalities {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (r : PathIndex p) (s : PathIndex 5) :
    ((Finset.univ : Finset (PathIndex (5 * p))).filter
      (fun i => foldedResidue p i.val = r.val)).card = 5 ∧
    ((Finset.univ : Finset (PathIndex (5 * p))).filter
      (fun i => foldedResidue 5 i.val = s.val)).card = p ∧
    ((Finset.univ : Finset (PathIndex (5 * p))).filter
      (fun i => foldedResidue p i.val = r.val ∧ foldedResidue 5 i.val = s.val)).card = 2 := by
  have hr := index_bounds r
  have hs := index_bounds s
  obtain ⟨k, hk⟩ := oddPrime hp hp5
  refine ⟨card_folded_block hr.1 (by omega), ?_, ?_⟩
  · let columnCount (q : ℕ) :=
      ((Finset.univ : Finset (PathIndex q)).filter
        (fun i => foldedResidue 5 i.val = s.val)).card
    change columnCount (5 * p) = p
    rw [Nat.mul_comm 5 p]
    exact card_folded_block hs.1 (by omega : 2 * s.val < 5)
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (5 * p) := ⟨by omega⟩
  let e := crt hp hp5
  let b : ZMod p := r.val
  let a : ZMod 5 := s.val
  have hb : b ≠ 0 := index_cast_ne_zero r
  have hbneg : b ≠ -b := by
    intro h
    rcases (ZMod.neg_eq_self_iff b).mp h.symm with hzero | hmid
    · exact hb hzero
    · omega
  have haneg : a ≠ -a := by
    intro h
    rcases (ZMod.neg_eq_self_iff a).mp h.symm with hzero | hmid
    · exact index_cast_ne_zero s hzero
    · omega
  let x (z : ZMod 5) : ZMod (5 * p) := e.symm (z, b)
  have hx (z : ZMod 5) : x z ≠ 0 := by
    intro h
    have he := congrArg e h
    simp only [x, RingEquiv.apply_symm_apply, map_zero] at he
    exact hb (congrArg Prod.snd he)
  let iOf (z : ZMod 5) : PathIndex (5 * p) := indexOf (x z) (hx z)
  have hproj (z : ZMod 5) :
      foldedResidue 5 (iOf z).val = fold z ∧ foldedResidue p (iOf z).val = r.val := by
    have h := indexOf_crt hp hp5 (hx z)
    simpa only [x, e, RingEquiv.apply_symm_apply, fold_index, b] using h
  have hinj : Function.Injective iOf := by
    intro z w h
    have hf : fold (x z) = fold (x w) := congrArg Subtype.val h
    rcases (fold_eq_iff _ _).mp hf with he | he
    · have h' := congrArg e he
      simpa only [x, RingEquiv.apply_symm_apply] using congrArg Prod.fst h'
    · have h' := congrArg e he
      simp only [x, map_neg, RingEquiv.apply_symm_apply] at h'
      exact (hbneg (congrArg Prod.snd h')).elim
  have hset : ((Finset.univ : Finset (PathIndex (5 * p))).filter
      (fun i => foldedResidue p i.val = r.val ∧ foldedResidue 5 i.val = s.val)) =
        {iOf a, iOf (-a)} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hr', hs'⟩
      have hcoord := crt_fold hp hp5 i
      have hfirst := (fold_eq_iff ((e (i.val : ZMod (5 * p))).1) a).mp
        (hcoord.1.trans (hs'.trans (fold_index s).symm))
      have hsecond := (fold_eq_iff ((e (i.val : ZMod (5 * p))).2) b).mp
        (hcoord.2.trans (hr'.trans (fold_index r).symm))
      have hpos (z : ZMod 5) (h : e (i.val : ZMod (5 * p)) = (z, b)) : i = iOf z := by
        apply Subtype.ext
        change i.val = fold (x z)
        rw [← fold_index i, ← e.symm_apply_apply (i.val : ZMod (5 * p)), h]
      have hneg (z : ZMod 5) (h : e (i.val : ZMod (5 * p)) = -(z, b)) : i = iOf z := by
        apply Subtype.ext
        change i.val = fold (x z)
        rw [← fold_index i, ← e.symm_apply_apply (i.val : ZMod (5 * p)), h, map_neg, fold_neg]
      rcases hfirst with hf | hf <;> rcases hsecond with hs | hs
      · exact Or.inl (hpos a (Prod.ext hf hs))
      · exact Or.inr (hneg (-a) (Prod.ext (by simpa only [Prod.fst_neg, neg_neg] using hf) hs))
      · exact Or.inr (hpos (-a) (Prod.ext hf hs))
      · exact Or.inl (hneg a (Prod.ext hf hs))
    · rintro (rfl | rfl)
      · exact ⟨(hproj _).2, (hproj _).1.trans (fold_index s)⟩
      · exact ⟨(hproj _).2, (hproj _).1.trans ((fold_neg a).trans (fold_index s))⟩
  have hdistinct : iOf a ≠ iOf (-a) := fun h => haneg (hinj h)
  rw [hset, Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hdistinct),
    Finset.card_singleton]

end D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeRelations
