/- GID: D5/S3/Combinatorics/Polycubes/BareChairQuotient
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/BareChairQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quotient blocks recover the unit bare chair with equal finite fibers. -/

module

public import D5.S3.Combinatorics.Polycubes.BareChair
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! Coordinatewise division identifies each retained coarse cell with a full block of
remainders. The corner condition depends only on the three quotient coordinates. -/

public section

namespace BareChair

/-- The coordinatewise integer quotient at block width `h`. -/
@[expose] def blockQuotient (h : ℕ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p.1 / h, p.2.1 / h, p.2.2 / h)

/-- A lattice point lies in the chair precisely when its block quotient lies in the unit chair. -/
theorem blockQuotient_mem (h : ℕ) (hh : 0 < h) (p : ℤ × ℤ × ℤ) :
    cell h p ↔ cell 1 (blockQuotient h p) := by
  have hInt : (0 : ℤ) < h := Int.ofNat_lt.2 hh
  simp only [cell, blockQuotient, Int.ediv_nonneg_iff_of_pos hInt,
    Int.ediv_lt_iff_lt_mul hInt, Int.le_ediv_iff_mul_le hInt, Int.mul_one, Int.one_mul]

private def divideCube (h : ℕ) [NeZero h] :
    (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) × (Fin h × Fin h × Fin h) where
  toFun p :=
    let x := Int.divModEquiv h p.1
    let y := Int.divModEquiv h p.2.1
    let z := Int.divModEquiv h p.2.2
    ((x.1, y.1, z.1), (x.2, y.2, z.2))
  invFun p :=
    let div := (Int.divModEquiv h).symm
    (div (p.1.1, p.2.1), div (p.1.2.1, p.2.2.1), div (p.1.2.2, p.2.2.2))
  left_inv p :=
    Prod.ext ((Int.divModEquiv h).symm_apply_apply p.1)
      (Prod.ext ((Int.divModEquiv h).symm_apply_apply p.2.1)
        ((Int.divModEquiv h).symm_apply_apply p.2.2))
  right_inv p := by
    have hx := (Int.divModEquiv h).apply_symm_apply (p.1.1, p.2.1)
    have hy := (Int.divModEquiv h).apply_symm_apply (p.1.2.1, p.2.2.1)
    have hz := (Int.divModEquiv h).apply_symm_apply (p.1.2.2, p.2.2.2)
    have hxq := congrArg Prod.fst hx
    have hyq := congrArg Prod.fst hy
    have hzq := congrArg Prod.fst hz
    have hxr := congrArg Prod.snd hx
    have hyr := congrArg Prod.snd hy
    have hzr := congrArg Prod.snd hz
    exact Prod.ext (Prod.ext hxq (Prod.ext hyq hzq)) (Prod.ext hxr (Prod.ext hyr hzr))

/-- Each retained quotient cell has precisely `h³` fine cells above it. -/
theorem blockQuotient_fiber_card (h : ℕ) (hh : 0 < h) (q : ℤ × ℤ × ℤ) (hq : cell 1 q) :
    Nat.card {p // cell h p ∧ blockQuotient h p = q} = h ^ 3 := by
  let : NeZero h := ⟨Nat.ne_of_gt hh⟩
  let e := divideCube h
  let restricted : {p // cell h p ∧ blockQuotient h p = q} ≃
      {a : (ℤ × ℤ × ℤ) × (Fin h × Fin h × Fin h) // a.1 = q} :=
    e.subtypeEquiv fun p => by
      change (cell h p ∧ blockQuotient h p = q) ↔ blockQuotient h p = q
      exact ⟨And.right, fun hp => ⟨(blockQuotient_mem h hh p).2 (hp.symm ▸ hq), hp⟩⟩
  let remainders : {a : (ℤ × ℤ × ℤ) × (Fin h × Fin h × Fin h) // a.1 = q} ≃
      Fin h × Fin h × Fin h :=
    { toFun := fun a => a.val.2
      invFun := fun r => ⟨(q, r), rfl⟩
      left_inv := fun a => Subtype.ext (Prod.ext a.property.symm rfl)
      right_inv := fun _ => rfl }
  calc
    _ = Nat.card (Fin h × Fin h × Fin h) := Nat.card_congr (restricted.trans remainders)
    _ = h ^ 3 := by simp [Nat.card_eq_fintype_card, pow_succ, Nat.mul_assoc]

private theorem unit_card : Nat.card {p : ℤ × ℤ × ℤ // cell 1 p} = 7 := by
  let cells : Finset (ℤ × ℤ × ℤ) :=
    {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)}
  have membership (p : ℤ × ℤ × ℤ) : p ∈ cells ↔ cell 1 p := by
    rcases p with ⟨x, y, z⟩
    simp only [cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, cell]
    omega
  rw [Nat.subtype_card cells membership]
  decide

/-- The whole chair has `7h³` fine cells and its quotient image is exactly the unit chair. -/
theorem blockQuotient_recovery (h : ℕ) (hh : 0 < h) :
    (Nat.card {p : ℤ × ℤ × ℤ // cell h p} = 7 * h ^ 3) ∧
      ∀ q : ℤ × ℤ × ℤ, cell 1 q ↔ ∃ p, cell h p ∧ blockQuotient h p = q := by
  let : NeZero h := ⟨Nat.ne_of_gt hh⟩
  constructor
  · let e := divideCube h
    let restricted : {p // cell h p} ≃
        {a : (ℤ × ℤ × ℤ) × (Fin h × Fin h × Fin h) // cell 1 a.1} :=
      e.subtypeEquiv fun p => blockQuotient_mem h hh p
    let blocks := restricted.trans Equiv.prodSubtypeFstEquivSubtypeProd
    rw [Nat.card_congr blocks, Nat.card_prod, unit_card]
    simp [Nat.card_eq_fintype_card, pow_succ, Nat.mul_assoc]
  · intro q
    constructor
    · intro hq
      have positive : 0 < Nat.card {p // cell h p ∧ blockQuotient h p = q} := by
        rw [blockQuotient_fiber_card h hh q hq]
        exact Nat.pow_pos hh
      rcases (Nat.card_pos_iff.mp positive).1 with ⟨p, hp⟩
      exact ⟨p, hp⟩
    · rintro ⟨p, hp, rfl⟩
      exact (blockQuotient_mem h hh p).mp hp

end BareChair
