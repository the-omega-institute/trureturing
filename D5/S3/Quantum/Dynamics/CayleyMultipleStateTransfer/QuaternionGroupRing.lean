/- GID: D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionGroupRing
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionGroupRing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The oriented quaternion quotient has 27 generators and signed square 54([z] − 1). -/

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The central quotient of three quaternion groups and its signed connection identity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped MonoidAlgebra
open QuaternionGroup

namespace D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Quaternion

noncomputable section

abbrev H := QuaternionGroup 2
abbrev Triple := H × H × H

def negUnit : H := a 2

def axis : Fin 3 → H
  | 0 => a 1
  | 1 => xa 0
  | 2 => xa 3

private theorem neg_sq : negUnit * negUnit = 1 := by decide
private theorem neg_comm (x : H) : negUnit * x = x * negUnit := by
  decide +revert

private theorem axis_inv (i : Fin 3) : (axis i)⁻¹ = negUnit * axis i := by
  decide +revert

def n12 : Triple := (negUnit, negUnit, 1)
def n13 : Triple := (negUnit, 1, negUnit)
def n23 : Triple := (1, negUnit, negUnit)

def evenSigns : Subgroup Triple where
  carrier := {x | x = 1 ∨ x = n12 ∨ x = n13 ∨ x = n23}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    change _ ∨ _ ∨ _ ∨ _ at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    change _ ∨ _ ∨ _ ∨ _ at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> decide

instance : evenSigns.Normal := Subgroup.normal_of_le_center (by
  intro x hx
  change _ ∨ _ ∨ _ ∨ _ at hx
  rw [Subgroup.mem_center_iff]
  rintro ⟨u, v, w⟩
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp [n12, n13, n23, Prod.mul_def, neg_comm u, neg_comm v, neg_comm w])

abbrev Q := Triple ⧸ evenSigns
def q : Triple →* Q := QuotientGroup.mk' evenSigns
def z : Q := q (negUnit, 1, 1)

def coord₁ : H →* Triple where
  toFun x := (x, 1, 1)
  map_one' := rfl
  map_mul' x y := by simp [Prod.mul_def]

def coord₂ : H →* Triple where
  toFun x := (1, x, 1)
  map_one' := rfl
  map_mul' x y := by simp [Prod.mul_def]

def coord₃ : H →* Triple where
  toFun x := (1, 1, x)
  map_one' := rfl
  map_mul' x y := by simp [Prod.mul_def]

private theorem negTriple_image : q (negUnit, negUnit, negUnit) = z := by
  have hn : q n23 = 1 := (QuotientGroup.eq_one_iff n23).2 (Or.inr (Or.inr (Or.inr rfl)))
  have h : (negUnit, 1, 1) * n23 = (negUnit, negUnit, negUnit) := by decide
  rw [← h, map_mul, hn, mul_one]
  rfl

def basisH : H →* ℤ[H] := MonoidAlgebra.of ℤ H
def basisQ : Q →* ℤ[Q] := MonoidAlgebra.of ℤ Q

def p : ℤ[H] := basisH (axis 0) + basisH (axis 1) + basisH (axis 2)
def n : ℤ[H] := basisH negUnit
def d : ℤ[H] := 1 - n

private theorem axis_square (i : Fin 3) : axis i * axis i = negUnit := by decide +revert

private theorem p_square : p * p = (3 : ℕ) • n + (p + n * p) := by
  have hij : axis 0 * axis 1 = axis 2 := by decide
  have hjk : axis 1 * axis 2 = axis 0 := by decide
  have hki : axis 2 * axis 0 = axis 1 := by decide
  have hji : axis 1 * axis 0 = negUnit * axis 2 := by decide
  have hkj : axis 2 * axis 1 = negUnit * axis 0 := by decide
  have hik : axis 0 * axis 2 = negUnit * axis 1 := by decide
  unfold p n
  simp only [add_mul, mul_add, ← map_mul, axis_square, hij, hjk, hki, hji, hkj, hik,
    three_nsmul]
  abel

private theorem n_square : n * n = 1 := by
  rw [n, ← map_mul, neg_sq, map_one]

private theorem d_mul_n : d * n = -d := by
  rw [d, sub_mul, one_mul, n_square, neg_sub]

private theorem local_square : d * (p * p) = (-3 : ℤ) • d := by
  rw [p_square, mul_add, mul_add, ← mul_assoc, d_mul_n, neg_mul, add_neg_cancel, add_zero]
  change d * (3 : ℕ) • n = (-(↑(3 : ℕ) : ℤ)) • d
  simp only [neg_zsmul, natCast_zsmul, three_nsmul, mul_add, d_mul_n]
  abel

def liftCoord (f : H →* Triple) : ℤ[H] →+* ℤ[Q] :=
  MonoidAlgebra.mapDomainRingHom ℤ (q.comp f)

private theorem lift_basis (f : H →* Triple) (x : H) :
    liftCoord f (basisH x) = basisQ (q (f x)) := by
  simp [liftCoord, basisH, basisQ, MonoidAlgebra.of_apply]

def e : ℤ[Q] := 1 - basisQ z

private theorem coord₂_image : q (coord₂ negUnit) = z := by
  have hn : q n12 = 1 := (QuotientGroup.eq_one_iff n12).2 (Or.inr (Or.inl rfl))
  have h : (negUnit, 1, 1) * n12 = coord₂ negUnit := by decide
  rw [← h, map_mul, hn, mul_one]
  rfl

private theorem coord₃_image : q (coord₃ negUnit) = z := by
  have hn : q n13 = 1 := (QuotientGroup.eq_one_iff n13).2 (Or.inr (Or.inr (Or.inl rfl)))
  have h : (negUnit, 1, 1) * n13 = coord₃ negUnit := by decide
  rw [← h, map_mul, hn, mul_one]
  rfl

private theorem lift_d (f : H →* Triple) (hf : q (f negUnit) = z) :
    liftCoord f d = e := by
  simp [d, n, e, lift_basis, hf]

private theorem factor_square (f : H →* Triple) (hf : q (f negUnit) = z) :
    e * (liftCoord f p * liftCoord f p) = (-3 : ℤ) • e := by
  simpa only [map_mul, map_zsmul, lift_d f hf] using congrArg (liftCoord f) local_square

private theorem commute_basis (f g : H →* Triple)
    (h : ∀ x y, Commute (f x) (g y)) (x y : H) :
    Commute (basisQ (q (f x))) (basisQ (q (g y))) :=
  ((h x y).map q).map basisQ

private theorem commute_factors (f g : H →* Triple)
    (h : ∀ x y, Commute (f x) (g y)) :
    Commute (liftCoord f p) (liftCoord g p) := by
  simp only [p, map_add, lift_basis]
  have row (i : Fin 3) :=
    (((commute_basis f g h (axis i) (axis 0)).add_right
      (commute_basis f g h (axis i) (axis 1))).add_right
      (commute_basis f g h (axis i) (axis 2)))
  exact ((row 0).add_left (row 1)).add_left (row 2)

theorem commute_e (f : H →* Triple) : Commute e (liftCoord f p) := by
  have hz (x : Q) : Commute (basisQ z) (basisQ x) := by
    apply Commute.map (f := basisQ)
    obtain ⟨⟨u,v,w⟩, rfl⟩ := QuotientGroup.mk'_surjective evenSigns x
    apply Commute.map (f := q)
    change (negUnit, 1, 1) * (u, v, w) = (u, v, w) * (negUnit, 1, 1)
    simp [Prod.mul_def, neg_comm u]
  apply Commute.sub_left (Commute.one_left _)
  simp only [p, map_add, lift_basis]
  exact ((hz _).add_right (hz _)).add_right (hz _)

private theorem coord₁₂ (x y : H) : Commute (coord₁ x) (coord₂ y) := by
  change coord₁ x * coord₂ y = coord₂ y * coord₁ x
  simp [coord₁, coord₂, Prod.mul_def]

private theorem coord₁₃ (x y : H) : Commute (coord₁ x) (coord₃ y) := by
  change coord₁ x * coord₃ y = coord₃ y * coord₁ x
  simp [coord₁, coord₃, Prod.mul_def]

private theorem coord₂₃ (x y : H) : Commute (coord₂ x) (coord₃ y) := by
  change coord₂ x * coord₃ y = coord₃ y * coord₂ x
  simp [coord₂, coord₃, Prod.mul_def]

private theorem d_square : d * d = d + d := by
  calc
    d * d = d * 1 - d * n := mul_sub _ _ _
    _ = d + d := by rw [mul_one, d_mul_n, sub_neg_eq_add]

private theorem e_square : e * e = e + e := by
  simpa only [map_mul, map_add, lift_d coord₁ rfl] using congrArg (liftCoord coord₁) d_square

private theorem reorder_square {R : Type*} [Monoid R] (x y w : R)
    (hxy : Commute x y) (hxw : Commute x w) (hyw : Commute y w) :
    (x * y * w) * (x * y * w) = (x * x) * (y * y) * (w * w) := by
  calc
    _ = (x * y) * (w * (x * y)) * w := by simp only [mul_assoc]
    _ = ((x * y) * (x * y)) * (w * w) := by
      rw [(hxw.symm.mul_right hyw.symm).eq]
      simp only [mul_assoc]
    _ = _ := by rw [hxy.symm.mul_mul_mul_comm x y]

def positiveProduct : ℤ[Q] := liftCoord coord₁ p * liftCoord coord₂ p * liftCoord coord₃ p

private theorem factored_square : (e * positiveProduct) * (e * positiveProduct) =
    (54 : ℕ) • (basisQ z - 1) := by
  let x := liftCoord coord₁ p
  let y := liftCoord coord₂ p
  let w := liftCoord coord₃ p
  let b := x * y * w
  let c := (x * x) * (y * y) * (w * w)
  have hc : b * b = c :=
    reorder_square x y w (commute_factors _ _ coord₁₂)
      (commute_factors _ _ coord₁₃) (commute_factors _ _ coord₂₃)
  have hb : Commute e b :=
    ((commute_e coord₁).mul_right (commute_e coord₂)).mul_right (commute_e coord₃)
  have hx : e * (x * x) = (-3 : ℤ) • e := factor_square coord₁ rfl
  have hy : e * (y * y) = (-3 : ℤ) • e := factor_square coord₂ coord₂_image
  have hw : e * (w * w) = (-3 : ℤ) • e := factor_square coord₃ coord₃_image
  have hec : e * c = (-27 : ℤ) • e := by
    change e * ((x * x) * (y * y) * (w * w)) = _
    rw [← mul_assoc e, ← mul_assoc e, hx, smul_mul_assoc, hy,
      smul_mul_assoc, smul_mul_assoc, hw, smul_smul, smul_smul]
    norm_num
  change (e * b) * (e * b) = _
  rw [hb.symm.mul_mul_mul_comm e b, hc, e_square, add_mul, hec, ← add_smul]
  change ((-27 : ℤ) + -27) • e = (54 : ℕ) • (basisQ z - 1)
  rw [show ((-27 : ℤ) + -27) = -(↑(54 : ℕ) : ℤ) by decide,
    neg_zsmul, natCast_zsmul, ← smul_neg, e, neg_sub]

def pos (i j k : Fin 3) : Q := q (axis i, axis j, axis k)

private theorem pos_inv (i j k : Fin 3) : (pos i j k)⁻¹ = z * pos i j k := by
  unfold pos
  rw [← map_inv, ← negTriple_image, ← map_mul]
  congr 1
  simp [Prod.mul_def, axis_inv]

private theorem triple_basis (x y w : H) :
    basisQ (q (coord₁ x)) * basisQ (q (coord₂ y)) * basisQ (q (coord₃ w)) =
      basisQ (q (x,y,w)) := by
  simp only [← map_mul]
  congr 2
  simp [coord₁, coord₂, coord₃, Prod.mul_def]

private theorem positiveProduct_eq : positiveProduct = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    basisQ (pos i j k) := by
  have hp (f : H →* Triple) : liftCoord f p = ∑ i : Fin 3, basisQ (q (f (axis i))) := by
    simp [p, Fin.sum_univ_three, lift_basis, add_assoc]
  calc
    _ = (∑ i : Fin 3, ∑ j : Fin 3,
      basisQ (q (coord₁ (axis i))) * basisQ (q (coord₂ (axis j)))) *
        (∑ k : Fin 3, basisQ (q (coord₃ (axis k)))) := by
      simp only [positiveProduct, hp]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum, triple_basis, pos]

def skew : ℤ[Q] :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (basisQ (pos i j k) - basisQ (pos i j k)⁻¹)

theorem skew_factored : skew = e * positiveProduct := by
  simp only [skew, pos_inv, map_mul, positiveProduct_eq, e, Finset.mul_sum, sub_mul, one_mul]

theorem quaternion_skew_square : skew * skew = (54 : ℕ) • (basisQ z - 1) := by
  rw [skew_factored, factored_square]

end
end D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Quaternion
namespace D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Quaternion

open scoped Pointwise

noncomputable section

abbrev AxisTriple := Fin 3 × Fin 3 × Fin 3

def posMap (t : AxisTriple) : Q := pos t.1 t.2.1 t.2.2

def positiveSet : Set Q := Set.range posMap

private def IsSign (x : H) : Prop := x = 1 ∨ x = negUnit

private theorem evenSigns_coordinates {t : Triple} (ht : t ∈ evenSigns) :
    IsSign t.1 ∧ IsSign t.2.1 ∧ IsSign t.2.2 := by
  change t = 1 ∨ t = n12 ∨ t = n13 ∨ t = n23 at ht
  rcases ht with rfl | rfl | rfl | rfl <;> unfold IsSign <;> decide

private theorem axis_div_isSign_iff (i j : Fin 3) :
    IsSign (axis i / axis j) ↔ i = j := by
  unfold IsSign
  decide +revert

private theorem axis_mul_isSign_iff (i j : Fin 3) :
    IsSign (axis i * axis j) ↔ i = j := by
  unfold IsSign
  decide +revert

theorem posMap_injective : Function.Injective posMap := by
  rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ h
  have hquot : (axis i, axis j, axis k) / (axis i', axis j', axis k') ∈ evenSigns :=
    QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨hi, hj, hk⟩ := evenSigns_coordinates hquot
  rw [(axis_div_isSign_iff i i').mp hi, (axis_div_isSign_iff j j').mp hj,
    (axis_div_isSign_iff k k').mp hk]

theorem positiveSet_card : Nat.card positiveSet = 27 := by
  rw [positiveSet, Nat.card_range_of_injective posMap_injective]
  simp [AxisTriple]

private theorem coord₁_mem_evenSigns_iff (x : H) :
    coord₁ x ∈ evenSigns ↔ x = 1 := by
  have hneg : (1 : H) ≠ negUnit := by decide
  constructor
  · intro h
    change coord₁ x = 1 ∨ coord₁ x = n12 ∨ coord₁ x = n13 ∨ coord₁ x = n23 at h
    rcases h with h | h | h | h
    · exact congrArg Prod.fst h
    · exact (hneg (congrArg (fun t : Triple => t.2.1) h)).elim
    · exact (hneg (congrArg (fun t : Triple => t.2.2) h)).elim
    · exact (hneg (congrArg (fun t : Triple => t.2.1) h)).elim
  · rintro rfl
    exact evenSigns.one_mem

private theorem z_ne_one : z ≠ 1 := by
  intro hz
  have hn : coord₁ negUnit ∈ evenSigns := (QuotientGroup.eq_one_iff _).mp hz
  exact (show negUnit ≠ (1 : H) by decide) ((coord₁_mem_evenSigns_iff _).mp hn)

theorem z_mul_z : z * z = 1 := by
  change q (coord₁ negUnit) * q (coord₁ negUnit) = 1
  rw [← map_mul, ← map_mul, neg_sq, map_one, map_one]

theorem z_central : z ∈ Subgroup.center Q := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨⟨x, y, w⟩, rfl⟩ := QuotientGroup.mk'_surjective evenSigns g
  change q (x, y, w) * q (negUnit, 1, 1) = q (negUnit, 1, 1) * q (x, y, w)
  rw [← map_mul, ← map_mul]
  simp [Prod.mul_def, neg_comm x]

theorem z_orderOf : orderOf z = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [pow_two, z_mul_z]) z_ne_one

private theorem pos_mul_pos (i j k : Fin 3) : pos i j k * pos i j k = z := by
  unfold pos
  rw [← map_mul]
  simpa only [Prod.mul_def, axis_square] using negTriple_image

private theorem pos_ne_inv_pos (i j k i' j' k' : Fin 3) :
    pos i j k ≠ (pos i' j' k')⁻¹ := by
  intro h
  have h' : q (axis i, axis j, axis k) = q ((axis i', axis j', axis k')⁻¹) := by
    rw [map_inv]
    exact h
  have hquot : (axis i, axis j, axis k) / (axis i', axis j', axis k')⁻¹ ∈ evenSigns :=
    QuotientGroup.eq_iff_div_mem.mp h'
  have hprod : (axis i, axis j, axis k) * (axis i', axis j', axis k') ∈ evenSigns := by
    simpa only [div_inv_eq_mul] using hquot
  obtain ⟨hi, hj, hk⟩ := evenSigns_coordinates hprod
  have hi' := (axis_mul_isSign_iff i i').mp hi
  have hj' := (axis_mul_isSign_iff j j').mp hj
  have hk' := (axis_mul_isSign_iff k k').mp hk
  subst i' j' k'
  apply z_ne_one
  rw [← pos_mul_pos i j k]
  calc
    pos i j k * pos i j k = (pos i j k)⁻¹ * pos i j k :=
      congrArg (· * pos i j k) h
    _ = 1 := inv_mul_cancel _

theorem positiveSet_disjoint_inv : Disjoint positiveSet positiveSet⁻¹ := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨i, j, k⟩, rfl⟩ h
  obtain ⟨⟨i', j', k'⟩, h'⟩ := Set.mem_inv.mp h
  apply pos_ne_inv_pos i j k i' j' k'
  simpa only [posMap, inv_inv] using (congrArg Inv.inv h').symm

private theorem pos_div_first (i i' j k : Fin 3) :
    pos i j k / pos i' j k = q (coord₁ (axis i / axis i')) := by
  unfold pos
  rw [← map_div]
  simp [coord₁, Prod.div_def]
  rfl

private theorem pos_div_second (i j j' k : Fin 3) :
    pos i j k / pos i j' k = q (coord₂ (axis j / axis j')) := by
  unfold pos
  rw [← map_div]
  simp [coord₂, Prod.div_def]

private theorem pos_div_third (i j k k' : Fin 3) :
    pos i j k / pos i j k' = q (coord₃ (axis k / axis k')) := by
  unfold pos
  rw [← map_div]
  simp [coord₃, Prod.div_def]

/-- Each axis is the quotient of the next two axes in cyclic order, taken backwards. -/
private def axisDivPair : Fin 3 → Fin 3 × Fin 3
  | 0 => (2, 1)
  | 1 => (0, 2)
  | 2 => (1, 0)

private theorem axisDivPair_spec (i : Fin 3) :
    axis (axisDivPair i).1 / axis (axisDivPair i).2 = axis i := by
  decide +revert

private theorem quaternion_signed_axes (x : H) :
    x = 1 ∨ x = negUnit ∨ ∃ i : Fin 3, x = axis i ∨ x = negUnit * axis i := by
  decide +revert

private theorem coord_mem_of_axes {S : Subgroup Q} (f : H →* Q)
    (h : ∀ i, f (axis i) ∈ S) (x : H) : f x ∈ S := by
  have hn : f negUnit ∈ S := by
    rw [← axis_square 0, map_mul]
    exact S.mul_mem (h 0) (h 0)
  rcases quaternion_signed_axes x with rfl | rfl | ⟨i, rfl | rfl⟩
  · simpa only [map_one] using S.one_mem
  · exact hn
  · exact h i
  · rw [map_mul]
    exact S.mul_mem hn (h i)

theorem positiveSet_generates : Subgroup.closure positiveSet = ⊤ := by
  let S := Subgroup.closure positiveSet
  have hpos (i j k : Fin 3) : pos i j k ∈ S :=
    Subgroup.subset_closure ⟨(i, j, k), rfl⟩
  have h₁ (i : Fin 3) : q (coord₁ (axis i)) ∈ S := by
    rw [← axisDivPair_spec i, ← pos_div_first _ _ 0 0]
    exact S.div_mem (hpos _ 0 0) (hpos _ 0 0)
  have h₂ (j : Fin 3) : q (coord₂ (axis j)) ∈ S := by
    rw [← axisDivPair_spec j, ← pos_div_second 0 _ _ 0]
    exact S.div_mem (hpos 0 _ 0) (hpos 0 _ 0)
  have h₃ (k : Fin 3) : q (coord₃ (axis k)) ∈ S := by
    rw [← axisDivPair_spec k, ← pos_div_third 0 0 _ _]
    exact S.div_mem (hpos 0 0 _) (hpos 0 0 _)
  apply (Subgroup.eq_top_iff' S).2
  intro g
  obtain ⟨⟨x, y, w⟩, rfl⟩ := QuotientGroup.mk'_surjective evenSigns g
  have htriple : coord₁ x * coord₂ y * coord₃ w = (x, y, w) := by
    simp [coord₁, coord₂, coord₃, Prod.mul_def]
  change q (x, y, w) ∈ S
  rw [← htriple, map_mul, map_mul]
  exact S.mul_mem
    (S.mul_mem (coord_mem_of_axes (q.comp coord₁) h₁ x)
      (coord_mem_of_axes (q.comp coord₂) h₂ y))
    (coord_mem_of_axes (q.comp coord₃) h₃ w)

theorem q_finite : Finite Q :=
  Finite.of_surjective q (QuotientGroup.mk'_surjective evenSigns)

private def evenSignTriple : Fin 4 → Triple
  | 0 => 1
  | 1 => n12
  | 2 => n13
  | 3 => n23

private def evenSignEnum (i : Fin 4) : evenSigns :=
  ⟨evenSignTriple i, by
    change evenSignTriple i = 1 ∨ evenSignTriple i = n12 ∨
      evenSignTriple i = n13 ∨ evenSignTriple i = n23
    decide +revert⟩

private theorem evenSignEnum_bijective : Function.Bijective evenSignEnum := by
  refine ⟨?_, ?_⟩
  · intro i j h
    exact (show ∀ i j : Fin 4, evenSignTriple i = evenSignTriple j → i = j by decide)
      i j (congrArg Subtype.val h)
  · rintro ⟨t, ht⟩
    change t = 1 ∨ t = n12 ∨ t = n13 ∨ t = n23 at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

theorem q_card : Nat.card Q = 128 := by
  have hN : Nat.card evenSigns = 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective evenSignEnum evenSignEnum_bijective), Nat.card_fin]
  have hH : Nat.card H = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup evenSigns
  change Nat.card Triple = Nat.card Q * Nat.card evenSigns at h
  simp only [Triple, Nat.card_prod, hH, hN] at h
  omega

private theorem q_coord₁_injective : Function.Injective (q.comp coord₁) := by
  intro x y h
  have hn : coord₁ x / coord₁ y ∈ evenSigns := QuotientGroup.eq_iff_div_mem.mp h
  rw [← map_div] at hn
  exact div_eq_one.mp ((coord₁_mem_evenSigns_iff _).mp hn)

theorem q_nonabelian : ∃ x y : Q, x * y ≠ y * x := by
  let f := q.comp coord₁
  refine ⟨f (axis 0), f (axis 1), ?_⟩
  intro h
  rw [← map_mul, ← map_mul] at h
  exact (show axis 0 * axis 1 ≠ axis 1 * axis 0 by decide) (q_coord₁_injective h)

end
end D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Quaternion
