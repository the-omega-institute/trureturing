/- GID: D5/S0/Certificates/Algebra/ReesPartialInner
   generality: G
   mirror-B: D5/B/S0/Certificates/Algebra/ReesPartialInner
   mirror-E: none(waiver:noncomputational)
   anchors: [mathlib/module/Mathlib.Basic.PEquiv, mathlib/module/Mathlib.GroupTheory.QuotientGroup.Basic]
   utility: none
   digest: Rees partial inner maps are Brandt arrows over the central quotient. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
The Brandt equivalence constructs the range of the actual block maps.
proof_shape: content for each public theorem.
escape_witness and consumers:
inn_subsingleton uses the literal generator computation on the singleton carrier.
-/

import Mathlib.Basic.PEquiv
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The partial inner maps of a Rees matrix semigroup

The domain and action are those of Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier,
arXiv:2605.00041v1, Definition 3.8 and Theorem 4.2. Composition is in application order.
-/

namespace D5.S0.Certificates.Algebra.ReesPartialInner

open scoped Classical
noncomputable section

universe u v w

variable {I : Type u} {Λ : Type v} {G : Type w} [Group G]

/-- A Rees matrix semigroup element, grouping its row and column into the block index. -/
structure Rees (P : Λ → I → G) where
  block : I × Λ
  entry : G

variable {P : Λ → I → G}

instance reesSemigroup : Semigroup (Rees P) where
  mul x y := ⟨(x.block.1, y.block.2), x.entry * P x.block.2 y.block.1 * y.entry⟩
  mul_assoc x y z := by
    change Rees.mk (x.block.1, z.block.2)
      (x.entry * P x.block.2 y.block.1 * y.entry * P y.block.2 z.block.1 * z.entry) =
      Rees.mk (x.block.1, z.block.2)
        (x.entry * P x.block.2 y.block.1 * (y.entry * P y.block.2 z.block.1 * z.entry))
    simp only [mul_assoc]

private theorem rees_mul (x y : Rees P) :
    x * y = ⟨(x.block.1, y.block.2), x.entry * P x.block.2 y.block.1 * y.entry⟩ := rfl

private def pivot (P : Λ → I → G) (i : I × Λ) : G := P i.2 i.1

private def atBlock (i : I × Λ) (g : G) : Rees P := ⟨i, (pivot P i)⁻¹ * g⟩

private def coordinate (x : Rees P) : G := pivot P x.block * x.entry

@[simp] private theorem atBlock_block (i : I × Λ) (g : G) :
    (atBlock (P := P) i g).block = i := rfl

@[simp] private theorem coordinate_atBlock (i : I × Λ) (g : G) :
    coordinate (atBlock (P := P) i g) = g := by simp [coordinate, atBlock]

@[simp] private theorem atBlock_coordinate (x : Rees P) :
    atBlock x.block (coordinate x) = x := by cases x; simp [coordinate, atBlock, pivot]

/-- Partial bijections with composition in the order the maps are applied. -/
structure PartialMaps (X : Type*) where
  map : PEquiv X X

instance partialMapsMonoid {X : Type*} : Monoid (PartialMaps X) where
  one := ⟨PEquiv.refl X⟩
  mul f g := ⟨f.map.trans g.map⟩
  one_mul f := congrArg PartialMaps.mk (PEquiv.refl_trans f.map)
  mul_one f := congrArg PartialMaps.mk (PEquiv.trans_refl f.map)
  mul_assoc f g h := congrArg PartialMaps.mk (PEquiv.trans_assoc f.map g.map h.map)

private theorem maps_ext {X : Type*} {f g : PartialMaps X}
    (h : ∀ x, f.map x = g.map x) : f = g := by
  cases f; cases g
  congr
  exact PEquiv.ext h

private def emptyMap {X : Type*} : PartialMaps X := ⟨⊥⟩

private theorem empty_mul {X : Type*} (f : PartialMaps X) :
    emptyMap * f = emptyMap := congrArg PartialMaps.mk (PEquiv.bot_trans f.map)

private theorem mul_empty {X : Type*} (f : PartialMaps X) :
    f * emptyMap = emptyMap := congrArg PartialMaps.mk (PEquiv.trans_bot f.map)

private def leftMultiply (u : WithOne (Rees P)) (x : Rees P) : Rees P :=
  WithOne.recOneCoe x (· * x) u

private def rightMultiply (x : Rees P) (u : WithOne (Rees P)) : Rees P :=
  WithOne.recOneCoe x (x * ·) u

private theorem coe_leftMultiply (u : WithOne (Rees P)) (x : Rees P) :
    (↑(leftMultiply u x) : WithOne (Rees P)) = u * ↑x := by
  cases u <;> rfl

private theorem coe_rightMultiply (x : Rees P) (u : WithOne (Rees P)) :
    (↑(rightMultiply x u) : WithOne (Rees P)) = ↑x * u := by
  cases u <;> rfl

/-- The two equations defining the domain of the partial conjugation. -/
def Domain (u v : WithOne (Rees P)) (x : Rees P) : Prop :=
  u * v * ↑x = ↑x ∧ (↑x : WithOne (Rees P)) * (u * v) = ↑x

private def sandwich (u v : WithOne (Rees P)) (x : Rees P) : Rees P :=
  rightMultiply (leftMultiply v x) u

private theorem coe_sandwich (u v : WithOne (Rees P)) (x : Rees P) :
    (↑(sandwich u v x) : WithOne (Rees P)) = v * ↑x * u := by
  rw [sandwich, coe_rightMultiply, coe_leftMultiply]

private theorem sandwich_domain {u v : WithOne (Rees P)} {x : Rees P}
    (h : Domain u v x) :
    Domain v u (sandwich u v x) ∧ sandwich v u (sandwich u v x) = x := by
  obtain ⟨hl, hr⟩ := h
  constructor
  · constructor
    · rw [coe_sandwich]
      calc
        v * u * (v * ↑x * u) = v * (u * v * ↑x) * u := by simp only [mul_assoc]
        _ = _ := by rw [hl]
    · rw [coe_sandwich]
      calc
        v * ↑x * u * (v * u) = v * (↑x * (u * v)) * u := by simp only [mul_assoc]
        _ = _ := by rw [hr]
  · apply WithOne.coe_injective
    rw [coe_sandwich, coe_sandwich]
    calc
      u * (v * ↑x * u) * v = (u * v * ↑x) * (u * v) := by simp only [mul_assoc]
      _ = ↑x := by rw [hl, hr]

/-- The literal partial bijection with domain `uvx = x = xuv` and value `vxu`. -/
def generator (u v : WithOne (Rees P)) : PartialMaps (Rees P) where
  map :=
    { toFun := fun x => if Domain u v x then some (sandwich u v x) else none
      invFun := fun x => if Domain v u x then some (sandwich v u x) else none
      inv := by
        intro x y
        constructor
        · intro h
          split at h
          · have hxy := Option.some.inj h
            subst x
            simp [(sandwich_domain ‹Domain v u y›).1, (sandwich_domain ‹Domain v u y›).2]
          · contradiction
        · intro h
          split at h
          · have hxy := Option.some.inj h
            subst y
            simp [(sandwich_domain ‹Domain u v x›).1, (sandwich_domain ‹Domain u v x›).2]
          · contradiction }

private theorem generator_apply (u v : WithOne (Rees P)) (x : Rees P) :
    (generator u v).map x =
      if Domain u v x then some (sandwich u v x) else none := rfl

/-- In the group case the formal extra unit of `WithOne` is omitted from the inputs. -/
def IsConjugator (u : WithOne (Rees P)) : Prop :=
  u ≠ 1 ∨ Nontrivial (I × Λ)

/-- The monoid generated by the source partial maps. Inverse maps are already generators,
because swapping the conjugators inverts the partial bijection. -/
def Inn (P : Λ → I → G) : Submonoid (PartialMaps (Rees P)) :=
  Submonoid.closure {f | ∃ u v, IsConjugator (P := P) u ∧ IsConjugator (P := P) v ∧
    f = generator u v}

private def arrow (i j : I × Λ) (a : MulAut G) : PartialMaps (Rees P) where
  map :=
    { toFun := fun x => if x.block = i then some (atBlock j (a⁻¹ (coordinate x))) else none
      invFun := fun x => if x.block = j then some (atBlock i (a (coordinate x))) else none
      inv := by
        intro x y
        constructor
        · intro h
          split at h
          · have hxy := Option.some.inj h
            subst x
            simpa using congrArg some ((show y.block = j from ‹_›) ▸ atBlock_coordinate y)
          · contradiction
        · intro h
          split at h
          · have hxy := Option.some.inj h
            subst y
            simpa using congrArg some ((show x.block = i from ‹_›) ▸ atBlock_coordinate x)
          · contradiction }

private theorem arrow_apply (i j : I × Λ) (a : MulAut G) (x : Rees P) :
    (arrow (P := P) i j a).map x =
      if x.block = i then some (atBlock j (a⁻¹ (coordinate x))) else none := rfl

private theorem arrow_mul (i j k l : I × Λ) (a b : MulAut G) :
    arrow (P := P) i j a * arrow k l b =
      if j = k then arrow i l (a * b) else emptyMap := by
  apply maps_ext
  intro x
  change ((arrow i j a).map x).bind (arrow k l b).map = _
  by_cases h : x.block = i <;> by_cases hj : j = k <;>
    simp [arrow_apply, h, hj, emptyMap, mul_inv_rev, MulAut.mul_apply]

private theorem domain_coe_iff (u v x : Rees P) :
    Domain (↑u) (↑v) x ↔
      x.block = (u.block.1, v.block.2) ∧
      u.entry * P u.block.2 v.block.1 * v.entry = (P v.block.2 u.block.1)⁻¹ := by
  change (↑((u * v) * x) : WithOne (Rees P)) = ↑x ∧
    (↑(x * (u * v)) : WithOne (Rees P)) = ↑x ↔ _
  simp only [WithOne.coe_inj, rees_mul]
  constructor
  · rintro ⟨hl, hr⟩
    have hi := congrArg (fun y : Rees P => y.block.1) hl
    have hj := congrArg (fun y : Rees P => y.block.2) hr
    refine ⟨Prod.ext hi.symm hj.symm, ?_⟩
    have hm := mul_right_cancel ((congrArg Rees.entry hl).trans (one_mul x.entry).symm)
    exact eq_inv_of_mul_eq_one_left (by simpa [← hi] using hm)
  · rintro ⟨hb, hv⟩
    have hi := congrArg (fun k : I × Λ => k.1) hb
    have hj := congrArg (fun k : I × Λ => k.2) hb
    constructor <;> cases x <;> simp_all [mul_assoc]

private theorem generator_coe (u v : Rees P) :
    generator (P := P) (↑u) (↑v) =
      if u.entry * P u.block.2 v.block.1 * v.entry = (P v.block.2 u.block.1)⁻¹ then
        arrow (u.block.1, v.block.2) (v.block.1, u.block.2)
          (MulAut.conj (P v.block.2 u.block.1 * u.entry))
      else emptyMap := by
  apply maps_ext
  intro x
  rw [generator_apply, domain_coe_iff]
  split
  next hb =>
      obtain ⟨hb, hv⟩ := hb
      rw [ite_eq_left hv, arrow_apply, ite_eq_left hb]
      congr 1
      have hi := congrArg (fun k : I × Λ => k.1) hb
      have hj := congrArg (fun k : I × Λ => k.2) hb
      have hnorm : P v.block.2 u.block.1 * u.entry * P u.block.2 v.block.1 * v.entry = 1 := by
        calc
          _ = P v.block.2 u.block.1 * (u.entry * P u.block.2 v.block.1 * v.entry) := by
            simp only [mul_assoc]
          _ = 1 := by rw [hv, mul_inv_cancel]
      have hentry : v.entry = (P v.block.2 u.block.1 * u.entry * P u.block.2 v.block.1)⁻¹ :=
        eq_inv_of_mul_eq_one_right hnorm
      change (v * x) * u = _
      simp [rees_mul, atBlock, coordinate, pivot, hi, hj, hentry,
        mul_inv_rev, mul_assoc]
  next hn =>
    split
    next hv =>
      have hb : x.block ≠ (u.block.1, v.block.2) := fun h => hn ⟨h, hv⟩
      simp [arrow_apply, hb]
    next _ => rfl

private theorem generator_mixed (x : Rees P) :
    generator (P := P) 1 (↑x) = if x.entry = (pivot P x.block)⁻¹ then
      arrow x.block x.block 1 else emptyMap := by
  apply maps_ext
  intro y
  rw [generator_apply]
  have hd : Domain 1 (↑x) y ↔
      y.block = x.block ∧ x.entry = (pivot P x.block)⁻¹ := by
    simp only [Domain, one_mul, ← WithOne.coe_mul, WithOne.coe_inj, rees_mul]
    constructor
    · rintro ⟨hl, hr⟩
      have hi := congrArg (fun z : Rees P => z.block.1) hl
      have hj := congrArg (fun z : Rees P => z.block.2) hr
      refine ⟨Prod.ext hi.symm hj.symm, eq_inv_of_mul_eq_one_left ?_⟩
      simpa [pivot, ← hi] using
        mul_right_cancel ((congrArg Rees.entry hl).trans (one_mul y.entry).symm)
    · rintro ⟨hb, he⟩
      have hi := congrArg (fun k : I × Λ => k.1) hb
      have hj := congrArg (fun k : I × Λ => k.2) hb
      constructor <;> cases y <;> simp_all [pivot, mul_assoc]
  rw [hd]
  by_cases he : x.entry = (pivot P x.block)⁻¹
  · rw [ite_eq_left he, arrow_apply]
    by_cases hb : y.block = x.block
    · have hxy : x * y = y := WithOne.coe_injective
        ((hd.mpr ⟨hb, he⟩).1 : (↑(x * y) : WithOne (Rees P)) = ↑y)
      rw [ite_eq_left ⟨hb, he⟩, ite_eq_left hb]
      change some (x * y) = some (atBlock x.block (coordinate y))
      rw [hxy, ← hb, atBlock_coordinate]
    · simp [hb]
  · simp [he, emptyMap]

private theorem generator_mixed_swap (x : Rees P) :
    generator (P := P) (↑x) 1 = generator (P := P) 1 (↑x) := by
  apply maps_ext
  intro y
  rw [generator_apply, generator_apply]
  have hd : Domain (P := P) (↑x) 1 y ↔ Domain 1 (↑x) y := by
    simp only [Domain, mul_one, one_mul]
  rw [hd]
  split
  next hy =>
    have hl : x * y = y := WithOne.coe_injective hy.1
    have hr : y * x = y := WithOne.coe_injective hy.2
    change some (y * x) = some (x * y)
    rw [hl, hr]
  next _ => rfl

private theorem generator_one : generator (P := P) 1 1 = 1 := by
  apply maps_ext
  intro x
  simp [generator_apply, Domain, sandwich, rightMultiply, leftMultiply]
  rfl

/-- The composition labels are inner automorphisms, written as the central quotient. -/
abbrev CentralQuotient (G : Type*) [Group G] := G ⧸ Subgroup.center G

private theorem conj_ker : (MulAut.conj : G →* MulAut G).ker = Subgroup.center G := by
  ext c
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro hc x
    have hx : c * x * c⁻¹ = x := DFunLike.congr_fun hc x
    simpa [mul_assoc] using (congrArg (· * c) hx).symm
  · intro hc
    ext x
    change c * x * c⁻¹ = x
    rw [← hc x, mul_assoc, mul_inv_cancel, mul_one]

private def quotientLabels : CentralQuotient G ≃* (MulAut.conj : G →* MulAut G).range :=
  (QuotientGroup.quotientMulEquivOfEq conj_ker.symm).trans
    (QuotientGroup.quotientKerEquivRange MulAut.conj)

private def label : CentralQuotient G →* MulAut G :=
  Subgroup.subtype _ |>.comp quotientLabels.toMonoidHom

private theorem label_injective : Function.Injective (label (G := G)) :=
  Subtype.coe_injective.comp quotientLabels.injective

/-- Brandt arrows with zero, and a global identity constructor available exactly when
there is more than one block. -/
inductive Brandt (K H : Type*) where
  | zero
  | global (h : Nontrivial K)
  | edge (source : K) (value : H) (target : K)

namespace Brandt

variable {K H : Type*} [Group H]

/-- The global unit is a local identity when the nonempty block type is a singleton. -/
protected def unit [Nonempty K] : Brandt K H :=
  if h : Nontrivial K then .global h else .edge (Classical.choice ‹Nonempty K›) 1
    (Classical.choice ‹Nonempty K›)

protected def product : Brandt K H → Brandt K H → Brandt K H
  | .zero, _ => .zero
  | _, .zero => .zero
  | .global _, y => y
  | x, .global _ => x
  | .edge i a j, .edge k b l => if j = k then .edge i (a * b) l else .zero

private theorem product_assoc (x y z : Brandt K H) :
    (x.product y).product z = x.product (y.product z) := by
  cases x <;> cases y <;> cases z <;> simp [Brandt.product]
  case global.edge.edge hn i a j k b l =>
    by_cases h : j = k <;> simp [h]
  case edge.edge.zero i a j k b l =>
    by_cases h : j = k <;> simp [h]
  case edge.edge.global i a j k b l hn =>
    by_cases h : j = k <;> simp [h]
  case edge.edge.edge i a j k b l m c n =>
    by_cases h : j = k <;> by_cases h' : l = m <;> simp [h, h', mul_assoc]

private theorem unit_left [Nonempty K] (x : Brandt K H) :
    Brandt.unit.product x = x := by
  unfold Brandt.unit
  split
  · cases x <;> rfl
  next h =>
    let : Subsingleton K := not_nontrivial_iff_subsingleton.mp h
    cases x with
    | zero => rfl
    | global hx => exact (h hx).elim
    | edge i a j =>
      have hi : Classical.choice ‹Nonempty K› = i := Subsingleton.elim _ _
      simp [Brandt.product, hi]

private theorem unit_right [Nonempty K] (x : Brandt K H) :
    x.product Brandt.unit = x := by
  unfold Brandt.unit
  split
  · cases x <;> rfl
  next h =>
    let : Subsingleton K := not_nontrivial_iff_subsingleton.mp h
    cases x with
    | zero => rfl
    | global hx => exact (h hx).elim
    | edge i a j =>
      have hj : Classical.choice ‹Nonempty K› = j := Subsingleton.elim _ _
      simp [Brandt.product, hj]

instance brandtMonoidWithZero [Nonempty K] : MonoidWithZero (Brandt K H) where
  one := Brandt.unit
  zero := .zero
  mul := Brandt.product
  mul_assoc := product_assoc
  one_mul := unit_left
  mul_one := unit_right
  zero_mul _ := rfl
  mul_zero x := by cases x <;> rfl

end Brandt

private theorem arrow_injective {i j k l : I × Λ} {a b : MulAut G}
    (h : arrow (P := P) i j a = arrow k l b) : i = k ∧ a = b ∧ j = l := by
  have he (g : G) := congrArg (fun f : PartialMaps (Rees P) =>
    f.map (atBlock (P := P) i g)) h
  have hik : i = k := by
    by_contra hn
    simpa [arrow_apply, hn] using he 1
  subst k
  have ht (g : G) : atBlock (P := P) j (a⁻¹ g) = atBlock l (b⁻¹ g) := by
    simpa [arrow_apply] using he g
  refine ⟨rfl, inv_injective ?_, congrArg Rees.block (ht 1)⟩
  ext g
  simpa using congrArg coordinate (ht g)

private theorem arrow_ne_empty (i j : I × Λ) (a : MulAut G) :
    arrow (P := P) i j a ≠ emptyMap := by
  intro h
  have hx := congrArg (fun f : PartialMaps (Rees P) => f.map (atBlock i (1 : G))) h
  simp [arrow_apply, emptyMap] at hx

private theorem arrow_ne_one (hn : Nontrivial (I × Λ)) (i j : I × Λ) (a : MulAut G) :
    arrow (P := P) i j a ≠ 1 := by
  obtain ⟨k, hk⟩ := exists_ne i
  intro h
  have hx := congrArg (fun f : PartialMaps (Rees P) => f.map (atBlock k (1 : G))) h
  change _ = some _ at hx
  simp [arrow_apply, hk] at hx

private def realizeMap :
    Brandt (I × Λ) (CentralQuotient G) → PartialMaps (Rees P)
  | .zero => emptyMap
  | .global _ => 1
  | .edge i a j => arrow i j (label a)

private def realize [Nonempty (I × Λ)] :
    Brandt (I × Λ) (CentralQuotient G) →* PartialMaps (Rees P) where
  toFun := realizeMap
  map_one' := by
    change realizeMap (P := P) Brandt.unit = _
    unfold Brandt.unit
    split
    · rfl
    next hn =>
      let : Subsingleton (I × Λ) := not_nontrivial_iff_subsingleton.mp hn
      apply maps_ext
      intro x
      change (arrow _ _ (label 1)).map x = some x
      have hx : x.block = Classical.choice ‹Nonempty (I × Λ)› := Subsingleton.elim _ _
      rw [map_one, arrow_apply, ite_eq_left hx, ← hx]
      simp
  map_mul' x y := by
    change realizeMap (x.product y) = realizeMap (P := P) x * realizeMap y
    cases x <;> cases y <;> simp only [Brandt.product, realizeMap, empty_mul, mul_empty,
      one_mul, mul_one, arrow_mul]
    case edge.edge i a j k b l =>
      by_cases h : j = k <;> simp [h]

private theorem realize_injective [Nonempty (I × Λ)] :
    Function.Injective (realize (P := P)) := by
  have hz : (emptyMap : PartialMaps (Rees P)) ≠ 1 := by
    intro h
    have hx := congrArg (fun f : PartialMaps (Rees P) =>
      f.map (atBlock (Classical.choice ‹Nonempty (I × Λ)›) (1 : G))) h
    change (none : Option (Rees P)) = some _ at hx
    contradiction
  intro x y h
  cases x <;> cases y <;> try rfl
  · exact (hz h).elim
  · exact (arrow_ne_empty _ _ _ h.symm).elim
  · exact (hz h.symm).elim
  · exact (arrow_ne_one ‹Nontrivial (I × Λ)› _ _ _ h.symm).elim
  · exact (arrow_ne_empty _ _ _ h).elim
  · exact (arrow_ne_one ‹Nontrivial (I × Λ)› _ _ _ h).elim
  · obtain ⟨rfl, ha, rfl⟩ := arrow_injective h
    rw [label_injective ha]

private theorem arrow_mem (i j : I × Λ) (a : (MulAut.conj : G →* MulAut G).range) :
    arrow (P := P) i j a ∈ Inn P := by
  obtain ⟨c, hc⟩ := a.property
  let b := (pivot P i)⁻¹ * c
  let u : Rees P := ⟨(i.1, j.2), b⟩
  let v : Rees P := ⟨(j.1, i.2), (pivot P i * b * pivot P j)⁻¹⟩
  apply Submonoid.subset_closure
  refine ⟨↑u, ↑v, Or.inl WithOne.coe_ne_one, Or.inl WithOne.coe_ne_one, ?_⟩
  rw [generator_coe]
  have hv : u.entry * P u.block.2 v.block.1 * v.entry = (P v.block.2 u.block.1)⁻¹ := by
    change b * pivot P j * (pivot P i * b * pivot P j)⁻¹ = (pivot P i)⁻¹
    simp [mul_inv_rev, mul_assoc]
  rw [ite_eq_left hv]
  change _ = arrow i j (MulAut.conj (pivot P i * ((pivot P i)⁻¹ * c)))
  simp [hc]

private theorem empty_mem [Nonempty (I × Λ)] [Nontrivial (Rees P)] :
    emptyMap ∈ Inn P := by
  let i := Classical.choice ‹Nonempty (I × Λ)›
  rcases subsingleton_or_nontrivial (I × Λ) with hs | ht
  · have hng : Nontrivial G := by
      rcases subsingleton_or_nontrivial G with hg | hg
      · obtain ⟨x, y, hxy⟩ := exists_pair_ne (Rees P)
        exact (hxy (by cases x; cases y; congr <;> apply Subsingleton.elim)).elim
      · exact hg
    obtain ⟨c, hc⟩ := exists_ne (1 : G)
    let u : Rees P := atBlock i c
    let v : Rees P := atBlock i 1
    apply Submonoid.subset_closure
    refine ⟨↑u, ↑v, Or.inl WithOne.coe_ne_one, Or.inl WithOne.coe_ne_one, ?_⟩
    rw [generator_coe]
    have hv : ¬ u.entry * P u.block.2 v.block.1 * v.entry = (P v.block.2 u.block.1)⁻¹ := by
      change ¬ (pivot P i)⁻¹ * c * pivot P i * ((pivot P i)⁻¹ * 1) = (pivot P i)⁻¹
      simpa [mul_assoc] using hc
    rw [ite_eq_right hv]
  · obtain ⟨j, hj⟩ := exists_ne i
    have ha : arrow (P := P) j j 1 ∈ Inn P := arrow_mem j j 1
    have hb : arrow (P := P) i i 1 ∈ Inn P := arrow_mem i i 1
    simpa [arrow_mul, hj] using (Inn P).mul_mem ha hb

private theorem realize_range [Nonempty (I × Λ)] [Nontrivial (Rees P)] :
    (MonoidHom.mrange (realize (P := P))) = Inn P := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    cases x with
    | zero => exact empty_mem
    | global _ => exact (Inn P).one_mem
    | edge i a j => exact arrow_mem i j (quotientLabels a)
  · apply Submonoid.closure_le.mpr
    rintro _ ⟨u, v, _, _, rfl⟩
    have he : (emptyMap : PartialMaps (Rees P)) ∈ (MonoidHom.mrange (realize (P := P))) :=
      ⟨Brandt.zero, rfl⟩
    have ha (i j : I × Λ) (c : G) :
        arrow (P := P) i j (MulAut.conj c) ∈ (MonoidHom.mrange (realize (P := P))) := by
      let a : (MulAut.conj : G →* MulAut G).range := ⟨_, ⟨c, rfl⟩⟩
      refine ⟨Brandt.edge i (quotientLabels.symm a) j, ?_⟩
      change arrow (P := P) i j (Subtype.val (quotientLabels (quotientLabels.symm a))) = _
      rw [MulEquiv.apply_symm_apply]
    have hm (u : Rees P) :
        generator (P := P) 1 (↑u) ∈ (MonoidHom.mrange (realize (P := P))) := by
      rw [generator_mixed]
      split
      · simpa using ha u.block u.block 1
      · exact he
    cases u with
    | one =>
      cases v with
      | one =>
        change generator (P := P) 1 1 ∈ _
        rw [generator_one]
        exact Submonoid.one_mem _
      | coe v => exact hm v
    | coe u =>
      cases v with
      | one =>
        change generator (P := P) (↑u) 1 ∈ _
        rw [generator_mixed_swap]
        exact hm u
      | coe v =>
        change generator (P := P) (↑u) (↑v) ∈ _
        rw [generator_coe]
        split
        · exact ha _ _ _
        · exact he

/-- For a nonsingleton Rees semigroup, the generated partial maps are exactly Brandt
arrows over the central quotient, including the empty map. -/
def brandtEquiv [Nonempty I] [Nonempty Λ] [Nontrivial (Rees P)] :
    Brandt (I × Λ) (CentralQuotient G) ≃* Inn P :=
  (MulEquiv.ofBijective (realize (P := P)).mrangeRestrict
    ⟨fun _ _ h => realize_injective (congrArg Subtype.val h),
      MonoidHom.mrangeRestrict_surjective _⟩).trans
    (MulEquiv.submonoidCongr (realize_range (P := P)))

private def reverseMap {X : Type*} (f : PartialMaps X) : PartialMaps X := ⟨f.map.symm⟩

private theorem reverse_mem {f : PartialMaps (Rees P)} (hf : f ∈ Inn P) :
    reverseMap f ∈ Inn P := by
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨u, v, hu, hv, rfl⟩ := hf
    exact Submonoid.subset_closure ⟨v, u, hv, hu, rfl⟩
  | one => exact (Inn P).one_mem
  | mul f g _ _ hf hg =>
    change reverseMap g * reverseMap f ∈ Inn P
    exact (Inn P).mul_mem hg hf

/-- Inversion of a literal partial inner map is its inverse partial bijection. -/
instance innInvolutiveInv : InvolutiveInv (Inn P) where
  inv f := ⟨reverseMap f.val, reverse_mem f.property⟩
  inv_inv _ := rfl

/-- With a singleton carrier, every allowed conjugator is the unique original element
and every generator is the identity. -/
theorem inn_subsingleton [Nonempty I] [Nonempty Λ] [Subsingleton (Rees P)] :
    Subsingleton (Inn P) := by
  have hnt : ¬ Nontrivial (I × Λ) := by
    intro h
    obtain ⟨i, j, hij⟩ := exists_pair_ne (I × Λ)
    exact hij (congrArg Rees.block (Subsingleton.elim (atBlock (P := P) i (1 : G))
      (atBlock j 1)))
  have he : Inn P = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submonoid.closure_le.mpr
    rintro _ ⟨u, v, hu, hv, rfl⟩
    cases u with
    | one => exact (hu.elim (fun h => h rfl) hnt).elim
    | coe u =>
      cases v with
      | one => exact (hv.elim (fun h => h rfl) hnt).elim
      | coe v =>
        change generator (P := P) (↑u) (↑v) = 1
        apply maps_ext
        intro y
        rw [generator_apply]
        have hy : Domain (P := P) (↑u) (↑v) y :=
          ⟨congrArg WithOne.coe (Subsingleton.elim ((u * v) * y) y),
            congrArg WithOne.coe (Subsingleton.elim (y * (u * v)) y)⟩
        rw [ite_eq_left hy, Subsingleton.elim (sandwich (P := P) (↑u) (↑v) y) y]
        rfl
  rw [he]
  exact ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩

end

end D5.S0.Certificates.Algebra.ReesPartialInner
