/- GID: D5/S3/FiniteGroups/StructureGraphs/MannaMandalSylowBoundsRefutation
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/StructureGraphs/MannaMandalSylowBoundsRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/FiniteGroups/StructureGraphs/MannaMandalSylowBoundsRefutation.claim; result=D5/S3/FiniteGroups/StructureGraphs/MannaMandalSylowBoundsRefutation.result; claim=D5/S3/FiniteGroups/StructureGraphs/MannaMandalSylowBoundsRefutation.claim
   digest: Odd nilpotent Sylow root bounds do not imply the nontrivial cyclic-subgroup bounds. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-!
# Manna–Mandal, arXiv:2611.27642v1, Problem 7.10

The second question asks whether (H1) implies (H2) for finite nilpotent
groups of odd order. The counterexample is the algebra group on J
times the cyclic group of order 23.

See the definitions preceding Theorem 7.6 and Problem 7.10 in
<https://arxiv.org/html/2611.27642v1#S7.SS3>.
-/

namespace D5.S3.FiniteGroups.StructureGraphs.MannaMandalSylowBoundsRefutation

/-- Coordinates in the ordered basis X, Y, X², XY, Y², z. -/
@[ext] structure J where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  d : ZMod 3
  e : ZMod 3
  f : ZMod 3
  deriving DecidableEq

private abbrev Tail := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
private abbrev Coordinates := (ZMod 3 × ZMod 3) × Tail

def coordinates : J ≃ Coordinates where
  toFun u := ((u.a, u.b), u.c, u.d, u.e, u.f)
  invFun u := ⟨u.1.1, u.1.2, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2⟩
  left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _, _, _, _⟩; rfl

instance : Fintype J := Fintype.ofEquiv Coordinates coordinates.symm

/-- The table from YX = X²Y = 0 and XY² = Y³ = -z.
Every product of total degree at least four is zero. -/
def algMul (u v : J) : J :=
  ⟨0, 0, u.a * v.a, u.a * v.b, u.b * v.b,
    u.a * (v.c - v.e) - u.b * v.e + u.c * v.a - (u.d + u.e) * v.b⟩

private def zeroJ : J := ⟨0, 0, 0, 0, 0, 0⟩
def topDegree (t : ZMod 3) : J := ⟨0, 0, 0, 0, 0, t⟩

private theorem algMul_assoc (u v w : J) : algMul (algMul u v) w = algMul u (algMul v w) := by
  ext <;> simp [algMul]
  ring

private def addJ (u v : J) : J :=
  ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d, u.e + v.e, u.f + v.f⟩

instance : NonUnitalRing J where
  __ := coordinates.addCommGroup
  mul := algMul
  mul_assoc := algMul_assoc
  zero_mul u := show algMul zeroJ u = zeroJ by
    ext <;> simp [algMul, zeroJ]
  mul_zero u := show algMul u zeroJ = zeroJ by
    ext <;> simp [algMul, zeroJ]
  left_distrib u v w := by
    change algMul u (addJ v w) = addJ (algMul u v) (algMul u w)
    ext <;> simp [algMul, addJ, mul_add, add_mul]
    ring
  right_distrib u v w := by
    change algMul (addJ u v) w = addJ (algMul u w) (algMul v w)
    ext <;> simp [algMul, addJ, add_mul]
    ring

/-- The carrier of the algebra group 1+J, represented by its J coordinate. -/
def P := J

instance : DecidableEq P := inferInstanceAs (DecidableEq J)
instance : Fintype P := inferInstanceAs (Fintype J)

private def circle (u v : J) : J :=
  let w := algMul u v
  ⟨u.a + v.a, u.b + v.b, u.c + v.c + w.c, u.d + v.d + w.d,
    u.e + v.e + w.e, u.f + v.f + w.f⟩

/-- The polynomial -u + u² - u³ is the inverse coordinate. -/
private def circleInv (u : J) : J :=
  let u2 := algMul u u
  let u3 := algMul u2 u
  ⟨-u.a, -u.b, -u.c + u2.c, -u.d + u2.d, -u.e + u2.e, -u.f + u2.f - u3.f⟩

instance : Group P where
  mul := circle
  one := zeroJ
  inv := circleInv
  mul_assoc u v w := show circle (circle u v) w = circle u (circle v w) by
    ext <;> simp [circle, algMul] <;> ring
  one_mul u := show circle zeroJ u = u by
    ext <;> simp [circle, zeroJ, algMul]
  mul_one u := show circle u zeroJ = u by
    ext <;> simp [circle, zeroJ, algMul]
  inv_mul_cancel u := show circle (circleInv u) u = zeroJ by
    ext <;> simp [circle, circleInv, zeroJ, algMul]
    ring

def ofJ (u : J) : P := u

def central (t : ZMod 3) : P := topDegree t

private lemma central_zero : central 0 = 1 := rfl

private lemma central_injective : Function.Injective central := by
  intro s t h
  exact congrArg J.f h

private lemma central_mul (s t : ZMod 3) : central s * central t = central (s + t) := by
  change circle (topDegree s) (topDegree t) = topDegree (s + t)
  ext <;> simp [circle, topDegree, algMul]

def cubeCoefficient (a b : ZMod 3) : ZMod 3 := a ^ 3 - a * b ^ 2 - b ^ 3

private theorem alg_cube_formula (u : J) :
    u * u * u = topDegree (cubeCoefficient u.a u.b) := by
  change algMul (algMul u u) u = topDegree _
  ext <;> simp [algMul, topDegree, cubeCoefficient]
  ring

/-- In characteristic three, the cube of the unit coordinate is the algebra cube. -/
private theorem cube_from_algebra (u : J) : ofJ u ^ 3 = ofJ (u * u * u) := by
  calc
    ofJ u ^ 3 = ofJ u * (ofJ u * ofJ u) := pow_three (ofJ u)
    _ = _ := by
      change circle u (circle u u) = algMul (algMul u u) u
      have h3 : (3 : ZMod 3) = 0 := by decide
      have h6 : (6 : ZMod 3) = 0 := by decide
      ext <;> simp [circle, algMul] <;> ring_nf <;> simp [h3, h6]

private theorem cube_formula (u : P) :
    u ^ 3 = central (cubeCoefficient (show J from u).a (show J from u).b) :=
  (cube_from_algebra u).trans (congrArg ofJ (alg_cube_formula u))

private theorem cubeCoefficient_reduced (a b : ZMod 3) :
    cubeCoefficient a b = if b = 0 then a else -b := by decide +revert

private lemma cube_eq_one_iff (u : P) :
    u ^ 3 = 1 ↔ (show J from u).a = 0 ∧ (show J from u).b = 0 := by
  rw [cube_formula, ← central_zero]
  rw [central_injective.eq_iff, cubeCoefficient_reduced]
  split <;> simp_all

private lemma central_cube (t : ZMod 3) : central t ^ 3 = 1 :=
  (cube_eq_one_iff (central t)).2 ⟨rfl, rfl⟩

private theorem ninth_power (u : P) : u ^ 9 = 1 := by
  calc
    u ^ 9 = (u ^ 3) ^ 3 := by
      simpa only [show (3 : ℕ) * 3 = 9 by decide] using (pow_mul u 3 3)
    _ = 1 := (congrArg (fun v : P => v ^ (3 : ℕ)) (cube_formula u)).trans (central_cube _)

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private theorem card_P : Nat.card P = 729 := by
  change Nat.card J = 729
  rw [Nat.card_congr coordinates]
  simp [Coordinates, Tail, Nat.card_eq_fintype_card, ZMod.card]

/-- Each cubic coefficient fiber is a product with four unconstrained coordinates. -/
private theorem card_cube_fiber (t : ZMod 3) :
    Nat.card {u : P // u ^ 3 = central t} = if t = 0 then 81 else 324 := by
  classical
  let fiber := {ab : ZMod 3 × ZMod 3 // cubeCoefficient ab.1 ab.2 = t}
  let equiv : {u : P // u ^ 3 = central t} ≃ fiber × Tail :=
    { toFun := fun u =>
        (⟨(coordinates u.val).1, central_injective ((cube_formula u.val).symm.trans u.prop)⟩,
          (coordinates u.val).2)
      invFun := fun u => ⟨coordinates.symm (u.1.val, u.2), by
        exact (cube_formula (coordinates.symm (u.1.val, u.2))).trans
          (congrArg central u.1.prop)⟩
      left_inv := fun u => Subtype.ext (coordinates.symm_apply_apply u.val)
      right_inv := by
        rintro ⟨⟨⟨a, b⟩, hab⟩, c, d, e, f⟩
        rfl }
  rw [Nat.card_congr equiv, Nat.card_prod]
  have hTail : Nat.card Tail = 81 := by
    simp [Tail, Nat.card_eq_fintype_card, ZMod.card]
  have hPairs (s : ZMod 3) :
      Fintype.card {ab : ZMod 3 × ZMod 3 // cubeCoefficient ab.1 ab.2 = s} =
        if s = 0 then 1 else 4 := by decide +revert
  change Nat.card {ab : ZMod 3 × ZMod 3 // cubeCoefficient ab.1 ab.2 = t} *
    Nat.card Tail = _
  rw [Nat.card_eq_fintype_card, hPairs, hTail]
  split <;> rfl

def C : Subgroup P := Subgroup.zpowers (central 1)

private theorem card_C : Nat.card C = 3 := by
  rw [C, Nat.card_zpowers]
  apply orderOf_eq_prime (central_cube 1)
  intro h
  exact (by decide : (1 : ZMod 3) ≠ 0) (central_injective (h.trans central_zero.symm))

private theorem C_nontrivial : C ≠ ⊥ := by
  intro h
  simpa [h] using card_C

private lemma central_mem_C (t : ZMod 3) : central t ∈ C := by
  have h : t = 0 ∨ t = 1 ∨ t = 1 + 1 := by
    generalize t = s
    decide +revert
  rcases h with rfl | rfl | rfl
  · rw [central_zero]; exact C.one_mem
  · exact Subgroup.mem_zpowers _
  · rw [← central_mul]; exact C.mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)

private lemma order_nine_iff (u : P) : orderOf u = 9 ↔ u ^ 3 ≠ 1 := by
  constructor
  · intro ho h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [ho] at hd
    exact (by decide : ¬ 9 ∣ 3) hd
  · intro h
    exact orderOf_eq_prime_pow (p := 3) (n := 1) h (ninth_power u)

private lemma C_le_zpowers_of_order_nine {u : P} (h : orderOf u = 9) :
    C ≤ Subgroup.zpowers u := by
  have hin : u ^ 3 ∈ C := by rw [cube_formula]; exact central_mem_C _
  have heq : Subgroup.zpowers (u ^ 3) = C :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hin) (by
      rw [Nat.card_zpowers, card_C, orderOf_pow, h]
      decide)
  rw [← heq]
  exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers u) 3)

private theorem card_order_three : Nat.card {u : P // orderOf u = 3} = 80 := by
  classical
  let roots := {u : P // u ^ 3 = 1}
  let identity : roots := ⟨1, one_pow _⟩
  let equiv : {u : P // orderOf u = 3} ≃ {u : roots // u ≠ identity} :=
    { toFun := fun u => ⟨⟨u.val, (orderOf_eq_prime_iff.mp u.prop).1⟩,
        fun h => (orderOf_eq_prime_iff.mp u.prop).2 (congrArg Subtype.val h)⟩
      invFun := fun u => ⟨u.val.val, orderOf_eq_prime u.val.prop
        (fun h => u.prop (Subtype.ext h))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hroots : Nat.card roots = 81 := by simpa [central_zero] using card_cube_fiber 0
  rw [← Nat.card_eq_fintype_card, hroots, Fintype.card_subtype_eq]

private theorem card_order_nine : Nat.card {u : P // orderOf u = 9} = 648 := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight order_nine_iff),
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
    card_P, ← Nat.card_eq_fintype_card]
  have hroots : Nat.card {u : P // u ^ 3 = 1} = 81 := by
    simpa [central_zero] using card_cube_fiber 0
  rw [hroots]

section Counts

variable {A : Type*} [Group A] [Finite A]

/-- Cyclic overgroups in which C has relative index p. In a finite p-group
this is the paper's condition that C be a maximal subgroup of the overgroup. -/
abbrev Children (p : ℕ) (C : Subgroup A) :=
  {D : Subgroup A // IsCyclic D ∧ C ≤ D ∧ C.relIndex D = p}

noncomputable def childCount (p : ℕ) (C : Subgroup A) : ℕ := Nat.card (Children p C)

private lemma index_iff_card {p : ℕ} {C D : Subgroup A} (hle : C ≤ D) :
    C.relIndex D = p ↔ Nat.card D = p * Nat.card C := by
  have h := Subgroup.relIndex_mul_card C D
  rw [inf_of_le_left hle] at h
  constructor
  · intro hp
    rw [← hp, h]
  · intro hc
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h.trans hc)

/-- The children of the identity are exactly the subgroups of order p. -/
noncomputable def orderPSubgroupCount (p : ℕ) (A : Type*) [Group A] : ℕ :=
  Nat.card {D : Subgroup A // Nat.card D = p}

omit [Finite A] in
private theorem rootCount_eq_orderPSubgroupCount (p : ℕ) [Fact p.Prime] :
    childCount p (⊥ : Subgroup A) = orderPSubgroupCount p A := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro D
  rw [Subgroup.relIndex_bot_left]
  simp only [bot_le, true_and, and_iff_right_iff_imp]
  intro h
  exact isCyclic_of_prime_card h

/-- The paper counts the cyclic overgroups in which C is maximal. -/
noncomputable def maximalChildCount (C : Subgroup A) : ℕ :=
  Nat.card {D : Subgroup A // IsCyclic D ∧ C ≤ D ∧ IsCoatom (C.subgroupOf D)}

private theorem maximalChildCount_eq (p : ℕ) [Fact p.Prime] (hpA : IsPGroup p A) (C : Subgroup A) :
    maximalChildCount C = childCount p C := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro D
  have hpD := hpA.to_subgroup D
  let : Group.IsNilpotent D := hpD.isNilpotent
  exact and_congr_right fun _ => and_congr_right fun _ => hpD.isCoatom_iff_index_eq_prime

private lemma zpowers_eq_of_order {D : Subgroup A} (x : D) (hx : orderOf x = Nat.card D) :
    Subgroup.zpowers (x : A) = D := by
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.prop)
  rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]

/-- Partition the elements by the cyclic subgroup they generate. Each fiber
contains exactly phi(|D|) generators. -/
private theorem childCount_mul_totient (p : ℕ) (C : Subgroup A) :
    childCount p C * Nat.totient (p * Nat.card C) =
      Nat.card {x : A // orderOf x = p * Nat.card C ∧ C ≤ Subgroup.zpowers x} := by
  classical
  let generators (D : Children p C) := {x : D.val // orderOf x = Nat.card D.val}
  have cardD (D : Children p C) : Nat.card D.val = p * Nat.card C :=
    (index_iff_card D.prop.2.1).mp D.prop.2.2
  have generators_ext (a b : Σ D : Children p C, generators D)
      (hD : a.1 = b.1) (hx : (a.2.val : A) = (b.2.val : A)) : a = b := by
    obtain ⟨Da, xa⟩ := a
    obtain ⟨Db, xb⟩ := b
    dsimp at hD hx
    subst Db
    have : xa = xb := Subtype.ext (Subtype.ext hx)
    cases this
    rfl
  let partition : (Σ D : Children p C, generators D) ≃
      {x : A // orderOf x = p * Nat.card C ∧ C ≤ Subgroup.zpowers x} :=
    { toFun := fun ⟨D, x⟩ => ⟨x.val.val,
        (Subgroup.orderOf_coe x.val).trans (x.prop.trans (cardD D)),
        by simpa only [zpowers_eq_of_order x.val x.prop] using D.prop.2.1⟩
      invFun := fun x => ⟨⟨Subgroup.zpowers x.val, Subgroup.isCyclic_zpowers x.val, x.prop.2,
          (index_iff_card x.prop.2).mpr ((Nat.card_zpowers x.val).trans x.prop.1)⟩,
        ⟨⟨x.val, Subgroup.mem_zpowers _⟩,
          (Subgroup.orderOf_coe _).symm.trans (Nat.card_zpowers _).symm⟩⟩
      left_inv := by
        rintro ⟨D, x⟩
        apply generators_ext
        · exact Subtype.ext (zpowers_eq_of_order x.val x.prop)
        · rfl
      right_inv := fun _ => rfl }
  have fiberCount (D : Children p C) : Nat.card (generators D) = Nat.totient (p * Nat.card C) := by
    let : Fintype D.val := Fintype.ofFinite _
    let : IsCyclic D.val := D.prop.1
    have h := IsCyclic.card_orderOf_eq_totient (α := D.val) (d := Fintype.card D.val) dvd_rfl
    change Nat.card {x : D.val // orderOf x = Nat.card D.val} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa only [← Nat.card_eq_fintype_card, cardD] using h
  let : Fintype (Children p C) := Fintype.ofFinite _
  rw [← Nat.card_congr partition, Nat.card_sigma]
  simp_rw [fiberCount]
  simp [childCount, Nat.card_eq_fintype_card]

private theorem rootCount_mul_totient (p : ℕ) :
    childCount p (⊥ : Subgroup A) * Nat.totient p = Nat.card {x : A // orderOf x = p} := by
  simpa using childCount_mul_totient p (⊥ : Subgroup A)

private theorem childCount_map {B : Type*} [Group B] [Finite B]
    (e : A ≃* B) (p : ℕ) (C : Subgroup A) :
    childCount p (e.mapSubgroup C) = childCount p C := by
  change Nat.card (Children p (e.mapSubgroup C)) = Nat.card (Children p C)
  apply Nat.card_congr
  apply Equiv.symm
  apply Equiv.subtypeEquiv (e.mapSubgroup.toEquiv)
  intro D
  have hCard (S : Subgroup A) : Nat.card (e.mapSubgroup S) = Nat.card S :=
    Nat.card_congr (e.subgroupMap S).symm.toEquiv
  change IsCyclic D ∧ C ≤ D ∧ C.relIndex D = p ↔
    IsCyclic (e.mapSubgroup D) ∧ e.mapSubgroup C ≤ e.mapSubgroup D ∧
      (e.mapSubgroup C).relIndex (e.mapSubgroup D) = p
  have hCyclic : IsCyclic (e.mapSubgroup D) ↔ IsCyclic D := (e.subgroupMap D).isCyclic.symm
  rw [hCyclic, e.mapSubgroup.le_iff_le]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  have hm : e.mapSubgroup C ≤ e.mapSubgroup D := e.mapSubgroup.monotone h
  rw [index_iff_card h, index_iff_card hm, hCard, hCard]

end Counts

private theorem count_40 : childCount 3 (⊥ : Subgroup P) = 40 := by
  have h := rootCount_mul_totient (A := P) 3
  rw [card_order_three, show Nat.totient 3 = 2 by decide] at h
  omega

private theorem count_108 : childCount 3 C = 108 := by
  have h := childCount_mul_totient 3 C
  rw [card_C] at h
  change childCount 3 C * Nat.totient 9 =
    Nat.card {u : P // orderOf u = 9 ∧ C ≤ Subgroup.zpowers u} at h
  have e : {u : P // orderOf u = 9 ∧ C ≤ Subgroup.zpowers u} ≃ {u : P // orderOf u = 9} :=
    Equiv.subtypeEquivRight fun u => ⟨And.left, fun hu => ⟨hu, C_le_zpowers_of_order_nine hu⟩⟩
  rw [Nat.card_congr e, card_order_nine, show Nat.totient 9 = 6 by decide] at h
  omega

/-- Conditions (H1) and (H2) in §7.3, with Sylow subgroups of the odd group K. -/
def H1 (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ S : Sylow p G,
    orderPSubgroupCount p S ≤ 2 * (Nat.card G / Nat.card S)

def H2 (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ S : Sylow p G,
    ∀ C : Subgroup S, IsCyclic C → C ≠ ⊥ →
      maximalChildCount C ≤ 2 * Nat.totient (Nat.card C) * (Nat.card G / Nat.card S) - 1

/-- The second question of Problem 7.10. -/
def claim : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsNilpotent G → Odd (Nat.card G) → H1 G → H2 G

abbrev Q := Multiplicative (ZMod 23)
abbrev K := P × Q

private theorem card_Q : Nat.card Q = 23 := by
  change Nat.card (ZMod 23) = 23
  simp [Nat.card_eq_fintype_card, ZMod.card]

private theorem card_K : Nat.card K = 16767 := by
  rw [Nat.card_prod, card_P, card_Q]

private theorem prime_divisors_K {p : ℕ} (hp : p.Prime) :
    p ∣ Nat.card K ↔ p = 3 ∨ p = 23 := by
  rw [Nat.card_prod, card_P, card_Q, hp.dvd_mul]
  change (p ∣ (3 : ℕ)^6 ∨ p ∣ 23) ↔ _
  constructor
  · rintro (h | h)
    · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
        (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
    · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 23)).mp h).resolve_left hp.ne_one)
  · rintro (rfl | rfl)
    · left
      decide
    · exact Or.inr dvd_rfl

private theorem pGroup_P : IsPGroup 3 P := IsPGroup.of_card (n := 6) card_P
private theorem pGroup_Q : IsPGroup 23 Q := IsPGroup.of_card (n := 1) card_Q

private theorem nilpotent_K : Group.IsNilpotent K := by
  let : Group.IsNilpotent P := pGroup_P.isNilpotent
  let : Group.IsNilpotent Q := pGroup_Q.isNilpotent
  infer_instance

private theorem odd_K : Odd (Nat.card K) := by
  rw [card_K]
  decide

private def factor3 : Subgroup K := (⊤ : Subgroup P).prod (⊥ : Subgroup Q)
private def factor23 : Subgroup K := (⊥ : Subgroup P).prod (⊤ : Subgroup Q)

private def factor3Equiv : P ≃* factor3 :=
  (Subgroup.prodEquiv _ _ |>.trans MulEquiv.prodUnique |>.trans Subgroup.topEquiv).symm

private def factor23Equiv : Q ≃* factor23 :=
  (Subgroup.prodEquiv _ _ |>.trans MulEquiv.uniqueProd |>.trans Subgroup.topEquiv).symm

private theorem card_factor3 : Nat.card factor3 = 729 :=
  (Nat.card_congr factor3Equiv.symm.toEquiv).trans card_P

private theorem card_factor23 : Nat.card factor23 = 23 :=
  (Nat.card_congr factor23Equiv.symm.toEquiv).trans card_Q

private theorem index_factor3 : factor3.index = 23 := by
  have h := factor3.card_mul_index
  rw [card_factor3, card_K] at h
  omega

private theorem index_factor23 : factor23.index = 729 := by
  have h := factor23.card_mul_index
  rw [card_factor23, card_K] at h
  omega

def sylow3 : Sylow 3 K := (IsPGroup.of_card (n := 6) card_factor3).toSylow (by
  rw [index_factor3]
  decide)

def sylow23 : Sylow 23 K := (IsPGroup.of_card (n := 1) card_factor23).toSylow (by
  rw [index_factor23]
  decide)

private theorem eq_sylow3 (S : Sylow 3 K) : S = sylow3 := by
  let : Unique (Sylow 3 K) :=
    Sylow.unique_of_normal sylow3 (Subgroup.prod_normal _ _)
  exact Subsingleton.elim _ _

private theorem eq_sylow23 (S : Sylow 23 K) : S = sylow23 := by
  let : Unique (Sylow 23 K) :=
    Sylow.unique_of_normal sylow23 (Subgroup.prod_normal _ _)
  exact Subsingleton.elim _ _

private theorem sylow3_index : Nat.card K / Nat.card sylow3 = 23 := by
  change Nat.card K / Nat.card factor3 = 23
  rw [card_K, card_factor3]

private theorem sylow23_index : Nat.card K / Nat.card sylow23 = 729 := by
  change Nat.card K / Nat.card factor23 = 729
  rw [card_K, card_factor23]

private theorem cyclic_Q : IsCyclic Q := by
  apply isCyclic_of_orderOf_eq_card (Multiplicative.ofAdd (1 : ZMod 23))
  exact (ZMod.addOrderOf_one 23).trans card_Q.symm

private theorem count_Q : childCount 23 (⊥ : Subgroup Q) = 1 := by
  let : IsCyclic Q := cyclic_Q
  classical
  have h := rootCount_mul_totient (A := Q) 23
  have hg := IsCyclic.card_orderOf_eq_totient (α := Q) (d := 23) (by
    rw [← Nat.card_eq_fintype_card, card_Q])
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hg,
    show Nat.totient 23 = 22 by decide] at h
  omega

private theorem count_sylow3 : childCount 3 (⊥ : Subgroup sylow3) = 40 := by
  change childCount 3 (⊥ : Subgroup factor3) = 40
  simpa using (childCount_map factor3Equiv 3 (⊥ : Subgroup P)).trans count_40

private theorem count_sylow23 : childCount 23 (⊥ : Subgroup sylow23) = 1 := by
  change childCount 23 (⊥ : Subgroup factor23) = 1
  simpa using (childCount_map factor23Equiv 23 (⊥ : Subgroup Q)).trans count_Q

private theorem holds_H1 : H1 K := by
  intro p hp hd S
  rcases (prime_divisors_K hp).mp hd with rfl | rfl
  · rw [eq_sylow3 S, ← rootCount_eq_orderPSubgroupCount, count_sylow3, sylow3_index]
    decide
  · rw [eq_sylow23 S, ← rootCount_eq_orderPSubgroupCount, count_sylow23, sylow23_index]
    decide

def witnessC : Subgroup sylow3 := factor3Equiv.mapSubgroup C

private theorem witness_count : maximalChildCount witnessC = 108 := by
  rw [maximalChildCount_eq 3 sylow3.isPGroup' witnessC]
  exact (childCount_map factor3Equiv 3 C).trans count_108

private theorem fails_H2 : ¬ H2 K := by
  intro h
  have hCyc : IsCyclic C := Subgroup.isCyclic_zpowers _
  have hWcyc : IsCyclic witnessC := (factor3Equiv.subgroupMap C).isCyclic.mp hCyc
  have hWne : witnessC ≠ ⊥ := by
    intro he
    apply C_nontrivial
    exact factor3Equiv.mapSubgroup.injective (he.trans factor3Equiv.mapSubgroup.map_bot.symm)
  have hWcard : Nat.card witnessC = 3 :=
    (C.card_mapSubgroup factor3Equiv).trans card_C
  have hbad := h 3 (by decide) ((prime_divisors_K (by decide)).mpr (Or.inl rfl))
    sylow3 witnessC hWcyc hWne
  rw [witness_count, hWcard, sylow3_index, show Nat.totient 3 = 2 by decide] at hbad
  omega

/-- A finite odd nilpotent group satisfies every root bound and violates a nontrivial
child bound. -/
theorem result : ¬ claim := by
  intro h
  exact fails_H2 (h K nilpotent_K odd_K holds_H1)

end D5.S3.FiniteGroups.StructureGraphs.MannaMandalSylowBoundsRefutation
