/- GID: D5/S3/ConceptDynamics/Coding/PrimitiveLifts/IndependentRootCoherenceSeparation
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/PrimitiveLifts/IndependentRootCoherenceSeparation
   mirror-E: none(waiver:symbolic-structural-theorems)
   anchors: []
   utility: none
   digest: A nonzero element has roots of every positive degree in a reduced abelian group. -/

import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A concrete quotient of a direct sum separates arbitrary roots from rational coherence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.ConceptDynamics.Coding.PrimitiveLifts.IndependentRootCoherenceSeparation

open scoped DirectSum

/-- The index j represents the positive degree j+1. -/
abbrev B := ⨁ j : ℕ, ZMod (2 * (j + 1))

def generator (j : ℕ) : B := DirectSum.of (fun j => ZMod (2 * (j + 1))) j 1

def relations : AddSubgroup B :=
  AddSubgroup.closure (Set.range fun j : ℕ => (j + 1) • generator j - generator 0)

/-- The common half-period of all the cyclic summands is identified. -/
abbrev G := B ⧸ relations

def c : G := QuotientAddGroup.mk' relations (generator 0)

def root (j : ℕ) : G := QuotientAddGroup.mk' relations (generator j)

private theorem root_relation (j : ℕ) : (j + 1) • root j = c := by
  apply sub_eq_zero.mp
  change (QuotientAddGroup.mk' relations) ((j + 1) • generator j - generator 0) = 0
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure ⟨j, rfl⟩)

private theorem two_c : (2 : ℕ) • c = 0 := by
  change (QuotientAddGroup.mk' relations) (2 • generator 0) = 0
  have h : (2 : ℕ) • generator 0 = 0 := by
    change (2 : ℕ) • DirectSum.of (fun j => ZMod (2 * (j + 1))) 0 1 = 0
    rw [← map_nsmul]
    rw [show (2 : ℕ) • (1 : ZMod (2 * (0 + 1))) = 0 by decide, map_zero]
  rw [h, map_zero]

/-- The purely algebraic rational circle; no topology is imposed. -/
abbrev QZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

private def qclass : ℚ →+ QZ := QuotientAddGroup.mk' _

private theorem qclass_one : qclass 1 = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)

private def componentCharacter (j : ℕ) : ZMod (2 * (j + 1)) →+ QZ :=
  ZMod.lift _ ⟨zmultiplesHom QZ (qclass (1 / (2 * (j + 1) : ℚ))), by
    change ((2 * (j + 1) : ℕ) : ℤ) • qclass (1 / (2 * (j + 1) : ℚ)) = 0
    rw [← map_zsmul, zsmul_eq_mul]
    convert qclass_one using 1
    push_cast
    field_simp⟩

private def character : B →+ QZ := DirectSum.toAddMonoid componentCharacter

private theorem character_generator (j : ℕ) :
    character (generator j) = qclass (1 / (2 * (j + 1) : ℚ)) := by
  simp only [character, generator, DirectSum.toAddMonoid_of]
  change ZMod.lift _ _ ((1 : ℤ) : ZMod (2 * (j + 1))) = _
  rw [ZMod.lift_coe]
  exact one_zsmul _

private theorem character_relations : relations ≤ character.ker := by
  apply (AddSubgroup.closure_le character.ker).mpr
  rintro _ ⟨j, rfl⟩
  change character ((j + 1) • generator j - generator 0) = 0
  rw [map_sub, map_nsmul, character_generator,
    character_generator, sub_eq_zero, ← map_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  field_simp
  <;> ring

private theorem c_ne_zero : c ≠ 0 := by
  intro hc
  have hmem : generator 0 ∈ relations := (QuotientAddGroup.eq_zero_iff _).mp hc
  have hz := character_relations hmem
  rw [AddMonoidHom.mem_ker, character_generator] at hz
  have hm := (QuotientAddGroup.eq_zero_iff _).mp hz
  obtain ⟨k, hk⟩ := hm
  have he : (k : ℚ) = 1 / 2 := by simpa [zsmul_eq_mul] using hk
  have hk0 : 0 ≤ k := by exact_mod_cast (show (0 : ℚ) ≤ k by linarith)
  have hk1 : k < 1 := by exact_mod_cast (show (k : ℚ) < 1 by linarith)
  have : k = 0 := by omega
  norm_num [this] at he

/-- The residual direct sum records the coordinates modulo their positive degrees. -/
abbrev D := ⨁ j : ℕ, ZMod (j + 1)

private def reduction (j : ℕ) : ZMod (2 * (j + 1)) →+ ZMod (j + 1) :=
  (ZMod.castHom (dvd_mul_left (j + 1) 2) (ZMod (j + 1))).toAddMonoidHom

private def beta : B →+ D := DirectSum.map reduction

private theorem beta_generator_zero : beta (generator 0) = 0 := by
  have hz : (1 : ZMod (0 + 1)) = 0 := by decide
  simp [beta, generator, reduction, hz]

private theorem beta_relations : relations ≤ beta.ker := by
  apply (AddSubgroup.closure_le beta.ker).mpr
  rintro _ ⟨j, rfl⟩
  change beta ((j + 1) • generator j - generator 0) = 0
  rw [map_sub, map_nsmul]
  have hj : (j + 1) • beta (generator j) = 0 := by
    simp only [beta, generator, DirectSum.map_of]
    rw [← map_nsmul]
    simp [reduction, nsmul_eq_mul, ZMod.natCast_self]
  rw [hj, beta_generator_zero, sub_self]

def projection : G →+ D := QuotientAddGroup.lift relations beta beta_relations

private theorem coefficient_kernel (j : ℕ) (x : ZMod (2 * (j + 1)))
    (hx : reduction j x = 0) :
    (QuotientAddGroup.mk' relations) (DirectSum.of (fun j => ZMod (2 * (j + 1))) j x)
      ∈ AddSubgroup.zmultiples c := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have ha : (a : ZMod (j + 1)) = 0 := by simpa [reduction] using hx
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a (j + 1)).mp ha
  refine ⟨k, ?_⟩
  rw [hk]
  have hcast : ((((j + 1 : ℕ) : ℤ) * k : ℤ) : ZMod (2 * (j + 1))) =
      k • ((j + 1) • (1 : ZMod (2 * (j + 1)))) := by
    push_cast
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [hcast, map_zsmul, map_nsmul, map_zsmul, map_nsmul]
  change k • c = k • ((j + 1) • root j)
  rw [root_relation]

private theorem kernel_projection (g : G) :
    projection g = 0 ↔ g ∈ AddSubgroup.zmultiples c := by
  constructor
  · obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective relations g
    intro hb
    change beta b = 0 at hb
    rw [← DirectSum.sum_support_of b, map_sum]
    apply AddSubgroup.sum_mem
    intro j _
    apply coefficient_kernel
    have h := congrArg (fun d : D => d j) hb
    simpa [beta] using h
  · rintro ⟨k, rfl⟩
    rw [map_zsmul]
    have hc : projection c = 0 := beta_generator_zero
    rw [hc, zsmul_zero]

private theorem rational_projection_zero (f : ℚ →+ G) (q : ℚ) : projection (f q) = 0 := by
  ext j
  have hj : (j + 1 : ℚ) ≠ 0 := by positivity
  have hq : q = (j + 1) • (q / (j + 1)) := by
    rw [nsmul_eq_mul]
    push_cast
    field_simp
  rw [hq, map_nsmul, map_nsmul, DFinsupp.nsmul_apply, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]
  rfl

private theorem rational_hom_zero (f : ℚ →+ G) : f = 0 := by
  ext q
  obtain ⟨k, hk⟩ := (kernel_projection (f (q / 2))).mp (rational_projection_zero f (q / 2))
  have hq : q = (2 : ℕ) • (q / 2) := by rw [nsmul_eq_mul]; ring
  rw [hq, map_nsmul, ← hk, smul_comm, two_c, zsmul_zero]
  rfl

/-- Independently chosen roots of every positive degree need not extend to rational time. -/
theorem independent_roots_without_rational_coherence :
    c ≠ 0 ∧ (2 : ℕ) • c = 0 ∧
      (∀ n : ℕ, 0 < n → ∃ b : G, n • b = c) ∧
      (∀ f : ℚ →+ G, f = 0) := by
  refine ⟨c_ne_zero, two_c, ?_, rational_hom_zero⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact ⟨root j, root_relation j⟩

/-- Every nontrivial degree has infinitely many actual roots of the same element c. -/
theorem infinite_root_fiber (m : ℕ) (hm : 1 < m) : Infinite {x : G // m • x = c} := by
  let i : ℕ → ℕ := fun n => m * (n + 1) - 1
  have hi (n : ℕ) : i n + 1 = m * (n + 1) := by
    dsimp [i]
    exact Nat.sub_add_cancel (by nlinarith)
  have hi_inj : Function.Injective i := by
    intro n k h
    have hmul : m * (n + 1) = m * (k + 1) := by rw [← hi n, ← hi k, h]
    have hsucc : n + 1 = k + 1 := (mul_left_cancel₀ (by omega : m ≠ 0)) hmul
    omega
  have hproj (j : ℕ) :
      projection (root j) = DirectSum.of (fun t => ZMod (t + 1)) j 1 := by
    change beta (generator j) = _
    simp [beta, generator, reduction]
  let F : ℕ → {x : G // m • x = c} := fun n =>
    ⟨(n + 1) • root (i n), by
      rw [← mul_nsmul', ← hi n, root_relation]⟩
  apply Infinite.of_injective F
  intro n k h
  by_contra hnk
  have hik : i n ≠ i k := fun he => hnk (hi_inj he)
  have he := congrArg (fun x : {x : G // m • x = c} => projection x.val (i n)) h
  change projection ((n + 1) • root (i n)) (i n) =
    projection ((k + 1) • root (i k)) (i n) at he
  rw [map_nsmul, map_nsmul, hproj, hproj, DFinsupp.nsmul_apply,
    DFinsupp.nsmul_apply, DirectSum.of_eq_same,
    DirectSum.of_eq_of_ne _ _ _ hik] at he
  simp only [nsmul_eq_mul, mul_one, mul_zero] at he
  have hlt : n + 1 < i n + 1 := by rw [hi]; nlinarith
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
  omega

private def splitS (m n : ℕ) : ℕ := 1 + m * (n + 1)

private def splitJ (m n : ℕ) : ℕ := m * splitS m n - 1

private theorem splitJ_succ (m n : ℕ) (hm : 1 < m) :
    splitJ m n + 1 = m * splitS m n := by
  dsimp [splitJ, splitS]
  have hpos : 0 < m * (1 + m * (n + 1)) := Nat.mul_pos (by omega) (by omega)
  exact Nat.sub_add_cancel (by omega)

private theorem splitJ_injective (m : ℕ) (hm : 1 < m) :
    Function.Injective (splitJ m) := by
  intro n k h
  have hmul : m * splitS m n = m * splitS m k := by
    rw [← splitJ_succ m n hm, ← splitJ_succ m k hm, h]
  have hs : splitS m n = splitS m k :=
    (mul_left_cancel₀ (by omega : m ≠ 0)) hmul
  have hprod : m * (n + 1) = m * (k + 1) := by
    simpa [splitS, Nat.add_left_cancel_iff] using hs
  have hsucc : n + 1 = k + 1 :=
    (mul_left_cancel₀ (by omega : m ≠ 0)) hprod
  omega

private theorem splitJ_ne_star (m n : ℕ) (hm : 1 < m) :
    splitJ m n ≠ m - 1 := by
  intro h
  have hmul : m * splitS m n = m := by
    rw [← splitJ_succ m n hm, h]
    exact Nat.sub_add_cancel (by omega)
  have hs : splitS m n = 1 :=
    (mul_left_cancel₀ (by omega : m ≠ 0)) (by simpa using hmul)
  have hpos : 0 < m * (n + 1) := Nat.mul_pos (by omega) (by omega)
  dsimp [splitS] at hs
  omega

private theorem splitJ_star_succ (m : ℕ) (hm : 1 < m) : m - 1 + 1 = m := by
  omega

private theorem projection_root (j : ℕ) :
    projection (root j) = DirectSum.of (fun t : ℕ => ZMod (t + 1)) j 1 := by
  change beta (generator j) = _
  simp [beta, generator, reduction]

private def splitA (m n : ℕ) : G :=
  splitS m n • root (splitJ m n) - root (m - 1)

private theorem splitA_annihilated (m n : ℕ) (hm : 1 < m) :
    m • splitA m n = 0 := by
  have hstar : m • root (m - 1) = c := by
    simpa only [splitJ_star_succ m hm] using root_relation (m - 1)
  rw [splitA, nsmul_sub, ← mul_nsmul', ← splitJ_succ m n hm,
    root_relation, hstar, sub_self]

private theorem splitA_projection (m n : ℕ) (hm : 1 < m) :
    projection (splitA m n) =
      splitS m n • DirectSum.of (fun t : ℕ => ZMod (t + 1)) (splitJ m n) 1 -
        DirectSum.of (fun t : ℕ => ZMod (t + 1)) (m - 1) 1 := by
  rw [splitA, map_sub, map_nsmul, projection_root, projection_root]

private def splitReduction (m n : ℕ) (hm : 1 < m) :
    ZMod (splitJ m n + 1) →+ ZMod m :=
  (ZMod.castHom (by rw [splitJ_succ m n hm]; exact dvd_mul_right m (splitS m n))
    (ZMod m)).toAddMonoidHom

private def splitComap (m : ℕ) (hm : 1 < m) :
    D →+ (⨁ n : ℕ, ZMod (splitJ m n + 1)) :=
  { toFun := fun x => DFinsupp.comapDomain (splitJ m) (splitJ_injective m hm) x
    map_zero' := DFinsupp.comapDomain_zero (splitJ m) (splitJ_injective m hm)
    map_add' := DFinsupp.comapDomain_add (splitJ m) (splitJ_injective m hm) }

private def splitSelection (m : ℕ) (hm : 1 < m) : D →+ (⨁ n : ℕ, ZMod m) :=
  (DFinsupp.mapRange.addMonoidHom (fun n => splitReduction m n hm)).comp
    (splitComap m hm)

private def splitRetraction (m : ℕ) (hm : 1 < m) : G →+ (⨁ n : ℕ, ZMod m) :=
  (splitSelection m hm).comp projection

private def splitComponent (m n : ℕ) (hm : 1 < m) : ZMod m →+ G :=
  ZMod.lift m ⟨zmultiplesHom G (splitA m n), by
    change (m : ℤ) • splitA m n = 0
    simpa using splitA_annihilated m n hm⟩

private def splitEmbedding (m : ℕ) (hm : 1 < m) :
    (⨁ n : ℕ, ZMod m) →+ G :=
  DirectSum.toAddMonoid (splitComponent m · hm)

private theorem splitSelection_single (m n : ℕ) (hm : 1 < m) (x : ZMod (splitJ m n + 1)) :
    splitSelection m hm (DirectSum.of (fun t : ℕ => ZMod (t + 1)) (splitJ m n) x) =
      DirectSum.of (fun t : ℕ => ZMod m) n (splitReduction m n hm x) := by
  ext k
  by_cases hkn : k = n
  · subst k
    change splitReduction m n hm
      ((DirectSum.of (fun t : ℕ => ZMod (t + 1)) (splitJ m n) x)
        (splitJ m n)) = _
    rw [DirectSum.of_eq_same]
    rw [DirectSum.of_eq_same]
  · have hj : splitJ m k ≠ splitJ m n := by
      intro h
      exact hkn (splitJ_injective m hm h)
    change splitReduction m k hm
      ((DirectSum.of (fun t : ℕ => ZMod (t + 1)) (splitJ m n) x)
        (splitJ m k)) = _
    rw [DirectSum.of_eq_of_ne _ _ _ hj]
    rw [DirectSum.of_eq_of_ne _ _ _ hkn]
    simp

private theorem splitRetraction_A (m n : ℕ) (hm : 1 < m) :
    splitRetraction m hm (splitA m n) =
      DirectSum.of (fun t : ℕ => ZMod m) n 1 := by
  change splitSelection m hm (projection (splitA m n)) = _
  rw [splitA_projection m n hm]
  have hne : splitJ m n ≠ m - 1 := splitJ_ne_star m n hm
  have hsel : splitSelection m hm
      (DirectSum.of (fun t : ℕ => ZMod (t + 1)) (m - 1) 1) = 0 := by
    ext k
    have hne' : splitJ m k ≠ m - 1 := splitJ_ne_star m k hm
    change splitReduction m k hm
      ((DirectSum.of (fun t : ℕ => ZMod (t + 1)) (m - 1) 1)
        (splitJ m k)) = 0
    rw [DirectSum.of_eq_of_ne _ _ _ hne']
    simp
  rw [map_sub, hsel, sub_zero]
  have hfirst : splitSelection m hm
      (splitS m n • DirectSum.of (fun t : ℕ => ZMod (t + 1)) (splitJ m n) 1) =
        DirectSum.of (fun t : ℕ => ZMod m) n 1 := by
    rw [map_nsmul, splitSelection_single]
    ext k
    by_cases hkn : k = n
    · subst k
      rw [DFinsupp.nsmul_apply, DirectSum.of_eq_same]
      have hcast : splitReduction m n hm (1 : ZMod (splitJ m n + 1)) = 1 := by
        change (ZMod.cast (1 : ZMod (splitJ m n + 1)) : ZMod m) = 1
        exact ZMod.cast_one (by
          rw [splitJ_succ m n hm]
          exact dvd_mul_right m (splitS m n))
      rw [hcast]
      rw [DirectSum.of_eq_same]
      rw [nsmul_eq_mul, mul_one]
      dsimp [splitS]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      norm_num
    · rw [DFinsupp.nsmul_apply, DirectSum.of_eq_of_ne _ _ _ hkn]
      rw [DirectSum.of_eq_of_ne _ _ _ hkn]
      simp
  exact hfirst

private theorem splitRetraction_component (m n : ℕ) (hm : 1 < m) (z : ZMod m) :
    splitRetraction m hm (splitComponent m n hm z) =
      DirectSum.of (fun t : ℕ => ZMod m) n z := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  change splitRetraction m hm (splitComponent m n hm (k : ZMod m)) = _
  have hcomp : splitComponent m n hm (k : ZMod m) = k • splitA m n := by
    simp [splitComponent, ZMod.lift_coe, zmultiplesHom_apply]
  rw [hcomp, map_zsmul, splitRetraction_A]
  change k • (DirectSum.of (fun t : ℕ => ZMod m) n 1) =
    DirectSum.of (fun t : ℕ => ZMod m) n (k : ZMod m)
  ext i
  by_cases hin : i = n
  · subst i
    rw [DFinsupp.zsmul_apply, DirectSum.of_eq_same]
    rw [DirectSum.of_eq_same]
    rw [zsmul_eq_mul, mul_one]
  · rw [DFinsupp.zsmul_apply, DirectSum.of_eq_of_ne _ _ _ hin]
    rw [DirectSum.of_eq_of_ne _ _ _ hin]
    simp

private theorem split_retraction_embedding (m : ℕ) (hm : 1 < m) :
    (splitRetraction m hm).comp (splitEmbedding m hm) =
      AddMonoidHom.id _ := by
  apply DirectSum.addHom_ext
  intro n z
  rw [AddMonoidHom.comp_apply, splitEmbedding, DirectSum.toAddMonoid_of,
    splitRetraction_component]
  rfl

private theorem split_embedding_annihilated (m : ℕ) (hm : 1 < m)
    (z : ⨁ n : ℕ, ZMod m) :
    m • splitEmbedding m hm z = 0 := by
  rw [splitEmbedding]
  have hz : m • z = 0 := by
    apply DirectSum.ext
    intro n
    rw [DFinsupp.nsmul_apply]
    change m • z n = 0
    simp [nsmul_eq_mul, ZMod.natCast_self]
  rw [← map_nsmul, hz, map_zero]

theorem split_torsion_direct_sum : ∀ m : Nat, 1 < m → ∃ F : (⨁ n : Nat, ZMod m) →+ G,
    ∃ R : G →+ (⨁ n : Nat, ZMod m),
      R.comp F = AddMonoidHom.id _ ∧ ∀ z : (⨁ n : Nat, ZMod m), m • F z = 0 := by
  intro m hm
  exact ⟨splitEmbedding m hm, splitRetraction m hm,
    split_retraction_embedding m hm, split_embedding_annihilated m hm⟩

end D5.S3.ConceptDynamics.Coding.PrimitiveLifts.IndependentRootCoherenceSeparation
