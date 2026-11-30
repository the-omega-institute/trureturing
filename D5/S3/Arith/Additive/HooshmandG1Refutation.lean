/- GID: D5/S3/Arith/Additive/HooshmandG1Refutation
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/HooshmandG1Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Additive/HooshmandG1Refutation.claim; result=D5/S3/Arith/Additive/HooshmandG1Refutation.result; claim=D5/S3/Arith/Additive/HooshmandG1Refutation.claim
   digest: The rational parabola stabilizes at two with infinite right subindices. -/

import D5.S3.Arith.Additive.HooshmandProblem214b
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The rational parabola in the multiplicative form of the additive rational plane. -/

set_option autoImplicit false

namespace D5.S3.Arith.Additive.HooshmandG1Refutation

open Set Cardinal
open scoped Pointwise
universe u

variable {G : Type u} [Group G]

/-- The left differences of a subset in multiplicative notation. -/
def leftDiff (A : Set G) : Set G := A⁻¹ * A

/-- Iterate left differences, starting at the given subset at index zero. -/
def iter (A : Set G) (n : ℕ) : Set G :=
  Nat.rec A (fun _ S => leftDiff S) n

/-- The union of all the positive iterates. -/
def positiveUnion (A : Set G) : Set G :=
  {g | ∃ n : ℕ, 0 < n ∧ g ∈ iter A n}

/-- Every product of a member of each subset has a unique representation. -/
def direct (A B : Set G) : Prop :=
  Function.Injective (fun p : A × B => (p.1 : G) * (p.2 : G))

/-- An inclusion-maximal right subset for which the product is direct. -/
def rightSubfactor (A B : Set G) : Prop :=
  direct A B ∧ ∀ C : Set G, B ⊆ C → direct A C → C ⊆ B

/-- The set of cardinalities of all right subfactors. -/
def cardinalSpectrum (A : Set G) : Set Cardinal.{u} :=
  {c | ∃ B : Set G, rightSubfactor A B ∧ Cardinal.mk B = c}

/-- The supremum of the right subfactor cardinalities. -/
noncomputable def upperRight (A : Set G) : Cardinal.{u} :=
  sSup (cardinalSpectrum A)

/-- The infimum of the right subfactor cardinalities. -/
noncomputable def lowerRight (A : Set G) : Cardinal.{u} :=
  sInf (cardinalSpectrum A)

/-- The implication in §1.4(g1), for groups in universe zero. -/
def claim : Prop :=
  ∀ (G : Type) [Group G] (A : Set G),
    positiveUnion A = Set.univ →
    (∃ n : ℕ, IsLeast {k | iter A k = iter A (k + 1)} n) →
    upperRight A < ℵ₀ ∨ lowerRight A < ℵ₀

private theorem mem_leftDiff {A : Set G} {g : G} :
    g ∈ leftDiff A ↔ ∃ a ∈ A, ∃ a' ∈ A, a⁻¹ * a' = g := by
  constructor
  · rintro ⟨a, ha, a', ha', he⟩
    exact ⟨a⁻¹, Set.mem_inv.mp ha, a', ha', by simpa using he⟩
  · rintro ⟨a, ha, a', ha', rfl⟩
    exact Set.mem_mul.mpr ⟨a⁻¹, Set.mem_inv.mpr (by simpa using ha), a', ha', rfl⟩

private theorem direct_iff_no_collision (A B : Set G) :
    direct A B ↔ ∀ b ∈ B, ∀ c ∈ B, b * c⁻¹ ∈ leftDiff A → b = c := by
  constructor
  · intro h b hb c hc hm
    obtain ⟨a, ha, a', ha', he⟩ := mem_leftDiff.mp hm
    have hprod : a * b = a' * c := calc
      a * b = a * ((b * c⁻¹) * c) := by simp [mul_assoc]
      _ = a * ((a⁻¹ * a') * c) := by rw [he]
      _ = a' * c := by simp [← mul_assoc]
    have hp := h (a₁ := (⟨a, ha⟩, ⟨b, hb⟩)) (a₂ := (⟨a', ha'⟩, ⟨c, hc⟩)) hprod
    exact congrArg (fun p : A × B => (p.2 : G)) hp
  · rintro h ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨c, hc⟩⟩ hp
    change a * b = a' * c at hp
    have hd : a⁻¹ * a' = b * c⁻¹ := calc
      a⁻¹ * a' = a⁻¹ * ((a' * c) * c⁻¹) := by simp [mul_assoc]
      _ = a⁻¹ * ((a * b) * c⁻¹) := by rw [hp]
      _ = b * c⁻¹ := by simp [← mul_assoc]
    have hbc : b = c := h b hb c hc (mem_leftDiff.mpr ⟨a, ha, a', ha', hd⟩)
    subst c
    have haa : a = a' := mul_right_cancel hp
    exact Prod.ext (Subtype.ext haa) (Subtype.ext rfl)

private abbrev Plane := ℚ × ℚ
private abbrev Model := Multiplicative Plane

private def imageMul (S : Set Plane) : Set Model := {g | g.toAdd ∈ S}

private def addDiff (S : Set Plane) : Set Plane :=
  {p | ∃ a ∈ S, ∃ b ∈ S, -a + b = p}

private def addIter (S : Set Plane) : ℕ → Set Plane
  | 0 => S
  | n + 1 => addDiff (addIter S n)

private theorem imageMul_addDiff (S : Set Plane) :
    imageMul (addDiff S) = leftDiff (imageMul S) := by
  ext g
  rw [mem_leftDiff]
  change (∃ a ∈ S, ∃ b ∈ S, -a + b = g.toAdd) ↔
    ∃ a : Model, a.toAdd ∈ S ∧ ∃ b : Model, b.toAdd ∈ S ∧ a⁻¹ * b = g
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨Multiplicative.ofAdd a, ha, Multiplicative.ofAdd b, hb,
      Multiplicative.toAdd.injective (by
        simpa only [toAdd_mul, toAdd_inv,
          toAdd_ofAdd] using h)⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a.toAdd, ha, b.toAdd, hb,
      by simpa only [toAdd_mul, toAdd_inv]
        using congrArg Multiplicative.toAdd h⟩

private theorem imageMul_addIter (S : Set Plane) (n : ℕ) :
    imageMul (addIter S n) = iter (imageMul S) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change imageMul (addDiff (addIter S n)) = leftDiff (iter (imageMul S) n)
    rw [imageMul_addDiff, ih]

private def parabola : Set Plane := {p | p.2 = p.1 ^ 2}
private def A : Set Model := imageMul parabola
private def firstRegion : Set Plane := {p | p.1 ≠ 0 ∨ p = 0}

private theorem addDiff_parabola : addDiff parabola = firstRegion := by
  ext p
  obtain ⟨d, e⟩ := p
  change (∃ a ∈ parabola, ∃ b ∈ parabola, -a + b = (d, e)) ↔
    d ≠ 0 ∨ (d, e) = (0, 0)
  have h := HooshmandProblem214b.exists_add_sq_sub_sq_eq_iff d e
  constructor
  · rintro ⟨⟨x, y⟩, ha, ⟨z, w⟩, hb, he⟩
    change y = x ^ 2 at ha
    change w = z ^ 2 at hb
    subst y
    subst w
    have hd : -x + z = d := congrArg Prod.fst he
    have hz : z = x + d := by rw [← hd, ← add_assoc, add_neg_cancel, zero_add]
    have he' : (x + d) ^ 2 - x ^ 2 = e := by
      rw [← hz, sub_eq_add_neg, add_comm]
      exact congrArg Prod.snd he
    rcases h.mp ⟨x, he'⟩ with hd | he'
    · exact Or.inl hd
    · by_cases hd' : d = 0
      · exact Or.inr (Prod.ext hd' he')
      · exact Or.inl hd'
  · intro hp
    obtain ⟨t, ht⟩ := h.mpr (hp.imp_right (congrArg Prod.snd))
    refine ⟨(t, t ^ 2), rfl, (t + d, (t + d) ^ 2), rfl, Prod.ext ?_ ?_⟩
    · change -t + (t + d) = d
      rw [← add_assoc, neg_add_cancel, zero_add]
    · change -(t ^ 2) + (t + d) ^ 2 = e
      rwa [add_comm, ← sub_eq_add_neg]

private theorem addDiff_firstRegion : addDiff firstRegion = Set.univ := by
  ext p
  change (∃ a ∈ firstRegion, ∃ b ∈ firstRegion, -a + b = p) ↔ True
  constructor
  · exact fun _ => trivial
  · intro _
    rcases p with ⟨d, e⟩
    obtain ⟨r, hr, hdr⟩ : ∃ r : ℚ, r ≠ 0 ∧ d + r ≠ 0 := by
      by_cases h : d + 1 = 0
      · refine ⟨2, by norm_num, ?_⟩
        have he : d + 2 = 1 := calc
          d + 2 = (d + 1) + 1 := by ring
          _ = 1 := by rw [h, zero_add]
        rw [he]
        norm_num
      · exact ⟨1, by norm_num, h⟩
    refine ⟨(r, 0), Or.inl hr, (d + r, e), Or.inl hdr, Prod.ext ?_ ?_⟩
    · change -r + (d + r) = d
      ring
    · change -(0 : ℚ) + e = e
      simp

private theorem D_one : iter A 1 = imageMul firstRegion := by
  change iter (imageMul parabola) 1 = _
  rw [← imageMul_addIter parabola 1]
  change imageMul (addDiff parabola) = imageMul firstRegion
  rw [addDiff_parabola]

private theorem D_two : iter A 2 = Set.univ := by
  change iter (imageMul parabola) 2 = _
  rw [← imageMul_addIter parabola 2]
  change imageMul (addDiff (addDiff parabola)) = Set.univ
  rw [addDiff_parabola, addDiff_firstRegion]
  rfl

private theorem D_two_add (k : ℕ) : iter A (2 + k) = Set.univ := by
  induction k with
  | zero => exact D_two
  | succ k ih =>
    change leftDiff (iter A (2 + k)) = Set.univ
    rw [ih]
    simp [leftDiff]

private theorem D_stabilizes (n : ℕ) (hn : 2 ≤ n) : iter A n = Set.univ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact D_two_add k

private theorem exhaustive : positiveUnion A = Set.univ :=
  Set.eq_univ_of_forall fun g => ⟨2, by decide, D_two ▸ Set.mem_univ g⟩

private theorem least_stabilization : IsLeast {n | iter A n = iter A (n + 1)} 2 := by
  refine ⟨D_two.trans (D_stabilizes 3 (by decide)).symm, ?_⟩
  intro n hn
  change iter A n = iter A (n + 1) at hn
  cases n with
  | zero =>
    have hmem : Multiplicative.ofAdd ((1 : ℚ), (0 : ℚ)) ∈ iter A 1 := by
      rw [D_one]
      exact Or.inl (by norm_num)
    have hnot : Multiplicative.ofAdd ((1 : ℚ), (0 : ℚ)) ∉ iter A 0 := by
      change ¬ ((0 : ℚ) = 1 ^ 2)
      norm_num
    exact False.elim (hnot (hn.symm ▸ hmem))
  | succ n =>
    cases n with
    | zero =>
      have hm : Multiplicative.ofAdd ((0 : ℚ), (1 : ℚ)) ∈ iter A 2 :=
        D_two ▸ Set.mem_univ _
      have hnot : Multiplicative.ofAdd ((0 : ℚ), (1 : ℚ)) ∉ iter A 1 := by
        rw [D_one]
        change ¬ ((0 : ℚ) ≠ 0 ∨ ((0 : ℚ), (1 : ℚ)) = ((0 : ℚ), (0 : ℚ)))
        intro h
        rcases h with h | h
        · exact h rfl
        · have he := congrArg Prod.snd h
          norm_num at he
      exact False.elim (hnot (hn.symm ▸ hm))
    | succ n =>
      omega

private def fiber (r : ℚ) : Set Model := {b | b.toAdd.1 = r}

private theorem direct_iff_vertical (B : Set Model) :
    direct A B ↔ ∀ b ∈ B, ∀ c ∈ B, b.toAdd.1 = c.toAdd.1 := by
  rw [direct_iff_no_collision]
  constructor
  · intro h b hb c hc
    by_contra hne
    have hm : b * c⁻¹ ∈ leftDiff A := by
      change b * c⁻¹ ∈ iter A 1
      rw [D_one]
      left
      rw [toAdd_mul, toAdd_inv]
      change b.toAdd.1 + -c.toAdd.1 ≠ 0
      intro he
      apply hne
      apply sub_eq_zero.mp
      simpa only [sub_eq_add_neg] using he
    exact hne (congrArg (fun g : Model => g.toAdd.1) (h b hb c hc hm))
  · intro h b hb c hc hm
    change b * c⁻¹ ∈ iter A 1 at hm
    rw [D_one] at hm
    change (b * c⁻¹).toAdd.1 ≠ 0 ∨ (b * c⁻¹).toAdd = 0 at hm
    have hfirst : (b * c⁻¹).toAdd.1 = 0 := by
      rw [toAdd_mul, toAdd_inv]
      change b.toAdd.1 + -c.toAdd.1 = 0
      rw [h b hb c hc, add_neg_cancel]
    rcases hm with hn | he
    · exact (hn hfirst).elim
    · have hone : b * c⁻¹ = 1 :=
        Multiplicative.toAdd.injective (he.trans toAdd_one.symm)
      calc
        b = (b * c⁻¹) * c := by simp [mul_assoc]
        _ = c := by rw [hone, one_mul]

private theorem fiber_direct (r : ℚ) : direct A (fiber r) :=
  (direct_iff_vertical _).mpr fun _ hb _ hc => (show _ = r from hb).trans
    (show _ = r from hc).symm

private theorem fiber_rightSubfactor (r : ℚ) : rightSubfactor A (fiber r) := by
  refine ⟨fiber_direct r, ?_⟩
  intro C hsub hd b hb
  have hr : Multiplicative.ofAdd (r, 0) ∈ fiber r := rfl
  exact (direct_iff_vertical C).mp hd b hb _ (hsub hr)

private theorem rightSubfactor_iff_fiber (B : Set Model) :
    rightSubfactor A B ↔ ∃ r : ℚ, B = fiber r := by
  constructor
  · rintro ⟨hd, hmax⟩
    have hB : B.Nonempty := by
      by_contra hn
      have hs : B ⊆ fiber 0 := fun b hb => False.elim (hn ⟨b, hb⟩)
      exact hn ⟨1, hmax (fiber 0) hs (fiber_direct 0) (show (1 : Model) ∈ fiber 0 from rfl)⟩
    obtain ⟨b, hb⟩ := hB
    have hsub : B ⊆ fiber b.toAdd.1 := fun c hc =>
      (direct_iff_vertical B).mp hd c hc b hb
    exact ⟨b.toAdd.1, Set.Subset.antisymm hsub (hmax _ hsub (fiber_direct _))⟩
  · rintro ⟨r, rfl⟩
    exact fiber_rightSubfactor r

private def fiberEquiv (r : ℚ) : ℚ ≃ (fiber r : Set Model) where
  toFun y := ⟨Multiplicative.ofAdd (r, y), rfl⟩
  invFun b := (b : Model).toAdd.2
  left_inv _ := rfl
  right_inv b :=
    Subtype.ext (Multiplicative.toAdd.injective (Prod.ext b.property.symm rfl))

private theorem rightSubfactor_cardinal {B : Set Model} (h : rightSubfactor A B) :
    Cardinal.mk B = ℵ₀ := by
  obtain ⟨r, rfl⟩ := (rightSubfactor_iff_fiber B).mp h
  exact (Cardinal.mk_congr (fiberEquiv r).symm).trans Cardinal.mkRat

private theorem spectrum_singleton : cardinalSpectrum A = {ℵ₀} := by
  ext c
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact Set.mem_singleton_iff.mpr (rightSubfactor_cardinal hB)
  · intro hc
    have he : c = ℵ₀ := Set.mem_singleton_iff.mp hc
    subst c
    exact ⟨fiber 0, fiber_rightSubfactor 0, rightSubfactor_cardinal (fiber_rightSubfactor 0)⟩

private theorem both_subindices : upperRight A = ℵ₀ ∧ lowerRight A = ℵ₀ := by
  unfold upperRight lowerRight
  rw [spectrum_singleton]
  exact ⟨csSup_singleton _, csInf_singleton _⟩

/-- The left difference length is two and both actual right subindices are countably infinite. -/
theorem result : ¬ claim := by
  intro h
  have hf := h Model A exhaustive ⟨2, least_stabilization⟩
  rw [both_subindices.1, both_subindices.2] at hf
  exact hf.elim (lt_irrefl _) (lt_irrefl _)

end D5.S3.Arith.Additive.HooshmandG1Refutation
