/- GID: D5/S0/Certificates/Algebra/ReesPartialInnerFiniteness
   generality: G
   mirror-B: D5/B/S0/Certificates/Algebra/ReesPartialInnerFiniteness
   mirror-E: none(waiver:noncomputational)
   anchors: [D5/S0/Certificates/Algebra/ReesPartialInner, D5/S0/Certificates/Algebra/ReesBrandtPresentation, mathlib/module/Mathlib.GroupTheory.Finiteness]
   utility: none
   digest: Finite generation and presentation of the literal partial inner monoid. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape: content for each public theorem.
escape_witness and consumers:
inn_fg_iff uses endpoint support and local loop factorizations.
inn_inverse_fg_iff uses closure under reversal of signed words.
inn_fp_iff combines the Brandt identification, finite endpoints, local units,
and the projection of nonzero presentation relations.
-/

import D5.S0.Certificates.Algebra.ReesPartialInner
import D5.S0.Certificates.Algebra.ReesBrandtPresentation
import Mathlib.GroupTheory.Finiteness

/-! # Finiteness of partial inner automorphisms of a Rees matrix semigroup -/

namespace D5.S0.Certificates.Algebra.ReesPartialInner

open scoped Classical
noncomputable section

variable {K H : Type*} [Group H] [Nonempty K]

private theorem closure_support {S : Set K} {T : Submonoid H} (o : K) (ho : o ∈ S) :
    ∀ x ∈ Submonoid.closure {x : Brandt K H | match x with
      | .edge i a j => i ∈ S ∧ a ∈ T ∧ j ∈ S
      | _ => True}, match x with
      | .edge i a j => i ∈ S ∧ a ∈ T ∧ j ∈ S
      | _ => True := by
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem _ hx => exact hx
  | one =>
    change (match (Brandt.unit : Brandt K H) with
      | .edge i a j => i ∈ S ∧ a ∈ T ∧ j ∈ S
      | _ => True)
    unfold Brandt.unit
    by_cases h : Nontrivial K
    · simp [h]
    · rw [dite_eq_right h]
      let : Subsingleton K := not_nontrivial_iff_subsingleton.mp h
      have hchoose : Classical.choice ‹Nonempty K› = o := Subsingleton.elim _ _
      exact ⟨by rwa [hchoose], T.one_mem, by rwa [hchoose]⟩
  | mul x y _ _ hx hy =>
    cases x <;> cases y <;> try first | exact True.intro | exact hx | exact hy
    case edge.edge i a j hxmem k b l hymem =>
      change (match (if j = k then Brandt.edge i (a * b) l else Brandt.zero) with
        | .edge i a j => i ∈ S ∧ a ∈ T ∧ j ∈ S
        | _ => True)
      by_cases h : j = k
      · rw [ite_eq_left h]
        exact ⟨hx.1, T.mul_mem hx.2.1 hy.2.1, hy.2.2⟩
      · simp [h]

private theorem brandt_fg : IsMulFG (Brandt K H) ↔ Finite K ∧ IsMulFG H := by
  constructor
  · intro h
    obtain ⟨A, hA, hgen⟩ := Monoid.isMulFG_iff_finite.mp h
    let o := Classical.choice ‹Nonempty K›
    let source : Brandt K H → K := fun x => match x with | .edge i _ _ => i | _ => o
    let target : Brandt K H → K := fun x => match x with | .edge _ _ j => j | _ => o
    let value : Brandt K H → H := fun x => match x with | .edge _ a _ => a | _ => 1
    let S := insert o (source '' A ∪ target '' A)
    let T := Submonoid.closure (value '' A)
    have hS : S.Finite := ((hA.image source).union (hA.image target)).insert o
    have hall (x : Brandt K H) : match x with
        | .edge i a j => i ∈ S ∧ a ∈ T ∧ j ∈ S
        | _ => True := by
      apply closure_support o (show o ∈ S by simp [S])
      have hx : x ∈ Submonoid.closure A := by rw [hgen]; trivial
      refine Submonoid.closure_mono ?_ hx
      intro y hy
      cases y with
      | zero | global => trivial
      | edge i a j =>
        exact ⟨Or.inr (Or.inl ⟨_, hy, rfl⟩), Submonoid.subset_closure ⟨_, hy, rfl⟩,
          Or.inr (Or.inr ⟨_, hy, rfl⟩)⟩
    constructor
    · have hu : S = Set.univ := Set.eq_univ_of_forall fun i =>
        (hall (.edge i 1 i)).1
      exact Set.finite_univ_iff.mp (hu ▸ hS)
    · refine Monoid.isMulFG_iff_finite.mpr ⟨_, hA.image value, ?_⟩
      exact top_unique fun a _ => (hall (.edge o a o)).2.1
  · rintro ⟨hK, hH⟩
    obtain ⟨A, hA, hgen⟩ := Monoid.isMulFG_iff_finite.mp hH
    let o := Classical.choice ‹Nonempty K›
    let left : K → Brandt K H := fun i => .edge i 1 o
    let right : K → Brandt K H := fun j => .edge o 1 j
    let loop : H → Brandt K H := fun a => .edge o a o
    let S := insert (0 : Brandt K H) (Set.range left ∪ Set.range right ∪ loop '' A)
    have hS : S.Finite := (((Set.finite_range left).union (Set.finite_range right)).union
      (hA.image loop)).insert 0
    have hl (i : K) : left i ∈ Submonoid.closure S :=
      Submonoid.subset_closure (Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))
    have hr (j : K) : right j ∈ Submonoid.closure S :=
      Submonoid.subset_closure (Or.inr (Or.inl (Or.inr ⟨j, rfl⟩)))
    have he (a : H) : loop a ∈ Submonoid.closure S := by
      have ha : a ∈ Submonoid.closure A := by rw [hgen]; trivial
      induction ha using Submonoid.closure_induction with
      | mem a ha => exact Submonoid.subset_closure (Or.inr (Or.inr ⟨a, ha, rfl⟩))
      | one => exact hl o
      | mul a b _ _ ha hb =>
        have hm : loop a * loop b = loop (a * b) := by
          change (Brandt.edge o a o).product (Brandt.edge o b o) = _
          simp [Brandt.product, loop]
        exact hm ▸ mul_mem ha hb
    refine Monoid.isMulFG_iff_finite.mpr ⟨S, hS, top_unique ?_⟩
    intro x _
    cases x with
    | zero => exact Submonoid.subset_closure (Or.inl rfl)
    | global hn =>
      have ho : (1 : Brandt K H) = .global hn := dite_eq_left hn
      exact ho ▸ one_mem _
    | edge i a j =>
      have hm : left i * loop a * right j = .edge i a j := by
        change ((Brandt.edge i 1 o).product (Brandt.edge o a o)).product (Brandt.edge o 1 j) = _
        simp [Brandt.product]
      exact hm ▸ mul_mem (mul_mem (hl i) (he a)) (hr j)

variable {I Λ G : Type*} [Group G] [Nonempty I] [Nonempty Λ]

private theorem finite_factors : Finite (I × Λ) ↔ Finite I ∧ Finite Λ :=
  ⟨fun _ => ⟨Finite.of_injective (fun i : I => (i, Classical.choice ‹Nonempty Λ›))
      (fun _ _ h => congrArg Prod.fst h),
    Finite.of_injective (fun j : Λ => (Classical.choice ‹Nonempty I›, j))
      (fun _ _ h => congrArg Prod.snd h)⟩,
    fun ⟨_, _⟩ => inferInstance⟩

private theorem subsingleton_factors {P : Λ → I → G} [Subsingleton (Rees P)] :
    Subsingleton I ∧ Subsingleton Λ ∧ Subsingleton G := by
  let i := Classical.choice ‹Nonempty I›
  let j := Classical.choice ‹Nonempty Λ›
  exact ⟨⟨fun a b => congrArg (fun x : Rees P => x.block.1)
      (Subsingleton.elim ⟨(a, j), 1⟩ ⟨(b, j), 1⟩)⟩,
    ⟨fun a b => congrArg (fun x : Rees P => x.block.2)
      (Subsingleton.elim ⟨(i, a), 1⟩ ⟨(i, b), 1⟩)⟩,
    ⟨fun a b => congrArg (fun x : Rees P => x.entry)
      (Subsingleton.elim ⟨(i, j), a⟩ ⟨(i, j), b⟩)⟩⟩

/-- Finite generation of the literal monoid and of the central quotient are equivalent
when and only when both index types are finite. -/
theorem inn_fg_iff (P : Λ → I → G) :
    IsMulFG (Inn P) ↔ Finite I ∧ Finite Λ ∧ IsMulFG (CentralQuotient G) := by
  rcases subsingleton_or_nontrivial (Rees P) with hs | hn
  · obtain ⟨hi, hj, hg⟩ := subsingleton_factors (P := P)
    let : Subsingleton (Inn P) := inn_subsingleton
    have hq : Subsingleton (CentralQuotient G) :=
      Function.Surjective.subsingleton (QuotientGroup.mk'_surjective (Subgroup.center G))
    exact ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩, fun _ => inferInstance⟩
  · rw [← isMulFG_congr (brandtEquiv (P := P)), brandt_fg, finite_factors]
    exact and_assoc

/-- Finite generation in the inverse signature means that no proper inverse-closed
submonoid contains the finite generating set. Adjoining inverse letters gives
an ordinary finite generating set. -/
theorem inn_inverse_fg_iff (P : Λ → I → G) :
    (∃ A : Set (Inn P), A.Finite ∧
      ∀ S : Submonoid (Inn P), A ⊆ S →
        (∀ f ∈ S, f⁻¹ ∈ S) → S = ⊤) ↔
      Finite I ∧ Finite Λ ∧ IsMulFG (CentralQuotient G) := by
  rw [← inn_fg_iff P, Monoid.isMulFG_iff_finite]
  constructor
  · rintro ⟨A, hA, hgen⟩
    let B := A ∪ (fun f : Inn P => f⁻¹) '' A
    refine ⟨B, hA.union (hA.image _), hgen _ ?_ ?_⟩
    · exact fun _ ha => Submonoid.subset_closure (Or.inl ha)
    · intro f hf
      induction hf using Submonoid.closure_induction with
      | mem f hf =>
        rcases hf with h | ⟨g, hg, rfl⟩
        · exact Submonoid.subset_closure (Or.inr ⟨f, h, rfl⟩)
        · exact Submonoid.subset_closure (Or.inl (inv_inv g ▸ hg))
      | one =>
        have h : (1 : Inn P)⁻¹ = 1 := rfl
        rw [h]
        exact Submonoid.one_mem _
      | mul f g _ _ hf hg =>
        have h : (f * g)⁻¹ = g⁻¹ * f⁻¹ := rfl
        rw [h]
        exact Submonoid.mul_mem _ hg hf
  · rintro ⟨A, hA, hgen⟩
    exact ⟨A, hA, fun S hS _ => top_unique (hgen ▸ Submonoid.closure_le.mpr hS)⟩

/-- For the literal partial inner monoid, ordinary finite presentation is equivalent
to finite row and column types and finite presentation of the central quotient group. -/
theorem inn_fp_iff (P : Λ → I → G) :
    MonoidFinitePresentation (Inn P) ↔
      Finite I ∧ Finite Λ ∧ Group.IsFinitelyPresented (CentralQuotient G) := by
  rcases subsingleton_or_nontrivial (Rees P) with hs | hn
  · obtain ⟨hi, hj, hg⟩ := subsingleton_factors (P := P)
    let : Subsingleton (Inn P) := inn_subsingleton
    have hq : Subsingleton (CentralQuotient G) :=
      Function.Surjective.subsingleton (QuotientGroup.mk'_surjective (Subgroup.center G))
    exact ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
      fun _ => MonoidFinitePresentation.of_subsingleton _⟩
  · constructor
    · intro h
      obtain ⟨hi, hj, _⟩ := (inn_fg_iff P).mp h.isMulFG
      exact ⟨hi, hj, Brandt.presentation_iff.mp
        ((MonoidFinitePresentation.congr (brandtEquiv (P := P))).mpr h)⟩
    · rintro ⟨hi, hj, hq⟩
      exact (MonoidFinitePresentation.congr (brandtEquiv (P := P))).mp
        (Brandt.presentation_iff.mpr hq)

end

end D5.S0.Certificates.Algebra.ReesPartialInner
