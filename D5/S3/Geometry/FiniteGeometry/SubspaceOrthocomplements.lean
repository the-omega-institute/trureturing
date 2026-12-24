/- GID: D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Order-reversing involutions of subspace lattices over finite division rings. -/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Group.Even
public import Mathlib.SetTheory.Cardinal.Finite
import D5.S3.Geometry.FiniteGeometry.PolarityAbsolutePoints
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Order-reversing involutions and orthocomplements of finite subspace lattices -/

public section

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.SubspaceOrthocomplements

open Module Configuration

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

section Lattice

variable {perp : Submodule K V → Submodule K V} (ha : Antitone perp)
  (hi : Function.Involutive perp)

include ha hi

private theorem perp_bot : perp ⊥ = ⊤ :=
  top_le_iff.mp ((hi ⊤).ge.trans (ha bot_le))

private theorem perp_eq_bot {U : Submodule K V} (h : perp U = ⊥) : U = ⊤ := by
  rw [← hi U, h, perp_bot ha hi]

private theorem perp_eq_top {U : Submodule K V} (h : perp U = ⊤) : U = ⊥ := by
  rw [← hi U, h, ← perp_bot ha hi, hi]

omit hi in
/-- Without self-orthogonal lines, every subspace meets its image trivially. -/
private theorem inf_perp (h : ∀ U : Submodule K V, finrank K U = 1 → ¬ U ≤ perp U)
    (U : Submodule K V) : U ⊓ perp U = ⊥ := by
  by_contra hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine h (K ∙ v) (finrank_span_singleton hv0) ?_
  rw [Submodule.span_singleton_le_iff_mem]
  exact ha ((Submodule.span_singleton_le_iff_mem v U).mpr hv.1) hv.2

private theorem sup_perp (h : ∀ U : Submodule K V, finrank K U = 1 → ¬ U ≤ perp U)
    (U : Submodule K V) : U ⊔ perp U = ⊤ := by
  refine perp_eq_bot ha hi (le_bot_iff.mp ?_)
  rw [← inf_perp ha h U]
  exact le_inf ((ha le_sup_right).trans (hi U).le) (ha le_sup_left)

/-- The image of an atom is a coatom. -/
private theorem isCoatom_perp {U : Submodule K V} (hU : IsAtom U) : IsCoatom (perp U) := by
  refine ⟨fun h => hU.1 (perp_eq_top ha hi h), fun W hW => ?_⟩
  refine perp_eq_bot ha hi (hU.2 _ (lt_of_le_of_ne ((ha hW.le).trans (hi U).le) ?_))
  rintro rfl
  exact hW.ne (hi W)

end Lattice

section Plane

variable (K V) in
/-- One-dimensional subspaces, the points of the plane. -/
private abbrev Pt := {U : Submodule K V // finrank K U = 1}

variable (K V) in
/-- Two-dimensional subspaces, the lines of the plane. -/
private abbrev Ln := {U : Submodule K V // finrank K U = 2}

private instance : Membership (Pt K V) (Ln K V) := ⟨fun l p => p.1 ≤ l.1⟩

private theorem mem_def {p : Pt K V} {l : Ln K V} : p ∈ l ↔ p.1 ≤ l.1 := Iff.rfl

variable [FiniteDimensional K V]

private theorem finrank_sup {p q : Pt K V} (h : p ≠ q) :
    finrank K (p.1 ⊔ q.1 : Submodule K V) = 2 := by
  have hd := (Submodule.isAtom_iff_finrank_eq_one.mpr p.2).disjoint_of_ne
    (Submodule.isAtom_iff_finrank_eq_one.mpr q.2) (fun h' => h (Subtype.ext h'))
  have := Submodule.finrank_sup_add_finrank_inf_eq p.1 q.1
  rw [hd.eq_bot, finrank_bot, p.2, q.2] at this
  exact this

private theorem line_eq {p q : Pt K V} (h : p ≠ q) {l : Ln K V} (hp : p ∈ l) (hq : q ∈ l) :
    p.1 ⊔ q.1 = l.1 :=
  Submodule.eq_of_le_of_finrank_eq (sup_le hp hq) ((finrank_sup h).trans l.2.symm)

/-- A third point on the line through two points. -/
private theorem third {p q : Pt K V} (h : p ≠ q) :
    ∃ t : Pt K V, t.1 ≤ p.1 ⊔ q.1 ∧ t ≠ p ∧ t ≠ q := by
  have hpq : ¬ q.1 ≤ p.1 := fun h' =>
    h (Subtype.ext (Submodule.eq_of_le_of_finrank_eq h' (q.2.trans p.2.symm)).symm)
  have hqp : ¬ p.1 ≤ q.1 := fun h' =>
    h (Subtype.ext (Submodule.eq_of_le_of_finrank_eq h' (p.2.trans q.2.symm)))
  obtain ⟨b, hb, hb'⟩ := IsConcreteLE.not_le_iff_exists.mp hpq
  obtain ⟨a, ha, ha'⟩ := IsConcreteLE.not_le_iff_exists.mp hqp
  have hab : a + b ≠ 0 := fun h0 => hb' (by
    rw [eq_neg_of_add_eq_zero_right h0]; exact p.1.neg_mem ha)
  refine ⟨⟨K ∙ (a + b), finrank_span_singleton hab⟩, ?_, ?_, ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.add_mem_sup ha hb
  · intro he
    have : a + b ∈ p.1 := by
      rw [← congrArg Subtype.val he]; exact Submodule.mem_span_singleton_self _
    exact hb' ((p.1.add_mem_iff_right ha).mp this)
  · intro he
    have : a + b ∈ q.1 := by
      rw [← congrArg Subtype.val he]; exact Submodule.mem_span_singleton_self _
    exact ha' ((q.1.add_mem_iff_left hb).mp this)

omit [FiniteDimensional K V] in
private theorem exists_point_off (U : Submodule K V) (h : finrank K U < finrank K V) :
    ∃ p : Pt K V, ¬ p.1 ≤ U := by
  have hU : U ≠ ⊤ := by rintro rfl; simp at h
  obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hU)
  refine ⟨⟨K ∙ v, finrank_span_singleton fun h0 => hv (h0 ▸ U.zero_mem)⟩, ?_⟩
  rwa [Submodule.span_singleton_le_iff_mem]

private theorem eq_or_eq {p₁ p₂ : Pt K V} {l₁ l₂ : Ln K V} (h₁ : p₁ ∈ l₁) (h₂ : p₂ ∈ l₁)
    (h₃ : p₁ ∈ l₂) (h₄ : p₂ ∈ l₂) : p₁ = p₂ ∨ l₁ = l₂ :=
  or_iff_not_imp_left.mpr fun h =>
    Subtype.ext ((line_eq h h₁ h₂).symm.trans (line_eq h h₃ h₄))

private theorem finrank_inf (h3 : finrank K V = 3) {l m : Ln K V} (h : l ≠ m) :
    finrank K (l.1 ⊓ m.1 : Submodule K V) = 1 := by
  have hlt : l.1 < l.1 ⊔ m.1 := by
    refine lt_of_le_of_ne le_sup_left fun he => h (Subtype.ext ?_)
    exact (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans he.ge)
      (m.2.trans l.2.symm)).symm
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_le (l.1 ⊔ m.1)
  have := Submodule.finrank_sup_add_finrank_inf_eq l.1 m.1
  rw [l.2, m.2] at this
  rw [l.2] at h1
  omega

/-- The points and lines of a three-dimensional space form a projective plane. -/
@[instance_reducible]
private noncomputable def plane (h3 : finrank K V = 3) : ProjectivePlane (Pt K V) (Ln K V) where
  exists_point l := exists_point_off l.1 (by rw [l.2, h3]; norm_num)
  exists_line p := by
    obtain ⟨q, hq⟩ := exists_point_off p.1 (by rw [p.2, h3]; norm_num)
    have hpq : p ≠ q := by rintro rfl; exact hq le_rfl
    obtain ⟨r, hr⟩ := exists_point_off (p.1 ⊔ q.1) (by rw [finrank_sup hpq, h3]; norm_num)
    have hqr : q ≠ r := by rintro rfl; exact hr le_sup_right
    refine ⟨⟨q.1 ⊔ r.1, finrank_sup hqr⟩, fun hp => hr ?_⟩
    have := line_eq hpq (l := ⟨q.1 ⊔ r.1, finrank_sup hqr⟩) hp (mem_def.mpr le_sup_left)
    exact this ▸ le_sup_right
  eq_or_eq := eq_or_eq
  mkPoint {l m} h := ⟨l.1 ⊓ m.1, finrank_inf h3 h⟩
  mkPoint_ax _ := ⟨mem_def.mpr inf_le_left, mem_def.mpr inf_le_right⟩
  mkLine {p q} h := ⟨p.1 ⊔ q.1, finrank_sup h⟩
  mkLine_ax _ := ⟨mem_def.mpr le_sup_left, mem_def.mpr le_sup_right⟩
  exists_config := by
    obtain ⟨p, -⟩ := exists_point_off (⊥ : Submodule K V) (by rw [finrank_bot, h3]; norm_num)
    obtain ⟨q, hq⟩ := exists_point_off p.1 (by rw [p.2, h3]; norm_num)
    have hpq : p ≠ q := by rintro rfl; exact hq le_rfl
    obtain ⟨x, hx⟩ := exists_point_off (p.1 ⊔ q.1) (by rw [finrank_sup hpq, h3]; norm_num)
    have hqx : q ≠ x := by rintro rfl; exact hx le_sup_right
    let l₂ : Ln K V := ⟨p.1 ⊔ q.1, finrank_sup hpq⟩
    let m : Ln K V := ⟨q.1 ⊔ x.1, finrank_sup hqx⟩
    have hp2 : p ∈ l₂ := mem_def.mpr le_sup_left
    have hq2 : q ∈ l₂ := mem_def.mpr le_sup_right
    have hqm : q ∈ m := mem_def.mpr le_sup_left
    have hxm : x ∈ m := mem_def.mpr le_sup_right
    have hx2 : x ∉ l₂ := hx
    have hpm : p ∉ m := fun h => (eq_or_eq hp2 hq2 h hqm).elim hpq fun h' => hx2 (h' ▸ hxm)
    obtain ⟨t, ht, htp, htq⟩ := third hpq
    obtain ⟨u, hu, huq, hux⟩ := third hqx
    have ht2 : t ∈ l₂ := ht
    have hum : u ∈ m := hu
    have hu2 : u ∉ l₂ := fun h =>
      (eq_or_eq h hq2 hum hqm).elim huq fun h' => hx2 (h' ▸ hxm)
    have htx : t ≠ x := by rintro rfl; exact hx2 ht2
    have hpu : p ≠ u := by rintro rfl; exact hu2 hp2
    let l₁ : Ln K V := ⟨t.1 ⊔ x.1, finrank_sup htx⟩
    let l₃ : Ln K V := ⟨p.1 ⊔ u.1, finrank_sup hpu⟩
    have ht1 : t ∈ l₁ := mem_def.mpr le_sup_left
    have hx1 : x ∈ l₁ := mem_def.mpr le_sup_right
    have hp3 : p ∈ l₃ := mem_def.mpr le_sup_left
    have hu3 : u ∈ l₃ := mem_def.mpr le_sup_right
    refine ⟨x, p, q, l₁, l₂, l₃, hx2, ?_, ?_, hp2, hp3, ?_, hq2, ?_⟩
    · exact fun h => (eq_or_eq h hu3 hxm hum).elim (fun h' => hux h'.symm)
        fun h' => hpm (h' ▸ hp3)
    · exact fun h => (eq_or_eq ht1 h ht2 hp2).elim htp fun h' => hx2 (h' ▸ hx1)
    · exact fun h => (eq_or_eq ht1 h ht2 hq2).elim htq fun h' => hx2 (h' ▸ hx1)
    · exact fun h => (eq_or_eq hp3 h hp2 hq2).elim hpq fun h' => hu2 (h' ▸ hu3)

end Plane

section Count

variable [Finite K]

/-- A two-dimensional subspace has `|K| + 1` points. -/
private theorem card_points (h2 : finrank K V = 2) : Nat.card (Pt K V) = Nat.card K + 1 := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have h := Projectivization.card' K V
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V), h2,
    Nat.card_congr (Projectivization.equivSubmodule K V)] at h
  obtain ⟨m, hm⟩ : ∃ m, Nat.card K = m + 1 := ⟨Nat.card K - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel] at h
  have h' : (m + 1) ^ 2 = Nat.card (Pt K V) * m + 1 := h
  rw [hm]
  exact Nat.eq_of_mul_eq_mul_right (show 0 < m by omega) (by linarith)

private theorem order_plane [FiniteDimensional K V] (h3 : finrank K V = 3) :
    let _ := plane (K := K) (V := V) h3
    ProjectivePlane.order (Pt K V) (Ln K V) = Nat.card K := by
  intro _
  have : Finite V := Module.finite_of_finite K
  obtain ⟨-, -, -, l, -⟩ := ProjectivePlane.exists_config (P := Pt K V) (L := Ln K V)
  have h := ProjectivePlane.pointCount_eq (Pt K V) l
  have e : {p : Pt K V // p ∈ l} ≃ Pt K l.1 :=
    { toFun := fun p => ⟨p.1.1.comap l.1.subtype, by
        rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
          inf_eq_right.mpr p.2, p.1.2]⟩
      invFun := fun p => ⟨⟨p.1.map l.1.subtype, by
        rw [Submodule.finrank_map_subtype_eq, p.2]⟩, Submodule.map_subtype_le _ _⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (by
        simpa using (inf_eq_right.mpr p.2)))
      right_inv := fun p => Subtype.ext
        (Submodule.comap_map_eq_of_injective l.1.injective_subtype _) }
  rw [pointCount, Nat.card_congr e, card_points l.2] at h
  omega

/-- **Self-orthogonal lines of a three-dimensional space.** For an order-reversing involution of
the subspace lattice over a finite division ring with `q` elements, the number of
one-dimensional subspaces contained in their image is `q + 1` when `q` is not a square, and
`s² + 1 + 2ks` with `0 ≤ 2k ≤ s² - s` when `q = s²`. -/
theorem self_orthogonal_count (h3 : finrank K V = 3) (perp : Submodule K V → Submodule K V)
    (ha : Antitone perp) (hi : Function.Involutive perp) :
    (¬ IsSquare (Nat.card K) →
      Nat.card {U : Submodule K V // finrank K U = 1 ∧ U ≤ perp U} = Nat.card K + 1) ∧
    ∀ s, Nat.card K = s ^ 2 →
      ∃ k, Nat.card {U : Submodule K V // finrank K U = 1 ∧ U ≤ perp U} = s ^ 2 + 1 + 2 * k * s ∧
        2 * k + s ≤ s ^ 2 := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  let _ := plane (K := K) (V := V) h3
  have hφ : ∀ p : Pt K V, finrank K (perp p.1) = 2 := by
    intro p
    have h := isSimpleModule_iff_finrank_eq_one.mp (isSimpleModule_iff_isCoatom.mpr
      (isCoatom_perp ha hi (Submodule.isAtom_iff_finrank_eq_one.mpr p.2)))
    have := Submodule.finrank_quotient_add_finrank (perp p.1)
    omega
  have key := PolarityAbsolutePoints.absolute_point_count (P := Pt K V) (L := Ln K V)
    (fun p => ⟨perp p.1, hφ p⟩) (fun p q h => (hi q.1).ge.trans (ha h))
  have hcard : Nat.card {p : Pt K V // p ∈ (⟨perp p.1, hφ p⟩ : Ln K V)} =
      Nat.card {U : Submodule K V // finrank K U = 1 ∧ U ≤ perp U} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun U : Submodule K V => finrank K U = 1) (fun U => U ≤ perp U))
  rwa [order_plane h3, hcard] at key

private theorem exists_self_orthogonal_three (h3 : finrank K V = 3)
    (perp : Submodule K V → Submodule K V) (ha : Antitone perp)
    (hi : Function.Involutive perp) : ∃ U : Submodule K V, finrank K U = 1 ∧ U ≤ perp U := by
  have key := self_orthogonal_count h3 perp ha hi
  have hne : Nat.card {U : Submodule K V // finrank K U = 1 ∧ U ≤ perp U} ≠ 0 := by
    by_cases hs : IsSquare (Nat.card K)
    · obtain ⟨s, hs⟩ := hs
      obtain ⟨k, hk, -⟩ := key.2 s (by rw [hs, pow_two])
      rw [hk]
      positivity
    · rw [key.1 hs]
      positivity
  obtain ⟨U⟩ := (Nat.card_ne_zero.mp hne).1
  exact ⟨U.1, U.2⟩

/-- **Every order-reversing involution has a self-orthogonal line in dimension at least three.**
No complement law is assumed. -/
theorem exists_self_orthogonal (h3 : 2 < Module.rank K V) (perp : Submodule K V → Submodule K V)
    (ha : Antitone perp) (hi : Function.Involutive perp) :
    ∃ U : Submodule K V, finrank K U = 1 ∧ U ≤ perp U := by
  by_contra! hno
  obtain ⟨t, ht, hli⟩ := le_rank_iff_exists_linearIndependent_finset.mp
    (show ((3 : ℕ) : Cardinal) ≤ Module.rank K V by
      have h := Cardinal.add_one_le_of_lt h3
      norm_num at h ⊢
      exact h)
  let W : Submodule K V := Submodule.span K (t : Set V)
  have hW : finrank K W = 3 := (finrank_span_finset_eq_card hli).trans ht
  have hmod (U : Submodule K V) (hU : U ≤ W) : W ⊓ perp (W ⊓ perp U) = U := by
    apply le_antisymm
    · have h1 : perp (W ⊓ perp U) ≤ U ⊔ perp W := by
        rw [← hi (U ⊔ perp W)]
        exact ha (le_inf ((ha le_sup_right).trans (hi W).le) (ha le_sup_left))
      calc W ⊓ perp (W ⊓ perp U) ≤ (U ⊔ perp W) ⊓ W := le_inf (inf_le_right.trans h1) inf_le_left
        _ = U ⊔ perp W ⊓ W := sup_inf_assoc_of_le _ hU
        _ = U := by rw [inf_comm, inf_perp ha hno, sup_bot_eq]
    · exact le_inf hU ((hi U).ge.trans (ha inf_le_right))
  obtain ⟨U, hU1, hU⟩ := exists_self_orthogonal_three hW
    (fun U => (perp (U.map W.subtype)).comap W.subtype)
    (fun A B h => Submodule.comap_mono (ha (Submodule.map_mono h)))
    (fun U => Submodule.map_injective_of_injective W.injective_subtype (by
      rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype]
      exact hmod _ (Submodule.map_subtype_le _ _)))
  exact hno (U.map W.subtype) (by rw [Submodule.finrank_map_subtype_eq, hU1])
    (Submodule.map_le_iff_le_comap.mpr hU)

/-- A finite type of even cardinality has a fixed-point-free involution. -/
private theorem exists_involution {α : Type*} [Finite α] (h : Even (Nat.card α)) :
    ∃ σ : α → α, Function.Involutive σ ∧ ∀ x, σ x ≠ x := by
  obtain ⟨m, hm⟩ := h
  have := Fintype.ofFinite α
  have e : α ≃ Fin m × Bool := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, hm]; simp [mul_two])
  refine ⟨fun x => e.symm ((e x).1, !(e x).2), fun x => by simp, fun x hx => ?_⟩
  have := congrArg (fun y => (e y).2) hx
  simp at this

/-- Pairing off the proper nonzero subspaces gives an orthocomplement in dimension at most
two. -/
private theorem of_even [FiniteDimensional K V] (h2 : finrank K V ≤ 2)
    (he : Even (Nat.card {U : Submodule K V // U ≠ ⊥ ∧ U ≠ ⊤})) :
    ∃ perp : Submodule K V → Submodule K V, Antitone perp ∧ Function.Involutive perp ∧
      ∀ U, IsCompl U (perp U) := by
  classical
  have : Finite V := Module.finite_of_finite K
  obtain ⟨σ, hσ, hσ'⟩ := exists_involution he
  have hdim : ∀ U : Submodule K V, U ≠ ⊥ → U ≠ ⊤ → finrank K U = 1 ∧ finrank K V = 2 := by
    intro U h h'
    have h1 := Submodule.finrank_lt h'
    have h0 : finrank K U ≠ 0 := fun h0 => h (Submodule.finrank_eq_zero.mp h0)
    omega
  let perp : Submodule K V → Submodule K V := fun U =>
    if h : U ≠ ⊥ ∧ U ≠ ⊤ then (σ ⟨U, h⟩).1 else if U = ⊥ then ⊤ else ⊥
  have hmid : ∀ (U : Submodule K V) (h : U ≠ ⊥ ∧ U ≠ ⊤), perp U = (σ ⟨U, h⟩).1 :=
    fun U h => dite_eq_left h
  have hbot : perp ⊥ = ⊤ := by simp [perp]
  have htop : perp ⊤ = ⊥ := by
    by_cases h : (⊤ : Submodule K V) = ⊥
    · rw [h, hbot, h]
    · simp [perp, h]
  refine ⟨perp, ?_, ?_, ?_⟩
  · intro U W hUW
    by_cases hU : U = ⊥
    · rw [hU, hbot]; exact le_top
    by_cases hW : W = ⊤
    · rw [hW, htop]; exact bot_le
    have hU' : U ≠ ⊤ := fun h => hW (top_le_iff.mp (h ▸ hUW))
    have hW' : W ≠ ⊥ := fun h => hU (le_bot_iff.mp (h ▸ hUW))
    rw [Submodule.eq_of_le_of_finrank_eq hUW
      ((hdim U hU hU').1.trans (hdim W hW' hW).1.symm)]
  · intro U
    by_cases hU : U = ⊥
    · rw [hU, hbot, htop]
    by_cases hU' : U = ⊤
    · rw [hU', htop, hbot]
    rw [hmid U ⟨hU, hU'⟩, hmid _ (σ ⟨U, hU, hU'⟩).2, hσ]
  · intro U
    by_cases hU : U = ⊥
    · rw [hU, hbot]; exact isCompl_bot_top
    by_cases hU' : U = ⊤
    · rw [hU', htop]; exact isCompl_top_bot
    rw [hmid U ⟨hU, hU'⟩]
    have h1 := hdim U hU hU'
    have h2 := hdim _ (σ ⟨U, hU, hU'⟩).2.1 (σ ⟨U, hU, hU'⟩).2.2
    have hne : U ≠ (σ ⟨U, hU, hU'⟩).1 := fun h => hσ' ⟨U, hU, hU'⟩ (Subtype.ext h.symm)
    have hd := (Submodule.isAtom_iff_finrank_eq_one.mpr h1.1).disjoint_of_ne
      (Submodule.isAtom_iff_finrank_eq_one.mpr h2.1) hne
    refine ⟨hd, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
    rw [h1.2]
    exact finrank_sup (p := ⟨U, h1.1⟩) (q := ⟨_, h2.1⟩) fun h => hne (congrArg Subtype.val h)

/-- **When a subspace lattice over a finite division ring has an orthocomplement.** An
order-reversing involution sending every subspace to a complement exists exactly in dimension at
most one, and in dimension two when the number of scalars is odd. -/
theorem exists_orthocomplement_iff :
    (∃ perp : Submodule K V → Submodule K V, Antitone perp ∧ Function.Involutive perp ∧
      ∀ U, IsCompl U (perp U)) ↔
    Module.rank K V ≤ 1 ∨ (Module.rank K V = 2 ∧ Odd (Nat.card K)) := by
  classical
  constructor
  · rintro ⟨perp, ha, hi, hc⟩
    rcases le_or_gt (Module.rank K V) 1 with h1 | h1
    · exact Or.inl h1
    have h2 : Module.rank K V ≤ 2 := by
      by_contra h
      obtain ⟨U, hU, hle⟩ := exists_self_orthogonal (not_le.mp h) perp ha hi
      have : U = ⊥ := (hc U).disjoint.eq_bot_of_le hle
      rw [this, finrank_bot] at hU
      omega
    have h2' : Module.rank K V = 2 := le_antisymm h2 (by
      rw [← one_add_one_eq_two]
      exact Cardinal.add_one_le_of_lt h1)
    refine Or.inr ⟨h2', ?_⟩
    have hf : finrank K V = 2 := finrank_eq_of_rank_eq h2'
    have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
    have : Finite V := Module.finite_of_finite K
    have := Fintype.ofFinite (Pt K V)
    have hd : ∀ p : Pt K V, finrank K (perp p.1) = 1 := fun p => by
      have := Submodule.finrank_add_eq_of_isCompl (hc p.1)
      rw [p.2, hf] at this
      omega
    let g : Function.End (Pt K V) := fun p => ⟨perp p.1, hd p⟩
    have hg : g ^ 2 ^ 1 = 1 := by
      rw [pow_one, pow_two]
      exact funext fun p => Subtype.ext (hi p.1)
    have key := Equiv.Perm.card_fixedPoints_modEq (p := 2) hg
    have : IsEmpty (Function.fixedPoints g) := ⟨fun p => by
      have h : perp p.1.1 = p.1.1 := congrArg Subtype.val p.2
      have hb := (hc p.1.1).disjoint.eq_bot_of_le h.ge
      have := p.1.2
      rw [hb, finrank_bot] at this
      omega⟩
    rw [Fintype.card_eq_zero (α := Function.fixedPoints g), ← Nat.card_eq_fintype_card,
      card_points hf, Nat.modEq_zero_iff_dvd] at key
    rw [Nat.odd_iff]
    omega
  · intro h
    have hle : Module.rank K V ≤ 2 := h.elim (fun h => h.trans (by norm_num)) fun h => h.1.le
    have : FiniteDimensional K V :=
      Module.rank_lt_aleph0_iff.mp (hle.trans_lt (by
        exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2)))
    have hf : finrank K V ≤ 2 := by
      have := hle
      rw [← finrank_eq_rank] at this
      exact_mod_cast this
    refine of_even hf ?_
    rcases h with h | ⟨h, ho⟩
    · have hf1 : finrank K V ≤ 1 := by
        rw [← finrank_eq_rank] at h
        exact_mod_cast h
      have : IsEmpty {U : Submodule K V // U ≠ ⊥ ∧ U ≠ ⊤} := ⟨fun U => by
        have h1 := Submodule.finrank_lt U.2.2
        exact U.2.1 (Submodule.finrank_eq_zero.mp (by omega))⟩
      simp
    · have hf2 : finrank K V = 2 := finrank_eq_of_rank_eq h
      have hiff : ∀ U : Submodule K V, (U ≠ ⊥ ∧ U ≠ ⊤) ↔ finrank K U = 1 := by
        intro U
        constructor
        · rintro ⟨hb, ht⟩
          have h1 := Submodule.finrank_lt ht
          have h0 : finrank K U ≠ 0 := fun h0 => hb (Submodule.finrank_eq_zero.mp h0)
          omega
        · intro h1
          constructor
          · rintro rfl
            rw [finrank_bot] at h1
            omega
          · rintro rfl
            rw [finrank_top] at h1
            omega
      rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), card_points hf2]
      exact ho.add_one

end Count

/-! ## The hypotheses cannot be dropped -/

/-- Over the infinite field `ℝ`, the Euclidean orthocomplement of `ℝ³` is an order-reversing
involution without self-orthogonal lines. -/
example : ∃ perp : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) →
      Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
    Antitone perp ∧ Function.Involutive perp ∧ ∀ U, IsCompl U (perp U) :=
  ⟨fun U => Uᗮ, fun _ _ h => Submodule.orthogonal_le h, fun U => U.orthogonal_orthogonal,
    fun U => U.isCompl_orthogonal⟩

open scoped Classical in
/-- Involutivity cannot be weakened to the symmetric relation `U ≤ perp W ↔ W ≤ perp U`. -/
example : ∃ perp : Submodule K V → Submodule K V, Antitone perp ∧
    (∀ U W, U ≤ perp W ↔ W ≤ perp U) ∧
    ∀ U : Submodule K V, finrank K U = 1 → ¬ U ≤ perp U := by
  refine ⟨fun U => if U = ⊥ then ⊤ else ⊥, fun U W h => ?_, fun U W => ?_, fun U hU h => ?_⟩
  · by_cases hU : U = ⊥
    · simp [hU]
    · have hW : W ≠ ⊥ := fun h' => hU (le_bot_iff.mp (h' ▸ h))
      simp [hU, hW]
  · by_cases hU : U = ⊥ <;> by_cases hW : W = ⊥ <;> simp [hU, hW]
  · have hne : U ≠ ⊥ := by rintro rfl; simp at hU
    simp [hne] at h

end D5.S3.Geometry.FiniteGeometry.SubspaceOrthocomplements
