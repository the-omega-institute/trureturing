/- GID: D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Anti-automorphisms and orthocomplements of finite subspace lattices. -/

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

/-! # Anti-automorphisms and orthocomplements of finite subspace lattices -/

public section

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.SubspaceOrthocomplements

open Module Configuration

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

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

omit [Finite K] in
/-- An anti-automorphism without self-orthogonal lines cuts a three-dimensional subspace `W` in
planes: the image of a line of `W` meets `W` in dimension two. -/
private theorem finrank_image {f g : Submodule K V → Submodule K V} (hf : Antitone f)
    (hg : Antitone g) (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f)
    (hn : ∀ U : Submodule K V, finrank K U = 1 → ¬ U ≤ f U) {W : Submodule K V}
    (hW : finrank K W = 3) (p : Pt K W) :
    finrank K ((f (p.1.map W.subtype)).comap W.subtype) = 2 := by
  set U := p.1.map W.subtype with hU
  have hU1 : finrank K U = 1 := by rw [hU, Submodule.finrank_map_subtype_eq, p.2]
  have hat : IsAtom U := Submodule.isAtom_iff_finrank_eq_one.mpr hU1
  have hbot : f ⊥ = ⊤ := top_le_iff.mp ((hfg ⊤).ge.trans (hf bot_le))
  have hco : IsCoatom (f U) := by
    refine ⟨fun h => hat.1 (hgf.injective (h.trans hbot.symm)), fun X hX => ?_⟩
    have : g X < U := lt_of_le_of_ne ((hg hX.le).trans (hgf U).le) fun h =>
      hX.ne (by rw [← h, hfg])
    rw [← hfg X, hat.2 _ this, hbot]
  have hs := isSimpleModule_iff_isCoatom.mpr hco
  let F : W →ₗ[K] V ⧸ f U := (f U).mkQ ∘ₗ W.subtype
  have hker : LinearMap.ker F = (f U).comap W.subtype := by simp [F, LinearMap.ker_comp]
  have hF : F ≠ 0 := by
    intro h0
    rw [h0, LinearMap.ker_zero] at hker
    exact hn U hU1 ((Submodule.map_subtype_le W p.1).trans
      (Submodule.comap_subtype_eq_top.mp hker.symm))
  have hr := LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hF)
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  have hk := LinearMap.finrank_range_add_finrank_ker F
  rw [hr, finrank_top, isSimpleModule_iff_finrank_eq_one.mp hs, hker, hW] at hk
  omega

/-- **Every anti-automorphism of the subspace lattice has a self-orthogonal line in dimension at
least three.** Neither involutivity nor a complement law is assumed. -/
theorem exists_self_orthogonal (h3 : 2 < Module.rank K V)
    (perp inv : Submodule K V → Submodule K V) (hp : Antitone perp) (hi : Antitone inv)
    (hl : Function.LeftInverse inv perp) (hr : Function.RightInverse inv perp) :
    ∃ U : Submodule K V, finrank K U = 1 ∧ U ≤ perp U := by
  by_contra! hno
  obtain ⟨t, ht, hli⟩ := le_rank_iff_exists_linearIndependent_finset.mp
    (show ((3 : ℕ) : Cardinal) ≤ Module.rank K V by
      have h := Cardinal.add_one_le_of_lt h3
      norm_num at h ⊢
      exact h)
  let W : Submodule K V := Submodule.span K (t : Set V)
  have hW : finrank K W = 3 := (finrank_span_finset_eq_card hli).trans ht
  have adj (A B : Submodule K V) : A ≤ perp B ↔ B ≤ inv A :=
    ⟨fun h => (hl B).ge.trans (hi h), fun h => (hr A).ge.trans (hp h)⟩
  have hno' (U : Submodule K V) (hU : finrank K U = 1) : ¬ U ≤ inv U := fun h =>
    hno U hU ((adj U U).mpr h)
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite K
  let _ := plane (K := K) (V := W) hW
  let φ : Pt K W → Ln K W := fun p => ⟨_, finrank_image hp hi hl hr hno hW p⟩
  let ψ : Pt K W → Ln K W := fun p => ⟨_, finrank_image hi hp hr hl hno' hW p⟩
  have key := PolarityAbsolutePoints.correlation_absolute_point_count φ ψ fun p q h =>
    Submodule.map_le_iff_le_comap.mp ((adj _ _).mp (Submodule.map_le_iff_le_comap.mpr h))
  have : IsEmpty {p // p ∈ φ p} := ⟨fun p => hno (p.1.1.map W.subtype)
    (by rw [Submodule.finrank_map_subtype_eq, p.1.2]) (Submodule.map_le_iff_le_comap.mpr p.2)⟩
  have h1 := ProjectivePlane.one_lt_order (Pt K W) (Ln K W)
  have h2 := Int.le_of_dvd (by simp) key
  simp at h2
  omega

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

variable (K V) in
/-- The proper nonzero subspaces. -/
private abbrev Mid := {U : Submodule K V // U ≠ ⊥ ∧ U ≠ ⊤}

open scoped Classical in
/-- Exchange `⊥` with `⊤` and apply `σ` to the proper nonzero subspaces. -/
private noncomputable def extend (σ : Mid K V → Mid K V) (U : Submodule K V) : Submodule K V :=
  if h : U ≠ ⊥ ∧ U ≠ ⊤ then (σ ⟨U, h⟩).1 else if U = ⊥ then ⊤ else ⊥

omit [Finite K] in
private theorem extend_mid (σ : Mid K V → Mid K V) (U : Mid K V) : extend σ U.1 = (σ U).1 :=
  dite_eq_left U.2

omit [Finite K] in
private theorem extend_bot (σ : Mid K V → Mid K V) : extend σ ⊥ = ⊤ := by simp [extend]

omit [Finite K] in
private theorem extend_top (σ : Mid K V → Mid K V) : extend σ ⊤ = ⊥ := by
  by_cases h : (⊤ : Submodule K V) = ⊥
  · rw [h, extend_bot, h]
  · simp [extend, h]

omit [Finite K] in
private theorem extend_leftInverse {σ τ : Mid K V → Mid K V} (h : Function.LeftInverse τ σ) :
    Function.LeftInverse (extend τ) (extend σ) := by
  intro U
  by_cases hU : U = ⊥
  · rw [hU, extend_bot, extend_top]
  by_cases hU' : U = ⊤
  · rw [hU', extend_top, extend_bot]
  rw [extend_mid σ ⟨U, hU, hU'⟩, extend_mid, h]

omit [Finite K] in
private theorem mid_dim [FiniteDimensional K V] (h2 : finrank K V ≤ 2) (U : Mid K V) :
    finrank K U.1 = 1 ∧ finrank K V = 2 := by
  have h1 := Submodule.finrank_lt U.2.2
  have h0 : finrank K U.1 ≠ 0 := fun h0 => U.2.1 (Submodule.finrank_eq_zero.mp h0)
  omega

omit [Finite K] in
private theorem extend_antitone [FiniteDimensional K V] (h2 : finrank K V ≤ 2)
    (σ : Mid K V → Mid K V) : Antitone (extend σ) := by
  intro U W hUW
  by_cases hU : U = ⊥
  · rw [hU, extend_bot]; exact le_top
  by_cases hW : W = ⊤
  · rw [hW, extend_top]; exact bot_le
  have hU' : U ≠ ⊤ := fun h => hW (top_le_iff.mp (h ▸ hUW))
  have hW' : W ≠ ⊥ := fun h => hU (le_bot_iff.mp (h ▸ hUW))
  rw [Submodule.eq_of_le_of_finrank_eq hUW
    ((mid_dim h2 ⟨U, hU, hU'⟩).1.trans (mid_dim h2 ⟨W, hW', hW⟩).1.symm)]

omit [Finite K] in
private theorem extend_isCompl [FiniteDimensional K V] (h2 : finrank K V ≤ 2)
    {σ : Mid K V → Mid K V} (hσ : ∀ U, σ U ≠ U) (U : Submodule K V) :
    IsCompl U (extend σ U) := by
  by_cases hU : U = ⊥
  · rw [hU, extend_bot]; exact isCompl_bot_top
  by_cases hU' : U = ⊤
  · rw [hU', extend_top]; exact isCompl_top_bot
  rw [extend_mid σ ⟨U, hU, hU'⟩]
  have h1 := mid_dim h2 ⟨U, hU, hU'⟩
  have h2 := mid_dim h2 (σ ⟨U, hU, hU'⟩)
  have hne : U ≠ (σ ⟨U, hU, hU'⟩).1 := fun h => hσ ⟨U, hU, hU'⟩ (Subtype.ext h.symm)
  have hd := (Submodule.isAtom_iff_finrank_eq_one.mpr h1.1).disjoint_of_ne
    (Submodule.isAtom_iff_finrank_eq_one.mpr h2.1) hne
  refine ⟨hd, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [h1.2]
  exact finrank_sup (p := ⟨U, h1.1⟩) (q := ⟨_, h2.1⟩) fun h => hne (congrArg Subtype.val h)

/-- In dimension two there are `|K| + 1` proper nonzero subspaces. -/
private theorem card_mid (h2 : finrank K V = 2) : Nat.card (Mid K V) = Nat.card K + 1 := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  rw [← card_points h2]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun U =>
    ⟨fun h => (mid_dim h2.le ⟨U, h⟩).1, fun h1 => ⟨?_, ?_⟩⟩)
  · rintro rfl
    rw [finrank_bot] at h1
    omega
  · rintro rfl
    rw [finrank_top] at h1
    omega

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
      obtain ⟨U, hU, hle⟩ := exists_self_orthogonal (not_le.mp h) perp perp ha ha hi hi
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
    have : Finite V := Module.finite_of_finite K
    obtain ⟨σ, hσ, hσ'⟩ := exists_involution (α := Mid K V) (by
      rcases h with h | ⟨h, ho⟩
      · have : IsEmpty (Mid K V) := ⟨fun U => by
          have := (mid_dim hf U).2
          rw [← finrank_eq_rank, this] at h
          norm_num at h⟩
        simp
      · rw [card_mid (finrank_eq_of_rank_eq h)]
        exact ho.add_one)
    exact ⟨extend σ, extend_antitone hf σ, extend_leftInverse hσ, extend_isCompl hf hσ'⟩

/-! ## The role of each hypothesis -/

/-- An injective order-reversing map is an anti-automorphism in finite dimension, so
`exists_self_orthogonal` applies to it. -/
example (h3 : 2 < finrank K V) (perp : Submodule K V → Submodule K V) (hp : Antitone perp)
    (hinj : Function.Injective perp) : ∃ U : Submodule K V, finrank K U = 1 ∧ U ≤ perp U := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  have : Finite (Submodule K V) := Finite.of_injective _ SetLike.coe_injective
  let e : Equiv.Perm (Submodule K V) := Equiv.ofBijective perp hinj.bijective_of_finite
  have he : ∀ U, perp (perp^[2 * (orderOf e - 1) + 1] U) = U := fun U => by
    have h1 := orderOf_pos e
    have h2 : (e ^ (2 * orderOf e)) U = U := by rw [mul_comm, pow_mul, pow_orderOf_eq_one]; simp
    rw [← Function.iterate_succ_apply' perp,
      show (2 * (orderOf e - 1) + 1).succ = 2 * orderOf e by omega]
    rwa [Equiv.Perm.coe_pow] at h2
  have hodd : ∀ m, Antitone perp^[2 * m + 1] := fun m => by
    rw [Function.iterate_succ, Function.iterate_mul]
    exact ((hp.comp hp).iterate m).comp_antitone hp
  exact exists_self_orthogonal (by rw [← finrank_eq_rank]; exact_mod_cast h3) perp _ hp (hodd _)
    (fun U => hinj (he _)) he

/-- Without involutivity, the parity condition of `exists_orthocomplement_iff` disappears: in
dimension two an anti-automorphism sending every subspace to a complement always exists. -/
example (h2 : finrank K V = 2) : ∃ perp inv : Submodule K V → Submodule K V,
    Antitone perp ∧ Antitone inv ∧ Function.LeftInverse inv perp ∧
    Function.RightInverse inv perp ∧ ∀ U, IsCompl U (perp U) := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  have : Finite (Mid K V) := Nat.finite_of_card_ne_zero (by rw [card_mid h2]; omega)
  obtain ⟨m, hm⟩ : ∃ m, Nat.card K = m + 1 := ⟨Nat.card K - 1, by
    have := Finite.one_lt_card (α := K); omega⟩
  let e : Mid K V ≃ Fin (m + 2) := Finite.equivFinOfCardEq (by rw [card_mid h2, hm])
  let σ : Equiv.Perm (Mid K V) := (e.trans (Equiv.addRight 1)).trans e.symm
  refine ⟨extend σ, extend σ.symm, extend_antitone h2.le _, extend_antitone h2.le _,
    extend_leftInverse σ.left_inv, extend_leftInverse σ.right_inv,
    extend_isCompl h2.le fun U h => ?_⟩
  have := congrArg e h
  simp [σ] at this

/-- `Antitone` cannot be dropped from `exists_self_orthogonal` or `exists_orthocomplement_iff`:
exchanging each line with a plane not containing it is an involution that sends every subspace of
a three-dimensional space to a complement. -/
example (h3 : finrank K V = 3) : ∃ perp : Submodule K V → Submodule K V,
    Function.Involutive perp ∧ (∀ U, IsCompl U (perp U)) ∧
    ∀ U : Submodule K V, finrank K U = 1 → ¬ U ≤ perp U := by
  classical
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  let _ := plane (K := K) (V := V) h3
  have := Fintype.ofFinite (Pt K V)
  have := Fintype.ofFinite (Ln K V)
  have hc := ProjectivePlane.card_points_eq_card_lines (Pt K V) (Ln K V)
  obtain ⟨f, hf, hf'⟩ := Nondegenerate.exists_injective_of_card_le
    (P := Dual (Ln K V)) (L := Dual (Pt K V)) hc.le
  let e : Pt K V ≃ Ln K V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf, hc⟩)
  have he : ∀ p : Pt K V, ¬ p.1 ≤ (e p).1 := fun p => hf' p
  have hmid : ∀ U : Submodule K V, (U ≠ ⊥ ∧ U ≠ ⊤) ↔ finrank K U = 1 ∨ finrank K U = 2 := by
    refine fun U => ⟨fun ⟨hb, ht⟩ => ?_, ?_⟩
    · have := Submodule.finrank_lt ht
      have : finrank K U ≠ 0 := fun h => hb (Submodule.finrank_eq_zero.mp h)
      omega
    · rintro h
      constructor <;> rintro rfl
      · rw [finrank_bot] at h; omega
      · rw [finrank_top] at h; omega
  let σ : Mid K V → Mid K V := fun U =>
    if h : finrank K U.1 = 1 then ⟨(e ⟨U.1, h⟩).1, (hmid _).mpr (.inr (e _).2)⟩
    else ⟨(e.symm ⟨U.1, ((hmid _).mp U.2).resolve_left h⟩).1, (hmid _).mpr (.inl (e.symm _).2)⟩
  have h1 : ∀ p : Pt K V, extend σ p.1 = (e p).1 := fun p => by
    rw [extend_mid σ ⟨p.1, (hmid _).mpr (.inl p.2)⟩]
    simp [σ, p.2]
  have h2 : ∀ l : Ln K V, extend σ l.1 = (e.symm l).1 := fun l => by
    rw [extend_mid σ ⟨l.1, (hmid _).mpr (.inr l.2)⟩]
    simp [σ, l.2]
  have hcl : ∀ p : Pt K V, IsCompl p.1 (e p).1 := fun p => by
    have hi : p.1 ⊓ (e p).1 = ⊥ :=
      ((Submodule.isAtom_iff_finrank_eq_one.mpr p.2).le_iff.mp inf_le_left).resolve_right
        fun h => he p (inf_eq_left.mp h)
    refine ⟨disjoint_iff.mpr hi, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
    have := Submodule.finrank_sup_add_finrank_inf_eq p.1 (e p).1
    rw [hi, finrank_bot, p.2, (e p).2] at this
    omega
  refine ⟨extend σ, extend_leftInverse fun U => Subtype.ext ?_, fun U => ?_, fun U h => ?_⟩
  · rw [← extend_mid σ (σ U), ← extend_mid σ U]
    rcases (hmid _).mp U.2 with h | h
    · rw [h1 ⟨U.1, h⟩, h2, e.symm_apply_apply]
    · rw [h2 ⟨U.1, h⟩, h1, e.apply_symm_apply]
  · by_cases hb : U = ⊥
    · rw [hb, extend_bot]; exact isCompl_bot_top
    by_cases ht : U = ⊤
    · rw [ht, extend_top]; exact isCompl_top_bot
    rcases (hmid U).mp ⟨hb, ht⟩ with h | h
    · rw [h1 ⟨U, h⟩]; exact hcl ⟨U, h⟩
    · rw [h2 ⟨U, h⟩]
      simpa only [e.apply_symm_apply] using (hcl (e.symm ⟨U, h⟩)).symm
  · rw [h1 ⟨U, h⟩]; exact he ⟨U, h⟩

end Count

/-- Over the infinite field `ℝ`, the Euclidean orthocomplement of `ℝ³` is an order-reversing
involution without self-orthogonal lines. -/
example : ∃ perp : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) →
      Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
    Antitone perp ∧ Function.Involutive perp ∧ ∀ U, IsCompl U (perp U) :=
  ⟨fun U => Uᗮ, fun _ _ h => Submodule.orthogonal_le h, fun U => U.orthogonal_orthogonal,
    fun U => U.isCompl_orthogonal⟩

open scoped Classical in
/-- Invertibility cannot be dropped from `exists_self_orthogonal`, even for a map with
`U ≤ perp W ↔ W ≤ perp U`. -/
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
