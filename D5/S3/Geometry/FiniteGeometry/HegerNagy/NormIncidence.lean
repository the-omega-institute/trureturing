/- GID: D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Norm fibers and line intersections for projective arcs. -/

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

section ArtinSchreier

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The absolute trace criterion for quadratic equations over finite fields of characteristic two. -/

namespace HegerNagy

noncomputable section

attribute [local instance] ZMod.algebra

variable {F : Type*} [Field F] [CharP F 2]

/-- The absolute trace to the prime field. -/
abbrev absTrace (F : Type*) [Field F] [CharP F 2] : F →ₗ[ZMod 2] ZMod 2 :=
  Algebra.trace (ZMod 2) F

variable [Finite F]

/-- Squaring preserves absolute trace in characteristic two. -/
private theorem absTrace_sq (x : F) : absTrace F (x ^ 2) = absTrace F x := by
  apply (algebraMap (ZMod 2) F).injective
  conv_rhs => rw [← ZMod.pow_card (absTrace F x), map_pow]
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow]
  change _ = (frobenius F 2) _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (x ^ 2) ^ _ = (x ^ _) ^ 2
  rw [pow_right_comm]

omit [Finite F] in
/-- The additive Artin–Schreier map. -/
private def artinSchreier (F : Type*) [Field F] [CharP F 2] : F →+ F :=
  { toFun := fun x => x ^ 2 + x
    map_zero' := by simp
    map_add' := fun x y => by rw [add_pow_char]; ac_rfl }

omit [Finite F] in
private theorem card_artinSchreier_ker : Nat.card (artinSchreier F).ker = 2 := by
  have h : ((artinSchreier F).ker : Set F) = {0, 1} := by
    ext x
    change x ^ 2 + x = 0 ↔ x = 0 ∨ x = 1
    rw [show x ^ 2 + x = x * (x + 1) by ring, mul_eq_zero, CharTwo.add_eq_zero]
  change Nat.card ↥((artinSchreier F).ker : Set F) = 2
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair zero_ne_one]

/-- A scalar is of the form `x² + x` exactly when its absolute trace is zero. -/
theorem artinSchreier_iff_trace_zero (c : F) :
    (∃ x : F, x ^ 2 + x = c) ↔ absTrace F c = 0 := by
  let f := artinSchreier F
  let g := (absTrace F).toAddMonoidHom
  have hg : Function.Surjective g :=
    LinearMap.surjective_of_ne_zero (Algebra.trace_ne_zero (ZMod 2) F)
  have h1 := AddSubgroup.card_ker_mul_card_range f
  have h2 := AddSubgroup.card_ker_mul_card_of_surjective hg
  rw [card_artinSchreier_ker] at h1
  have htwo : Nat.card (ZMod 2) = 2 := by simp [Nat.card_eq_fintype_card, ZMod.card]
  rw [htwo] at h2
  have hincl : (f.range : Set F) ⊆ (g.ker : Set F) := by
    rintro _ ⟨x, rfl⟩
    change absTrace F (x ^ 2 + x) = 0
    rw [map_add, absTrace_sq, CharTwo.add_self_eq_zero]
  have heq : (f.range : Set F) = (g.ker : Set F) :=
    Set.eq_of_subset_of_ncard_le hincl (show Nat.card g.ker ≤ Nat.card f.range by omega)
  change c ∈ (f.range : Set F) ↔ c ∈ (g.ker : Set F)
  rw [heq]

/-- A solvable Artin–Schreier equation has two roots. -/
private theorem card_artinSchreier_fiber {c : F} (hc : absTrace F c = 0) :
    Nat.card {x : F // x ^ 2 + x = c} = 2 := by
  obtain ⟨v, hv⟩ := (artinSchreier_iff_trace_zero c).2 hc
  change artinSchreier F v = c at hv
  subst c
  exact (Nat.card_congr ((artinSchreier F).fiberEquivKer v)).trans card_artinSchreier_ker

end

end HegerNagy

end ArtinSchreier

section QuadraticNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Norm and trace in a quadratic extension of a finite field of characteristic two. -/

namespace HegerNagy

noncomputable section

attribute [local instance] ZMod.algebra

variable {F E : Type*} [Field F] [Field E] [Finite F] [Finite E] [Algebra F E]
  [CharP F 2] [CharP E 2]

private def conjugate (F : Type*) (E : Type*) [Field F] [Field E] [Finite F] [Finite E]
    [Algebra F E] : E ≃ₐ[F] E := by
  letI := Fintype.ofFinite F
  exact FiniteField.frobeniusAlgEquivOfAlgebraic F E

omit [CharP F 2] [CharP E 2] in
private theorem conjugate_apply (x : E) : conjugate F E x = x ^ Nat.card F := by
  let := Fintype.ofFinite F
  rw [conjugate, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

variable (hd : Module.finrank F E = 2)

include hd

omit [CharP F 2] [CharP E 2] in
private theorem map_norm (x : E) :
    algebraMap F E (Algebra.norm F x) = x * conjugate F E x := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, hd, conjugate_apply]
  simp [Finset.prod_range_succ]

omit [CharP F 2] [CharP E 2] in
private theorem map_trace (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + conjugate F E x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hd, conjugate_apply]
  simp [Finset.sum_range_succ]

omit [CharP F 2] [CharP E 2] in
/-- Adding a base-field scalar to a quadratic norm argument. -/
theorem norm_add_scalar (u : E) (t : F) :
    Algebra.norm F (u + algebraMap F E t) =
      t ^ 2 + Algebra.trace F E u * t + Algebra.norm F u := by
  apply (algebraMap F E).injective
  simp only [map_add, map_mul, map_pow, map_norm hd, map_trace hd, AlgEquiv.commutes]
  ring

omit [CharP F 2] [CharP E 2] in
private theorem card_extension :
    Nat.card E = Nat.card F ^ 2 := by
  let := Fintype.ofFinite F
  let := Fintype.ofFinite E
  simpa only [Nat.card_eq_fintype_card, hd] using Module.card_eq_pow_finrank (K := F) (V := E)

omit [CharP E 2] in
theorem trace_zero_iff_scalar (x : E) :
    Algebra.trace F E x = 0 ↔ x ∈ Set.range (algebraMap F E) := by
  let tr := (Algebra.trace F E).toAddMonoidHom
  have hsurj : Function.Surjective tr :=
    LinearMap.surjective_of_ne_zero (Algebra.trace_ne_zero F E)
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective hsurj
  rw [card_extension hd, pow_two] at hcard
  have hk : Nat.card tr.ker = Nat.card F :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos hcard
  have hsub : Set.range (algebraMap F E) ⊆ (tr.ker : Set E) := by
    rintro _ ⟨y, rfl⟩
    change Algebra.trace F E (algebraMap F E y) = 0
    rw [Algebra.trace_algebraMap, hd, two_nsmul, CharTwo.add_self_eq_zero]
  have hrange : (Set.range (algebraMap F E)).ncard = Nat.card F :=
    (Nat.card_congr (Equiv.ofInjective _ (algebraMap F E).injective)).symm
  have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [hrange]
    exact hk.le)
  change x ∈ (tr.ker : Set E) ↔ _
  rw [heq]

omit [Finite F] [CharP F 2] [CharP E 2] hd in
private theorem norm_fiber_zero :
    Nat.card {x : E // Algebra.norm F x = 0} = 1 := by
  have h : {x : E | Algebra.norm F x = 0} = {0} := by
    ext x
    exact Algebra.norm_eq_zero_iff
  change Nat.card ↥{x : E | Algebra.norm F x = 0} = 1
  rw [h]
  simp

omit [CharP F 2] [CharP E 2] in
/-- Each nonzero norm value in a finite quadratic extension has `q + 1` preimages. -/
private theorem card_norm_fiber_nonzero {a : F} (ha : a ≠ 0) :
    Nat.card {x : E // Algebra.norm F x = a} = Nat.card F + 1 := by
  let f : Eˣ →* Fˣ := Units.map (Algebra.norm F (S := E))
  have hsurj : Function.Surjective f := FiniteField.unitsMap_norm_surjective F E
  have hk := Subgroup.card_ker_mul_card_of_surjective hsurj
  rw [Nat.card_units, Nat.card_units, card_extension hd] at hk
  have hql : 1 < Nat.card F := Finite.one_lt_card
  have hfactor : Nat.card F ^ 2 - 1 = (Nat.card F + 1) * (Nat.card F - 1) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt Nat.card_pos : Nat.card F ≠ 0)
    rw [hn]
    simp [pow_two, Nat.succ_mul, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    omega
  have hker : Nat.card f.ker = Nat.card F + 1 :=
    Nat.eq_of_mul_eq_mul_right (by omega) (hk.trans hfactor)
  let aUnit := Units.mk0 a ha
  let e : {x : E // Algebra.norm F x = a} ≃ f ⁻¹' ({aUnit} : Set Fˣ) :=
    { toFun := fun x => ⟨Units.mk0 x.val (by
        intro hx
        have h := x.property
        rw [hx, Algebra.norm_zero] at h
        exact ha h.symm), Units.ext x.property⟩
      invFun := fun x => ⟨x.val.val, congrArg Units.val x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  exact (Nat.card_congr (e.trans (MonoidHom.fiberEquivKerOfSurjective hsurj aUnit))).trans hker

/-- The affine norm arc is the nucleus together with the nonzero norm fibers indexed by `H`. -/
private def normArc (E : Type*) {F : Type*} [Field F] [Field E] [Algebra F E]
    (H : AddSubgroup F) : Set E :=
  {x | Algebra.norm F x ∈ H}

omit [CharP F 2] [CharP E 2] in
/-- Four norm values give the nucleus and three conics of size `q + 1`. -/
private theorem card_normArc (H : AddSubgroup F) (hH : Nat.card H = 4) :
    (normArc E H).ncard = 3 * Nat.card F + 4 := by
  classical
  let := Fintype.ofFinite H
  let f : normArc E H → H := fun x => ⟨Algebra.norm F x.val, x.property⟩
  have hfiber (a : H) :
      Nat.card {x // f x = a} = Nat.card {x : E // Algebra.norm F x = a.val} := by
    exact Nat.card_congr
      { toFun := fun x => ⟨x.val.val, congrArg (fun y : H => y.val) x.property⟩
        invFun := fun x => ⟨⟨x.val, by change Algebra.norm F x.val ∈ H; rw [x.property]; exact a.property⟩, Subtype.ext x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : H))]
  rw [hfiber, show (↑(0 : H) : F) = 0 from rfl, norm_fiber_zero]
  have hsum : ∀ a ∈ (Finset.univ : Finset H).erase 0,
      Nat.card {x // f x = a} = Nat.card F + 1 := by
    intro a ha
    rw [hfiber]
    apply card_norm_fiber_nonzero hd
    intro haz
    exact (Finset.mem_erase.mp ha).1 (Subtype.ext haz)
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ← Nat.card_eq_fintype_card, hH]
  omega


omit [Field F] [Finite F] [Finite E] [Algebra F E] [CharP F 2] hd in
private theorem add_eq_zero_or_one_of_artin_eq {x y : E}
    (h : x ^ 2 + x = y ^ 2 + y) : x + y = 0 ∨ x + y = 1 := by
  have hzero : (x + y) * ((x + y) + 1) = 0 := by
    calc
      _ = (x + y) ^ 2 + (x + y) := by ring
      _ = (x ^ 2 + x) + (y ^ 2 + y) := by rw [add_pow_char]; ac_rfl
      _ = 0 := by rw [h, CharTwo.add_self_eq_zero]
  simpa only [mul_eq_zero, CharTwo.add_eq_zero] using hzero

private theorem exists_trace_one_norm_iff (c : F) :
    (∃ y : E, Algebra.trace F E y = 1 ∧ Algebra.norm F y = c) ↔ absTrace F c ≠ 0 := by
  constructor
  · rintro ⟨y, hy, hny⟩ hc
    obtain ⟨x, hx⟩ := (artinSchreier_iff_trace_zero c).2 hc
    have hy' := map_trace hd y
    rw [hy, map_one] at hy'
    have hn := map_norm hd y
    rw [hny] at hn
    have hyc : y ^ 2 + y = algebraMap F E c := by
      calc
        y ^ 2 + y = y * (y + 1) := by ring
        _ = y * conjugate F E y := by
          congr 1
          have he := congrArg (y + ·) hy'.symm
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at he
          exact he.symm
        _ = _ := hn.symm
    have hx' : (algebraMap F E x) ^ 2 + algebraMap F E x = algebraMap F E c := by
      rw [← map_pow, ← map_add, hx]
    have hs : Algebra.trace F E (y + algebraMap F E x) = 1 := by
      rw [map_add, hy, (trace_zero_iff_scalar hd _).2 ⟨x, rfl⟩, add_zero]
    have hc := add_eq_zero_or_one_of_artin_eq (hyc.trans hx'.symm)
    rcases hc with hz | ho
    · rw [hz, map_zero] at hs
      exact zero_ne_one hs
    · rw [ho, ← map_one (algebraMap F E),
        (trace_zero_iff_scalar hd _).2 ⟨1, rfl⟩] at hs
      exact zero_ne_one hs
  · intro hc
    have habs : absTrace E (algebraMap F E c) = 0 := by
      rw [← Algebra.trace_trace (R := ZMod 2) (S := F),
        (trace_zero_iff_scalar hd _).2 ⟨c, rfl⟩, map_zero]
    obtain ⟨y, hy⟩ := (artinSchreier_iff_trace_zero (algebraMap F E c)).2 habs
    have hyc : (conjugate F E y) ^ 2 + conjugate F E y = algebraMap F E c := by
      rw [← map_pow, ← map_add, hy, AlgEquiv.commutes]
    have hsum : y + conjugate F E y = 1 := by
      rcases add_eq_zero_or_one_of_artin_eq (hy.trans hyc.symm) with hz | ho
      · have htr : Algebra.trace F E y = 0 :=
          (algebraMap F E).injective (by rw [map_trace hd, hz, map_zero])
        obtain ⟨x, rfl⟩ := (trace_zero_iff_scalar hd y).1 htr
        have hx : x ^ 2 + x = c :=
          (algebraMap F E).injective (by simpa only [map_add, map_pow] using hy)
        exact False.elim (hc ((artinSchreier_iff_trace_zero c).1 ⟨x, hx⟩))
      · exact ho
    refine ⟨y, (algebraMap F E).injective (by rw [map_trace hd, hsum, map_one]), ?_⟩
    apply (algebraMap F E).injective
    rw [map_norm hd, ← hy]
    have he := congrArg (y + ·) hsum
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at he
    rw [he]
    ring

omit [CharP F 2] [CharP E 2] in
private theorem norm_scalar (s : F) : Algebra.norm F (algebraMap F E s) = s ^ 2 := by
  simpa using norm_add_scalar hd (0 : E) s

omit [Finite F] [Finite E] [CharP F 2] [CharP E 2] hd in
private theorem trace_scale (s : F) (x : E) :
    Algebra.trace F E (algebraMap F E s * x) = s * Algebra.trace F E x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Prescribing norm and relative trace. The zero-trace fiber is always attainable. -/
theorem exists_trace_norm_iff (t h : F) :
    (∃ x : E, Algebra.trace F E x = t ∧ Algebra.norm F x = h) ↔
      t = 0 ∨ absTrace F (h / t ^ 2) ≠ 0 := by
  by_cases ht : t = 0
  · subst t
    have hinj : Function.Injective (fun x : F => x ^ 2) := (frobenius F 2).injective
    obtain ⟨s, hs⟩ := Finite.surjective_of_injective hinj h
    simp only [true_or, iff_true]
    exact ⟨algebraMap F E s, (trace_zero_iff_scalar hd _).2 ⟨s, rfl⟩,
      (norm_scalar hd s).trans hs⟩
  · simp only [ht, false_or]
    rw [← exists_trace_one_norm_iff hd]
    constructor
    · rintro ⟨x, htx, hnx⟩
      refine ⟨algebraMap F E t⁻¹ * x, ?_, ?_⟩
      · rw [trace_scale, htx, inv_mul_cancel₀ ht]
      · rw [map_mul, norm_scalar hd, hnx, inv_pow, div_eq_mul_inv, mul_comm]
    · rintro ⟨y, hty, hny⟩
      refine ⟨algebraMap F E t * y, ?_, ?_⟩
      · rw [trace_scale, hty, mul_one]
      · rw [map_mul, norm_scalar hd, hny, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ ht)]

/-- For disjointness of unit translates, every pair of allowed norm values must have
nonzero relative trace parameter and zero normalized absolute trace. -/
private theorem disjoint_translate_iff (H K : AddSubgroup F) :
    Disjoint (normArc E H) ((fun x : E => 1 + x) '' normArc E K) ↔
      ∀ h ∈ H, ∀ k ∈ K,
        h + k ≠ (1 : F) ∧ absTrace F (h / (1 + h + k) ^ 2) = 0 := by
  have hshift (x : E) :
      Algebra.norm F (x + 1) = 1 + Algebra.trace F E x + Algebra.norm F x := by
    simpa using norm_add_scalar hd x 1
  have hpair (h k : F) :
      (∃ x : E, Algebra.norm F x = h ∧ Algebra.norm F (x + 1) = k) ↔
        (1 + h + k = 0 ∨ absTrace F (h / (1 + h + k) ^ 2) ≠ 0) := by
    rw [← exists_trace_norm_iff hd]
    constructor
    · rintro ⟨x, hn, hnext⟩
      refine ⟨x, ?_, hn⟩
      rw [hshift, hn] at hnext
      linear_combination hnext - CharTwo.add_self_eq_zero (1 : F) -
        CharTwo.add_self_eq_zero h
    · rintro ⟨x, htr, hn⟩
      refine ⟨x, hn, ?_⟩
      rw [hshift, hn, htr]
      linear_combination CharTwo.add_self_eq_zero (1 : F) + CharTwo.add_self_eq_zero h
  have hone (h k : F) : 1 + h + k = 0 ↔ h + k = 1 := by
    rw [add_assoc, add_comm 1, CharTwo.add_eq_zero]
  have hmem (x : E) :
      x ∈ (fun y : E => 1 + y) '' normArc E K ↔ Algebra.norm F (x + 1) ∈ K := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      change Algebra.norm F y ∈ K at hy
      change Algebra.norm F ((1 + y) + 1) ∈ K
      rwa [add_comm (1 : E) y, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · intro hx
      refine ⟨x + 1, hx, ?_⟩
      change 1 + (x + 1) = x
      rw [add_comm x 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [Set.disjoint_left]
  constructor
  · intro hdis h hh k hk
    have hbad : ¬ ∃ x : E, Algebra.norm F x = h ∧ Algebra.norm F (x + 1) = k := by
      rintro ⟨x, hnx, hnnext⟩
      exact hdis (show Algebra.norm F x ∈ H from hnx.symm ▸ hh)
        ((hmem x).2 (hnnext.symm ▸ hk))
    simpa only [hpair, hone, not_or, not_not] using hbad
  · intro hgood x hx hx'
    have hnx := hgood (Algebra.norm F x) hx _ ((hmem x).1 hx')
    rcases (hpair _ _).1 ⟨x, rfl, rfl⟩ with hz | ht
    · exact hnx.1 ((hone _ _).1 hz)
    · exact ht hnx.2

end

end HegerNagy

end QuadraticNorm

section AffineLines

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! An affine line meets a norm arc in zero or four points. -/

namespace HegerNagy

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Finite F] [Finite E] [Algebra F E]
  [CharP F 2] [CharP E 2]

omit [Finite F] [Finite E] [CharP F 2] [CharP E 2] in
private theorem affineParam_injective (u v : E) (hv : v ≠ 0) :
    Function.Injective (fun t : F => v * (u + algebraMap F E t)) := by
  intro x y hxy
  exact (algebraMap F E).injective (add_left_cancel (mul_left_cancel₀ hv hxy))

omit [Finite F] [CharP F 2] in
private theorem card_trace_one_on_four (H : AddSubgroup F) (hH : Nat.card H = 4)
    (f : H →+ ZMod 2) : Nat.card {h : H // f h = 1} = 0 ∨
      Nat.card {h : H // f h = 1} = 2 := by
  by_cases h : ∃ h : H, f h = 1
  · obtain ⟨a, ha⟩ := h
    have hs : Function.Surjective f := by
      intro z
      fin_cases z
      · exact ⟨0, map_zero f⟩
      · exact ⟨a, ha⟩
    have hk := AddSubgroup.card_ker_mul_card_of_surjective hs
    have htwo : Nat.card (ZMod 2) = 2 := by simp [Nat.card_eq_fintype_card, ZMod.card]
    rw [htwo, hH] at hk
    right
    exact (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hs 1)).trans (by omega)
  · left
    have : IsEmpty {h : H // f h = 1} := ⟨fun a => h ⟨a.val, a.property⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

variable (hd : Module.finrank F E = 2)

include hd

private theorem card_affine_parameters (H : AddSubgroup F) (hH : Nat.card H = 4)
    (u v : E) (hv : v ≠ 0) :
    let n := Nat.card {t : F // v * (u + algebraMap F E t) ∈ normArc E H}
    n = 0 ∨ n = 4 := by
  classical
  dsimp only
  let B := Algebra.trace F E u
  let C := Algebra.norm F u
  let N := Algebra.norm F v
  have hN : N ≠ 0 := by
    simpa [N] using (Algebra.norm_ne_zero_iff (R := F)).2 hv
  have hnorm (t : F) :
      Algebra.norm F (v * (u + algebraMap F E t)) = N * (t ^ 2 + B * t + C) := by
    rw [map_mul, norm_add_scalar hd]
  by_cases hB : B = 0
  · let f : F → F := fun t => N * (t ^ 2 + C)
    have hf : Function.Injective f := by
      intro t s hts
      exact (frobenius F 2).injective (add_right_cancel (mul_left_cancel₀ hN hts))
    let e := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
    right
    calc
      _ = Nat.card H := Nat.card_congr (e.subtypeEquiv (fun t => by
        change Algebra.norm F (v * (u + algebraMap F E t)) ∈ H ↔ f t ∈ H
        rw [hnorm, hB, zero_mul, add_zero]))
      _ = 4 := hH
  · let qnorm : F → F := fun r => N * (B ^ 2 * (r ^ 2 + r) + C)
    have hscale (r : F) :
        Algebra.norm F (v * (u + algebraMap F E (B * r))) = qnorm r := by
      rw [hnorm]
      dsimp only [qnorm]
      ring
    have hB2 := pow_ne_zero 2 hB
    let f : H →+ ZMod 2 :=
      { toFun := fun a => absTrace F (a.val / N / B ^ 2)
        map_zero' := by simp
        map_add' := fun a b => by
          change absTrace F ((a.val + b.val) / N / B ^ 2) = _
          rw [add_div, add_div, map_add] }
    have hC : absTrace F (C / B ^ 2) = 1 := by
      have hz :=
        ((exists_trace_norm_iff hd B C).1 ⟨u, rfl, rfl⟩).resolve_left hB
      generalize absTrace F (C / B ^ 2) = z at hz ⊢
      fin_cases z
      · exact False.elim (hz rfl)
      · rfl
    have hfiber (r a : F) :
        qnorm r = a ↔ r ^ 2 + r = (a / N + C) / B ^ 2 := by
      dsimp only [qnorm]
      rw [mul_comm N, ← eq_div_iff hN, ← eq_sub_iff_add_eq, CharTwo.sub_eq_add,
        eq_div_iff hB2, mul_comm (r ^ 2 + r)]
    have hfiberTrace (a : H) :
        absTrace F ((a.val / N + C) / B ^ 2) = 0 ↔ f a = 1 := by
      change _ ↔ absTrace F (a.val / N / B ^ 2) = 1
      rw [add_div, map_add, hC, CharTwo.add_eq_zero]
    let T := {a : H // f a = 1}
    let g : {r : F // qnorm r ∈ H} → T := fun r =>
      ⟨⟨qnorm r.val, r.property⟩, (hfiberTrace _).1
        ((artinSchreier_iff_trace_zero _).1 ⟨r.val, (hfiber _ _).1 rfl⟩)⟩
    have htwo (a : T) : Nat.card {r // g r = a} = 2 := by
      rw [← card_artinSchreier_fiber ((hfiberTrace a.val).2 a.property)]
      exact Nat.card_congr
        { toFun := fun r => ⟨r.val.val, (hfiber _ _).1
            (congrArg (fun z : T => z.val.val) r.property)⟩
          invFun := fun r =>
            have heq := (hfiber r.val a.val.val).2 r.property
            ⟨⟨r.val, heq.symm ▸ a.val.property⟩, Subtype.ext (Subtype.ext heq)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let e : F ≃ F := Equiv.mulLeft₀ B hB
    have hcount :
        Nat.card {t : F // v * (u + algebraMap F E t) ∈ normArc E H} = Nat.card T * 2 := by
      let := Fintype.ofFinite T
      calc
        _ = Nat.card {r : F // qnorm r ∈ H} :=
          Nat.card_congr (e.subtypeEquiv (fun r => by
            change qnorm r ∈ H ↔ Algebra.norm F (v * (u + algebraMap F E (B * r))) ∈ H
            rw [hscale])).symm
        _ = _ := by
          rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
          simp [htwo, Nat.card_eq_fintype_card]
    rw [hcount]
    rcases card_trace_one_on_four H hH f with h | h <;> simp [T, h]

/-- Every affine line `v(u + F)`, with nonzero direction `v`, meets the norm arc
in zero or four points. -/
private theorem affineLine_card_inter (H : AddSubgroup F) (hH : Nat.card H = 4)
    (u v : E) (hv : v ≠ 0) :
    let L := Set.range (fun t : F => v * (u + algebraMap F E t))
    (normArc E H ∩ L).ncard = 0 ∨ (normArc E H ∩ L).ncard = 4 := by
  let f := fun t : F => v * (u + algebraMap F E t)
  have he : (normArc E H ∩ Set.range f).ncard = (f ⁻¹' normArc E H).ncard := by
    rw [← Set.image_preimage_eq_inter_range,
      Set.ncard_image_of_injective _ (affineParam_injective u v hv)]
  change (normArc E H ∩ Set.range f).ncard = 0 ∨ (normArc E H ∩ Set.range f).ncard = 4
  rw [he]
  exact card_affine_parameters hd H hH u v hv

end

end HegerNagy

end AffineLines

section ProjectiveArcs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The projective norm arcs in the affine chart of the plane over `F`. -/

namespace HegerNagy

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Finite F] [Finite E] [Algebra F E]
  [CharP F 2] [CharP E 2]

/-- The affine chart `x ↦ [x:1]` of the projectivization of `E ⊕ F`. -/
def affinePoint (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] (x : E) :
    Projectivization F (E × F) :=
  Projectivization.mk F (x, 1) (fun h => one_ne_zero (congrArg Prod.snd h))

omit [Finite F] [Finite E] [CharP F 2] [CharP E 2] in
private theorem affinePoint_injective : Function.Injective (affinePoint F (E := E)) := by
  intro x y h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 h
  have ha' : a = 1 := by
    have hs := congrArg Prod.snd ha
    change a * (1 : F) = (1 : F) at hs
    rwa [mul_one] at hs
  simpa [ha'] using (congrArg Prod.fst ha).symm

/-- The norm level `a` in the projective plane, represented in the affine chart. -/
def normConic (E : Type*) {F : Type*} [Field F] [Field E] [Algebra F E] (a : F) :
    Set (Projectivization F (E × F)) :=
  affinePoint F '' {x : E | Algebra.norm F x = a}

/-- A projective norm arc with affine center `c`, given by the image of the
translated norm fibers in the affine chart. -/
def projectiveNormArc (c : E) (H : AddSubgroup F) :
    Set (Projectivization F (E × F)) :=
  (fun x => affinePoint F (c + x)) '' normArc E H

/-- The projective points on a line represented by a two-dimensional subspace. -/
def linePoints (L : Submodule F (E × F)) : Set (Projectivization F (E × F)) :=
  {p | p.submodule ≤ L}

omit [Finite F] [Finite E] [CharP F 2] [CharP E 2] in
private theorem affinePoint_mem_linePoints (L : Submodule F (E × F)) (x : E) :
    affinePoint F x ∈ linePoints L ↔ (x, 1) ∈ L := by
  change (Projectivization.mk F (x, 1) _).submodule ≤ L ↔ _
  rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

variable (hd : Module.finrank F E = 2)

include hd

omit [Finite F] [CharP F 2] [CharP E 2] in
/-- The affine norm fiber is exactly the projective locus of its homogeneous equation. -/
theorem mem_normConic_iff (a : F) (x : E) (s : F) (hp : (x, s) ≠ 0) :
    Projectivization.mk F (x, s) hp ∈ normConic E a ↔ Algebra.norm F x = a * s ^ 2 := by
  have hnorm (r : F) : Algebra.norm F (algebraMap F E r) = r ^ 2 := by
    rw [Algebra.norm_algebraMap, hd]
  constructor
  · rintro ⟨y, hy, heq⟩
    obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 heq.symm
    have hs := congrArg Prod.snd hr
    change r * (1 : F) = s at hs
    rw [mul_one] at hs
    subst r
    have hx : algebraMap F E s * y = x := by
      have hx := congrArg Prod.fst hr
      change s • y = x at hx
      rwa [Algebra.smul_def] at hx
    change Algebra.norm F y = a at hy
    rw [← hx, map_mul, hnorm, hy, mul_comm]
  · intro hx
    have hs : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by decide : 2 ≠ 0), mul_zero, Algebra.norm_eq_zero_iff] at hx
      exact hp (by simp [hx])
    let y := algebraMap F E s⁻¹ * x
    refine ⟨y, ?_, ?_⟩
    · change Algebra.norm F (algebraMap F E s⁻¹ * x) = a
      rw [map_mul, hnorm, hx, inv_pow, ← mul_assoc, mul_comm ((s ^ 2)⁻¹) a,
        mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs), mul_one]
    · symm
      apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
      refine ⟨s, Prod.ext ?_ ?_⟩
      · change s • y = x
        rw [Algebra.smul_def]
        dsimp only [y]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul]
      · change s * 1 = s
        rw [mul_one]

omit [CharP F 2] [CharP E 2] in
/-- Each nonzero norm conic has `q + 1` projective points. -/
private theorem card_normConic (a : F) (ha : a ≠ 0) :
    (normConic E a).ncard = Nat.card F + 1 := by
  rw [normConic, Set.ncard_image_of_injective _ affinePoint_injective, ← Nat.card_coe_set_eq]
  exact card_norm_fiber_nonzero hd ha

omit [CharP F 2] [CharP E 2] in
/-- A four-value projective norm arc has `3q + 4` points, for every affine center. -/
theorem card_projectiveNormArc (c : E) (H : AddSubgroup F) (hH : Nat.card H = 4) :
    (projectiveNormArc c H).ncard = 3 * Nat.card F + 4 := by
  have hinj : Function.Injective (fun x : E => affinePoint F (c + x)) :=
    affinePoint_injective.comp (add_right_injective c)
  rw [projectiveNormArc, Set.ncard_image_of_injective _ hinj, card_normArc hd H hH]

private theorem card_normArc_inter_level (H : AddSubgroup F) (hH : Nat.card H = 4)
    (f : E →ₗ[F] F) (hf : f ≠ 0) (b : F) :
    let S := normArc E H ∩ {x | f x = b}
    S.ncard = 0 ∨ S.ncard = 4 := by
  obtain ⟨p, hp⟩ := LinearMap.surjective_of_ne_zero hf b
  have hker : Module.finrank F f.ker = 1 := by
    have hsum := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    omega
  let e := LinearEquiv.ofFinrankEq F f.ker (by rw [Module.finrank_self, hker])
  let v : E := (e 1).val
  have hv : v ≠ 0 := by
    intro hz
    have he : e 1 = e 0 := Subtype.ext (by
      change v = (e 0).val
      rw [hz, map_zero]
      rfl)
    exact one_ne_zero (e.injective he)
  have hdir (t : F) : v * algebraMap F E t = (e t).val := by
    have he : e t = t • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [he]
    change v * algebraMap F E t = t • v
    rw [Algebra.smul_def, mul_comm]
  have hparam (t : F) :
      v * (p / v + algebraMap F E t) = p + (e t).val := by
    rw [mul_add, hdir, mul_comm v (p / v), div_mul_cancel₀ _ hv]
  have hline :
      {x : E | f x = b} = Set.range (fun t : F => v * (p / v + algebraMap F E t)) := by
    ext x
    constructor
    · intro hx
      have hk : x - p ∈ f.ker :=
        LinearMap.mem_ker.2 (by rw [map_sub, hp, show f x = b from hx, sub_self])
      let w : f.ker := ⟨x - p, hk⟩
      refine ⟨e.symm w, ?_⟩
      change v * (p / v + algebraMap F E (e.symm w)) = x
      rw [hparam, e.apply_symm_apply]
      change p + (x - p) = x
      abel
    · rintro ⟨t, rfl⟩
      change f (v * (p / v + algebraMap F E t)) = b
      rw [hparam, map_add, hp, LinearMap.mem_ker.1 (e t).property, add_zero]
  simpa only [hline] using affineLine_card_inter hd H hH (p / v) v hv

/-- Every projective line meets the norm arc in zero or four points.
The quantifier ranges over every two-dimensional subspace of the
three-dimensional homogeneous coordinate space, including the line at infinity. -/
theorem projectiveLine_card_inter (c : E) (H : AddSubgroup F) (hH : Nat.card H = 4)
    (L : Submodule F (E × F)) (hL : Module.finrank F L = 2) :
    let S := projectiveNormArc c H ∩ linePoints L
    S.ncard = 0 ∨ S.ncard = 4 := by
  have hquot : Module.finrank F ((E × F) ⧸ L) = 1 := by
    have hsum := L.finrank_quotient_add_finrank
    rw [Module.finrank_prod, hd, Module.finrank_self, hL] at hsum
    omega
  let e := LinearEquiv.ofFinrankEq ((E × F) ⧸ L) F (by rw [hquot, Module.finrank_self])
  let ℓ := e.toLinearMap.comp L.mkQ
  have hℓ : LinearMap.ker ℓ = L := by
    ext x
    change e (L.mkQ x) = 0 ↔ x ∈ L
    rw [← map_zero e, e.injective.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hsurj : Function.Surjective ℓ := e.surjective.comp L.mkQ_surjective
  have hne : ℓ ≠ 0 := LinearMap.surjective_iff_ne_zero.1 hsurj
  let f : E →ₗ[F] F := ℓ.comp (LinearMap.inl F E F)
  let a : F := ℓ (0, 1)
  let b := -a - f c
  have hsplit (x : E) : ℓ (x, 1) = f x + a := by
    change ℓ (x, 1) = ℓ (x, 0) + ℓ (0, 1)
    rw [← map_add]
    simp
  let g : E → Projectivization F (E × F) := fun x => affinePoint F (c + x)
  have hpre : g ⁻¹' linePoints L = {x | f x = b} := by
    ext x
    change affinePoint F (c + x) ∈ linePoints L ↔ f x = b
    rw [affinePoint_mem_linePoints, ← hℓ, LinearMap.mem_ker, hsplit, map_add]
    dsimp only [b]
    constructor <;> intro hx <;> linear_combination hx
  have hg : Function.Injective g := affinePoint_injective.comp (add_right_injective c)
  dsimp only
  rw [show projectiveNormArc c H = g '' normArc E H from rfl,
    ← Set.image_inter_preimage, Set.ncard_image_of_injective _ hg, hpre]
  by_cases hf : f = 0
  · have ha : a ≠ 0 := by
      intro ha
      apply hne
      apply LinearMap.ext
      rintro ⟨x, t⟩
      change ℓ (x, t) = 0
      have hdecomp : (x, t) = (x, 0) + t • (0, 1) := by simp
      have hfx : f x = 0 := by simp [hf]
      rw [hdecomp, map_add, map_smul]
      change f x + t • a = 0
      simp [hfx, ha]
    left
    have hempty : {x : E | f x = b} = ∅ := by
      ext x
      simp [b, hf, ha]
    simp [hempty]
  · exact card_normArc_inter_level hd H hH f hf b

/-- Disjointness of the projective norm arcs with centers zero and one is equivalent
to the absolute trace test on the two additive subgroups. -/
theorem disjoint_projectiveNormArcs_iff (H K : AddSubgroup F) :
    Disjoint (projectiveNormArc (0 : E) H) (projectiveNormArc (1 : E) K) ↔
      ∀ h ∈ H, ∀ k ∈ K,
        h + k ≠ (1 : F) ∧ absTrace F (h / (1 + h + k) ^ 2) = 0 := by
  rw [← disjoint_translate_iff hd]
  have hzero : projectiveNormArc (0 : E) H = affinePoint F '' normArc E H := by
    simp [projectiveNormArc]
  have hone : projectiveNormArc (1 : E) K =
      affinePoint F '' ((fun x : E => 1 + x) '' normArc E K) := by
    rw [Set.image_image]
    rfl
  rw [hzero, hone, Set.disjoint_image_iff affinePoint_injective]

end

end HegerNagy

end ProjectiveArcs
