/- GID: D5/S3/Arith/ResidueRings/MesyanPrimeQuantaleReconstruction
   generality: I
   mirror-B: D5/B/S3/Arith/ResidueRings/MesyanPrimeQuantaleReconstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Lifts multiplicative submodule order isomorphisms to ring equivalences. -/

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import OmegaBuild.Commands

/-!
# Ring reconstruction from submodule order isomorphisms

In rank at least three over a prime field, a submodule order isomorphism lifts to
a linear equivalence. If the order isomorphism preserves the unit line and
ordered submodule products, a normalization of the lift induces the given
order isomorphism and preserves the ring operations.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Pointwise
open Module Submodule

namespace D5.S3.Arith.ResidueRings.MesyanPrimeQuantaleReconstruction

attribute [local instance 100] ZMod.algebra

/-! ## Recovering multiplication from a projective lift -/

private theorem proportional_of_pointwise_span_le
    {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (f g : E →ₗ[K] F)
    (h : ∀ x, g x ∈ Submodule.span K {f x}) :
    ∃ c : K, g = c • f := by
  classical
  have hzero (x : E) (hx : f x = 0) : g x = 0 := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h x)
    simpa [hx] using ha.symm
  by_cases hf : ∃ u, f u ≠ 0
  · obtain ⟨u, hu⟩ := hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h u)
    refine ⟨c, LinearMap.ext fun x => ?_⟩
    change g x = c • f x
    by_cases hx : f x ∈ Submodule.span K {f u}
    · obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hx
      have hg : g (x - d • u) = 0 := hzero _ (by simp [map_sub, map_smul, hd])
      have hg' : g x = d • g u := sub_eq_zero.mp (by simpa only [map_sub, map_smul] using hg)
      rw [hg', ← hc, ← hd, smul_smul, smul_smul, mul_comm d c]
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h x)
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (h (x + u))
      have hsum : a • f x + c • f u = b • f x + b • f u := by
        rw [ha, hc]
        simpa only [map_add, smul_add] using hb.symm
      have hd : (a - b) • f x = (b - c) • f u := calc
        _ = (a • f x + c • f u) - (b • f x + c • f u) := by rw [sub_smul]; abel
        _ = _ := by rw [hsum, sub_smul]; abel
      have hab : a - b = 0 := by
        by_contra hne
        apply hx
        refine Submodule.mem_span_singleton.mpr ⟨(a - b)⁻¹ * (b - c), ?_⟩
        rw [← smul_smul, ← hd, smul_smul, inv_mul_cancel₀ hne, one_smul]
      have hbc : b - c = 0 :=
        (smul_eq_zero.mp (by simpa [hab] using hd.symm)).resolve_right hu
      rw [← ha, sub_eq_zero.mp hab, sub_eq_zero.mp hbc]
  · refine ⟨0, LinearMap.ext fun x => ?_⟩
    have hx : f x = 0 := by
      by_contra hne
      exact hf ⟨x, hne⟩
    simpa using hzero x hx

private theorem eq_of_pointwise_span_eq_of_agree
    {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (f g : E →ₗ[K] F)
    (h : ∀ x, Submodule.span K {g x} = Submodule.span K {f x})
    {u : E} (hu : f u ≠ 0) (he : g u = f u) : g = f := by
  obtain ⟨c, rfl⟩ := proportional_of_pointwise_span_le f g
    (fun x => h x ▸ Submodule.mem_span_singleton_self (R := K) (g x))
  change c • f u = f u at he
  have hz : (c - 1) • f u = 0 := by rw [sub_smul, one_smul, he, sub_self]
  have hc : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hu)
  rw [hc, one_smul]

private theorem normalize_linear_equiv_at_point
    {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (e : E ≃ₗ[K] F)
    {u : E} {v : F}
    (h : e u ∈ Submodule.span K {v}) (he : e u ≠ 0) :
    ∃ f : E ≃ₗ[K] F, f u = v ∧
      ∀ x, Submodule.span K {f x} = Submodule.span K {e x} := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have ha0 : a ≠ 0 := by
    intro h0
    exact he (by simpa [h0] using ha.symm)
  let f := e.trans (LinearEquiv.smulOfNeZero K F a⁻¹ (inv_ne_zero ha0))
  have hf (x : E) : f x = a⁻¹ • e x := rfl
  refine ⟨f, ?_, fun x => ?_⟩
  · rw [hf, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  · rw [hf, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero ha0))]

section Rings

variable {p : ℕ} [Fact p.Prime] {R S : Type*}
  [Ring R] [Ring S] [CharP R p] [CharP S p] [Nontrivial R]

private theorem normalize_ring_one (e : R ≃ₗ[ZMod p] S)
    (h : Submodule.span (ZMod p) {e 1} = Submodule.span (ZMod p) {(1 : S)}) :
    ∃ f : R ≃ₗ[ZMod p] S, f 1 = 1 ∧
      ∀ x, Submodule.span (ZMod p) {f x} = Submodule.span (ZMod p) {e x} := by
  exact normalize_linear_equiv_at_point e
    (h ▸ Submodule.mem_span_singleton_self (R := ZMod p) (e 1))
    (fun h0 => one_ne_zero (e.injective (h0.trans (map_zero e).symm)))

omit [Nontrivial R] in
/-- The exact multiplicativity step once there is a linear lift of the point map. -/
private theorem ringEquiv_of_normalized_pointwise_product
    (f : R ≃ₗ[ZMod p] S) (hOne : f 1 = 1)
    (hPoint : ∀ x y : R, Submodule.span (ZMod p) {f (x * y)} =
      Submodule.span (ZMod p) {f x * f y}) :
    ∃ e : R ≃+* S, ∀ x, e x = f x := by
  have hMul (x y : R) : f (x * y) = f x * f y := by
    let g := f.toLinearMap.comp (LinearMap.mulLeft (ZMod p) x)
    let h := (LinearMap.mulLeft (ZMod p) (f x)).comp f.toLinearMap
    by_cases hx : x = 0
    · simp [hx]
    · have h₀ : h 1 ≠ 0 := by
        change f x * f 1 ≠ 0
        rw [hOne, mul_one]
        exact fun h0 => hx (f.injective (h0.trans (map_zero f).symm))
      have h₁ : g 1 = h 1 := by
        change f (x * 1) = f x * f 1
        simp [hOne]
      have he : g = h := eq_of_pointwise_span_eq_of_agree h g (hPoint x) h₀ h₁
      exact DFunLike.congr_fun he y
  exact ⟨{ f.toAddEquiv with map_mul' := hMul }, fun _ => rfl⟩

/-- Before normalizing, pointwise products are transported by span, including at zero. -/
private theorem ringEquiv_of_pointwise_linear_lift
    (e : R ≃ₗ[ZMod p] S)
    (hOne : Submodule.span (ZMod p) {e 1} = Submodule.span (ZMod p) {(1 : S)})
    (hPoint : ∀ x y : R, Submodule.span (ZMod p) {e (x * y)} =
      Submodule.span (ZMod p) {e x * e y}) :
    ∃ f : R ≃+* S, ∀ x, Submodule.span (ZMod p) {f x} =
      Submodule.span (ZMod p) {e x} := by
  obtain ⟨f, hf, hspan⟩ := normalize_ring_one e hOne
  have hMultiply (x y : R) : Submodule.span (ZMod p) {f (x * y)} =
      Submodule.span (ZMod p) {f x * f y} := by
    rw [hspan, hPoint]
    apply le_antisymm
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
        ((hspan x).symm ▸ Submodule.mem_span_singleton_self (R := ZMod p) (e x))
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
        ((hspan y).symm ▸ Submodule.mem_span_singleton_self (R := ZMod p) (e y))
      exact Submodule.mem_span_singleton.mpr ⟨a * b, by
        rw [← ha, ← hb, smul_mul_smul_comm]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
        (hspan x ▸ Submodule.mem_span_singleton_self (R := ZMod p) (f x))
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
        (hspan y ▸ Submodule.mem_span_singleton_self (R := ZMod p) (f y))
      exact Submodule.mem_span_singleton.mpr ⟨a * b, by
        rw [← ha, ← hb, smul_mul_smul_comm]⟩
  obtain ⟨g, hg⟩ := ringEquiv_of_normalized_pointwise_product f hf hMultiply
  exact ⟨g, fun x => by rw [hg, hspan]⟩

end Rings

/-! ## Lifting the submodule order isomorphism -/

namespace AffineChart

section Chart

variable {K : Type*} [Field K]
variable {H J : Type*} [AddCommGroup H] [Module K H] [AddCommGroup J] [Module K J]

private abbrev point (x : H) : Submodule K (K × H) :=
  span K {(1, x)}

private abbrev direction (v : H) : Submodule K (K × H) :=
  span K {(0, v)}

private abbrev horizon (K : Type*) [Field K] (H : Type*) [AddCommGroup H] [Module K H] :
    Submodule K (K × H) :=
  (LinearMap.fst K K H).ker

private theorem point_injective :
    Function.Injective (point (K := K) (H := H)) := by
  intro x y h
  have hm : ((1 : K), x) ∈ point y := h ▸ mem_span_singleton_self ((1 : K), x)
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
  have hc1 : c = 1 := by simpa using congrArg Prod.fst hc
  simpa [hc1] using (congrArg Prod.snd hc).symm

private theorem point_spec (x : H) :
    IsAtom (point (K := K) x) ∧ ¬point x ≤ horizon K H := by
  constructor
  · apply Submodule.isAtom_iff_finrank_eq_one.mpr (finrank_span_singleton ?_)
    simp
  · rw [span_singleton_le_iff_mem]
    change ¬(1 : K) = 0
    exact one_ne_zero

private theorem exists_point {P : Submodule K (K × H)} (hP : IsAtom P)
    (horizon_free : ¬P ≤ horizon K H) : ∃ x : H, point x = P := by
  obtain ⟨⟨a, x⟩, hx, ha⟩ := IsConcreteLE.not_le_iff_exists.mp horizon_free
  change ¬a = 0 at ha
  have hnormalize : a⁻¹ • (a, x) = ((1 : K), a⁻¹ • x) := by
    ext
    · change a⁻¹ * a = 1
      exact inv_mul_cancel₀ ha
    · rfl
  have hle : point (a⁻¹ • x) ≤ P := by
    rw [span_singleton_le_iff_mem, ← hnormalize]
    exact P.smul_mem _ hx
  exact ⟨_, (hP.le_iff_eq (by simp [point])).mp hle⟩

private noncomputable def chart (K : Type*) [Field K] (H : Type*) [AddCommGroup H]
    [Module K H] :
    H ≃ {P : Submodule K (K × H) // IsAtom P ∧ ¬P ≤ horizon K H} :=
  Equiv.ofBijective (fun x => ⟨point x, point_spec x⟩) ⟨
    fun _ _ h => point_injective (congrArg Subtype.val h),
    fun ⟨_P, hAtom, hHorizon⟩ =>
      let ⟨x, hx⟩ := exists_point hAtom hHorizon
      ⟨x, Subtype.ext hx⟩⟩

variable (φ : Submodule K (K × H) ≃o Submodule K (K × J))
    (hHorizon : φ (horizon K H) = horizon K J)

private noncomputable def chartMap : H ≃ J :=
  ((chart K H).trans (φ.toEquiv.subtypeEquiv fun P => by
    change IsAtom P ∧ ¬P ≤ horizon K H ↔ IsAtom (φ P) ∧ ¬φ P ≤ horizon K J
    rw [← hHorizon, φ.le_iff_le, φ.isAtom_iff])).trans (chart K J).symm

private theorem map_point (x : H) : φ (point x) = point (chartMap φ hHorizon x) := by
  change φ (point x) = ((chart K J) (chartMap φ hHorizon x)).val
  simp [chartMap]
  rfl

private theorem mem_point_sup_direction (a : K) (x z v : H) :
    (a, z) ∈ point x ⊔ direction v ↔ z - a • x ∈ span K {v} := by
  rw [← span_insert, mem_span_pair, mem_span_singleton]
  constructor
  · rintro ⟨b, c, h⟩
    have hb : b = a := by simpa using congrArg Prod.fst h
    have hs : b • x + c • v = z := congrArg Prod.snd h
    exact ⟨c, eq_sub_of_add_eq (by simpa [hb, add_comm] using hs)⟩
  · rintro ⟨c, hc⟩
    refine ⟨a, c, Prod.ext ?_ ?_⟩
    · change a * 1 + c * 0 = a
      simp
    · change a • x + c • v = z
      simp [hc]

private theorem point_le_parallel_iff (x z v : H) :
    point (K := K) z ≤ point x ⊔ direction v ↔ z - x ∈ span K {v} := by
  rw [span_singleton_le_iff_mem, mem_point_sup_direction, one_smul]

private theorem point_sup_point (x y : H) :
    point (K := K) x ⊔ point y = point x ⊔ direction (y - x) := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    exact (point_le_parallel_iff x y (y - x)).mpr (mem_span_singleton_self _)
  · refine sup_le le_sup_left ?_
    rw [span_singleton_le_iff_mem]
    have h := (point (K := K) x ⊔ point y).sub_mem
      ((le_sup_right : point y ≤ point x ⊔ point y) (mem_span_singleton_self ((1 : K), y)))
      ((le_sup_left : point x ≤ point x ⊔ point y) (mem_span_singleton_self ((1 : K), x)))
    change ((1 - 1 : K), y - x) ∈ point x ⊔ point y at h
    simpa only [sub_self] using h

private theorem mem_direction (a : K) (z v : H) :
    (a, z) ∈ direction v ↔ a = 0 ∧ z ∈ span K {v} := by
  change (a, z) ∈ span K {((0 : K), v)} ↔ _
  rw [mem_span_singleton, mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨by simpa using (congrArg Prod.fst hc).symm, c, congrArg Prod.snd hc⟩
  · rintro ⟨rfl, c, hc⟩
    exact ⟨c, Prod.ext (mul_zero c) hc⟩

/-- The meet with the horizon retains the displacement ray, also when the endpoints coincide. -/
private theorem direction_eq_inf (x y : H) :
    (point (K := K) x ⊔ point y) ⊓ horizon K H = direction (y - x) := by
  rw [point_sup_point]
  ext ⟨a, z⟩
  rw [mem_inf, mem_point_sup_direction, mem_direction]
  change z - a • x ∈ span K {y - x} ∧ a = 0 ↔ a = 0 ∧ z ∈ span K {y - x}
  constructor
  · rintro ⟨hz, rfl⟩
    exact ⟨rfl, by simpa only [zero_smul, sub_zero] using hz⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨by simpa only [zero_smul, sub_zero] using hz, rfl⟩

private theorem map_direction_of_difference (x y : H) :
    φ (direction (y - x)) = direction (chartMap φ hHorizon y - chartMap φ hHorizon x) := by
  rw [← direction_eq_inf, φ.map_inf, φ.map_sup, hHorizon, map_point φ hHorizon,
    map_point φ hHorizon, direction_eq_inf]

private theorem chartMap_zero (hOrigin : φ (point (0 : H)) = point (0 : J)) :
    chartMap φ hHorizon 0 = 0 :=
  point_injective ((map_point φ hHorizon 0).symm.trans hOrigin)

private theorem map_direction (hOrigin : φ (point (0 : H)) = point (0 : J)) (v : H) :
    φ (direction v) = direction (chartMap φ hHorizon v) := by
  simpa only [chartMap_zero φ hHorizon hOrigin, sub_zero] using
    map_direction_of_difference φ hHorizon 0 v

private theorem direction_disjoint_iff (x y : H) :
    Disjoint (direction (K := K) x) (direction y) ↔ Disjoint (span K {x}) (span K {y}) := by
  simp only [disjoint_iff_inf_le]
  constructor
  · intro h v hv
    have hz := h (x := ((0 : K), v))
      ⟨(mem_direction 0 v x).mpr ⟨rfl, hv.1⟩, (mem_direction 0 v y).mpr ⟨rfl, hv.2⟩⟩
    exact (mem_bot K).mpr (congrArg Prod.snd ((mem_bot K).mp hz))
  · rintro h ⟨a, v⟩ hv
    obtain ⟨rfl, hx⟩ := (mem_direction a v x).mp hv.1
    have hz := (mem_bot K).mp (h (x := v) ⟨hx, (mem_direction 0 v y).mp hv.2 |>.2⟩)
    exact (mem_bot K).mpr (Prod.ext rfl hz)

private theorem chartMap_add_of_disjoint
    (hOrigin : φ (point (0 : H)) = point (0 : J)) (x y : H)
    (hxy : Disjoint (span K {x}) (span K {y})) :
    chartMap φ hHorizon (x + y) = chartMap φ hHorizon x + chartMap φ hHorizon y := by
  let g := chartMap φ hHorizon
  have hD : Disjoint (span K {g x}) (span K {g y}) := by
    apply (direction_disjoint_iff (g x) (g y)).mp
    rw [← map_direction φ hHorizon hOrigin, ← map_direction φ hHorizon hOrigin]
    exact ((direction_disjoint_iff x y).mpr hxy).map_orderIso φ
  have hdiff (a b : H) : g b - g a ∈ span K {g (b - a)} := by
    have he := (map_direction φ hHorizon hOrigin (b - a)).symm.trans
      (map_direction_of_difference φ hHorizon a b)
    have hm : ((0 : K), g b - g a) ∈ direction (g (b - a)) :=
      he.symm ▸ mem_span_singleton_self ((0 : K), g b - g a)
    exact ((mem_direction 0 _ _).mp hm).2
  have hy : g (x + y) - g x ∈ span K {g y} := by
    simpa only [add_sub_cancel_left] using hdiff x (x + y)
  have hx : g (x + y) - g y ∈ span K {g x} := by
    simpa only [add_sub_cancel_right] using hdiff y (x + y)
  -- Subtract the candidate fourth corner. The residual belongs to both direction lines.
  have hsum : g (x + y) - (g x + g y) = g (x + y) - g x - g y := by abel
  have hsum' : g (x + y) - (g x + g y) = g (x + y) - g y - g x := by abel
  have hd := (disjoint_iff_inf_le.mp hD)
    (x := g (x + y) - (g x + g y)) ⟨hsum' ▸ (span K {g x}).sub_mem hx
      (mem_span_singleton_self _), hsum ▸ (span K {g y}).sub_mem hy
      (mem_span_singleton_self _)⟩
  exact sub_eq_zero.mp ((mem_bot K).mp hd)

private theorem chartMap_add
    (hOrigin : φ (point (0 : H)) = point (0 : J))
    (hRank : 1 < Module.rank K H) (x y : H) :
    chartMap φ hHorizon (x + y) = chartMap φ hHorizon x + chartMap φ hHorizon y := by
  let g := chartMap φ hHorizon
  by_cases hy : y ∈ span K {x}
  · have hz : ∃ z : H, z ∉ span K {x} := by
      by_contra! hall
      exact (not_le_of_gt hRank) (rank_le_one_iff.mpr
        ⟨x, fun v => mem_span_singleton.mp (hall v)⟩)
    obtain ⟨z, hz⟩ := hz
    -- Translate the dependent pair by a vector outside the shared line.
    have add_z (w : H) (hw : w ∈ span K {x}) : g (w + z) = g w + g z :=
      chartMap_add_of_disjoint φ hHorizon hOrigin w z
        (disjoint_span_singleton_of_notMem (fun hz' => hz ((span_singleton_le_iff_mem _ _).mpr
          hw hz')))
    have hyz : y + z ∉ span K {x} := by
      intro hyz
      exact hz (((span K {x}).add_mem_iff_right hy).mp hyz)
    have hxyz : g (x + (y + z)) = g x + g (y + z) :=
      chartMap_add_of_disjoint φ hHorizon hOrigin x (y + z)
        (disjoint_span_singleton_of_notMem hyz)
    apply add_right_cancel (b := g z)
    calc
      g (x + y) + g z = g (x + y + z) :=
        (add_z (x + y) ((span K {x}).add_mem (mem_span_singleton_self x) hy)).symm
      _ = g (x + (y + z)) := by rw [add_assoc]
      _ = g x + (g y + g z) := by rw [hxyz, add_z y hy]
      _ = g x + g y + g z := (add_assoc _ _ _).symm
  · exact chartMap_add_of_disjoint φ hHorizon hOrigin x y
      (disjoint_span_singleton_of_notMem hy)

end Chart
section PrimeField

variable {p : ℕ} [Fact p.Prime]
variable {H J : Type*} [AddCommGroup H] [Module (ZMod p) H]
  [AddCommGroup J] [Module (ZMod p) J]

private noncomputable def chartLinearEquiv
    (φ : Submodule (ZMod p) (ZMod p × H) ≃o Submodule (ZMod p) (ZMod p × J))
    (hHorizon : φ (horizon (ZMod p) H) = horizon (ZMod p) J)
    (hOrigin : φ (point (0 : H)) = point (0 : J))
    (hRank : 1 < Module.rank (ZMod p) H) : H ≃ₗ[ZMod p] J := by
  let g := chartMap φ hHorizon
  let a : H →+ J :=
    { toFun := g
      map_zero' := chartMap_zero φ hHorizon hOrigin
      map_add' := chartMap_add φ hHorizon hOrigin hRank }
  exact LinearEquiv.ofBijective
    { toFun := a
      map_add' := a.map_add
      map_smul' := by
        intro c x
        obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective (n := p) c
        change a ((n : ZMod p) • x) = (n : ZMod p) • a x
        rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul] }
    g.bijective

/-- In split coordinates, the linear lift uses the identity on the first coordinate. -/
private theorem lift_product
    (φ : Submodule (ZMod p) (ZMod p × H) ≃o Submodule (ZMod p) (ZMod p × J))
    (hHorizon : φ (horizon (ZMod p) H) = horizon (ZMod p) J)
    (hOrigin : φ (point (0 : H)) = point (0 : J))
    (hRank : 1 < Module.rank (ZMod p) H) :
    ∃ e : (ZMod p × H) ≃ₗ[ZMod p] (ZMod p × J),
      ∀ x, φ (span (ZMod p) {x}) = span (ZMod p) {e x} := by
  let l := chartLinearEquiv φ hHorizon hOrigin hRank
  let e := (LinearEquiv.refl (ZMod p) (ZMod p)).prodCongr l
  refine ⟨e, fun ⟨a, x⟩ => ?_⟩
  by_cases ha : a = 0
  · subst a
    exact map_direction φ hHorizon hOrigin x
  · have hnormal : a • ((1 : ZMod p), a⁻¹ • x) = (a, x) := by
      ext
      · change a * 1 = a
        exact mul_one a
      · change a • (a⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
    rw [← hnormal, e.map_smul, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha),
      span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha)]
    exact map_point φ hHorizon (a⁻¹ • x)

end PrimeField

section Complement

variable {K : Type*} [Field K] {V W : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private noncomputable def fromChart (v : V) (hv : v ≠ 0) (H : Submodule K V)
    (hH : IsCompl (span K {v}) H) : (K × H) ≃ₗ[K] V :=
  ((LinearEquiv.toSpanNonzeroSingleton K V v hv).prodCongr (LinearEquiv.refl K H)).trans
    (Submodule.prodEquivOfIsCompl _ _ hH)

private theorem fromChart_apply (v : V) (hv : v ≠ 0) (H : Submodule K V)
    (hH : IsCompl (span K {v}) H) (a : K) (x : H) :
    fromChart v hv H hH (a, x) = a • v + (x : V) := rfl

private theorem map_ray (e : V ≃ₗ[K] W) (x : V) :
    orderIsoMapComap e (span K {x}) = span K {e x} := by
  change map e.toLinearMap (span K {x}) = _
  rw [map_span, Set.image_singleton]
  rfl

private theorem fromChart_horizon (v : V) (hv : v ≠ 0) (H : Submodule K V)
    (hH : IsCompl (span K {v}) H) :
    orderIsoMapComap (fromChart v hv H hH) (horizon K H) = H := by
  change map (fromChart v hv H hH).toLinearMap (horizon K H) = H
  ext z
  constructor
  · rintro ⟨⟨a, x⟩, ha, rfl⟩
    change a = 0 at ha
    subst a
    simp [fromChart_apply]
  · intro hz
    exact ⟨(0, ⟨z, hz⟩), rfl, by simp [fromChart_apply]⟩

private theorem fromChart_origin (v : V) (hv : v ≠ 0) (H : Submodule K V)
    (hH : IsCompl (span K {v}) H) :
    orderIsoMapComap (fromChart v hv H hH) (point (0 : H)) = span K {v} := by
  rw [map_ray]
  simp [fromChart_apply]

private theorem complement_rank (v : V) (hv : v ≠ 0) (H : Submodule K V)
    (hH : IsCompl (span K {v}) H) (hRank : 3 ≤ Module.rank K V) :
    1 < Module.rank K H := by
  by_contra! h
  have hr := (Submodule.prodEquivOfIsCompl _ _ hH).rank_eq
  have hLine : Module.rank K (span K {v}) = 1 :=
    rank_eq_one_iff_finrank_eq_one.mpr (finrank_span_singleton hv)
  rw [rank_prod', hLine] at hr
  have h₂ : Module.rank K V ≤ 2 := calc
    Module.rank K V = 1 + Module.rank K H := hr.symm
    _ ≤ 1 + 1 := add_le_add_right h 1
    _ = 2 := by norm_num
  exact (not_le_of_gt (by norm_num : (2 : Cardinal) < 3)) (hRank.trans h₂)

end Complement

/-- A rank-at-least-three prime-field submodule order isomorphism lifts on every singleton span. -/
private theorem lift {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (hRank : 3 ≤ Module.rank (ZMod p) V) (v : V) (hv : v ≠ 0)
    (φ : Submodule (ZMod p) V ≃o Submodule (ZMod p) W) :
    ∃ e : V ≃ₗ[ZMod p] W, ∀ x, φ (span (ZMod p) {x}) = span (ZMod p) {e x} := by
  let K := ZMod p
  have hvAtom : IsAtom (span K {v}) :=
    isAtom_iff_finrank_eq_one.mpr (finrank_span_singleton hv)
  have hwAtom : IsAtom (φ (span K {v})) := (φ.isAtom_iff _).mpr hvAtom
  obtain ⟨w, hwMem, hw⟩ := exists_mem_ne_zero_of_ne_bot hwAtom.ne_bot
  have hwSpan : span K {w} = φ (span K {v}) :=
    (hwAtom.le_iff_eq (fun h => hw (span_singleton_eq_bot.mp h))).mp
      ((span_singleton_le_iff_mem _ _).mpr hwMem)
  obtain ⟨H, hH⟩ := (span K {v}).exists_isCompl
  have hW : IsCompl (span K {w}) (φ H) := hwSpan.symm ▸ φ.isCompl hH
  let u := fromChart v hv H hH
  let t := fromChart w hw (φ H) hW
  let U := orderIsoMapComap u
  let T := orderIsoMapComap t
  let θ := (U.trans φ).trans T.symm
  have hHorizon : θ (horizon K H) = horizon K (φ H) := by
    apply T.injective
    change T (T.symm (φ (U (horizon K H)))) = T (horizon K (φ H))
    rw [T.apply_symm_apply, fromChart_horizon v hv H hH, fromChart_horizon w hw (φ H) hW]
  have hOrigin : θ (point (0 : H)) = point (0 : φ H) := by
    apply T.injective
    change T (T.symm (φ (U (point (0 : H))))) = T (point (0 : φ H))
    rw [T.apply_symm_apply, fromChart_origin v hv H hH, fromChart_origin w hw (φ H) hW, hwSpan]
  obtain ⟨e, he⟩ := lift_product θ hHorizon hOrigin (complement_rank v hv H hH hRank)
  refine ⟨(u.symm.trans e).trans t, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := u.surjective x
  change φ (span K {u y}) = span K {t (e (u.symm (u y)))}
  rw [u.symm_apply_apply, ← map_ray u, ← map_ray t, ← he]
  exact (T.apply_symm_apply _).symm

end AffineChart

section Rings

variable {p : ℕ} [Fact p.Prime] {R S : Type*}
  [Ring R] [Ring S] [CharP R p] [CharP S p]

/-- At rank at least three, a multiplicative submodule order isomorphism that
preserves the unit line is induced by a ring equivalence. -/
theorem ringEquiv_of_submodule_iso
    (hRank : 3 ≤ Module.rank (ZMod p) R)
    (φ : Submodule (ZMod p) R ≃o Submodule (ZMod p) S)
    (hOne : φ (Submodule.span (ZMod p) {(1 : R)}) = Submodule.span (ZMod p) {(1 : S)})
    (hMul : ∀ P Q, φ (P * Q) = φ P * φ Q) :
    ∃ g : R ≃+* S,
      ∀ P, φ P = P.map (g.toAddMonoidHom.toZModLinearMap p) := by
  letI : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  obtain ⟨e, hLift⟩ := AffineChart.lift hRank (1 : R) one_ne_zero φ
  have hPoint (x y : R) : Submodule.span (ZMod p) {e (x * y)} =
      Submodule.span (ZMod p) {e x * e y} := calc
    _ = φ (Submodule.span (ZMod p) {x * y}) := (hLift _).symm
    _ = φ (Submodule.span (ZMod p) {x} * Submodule.span (ZMod p) {y}) := by
      rw [Submodule.span_mul_span, Set.singleton_mul_singleton]
    _ = Submodule.span (ZMod p) {e x} * Submodule.span (ZMod p) {e y} := by
      rw [hMul, hLift, hLift]
    _ = _ := by rw [Submodule.span_mul_span, Set.singleton_mul_singleton]
  obtain ⟨g, hg⟩ := ringEquiv_of_pointwise_linear_lift e ((hLift 1).symm.trans hOne) hPoint
  refine ⟨g, fun P => SetLike.ext fun z => ?_⟩
  obtain ⟨x, rfl⟩ := g.surjective z
  have hm : g x ∈ P.map (g.toAddMonoidHom.toZModLinearMap p) ↔ x ∈ P := by
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hey⟩
      exact (g.injective hey) ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  calc
    g x ∈ φ P ↔ Submodule.span (ZMod p) {g x} ≤ φ P :=
      (Submodule.span_singleton_le_iff_mem ..).symm
    _ ↔ Submodule.span (ZMod p) {x} ≤ P := by rw [hg, ← hLift, φ.le_iff_le]
    _ ↔ _ := (Submodule.span_singleton_le_iff_mem ..).trans hm.symm

end Rings

end D5.S3.Arith.ResidueRings.MesyanPrimeQuantaleReconstruction
