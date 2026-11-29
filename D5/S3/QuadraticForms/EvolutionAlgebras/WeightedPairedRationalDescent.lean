/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Unique root-normalized descent of weighted paired graph lifts. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints

/-!
# Rational descent of weighted paired graph lifts

Along a weak path the normalized phases are products of field weight ratios.
On each nonzero permutation corner the same normalized lift determines the
projected automorphism up to a scalar root of unity in that corner.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent

open PairedDigraphEvolutionAlgebra (pairedPerm)
open PairedDigraphRingPoints (Aut Coordinates rowPerm)
open DiagonalRingMonomial (cornerProjection cornerProjection_val permutationIdempotent)
open WeightedPairedDigraphEvolutionAlgebra
open WeightedPairedDigraphRingPoints

variable {K S V : Type*} [Field K] [CommRing S]
variable {E : V → V → Prop} {w : V → V → K} {m : ℕ}

/-- The weighted equation transports membership in the scalar image across an edge. -/
private theorem range_of_weighted_eq (φ : K →+* S) {k l : K} (hk : k ≠ 0) {x y : S}
    (h : φ k * y = x * φ l) (hx : x ∈ Set.range φ) : y ∈ Set.range φ := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨a * (l / k), ((isUnit_iff_ne_zero.mpr hk).map φ).mul_left_cancel ?_⟩
  calc
    φ k * φ (a * (l / k)) = φ (a * ((l / k) * k)) := by
      rw [map_mul, map_mul, map_mul]
      ring
    _ = φ a * φ l := by rw [div_mul_cancel₀ _ hk, map_mul]
    _ = φ k * y := h.symm

private theorem normalized_parameter_unique (v₀ : V) (hc : ∀ v, Relation.EqvGen E v₀ v)
    (hw : ∀ v u, E v u → w v u ≠ 0) {s t : Parameters E w m}
    (hp : s.perm = t.perm) (hs : s.phase v₀ = 1) (ht : t.phase v₀ = 1) : s = t := by
  obtain ⟨z, hz, _⟩ := phase_fiber v₀ hc
    (fun v u h => isUnit_iff_ne_zero.mpr (hw v u h)) s t hp
  have hz₁ : z = 1 := by simpa [hs, ht] using (hz v₀).symm
  have hphase : s.phase = t.phase := funext fun v => by simpa [hz₁] using hz v
  cases s
  cases t
  simp_all

/-- Dividing by the root phase yields the unique normalized base-field parameter
with the same graph permutation. After base change the original phases are
recovered by multiplying by the original root phase. -/
theorem normalized_lift_descends [Nontrivial S] (φ : K →+* S)
    (v₀ : V) (hc : ∀ v, Relation.EqvGen E v₀ v)
    (hw : ∀ v u, E v u → w v u ≠ 0) (t : Parameters E (fun v u => φ (w v u)) m) :
    ∃! s : Parameters E w m, s.perm = t.perm ∧ s.phase v₀ = 1 ∧
      ∀ v, t.phase v = t.phase v₀ * (mapParameters φ s).phase v := by
  let normalized (v : V) := t.phase v / t.phase v₀
  let value (v : V) : S := (normalized v).val
  have hroot : normalized v₀ = 1 := by simp [normalized]
  have hweight (v u : V) :
      φ (w v u) * value u = value v * φ (w (t.perm.val v) (t.perm.val u)) := by
    change φ (w v u) * ((t.phase u).val.val * (((t.phase v₀).val⁻¹ : Sˣ) : S)) =
      ((t.phase v).val.val * (((t.phase v₀).val⁻¹ : Sˣ) : S)) *
        φ (w (t.perm.val v) (t.perm.val u))
    rw [← mul_assoc, t.weight_mul_phase, mul_right_comm]
  have hreach {v u : V} (h : Relation.EqvGen E v u) :
      value v ∈ Set.range φ ↔ value u ∈ Set.range φ := by
    induction h with
    | rel v u he =>
        have he' : E (t.perm.val v) (t.perm.val u) := (t.perm.property v u).mpr he
        exact ⟨range_of_weighted_eq φ (hw v u he) (hweight v u),
          range_of_weighted_eq φ (hw _ _ he') (by
            simpa only [mul_comm] using (hweight v u).symm)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hbase : value v₀ ∈ Set.range φ := ⟨1, by simp [value, hroot]⟩
  choose c hc' using fun v => (hreach (hc v)).mp hbase
  have hc_ne (v : V) : c v ≠ 0 := by
    intro h
    apply (normalized v).val.ne_zero
    change value v = 0
    rw [← hc' v, h, map_zero]
  let phase (v : V) : rootsOfUnity (m - 1) K :=
    ⟨Units.mk0 (c v) (hc_ne v), (mem_rootsOfUnity' _ _).mpr (φ.injective (by
      change φ (c v ^ (m - 1)) = φ 1
      rw [map_pow, hc', map_one]
      exact (mem_rootsOfUnity' _ _).mp (normalized v).property))⟩
  let s : Parameters E w m := ⟨t.perm, phase, fun v u => φ.injective (by
    change φ (w v u * c u) = φ (c v * w (t.perm.val v) (t.perm.val u))
    simpa only [map_mul, hc'] using hweight v u)⟩
  have hs : s.phase v₀ = 1 := by
    apply rootsOfUnity.coe_injective
    apply φ.injective
    change φ (c v₀) = φ 1
    simp [hc', value, hroot]
  refine ⟨s, ⟨rfl, hs, fun v => ?_⟩, fun t' ht' => ?_⟩
  · have hmap : (mapParameters φ s).phase v = normalized v :=
      rootsOfUnity.coe_injective (hc' v)
    rw [hmap]
    exact (div_eq_iff_eq_mul'.mp rfl)
  · exact normalized_parameter_unique v₀ hc hw ht'.1 ht'.2.1 hs

variable [Fintype V] [DecidableEq V]

/-- Each nonzero permutation corner of an actual weighted automorphism has a
unique normalized base-field lift and a unique scalar root in the corner ring. -/
theorem normalized_corner (φ : K →+* S) (hm : 2 ≤ m)
    (hE : ∀ v, ¬ E v v) (hw : ∀ v u, w v u ≠ 0 ↔ E v u)
    (v₀ : V) (hc : ∀ v, Relation.EqvGen E v₀ v)
    (a : Aut (product (fun v u => φ (w v u)) m)) (p : Equiv.Perm (V ⊕ V))
    (hp : permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p ≠ 0) :
    let h := monomial hm a
    let proj := cornerProjection h.partition p
    let C := (h.partition.idem p).Corner
    ∃! data : Parameters E w m × rootsOfUnity (m - 1) C,
      data.1.phase v₀ = 1 ∧ p = rowPerm E data.1.perm ∧
      ∀ x i, proj (a.val x i) =
        (data.2.val : C) * proj (actionLinear (mapParameters φ data.1) x i) := by
  let h := monomial hm a
  let proj := cornerProjection h.partition p
  let C := (h.partition.idem p).Corner
  let _ : Nontrivial C := nontrivial_of_ne 1 0 (fun he => hp (congrArg Subtype.val he))
  have hunit : UnitWeights E w := fun v u => ⟨
    fun he => isUnit_iff_ne_zero.mpr ((hw v u).mpr he),
    fun he => not_ne_iff.mp (fun hn => he ((hw v u).mp hn))⟩
  obtain ⟨t, ht, haction⟩ := classify_corner hm hE (hunit.map φ) a p hp
  have hnonzero (v u : V) (he : E v u) := (hw v u).mpr he
  obtain ⟨s, ⟨hperm, hs, hphase⟩, _⟩ :=
    normalized_lift_descends (proj.comp φ) v₀ hc hnonzero t
  have hrow : p = rowPerm E s.perm := ht.trans (congrArg (rowPerm E) hperm.symm)
  have htag (i : V ⊕ V) :
      tagPhase t i = t.phase v₀ * tagPhase (mapParameters (proj.comp φ) s) i := by
    cases i <;> exact hphase _
  have hprojected (x : Coordinates S V) (i : V ⊕ V) :
      proj (actionLinear (mapParameters φ s) x (pairedPerm t.perm.val i)) =
        (tagPhase (mapParameters (proj.comp φ) s) i).val.val * proj (x i) := by
    rw [← hperm]
    change proj (actionLinear (mapParameters φ s) x
      (pairedPerm (mapParameters φ s).perm.val i)) = _
    rw [actionLinear_apply, map_mul, mapParameters_tagPhase, mapParameters_tagPhase]
    rfl
  have hfactor (x : Coordinates S V) (j : V ⊕ V) :
      proj (a.val x j) =
        (t.phase v₀).val.val * proj (actionLinear (mapParameters φ s) x j) := by
    obtain ⟨i, rfl⟩ := (pairedPerm t.perm.val).surjective j
    rw [haction, hprojected, htag]
    exact mul_assoc _ _ _
  refine ⟨⟨s, t.phase v₀⟩, ⟨hs, hrow, hfactor⟩, ?_⟩
  rintro ⟨s', z'⟩ ⟨hs', hrow', hfactor'⟩
  have hperm' : s'.perm = s.perm := by
    apply Subtype.ext
    apply Equiv.ext
    intro v
    exact Sum.inl.inj (congrArg (fun σ : Equiv.Perm (V ⊕ V) => σ.symm (.inl v))
      (hrow'.symm.trans hrow))
  have heq : s' = s := normalized_parameter_unique v₀ hc hnonzero hperm' hs' hs
  subst s'
  congr 1
  apply rootsOfUnity.coe_injective
  have he := (hfactor' (fun _ => 1) (pairedPerm t.perm.val (.inl v₀))).symm.trans
    (hfactor (fun _ => 1) (pairedPerm t.perm.val (.inl v₀)))
  rw [hprojected, map_one, mul_one] at he
  have hunitPhase : ((tagPhase (mapParameters (proj.comp φ) s) (.inl v₀)).val : C) = 1 := by
    rw [mapParameters_tagPhase]
    change (proj.comp φ) (s.phase v₀).val.val = 1
    rw [hs]
    exact map_one _
  simpa only [hunitPhase, mul_one] using he

private def corner_aut_assembly (wS : V → V → S) {q : Equiv.Perm (V ⊕ V) → S}
    (hq : CompleteOrthogonalIdempotents q)
    (f : ∀ p, Aut (product (fun v u => cornerProjection hq p (wS v u)) m)) :
    {a : Aut (product wS m) // ∀ p x i,
      cornerProjection hq p (a.val x i) = (f p).val (cornerProjection hq p ∘ x) i} := by
  let e := hq.ringEquivOfComm
  let restrict (x : Coordinates S V) p := cornerProjection hq p ∘ x
  let assemble (x : ∀ p, Coordinates ((hq.idem p).Corner) V) : Coordinates S V :=
    fun i => e.symm (fun p => x p i)
  have restrict_assemble (x : ∀ p, Coordinates ((hq.idem p).Corner) V) (p) :
      restrict (assemble x) p = x p := by
    funext i
    exact congrFun (e.apply_symm_apply (fun p => x p i)) p
  have ext_corners {x y : Coordinates S V} (h : ∀ p, restrict x p = restrict y p) : x = y := by
    funext i
    apply e.injective
    exact funext fun p => congrFun (h p) i
  let F (x : Coordinates S V) := assemble (fun p => (f p).val (restrict x p))
  let B (x : Coordinates S V) := assemble (fun p => (f p).val.symm (restrict x p))
  have hF (x : Coordinates S V) p : restrict (F x) p = (f p).val (restrict x p) :=
    restrict_assemble _ p
  have hB (x : Coordinates S V) p : restrict (B x) p = (f p).val.symm (restrict x p) :=
    restrict_assemble _ p
  let L : Coordinates S V ≃ₗ[S] Coordinates S V :=
    { toFun := F
      invFun := B
      left_inv := fun x => ext_corners fun p => by
        rw [hB, hF, LinearEquiv.symm_apply_apply]
      right_inv := fun x => ext_corners fun p => by
        rw [hF, hB, LinearEquiv.apply_symm_apply]
      map_add' := fun x y => ext_corners fun p => by
        change restrict (F (x + y)) p = restrict (F x + F y) p
        have hadd (u v : Coordinates S V) : restrict (u + v) p = restrict u p + restrict v p :=
          funext fun i => map_add (cornerProjection hq p) (u i) (v i)
        rw [hadd, hF, hF, hF, hadd, map_add]
      map_smul' := fun c x => ext_corners fun p => by
        change restrict (F (c • x)) p = restrict (c • F x) p
        have hsmul (u : Coordinates S V) :
            restrict (c • u) p = cornerProjection hq p c • restrict u p :=
          funext fun i => map_mul (cornerProjection hq p) c (u i)
        rw [hsmul, hF, hF, hsmul, map_smul] }
  refine ⟨⟨L, fun x => ext_corners fun p => ?_⟩, fun p x i => congrFun (hF x p) i⟩
  let μ := product (fun v u => cornerProjection hq p (wS v u)) m
  have hprod (y : Fin m → Coordinates S V) :
      restrict (product wS m y) p = μ (fun j => restrict (y j) p) :=
    funext fun i => product_map (cornerProjection hq p) y i
  change restrict (F (product wS m x)) p = restrict (product wS m (F ∘ x)) p
  rw [hF, hprod, hprod, (f p).property]
  exact congrArg μ (funext fun j => (hF (x j) p).symm)

set_option warn.classDefReducibility false in
/-- A complete permutation partition with a normalized field lift and a corner
root of unity on every nonzero piece reconstructs a unique actual automorphism. -/
def assembleNormalizedPartition (φ : K →+* S) (hm : 2 ≤ m) (v₀ : V)
    {q : Equiv.Perm (V ⊕ V) → S} (hq : CompleteOrthogonalIdempotents q)
    (d : ∀ p, q p ≠ 0 →
      {t : Parameters E w m // t.phase v₀ = 1 ∧ p = rowPerm E t.perm} ×
        rootsOfUnity (m - 1) (hq.idem p).Corner) :
    Unique {a : Aut (product (fun v u => φ (w v u)) m) //
      permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) = q ∧
      ∀ p (hp : q p ≠ 0) x i, cornerProjection hq p (a.val x i) =
        ((d p hp).2.val : (hq.idem p).Corner) *
          cornerProjection hq p (actionLinear (mapParameters φ (d p hp).1.val) x i)} := by
  classical
  let proj := cornerProjection hq
  let twist p (hp : q p ≠ 0) : Parameters E (fun v u => proj p (φ (w v u))) m :=
    let base := mapParameters ((proj p).comp φ) (d p hp).1.val
    let z := (d p hp).2
    ⟨base.perm, fun v => z * base.phase v, fun v u => by
      change proj p (φ (w v u)) * (z.val.val * (base.phase u).val.val) =
        (z.val.val * (base.phase v).val.val) *
          proj p (φ (w (base.perm.val v) (base.perm.val u)))
      rw [mul_left_comm, mul_assoc (z.val.val)]
      exact congrArg (fun r => z.val.val * r) (base.weight_mul_phase v u)⟩
  let f p : Aut (product (fun v u => proj p (φ (w v u))) m) :=
    if hp : q p ≠ 0 then actionAut (by omega) (twist p hp) else 1
  have hfactor p (hp : q p ≠ 0) x j :
      (f p).val (proj p ∘ x) j =
        ((d p hp).2.val : (hq.idem p).Corner) *
          proj p (actionLinear (mapParameters φ (d p hp).1.val) x j) := by
    let t := (d p hp).1.val
    obtain ⟨i, rfl⟩ := (pairedPerm t.perm.val).surjective j
    have hf : f p = actionAut (by omega) (twist p hp) := dite_eq_left hp
    rw [hf]
    change actionLinear (twist p hp) (proj p ∘ x) (pairedPerm (twist p hp).perm.val i) =
      _ * proj p (actionLinear (mapParameters φ t) x (pairedPerm (mapParameters φ t).perm.val i))
    rw [actionLinear_apply, actionLinear_apply, map_mul, mapParameters_tagPhase]
    cases i <;> exact mul_assoc _ _ _
  obtain ⟨a, ha⟩ := corner_aut_assembly (fun v u => φ (w v u)) hq f
  have haction p (hp : q p ≠ 0) x i := (ha p x i).trans (hfactor p hp x i)
  have hpartition : permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) = q := by
    symm
    apply (monomial hm a).unique q hq.complete
    intro p i j hij
    by_cases hp : q p = 0
    · simp [hp]
    let t := (d p hp).1.val
    have he := haction p hp (Pi.single j 1) i
    change proj p (automorphismMatrix a i j) = _ at he
    have hrow : p = rowPerm E t.perm := (d p hp).1.property.2
    change p = (pairedPerm t.perm.val).symm at hrow
    have hmon : actionLinear (mapParameters φ t) (Pi.single j 1) i = 0 := by
      rw [show i = pairedPerm t.perm.val (p i) by rw [hrow, Equiv.apply_symm_apply]]
      change actionLinear (mapParameters φ t) (Pi.single j 1)
        (pairedPerm (mapParameters φ t).perm.val (p i)) = 0
      rw [actionLinear_apply, Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
    rw [hmon, map_zero, mul_zero] at he
    rw [← cornerProjection_val hq]
    exact congrArg Subtype.val he
  refine ⟨⟨a, hpartition, haction⟩, fun b => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext i
  apply hq.ringEquivOfComm.injective
  funext p
  change proj p (b.val.val x i) = proj p (a.val x i)
  by_cases hp : q p ≠ 0
  · exact (b.property.2 p hp x i).trans (haction p hp x i).symm
  · apply Subtype.ext
    rw [cornerProjection_val, cornerProjection_val, not_ne_iff.mp hp, zero_mul, zero_mul]

end D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent
