/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: The normalized section and scalar cocycle of weighted paired automorphisms. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent

/-!
# The normalized section of weighted paired automorphisms

The field image in the graph automorphism group indexes the nonzero permutation
corners over every coefficient algebra. The normalized phases determine the
central extension through evaluation at the image of the root.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedNormalizedAutomorphismCocycle

open PairedDigraphEvolutionAlgebra (GraphAut pairedPerm)
open PairedDigraphRingPoints (Aut rowPerm)
open DiagonalRingMonomial (cornerProjection cornerProjection_val permutationIdempotent)
open WeightedPairedDigraphEvolutionAlgebra
open WeightedPairedDigraphRingPoints
open WeightedPairedRationalDescent

variable {K S V : Type*}
variable {E : V → V → Prop} {w : V → V → K} {m : ℕ}

private abbrev Phase (K : Type*) [CommRing K] (m : ℕ) := rootsOfUnity (m - 1) K

section ParameterGroup

variable [CommRing K]

private theorem parameter_ext {t s : Parameters E w m}
    (hp : t.perm = s.perm) (ha : t.phase = s.phase) : t = s := by
  cases t
  cases s
  cases hp
  cases ha
  rfl

private def scalarParameter (z : Phase K m) : Parameters E w m :=
  ⟨1, fun _ => z, fun v u => mul_comm (w v u) (z.val : K)⟩

private def compose (t s : Parameters E w m) : Parameters E w m :=
  ⟨t.perm * s.perm, fun v => t.phase (s.perm.val v) * s.phase v, fun v u => by
    change w v u * ((t.phase (s.perm.val u)).val.val * (s.phase u).val.val) =
      ((t.phase (s.perm.val v)).val.val * (s.phase v).val.val) *
        w (t.perm.val (s.perm.val v)) (t.perm.val (s.perm.val u))
    rw [mul_left_comm, s.weight_mul_phase, ← mul_assoc,
      mul_comm ((t.phase (s.perm.val u)).val : K), mul_assoc,
      mul_comm ((t.phase (s.perm.val u)).val : K), t.weight_mul_phase]
    ring⟩

private def inverse (t : Parameters E w m) : Parameters E w m :=
  ⟨t.perm⁻¹, fun v => (t.phase (t.perm.val.symm v))⁻¹, fun v u => by
    let a := (t.phase (t.perm.val.symm v)).val
    let b := (t.phase (t.perm.val.symm u)).val
    change w v u * ((b⁻¹ : Kˣ) : K) = ((a⁻¹ : Kˣ) : K) *
      w (t.perm.val.symm v) (t.perm.val.symm u)
    apply (a.isUnit.mul b.isUnit).mul_left_cancel
    have h := t.weight_mul_phase (t.perm.val.symm v) (t.perm.val.symm u)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    change w _ _ * (b : K) = (a : K) * w v u at h
    calc
      (a.val * b.val) * (w v u * (b⁻¹ : Kˣ).val) = a.val * w v u := by
        calc
          _ = a.val * w v u * (b.val * (b⁻¹ : Kˣ).val) := by ring
          _ = _ := by rw [Units.mul_inv, mul_one]
      _ = w (t.perm.val.symm v) (t.perm.val.symm u) * b.val := h.symm
      _ = (a.val * b.val) * ((a⁻¹ : Kˣ).val *
          w (t.perm.val.symm v) (t.perm.val.symm u)) := by
        calc
          _ = (a.val * (a⁻¹ : Kˣ).val) *
              (w (t.perm.val.symm v) (t.perm.val.symm u) * b.val) := by
            rw [Units.mul_inv, one_mul]
          _ = _ := by ring⟩

/-- The group of admissible weighted parameters, with composition in action order. -/
scoped instance parametersGroup : Group (Parameters E w m) where
  one := scalarParameter 1
  mul := compose
  inv := inverse
  mul_assoc t s r := parameter_ext (mul_assoc ..) (funext fun v => mul_assoc ..)
  one_mul t := parameter_ext (one_mul _) (funext fun v => one_mul _)
  mul_one t := parameter_ext (mul_one _) (funext fun v => mul_one _)
  inv_mul_cancel t := parameter_ext (inv_mul_cancel _) (funext fun v => by
    change (t.phase (t.perm.val.symm (t.perm.val v)))⁻¹ * t.phase v = 1
    rw [Equiv.symm_apply_apply, inv_mul_cancel])

private def permHom : Parameters E w m →* GraphAut E where
  toFun := Parameters.perm
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Graph automorphisms that possess an admissible lift over the base field. -/
def liftable (E : V → V → Prop) (w : V → V → K) (m : ℕ) : Subgroup (GraphAut E) :=
  (permHom (w := w) (m := m) (E := E)).range

/-- The permutation of an admissible parameter, with codomain restricted to its image. -/
def liftableQuotient : Parameters E w m →* liftable E w m :=
  permHom.rangeRestrict

/-- A constant root-of-unity phase on the identity permutation. -/
def scalar : Phase K m →* Parameters E w m where
  toFun := scalarParameter
  map_one' := rfl
  map_mul' _ _ := parameter_ext rfl (funext fun _ => by
    change _ = _ * _
    rfl)

private def parameterAction [Fintype V] : GroupAction (Parameters E w m) E w m :=
  ⟨permHom, Parameters.phase, Parameters.weight_mul_phase, fun _ _ _ => rfl⟩

/-- Apply a coefficient homomorphism to a scalar root of unity. -/
def mapRoot [CommRing S] (φ : K →+* S) : Phase K m →* Phase S m where
  toFun z := ⟨Units.map φ.toMonoidHom z.val, map_rootsOfUnity
    (Units.map φ.toMonoidHom) _ ⟨z.val, z.property, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

end ParameterGroup

variable [Field K] [CommRing S]
variable (v₀ : V) (hc : ∀ v, Relation.EqvGen E v₀ v)
variable (hw : ∀ v u, E v u → w v u ≠ 0)

include hc hw in
private theorem exists_normalized (q : liftable E w m) :
    ∃! t : Parameters E w m, t.perm = q.val ∧ t.phase v₀ = 1 := by
  obtain ⟨s, hs⟩ := q.property
  have hs' : s.perm = q.val := hs
  obtain ⟨t, ⟨ht, hn, _⟩, _⟩ := normalized_lift_descends (RingHom.id K) v₀ hc hw s
  refine ⟨t, ⟨ht.trans hs', hn⟩, fun r hr => ?_⟩
  obtain ⟨z, hz, _⟩ := phase_fiber v₀ hc
    (fun v u h => isUnit_iff_ne_zero.mpr (hw v u h)) r t (hr.1.trans (ht.trans hs').symm)
  have hz₁ : z = 1 := by simpa [hr.2, hn] using (hz v₀).symm
  exact parameter_ext (hr.1.trans (ht.trans hs').symm) (funext fun v => by
    simpa [hz₁] using hz v)

/-- The unique lift with phase one at the chosen root. -/
def normalizedSection (q : liftable E w m) : Parameters E w m :=
  (exists_normalized v₀ hc hw q).exists.choose

private theorem section_spec (q : liftable E w m) :
    (normalizedSection v₀ hc hw q).perm = q.val ∧
      (normalizedSection v₀ hc hw q).phase v₀ = 1 :=
  (exists_normalized v₀ hc hw q).exists.choose_spec

private theorem section_unique (q : liftable E w m) {s : Parameters E w m}
    (hp : s.perm = q.val) (hn : s.phase v₀ = 1) :
    s = normalizedSection v₀ hc hw q :=
  (exists_normalized v₀ hc hw q).unique ⟨hp, hn⟩ (section_spec v₀ hc hw q)

private theorem section_one : normalizedSection (m := m) v₀ hc hw 1 = 1 :=
  (section_unique v₀ hc hw (1 : liftable E w m) (s := 1) rfl rfl).symm

/-- The scalar multiplier in the product of two normalized lifts. -/
def multiplier (q r : liftable E w m) : Phase K m :=
  (normalizedSection v₀ hc hw q).phase (r.val.val v₀)

private theorem fiber_factor (t : Parameters E w m) :
    t = scalar (t.phase v₀) * normalizedSection v₀ hc hw (liftableQuotient t) := by
  let s := normalizedSection v₀ hc hw (liftableQuotient t)
  have hs := section_spec v₀ hc hw (liftableQuotient t)
  have hp : s.perm = t.perm := hs.1
  obtain ⟨z, hz, _⟩ := phase_fiber v₀ hc
    (fun v u h => isUnit_iff_ne_zero.mpr (hw v u h)) t s hp.symm
  have hroot : s.phase v₀ = 1 := hs.2
  have hz₀ : z = t.phase v₀ := by simpa [hroot] using (hz v₀).symm
  apply parameter_ext
  · change t.perm = 1 * s.perm
    rw [one_mul, hp]
  · funext v
    change t.phase v = t.phase v₀ * s.phase v
    rw [← hz₀, hz]

private theorem section_phase (q r : liftable E w m) (v : V) :
    (normalizedSection v₀ hc hw q).phase (r.val.val v) * (normalizedSection v₀ hc hw r).phase v =
      multiplier v₀ hc hw q r * (normalizedSection v₀ hc hw (q * r)).phase v := by
  let s := normalizedSection (m := m) v₀ hc hw
  have hq (a : liftable E w m) : liftableQuotient (s a) = a :=
    Subtype.ext (section_spec v₀ hc hw a).1
  have hf := fiber_factor v₀ hc hw (s q * s r)
  rw [map_mul, hq, hq] at hf
  have he := congrArg (fun p : Parameters E w m => p.phase v) hf
  change (s q).phase ((s r).perm.val v) * (s r).phase v =
    ((s q).phase ((s r).perm.val v₀) * (s r).phase v₀) * (s (q * r)).phase v at he
  rw [(section_spec v₀ hc hw r).1, (section_spec v₀ hc hw r).2, mul_one] at he
  exact he

/-- The root-normalized section gives a normalized central two-cocycle. -/
theorem normalized_cocycle :
    (∀ q : liftable E w m, multiplier v₀ hc hw 1 q = 1 ∧ multiplier v₀ hc hw q 1 = 1) ∧
    ∀ q r t : liftable E w m, multiplier v₀ hc hw q r * multiplier v₀ hc hw (q * r) t =
      multiplier v₀ hc hw r t * multiplier v₀ hc hw q (r * t) := by
  constructor
  · intro q
    constructor
    · unfold multiplier
      rw [section_one]
      rfl
    · exact (section_spec v₀ hc hw q).2
  · intro q r t
    exact (section_phase v₀ hc hw q r (t.val.val v₀)).symm.trans (mul_comm _ _)

/-- The permutation projection is a central extension with a normalized
set-theoretic section. Multiplication in these coordinates is twisted by the
root evaluation multiplier. -/
theorem central_extension :
    Function.Injective (scalar (E := E) (w := w) (m := m)) ∧
    (liftableQuotient (E := E) (w := w) (m := m)).ker = scalar.range ∧
    (∀ z (a : Parameters E w m), Commute (scalar z) a) ∧
    (∀ q : liftable E w m, liftableQuotient (normalizedSection v₀ hc hw q) = q ∧
      (normalizedSection v₀ hc hw q).phase v₀ = 1) ∧
    (∀ a : Parameters E w m,
      a = scalar (a.phase v₀) * normalizedSection v₀ hc hw (liftableQuotient a)) ∧
    ∀ (q r : liftable E w m) (z y : Phase K m),
      (scalar z * normalizedSection v₀ hc hw q) *
          (scalar y * normalizedSection v₀ hc hw r) =
        scalar (z * y * multiplier v₀ hc hw q r) * normalizedSection v₀ hc hw (q * r) := by
  let s := normalizedSection (m := m) v₀ hc hw
  have hq (q : liftable E w m) : liftableQuotient (s q) = q :=
    Subtype.ext (section_spec v₀ hc hw q).1
  refine ⟨fun z y h => congrArg (fun a : Parameters E w m => a.phase v₀) h,
    ?_, ?_, fun q => ⟨hq q, (section_spec v₀ hc hw q).2⟩, fiber_factor v₀ hc hw, ?_⟩
  · ext a
    constructor
    · intro ha
      have h : liftableQuotient a = 1 := ha
      refine ⟨a.phase v₀, ?_⟩
      simpa only [h, section_one, mul_one] using (fiber_factor v₀ hc hw a).symm
    · rintro ⟨z, rfl⟩
      exact Subtype.ext rfl
  · intro z a
    exact parameter_ext ((one_mul _).trans (mul_one _).symm) (funext fun _ => mul_comm _ _)
  · intro q r z y
    apply parameter_ext
    · change (1 * (s q).perm) * (1 * (s r).perm) = 1 * (s (q * r)).perm
      rw [one_mul, one_mul, one_mul, (section_spec v₀ hc hw q).1,
        (section_spec v₀ hc hw r).1, (section_spec v₀ hc hw (q * r)).1]
      rfl
    · funext v
      change (z * (s q).phase ((1 * (s r).perm : GraphAut E).val v)) * (y * (s r).phase v) =
        (z * y * multiplier v₀ hc hw q r) * (s (q * r)).phase v
      rw [one_mul, (section_spec v₀ hc hw r).1]
      calc
        _ = (z * y) * ((s q).phase (r.val.val v) * (s r).phase v) := by ac_rfl
        _ = _ := by rw [section_phase v₀ hc hw]; simp only [mul_assoc, s]

variable [Fintype V]

/-- The parameter group is the full group of field-valued automorphisms. -/
def fieldAutomorphismEquiv (hm : 2 ≤ m) (hE : ∀ v, ¬ E v v)
    (hweights : ∀ v u, w v u ≠ 0 ↔ E v u) :
    Parameters E w m ≃* Aut (product w m) := by
  let f := (parameterAction (E := E) (w := w) (m := m)).actionHom (by omega : 0 < m)
  let e := parametersEquiv hm hE hweights
  exact { e with map_mul' := f.map_mul }

/-- The scalar twist of the base-changed normalized section on a single piece. -/
def ringLift (φ : K →+* S) (hm : 0 < m) (q : liftable E w m) (z : Phase S m) :
    Aut (product (fun v u => φ (w v u)) m) :=
  parameterAction.actionHom hm (scalar z * mapParameters φ (normalizedSection v₀ hc hw q))

/-- The same scalar cocycle controls composition over every coefficient ring. -/
theorem ring_lift_mul (φ : K →+* S) (hm : 0 < m) (q r : liftable E w m) (z y : Phase S m) :
    ringLift v₀ hc hw φ hm q z * ringLift v₀ hc hw φ hm r y =
      ringLift v₀ hc hw φ hm (q * r) (z * y * mapRoot φ (multiplier v₀ hc hw q r)) := by
  let s := normalizedSection (m := m) v₀ hc hw
  unfold ringLift
  rw [← map_mul]
  congr 1
  apply parameter_ext
  · change (1 * (s q).perm) * (1 * (s r).perm) = 1 * (s (q * r)).perm
    rw [one_mul, one_mul, one_mul, (section_spec v₀ hc hw q).1,
      (section_spec v₀ hc hw r).1, (section_spec v₀ hc hw (q * r)).1]
    rfl
  · funext v
    apply rootsOfUnity.coe_injective
    change (z.val.val * φ ((s q).phase ((1 * (s r).perm : GraphAut E).val v)).val.val) *
        (y.val.val * φ ((s r).phase v).val.val) =
      z.val.val * y.val.val * φ (multiplier v₀ hc hw q r).val.val *
        φ ((s (q * r)).phase v).val.val
    rw [one_mul, (section_spec v₀ hc hw r).1]
    have h := congrArg (fun a : Phase K m => φ a.val.val) (section_phase v₀ hc hw q r v)
    change φ (((s q).phase (r.val.val v)).val.val * ((s r).phase v).val.val) =
      φ ((multiplier v₀ hc hw q r).val.val * ((s (q * r)).phase v).val.val) at h
    simp only [map_mul] at h
    calc
      _ = (z.val.val * y.val.val) *
          (φ ((s q).phase (r.val.val v)).val.val * φ ((s r).phase v).val.val) := by ac_rfl
      _ = _ := by rw [h, ← mul_assoc]

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem row_injective : Function.Injective (rowPerm E) := by
  intro q r h
  apply Subtype.ext
  apply Equiv.ext
  intro v
  exact Sum.inl.inj (congrArg (fun p : Equiv.Perm (V ⊕ V) => p.symm (.inl v)) h)

/-- Every nonzero permutation corner has a unique liftable label and scalar.
The row permutation used for its idempotent is the inverse of the permutation
used for the action. -/
theorem liftable_corner (φ : K →+* S) (hm : 2 ≤ m) (hE : ∀ v, ¬ E v v)
    (hweights : ∀ v u, w v u ≠ 0 ↔ E v u)
    (a : Aut (product (fun v u => φ (w v u)) m)) (p : Equiv.Perm (V ⊕ V))
    (hp : permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p ≠ 0) :
    let h := monomial hm a
    let proj := cornerProjection h.partition p
    let C := (h.partition.idem p).Corner
    ∃! data : liftable E w m × Phase C m,
      p = rowPerm E data.1.val ∧
      ∀ x i, proj (a.val x i) = (data.2.val : C) *
        proj (actionLinear (mapParameters φ (normalizedSection v₀ hc hw data.1)) x i) := by
  dsimp only
  obtain ⟨⟨t, z⟩, ⟨ht, hrow, ha⟩, hu⟩ := normalized_corner φ hm hE hweights v₀ hc a p hp
  let q := liftableQuotient t
  have hs : t = normalizedSection v₀ hc hw q := section_unique v₀ hc hw q rfl ht
  refine ⟨(q, z), ⟨hrow, fun x i => ?_⟩, ?_⟩
  · rw [← hs]
    exact ha x i
  · rintro ⟨r, y⟩ ⟨hr, hy⟩
    have hrq : r = q := Subtype.ext (row_injective (hr.symm.trans hrow))
    subst r
    have h := hu (t, y) ⟨ht, hrow, by simpa only [← hs] using hy⟩
    exact Prod.ext rfl ((Prod.mk.inj h).2)

/-- The row-permutation label of a liftable graph automorphism. -/
def rowLabel : liftable E w m ↪ Equiv.Perm (V ⊕ V) :=
  ⟨fun q => rowPerm E q.val, fun _ _ h => Subtype.ext (row_injective h)⟩

omit [Fintype V] in
instance liftableFinite [Finite V] : Finite (liftable E w m) :=
  Finite.of_injective rowLabel rowLabel.injective

open scoped BigOperators

scoped instance liftableFintype : Fintype (liftable E w m) := Fintype.ofFinite _

private theorem sum_supported (f : Equiv.Perm (V ⊕ V) → S)
    (hf : ∀ p, (¬ ∃ q, rowLabel (E := E) (w := w) (m := m) q = p) → f p = 0) :
    ∑ q : liftable E w m, f (rowLabel q) = ∑ p, f p := by
  classical
  rw [← Finset.sum_map]
  exact Finset.sum_subset (Finset.subset_univ _) (fun p _ hp =>
    hf p (fun ⟨q, hq⟩ => hp (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, hq⟩)))

/-- The idempotents of the constant quotient and the scalar root on the whole
coefficient ring. The root on a piece is its image under the corner projection. -/
structure RingPoints (E : V → V → Prop) (w : V → V → K) (m : ℕ)
    (S : Type*) [CommRing S] where
  idempotent : liftable E w m → S
  complete : CompleteOrthogonalIdempotents idempotent
  root : Phase S m

private def extendPartition (d : RingPoints E w m S) : Equiv.Perm (V ⊕ V) → S :=
  Function.extend rowLabel d.idempotent (fun _ => 0)

omit [DecidableEq V] in
private theorem extend_at (d : RingPoints E w m S) (q : liftable E w m) :
    extendPartition d (rowLabel q) = d.idempotent q :=
  rowLabel.injective.extend_apply _ _ q

omit [DecidableEq V] in
private theorem extend_outside (d : RingPoints E w m S) {p : Equiv.Perm (V ⊕ V)}
    (hp : ¬ ∃ q : liftable E w m, rowLabel q = p) : extendPartition d p = 0 :=
  Function.extend_apply' _ _ _ hp

private theorem extend_complete (d : RingPoints E w m S) :
    CompleteOrthogonalIdempotents (extendPartition d) := by
  classical
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, ?_⟩
  · intro p t hpt
    by_cases hp : ∃ q : liftable E w m, rowLabel q = p
    · obtain ⟨q, rfl⟩ := hp
      by_cases ht : ∃ q : liftable E w m, rowLabel q = t
      · obtain ⟨r, rfl⟩ := ht
        rw [extend_at, extend_at]
        exact d.complete.ortho (fun h => hpt (congrArg rowLabel h))
      · rw [extend_outside d ht, mul_zero]
    · rw [extend_outside d hp, zero_mul]
  · rw [← sum_supported (extendPartition d) (fun _ => extend_outside d)]
    simpa only [extend_at] using d.complete.complete

private def assemblyData (d : RingPoints E w m S)
    (p : Equiv.Perm (V ⊕ V)) (hp : extendPartition d p ≠ 0) :
    {t : Parameters E w m // t.phase v₀ = 1 ∧ p = rowPerm E t.perm} ×
      Phase ((extend_complete d).idem p).Corner m := by
  have h : ∃ q, rowLabel (E := E) (w := w) (m := m) q = p := by
    by_contra he
    exact hp (extend_outside d he)
  let q := h.choose
  exact (⟨normalizedSection v₀ hc hw q, (section_spec v₀ hc hw q).2,
    h.choose_spec.symm.trans (congrArg (rowPerm E) (section_spec v₀ hc hw q).1.symm)⟩,
    mapRoot (cornerProjection (extend_complete d) p) d.root)

private def assemble (φ : K →+* S) (hm : 2 ≤ m) (d : RingPoints E w m S) :
    Aut (product (fun v u => φ (w v u)) m) :=
  (assembleNormalizedPartition φ hm v₀ (extend_complete d)
    (assemblyData v₀ hc hw d)).default.val

private theorem assemble_spec (φ : K →+* S) (hm : 2 ≤ m) (d : RingPoints E w m S) :
    let a := assemble v₀ hc hw φ hm d
    permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) = extendPartition d ∧
    ∀ q x i, d.idempotent q * a.val x i =
      d.idempotent q * (d.root.val.val *
        actionLinear (mapParameters φ (normalizedSection v₀ hc hw q)) x i) := by
  let e := extend_complete d
  let a := (assembleNormalizedPartition φ hm v₀ e (assemblyData v₀ hc hw d)).default
  change permutationIdempotent (automorphismMatrix a.val) (automorphismMatrix a.val⁻¹) =
    extendPartition d ∧ _
  refine ⟨a.property.1, fun q x i => ?_⟩
  by_cases hq : extendPartition d (rowLabel q) = 0
  · rw [extend_at] at hq
    simp [hq]
  · let p := rowLabel q
    let proj := cornerProjection e p
    have hs : (assemblyData v₀ hc hw d p hq).1.val = normalizedSection v₀ hc hw q :=
      section_unique v₀ hc hw q
        (row_injective (assemblyData v₀ hc hw d p hq).1.property.2.symm)
        (assemblyData v₀ hc hw d p hq).1.property.1
    have h := a.property.2 p hq x i
    change proj (a.val.val x i) = proj d.root.val.val *
      proj (actionLinear (mapParameters φ (assemblyData v₀ hc hw d p hq).1.val) x i) at h
    rw [hs, ← map_mul] at h
    have he := congrArg Subtype.val h
    simp only [proj, cornerProjection_val, p, extend_at] at he
    exact he

omit [DecidableEq V] in
private theorem partition_ext (d : RingPoints E w m S) {a b : S}
    (h : ∀ q, d.idempotent q * a = d.idempotent q * b) : a = b := by
  calc
    a = ∑ q, d.idempotent q * a := by rw [← Finset.sum_mul, d.complete.complete, one_mul]
    _ = ∑ q, d.idempotent q * b := Finset.sum_congr rfl fun q _ => h q
    _ = b := by rw [← Finset.sum_mul, d.complete.complete, one_mul]

private theorem assemble_injective (φ : K →+* S) (hm : 2 ≤ m) :
    Function.Injective (assemble v₀ hc hw φ hm) := by
  intro d f h
  have hd := assemble_spec v₀ hc hw φ hm d
  have hf := assemble_spec v₀ hc hw φ hm f
  dsimp only at hd hf
  have he : d.idempotent = f.idempotent := by
    rw [h] at hd
    have he := hd.1.symm.trans hf.1
    funext q
    simpa only [extend_at] using congrFun he (rowLabel q)
  have hz : d.root = f.root := by
    apply rootsOfUnity.coe_injective
    apply partition_ext d
    intro q
    let t := mapParameters φ (normalizedSection v₀ hc hw q)
    let i := pairedPerm t.perm.val (.inl v₀)
    have hone : actionLinear t (fun _ => 1) i = 1 := by
      rw [actionLinear_apply, mul_one, mapParameters_tagPhase]
      change φ ((normalizedSection v₀ hc hw q).phase v₀).val.val = 1
      rw [(section_spec v₀ hc hw q).2]
      exact map_one _
    have hdq := hd.2 q (fun _ => 1) i
    have hfq := hf.2 q (fun _ => 1) i
    change _ = d.idempotent q * (d.root.val.val * actionLinear t (fun _ => 1) i) at hdq
    change _ = f.idempotent q * (f.root.val.val * actionLinear t (fun _ => 1) i) at hfq
    rw [h, hone, mul_one] at hdq
    rw [← he, hone, mul_one] at hfq
    exact hdq.symm.trans hfq
  cases d
  cases f
  cases he
  cases hz
  rfl

private theorem assemble_surjective (φ : K →+* S) (hm : 2 ≤ m)
    (hE : ∀ v, ¬ E v v) (hweights : ∀ v u, w v u ≠ 0 ↔ E v u) :
    Function.Surjective (assemble v₀ hc hw φ hm) := by
  classical
  intro a
  let e := (monomial hm a).partition
  let f := permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹)
  let C p := (e.idem p).Corner
  let proj := cornerProjection e
  let piece p (hp : f p ≠ 0) :=
    (liftable_corner v₀ hc hw φ hm hE hweights a p hp).exists.choose
  have hpiece p hp := (liftable_corner v₀ hc hw φ hm hE hweights a p hp).exists.choose_spec
  have hsupport (p) (hp : ¬ ∃ q : liftable E w m, rowLabel q = p) : f p = 0 := by
    by_contra hn
    exact hp ⟨(piece p hn).1, (hpiece p hn).1.symm⟩
  let z p : Phase (C p) m := if hp : f p ≠ 0 then (piece p hp).2 else 1
  let z₀ := e.ringEquivOfComm.symm (fun p => (z p).val.val)
  have hproj p : proj p z₀ = (z p).val.val :=
    congrFun (e.ringEquivOfComm.apply_symm_apply (fun p => (z p).val.val)) p
  have hz : z₀ ^ (m - 1) = 1 := by
    apply e.ringEquivOfComm.injective
    funext p
    change proj p (z₀ ^ (m - 1)) = proj p 1
    rw [map_pow, map_one, hproj]
    exact (mem_rootsOfUnity' _ _).mp (z p).property
  let _ : NeZero (m - 1) := ⟨by omega⟩
  let d : RingPoints E w m S :=
    ⟨fun q => f (rowLabel q),
      CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
        ⟨fun _ _ h => e.ortho (rowLabel.injective.ne h),
          (sum_supported f hsupport).trans e.complete⟩,
      rootsOfUnity.mkOfPowEq z₀ hz⟩
  refine ⟨d, ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext i
  apply partition_ext d
  intro q
  rw [(assemble_spec v₀ hc hw φ hm d).2]
  let p := rowLabel q
  change f p * (d.root.val.val *
      actionLinear (mapParameters φ (normalizedSection v₀ hc hw q)) x i) =
    f p * a.val x i
  by_cases hp : f p = 0
  · simp [hp]
  · have hq : (piece p hp).1 = q := rowLabel.injective (hpiece p hp).1.symm
    have h := (hpiece p hp).2 x i
    change proj p (a.val x i) = (piece p hp).2.val.val *
      proj p (actionLinear (mapParameters φ (normalizedSection v₀ hc hw (piece p hp).1)) x i) at h
    rw [hq, ← show proj p z₀ = (piece p hp).2.val.val from by rw [hproj]; simp only [z, dite_eq_left hp],
      ← map_mul] at h
    have he := congrArg Subtype.val h
    simp only [proj, cornerProjection_val] at he
    exact he.symm

/-- Over any coefficient algebra, all automorphisms correspond bijectively to
complete idempotent partitions indexed by the liftable permutations, together
with a scalar root of unity in the coefficient ring. -/
def ringPointsEquiv (φ : K →+* S) (hm : 2 ≤ m) (hE : ∀ v, ¬ E v v)
    (hweights : ∀ v u, w v u ≠ 0 ↔ E v u) :
    RingPoints E w m S ≃ Aut (product (fun v u => φ (w v u)) m) :=
  Equiv.ofBijective (assemble v₀ hc hw φ hm)
    ⟨assemble_injective v₀ hc hw φ hm, assemble_surjective v₀ hc hw φ hm hE hweights⟩

private theorem ring_lift_apply (φ : K →+* S) (hm : 0 < m) (q : liftable E w m) (z : Phase S m)
    (x : (V ⊕ V) → S) (i : V ⊕ V) :
    (ringLift v₀ hc hw φ hm q z).val x i =
      z.val.val * actionLinear (mapParameters φ (normalizedSection v₀ hc hw q)) x i := by
  let t := mapParameters φ (normalizedSection v₀ hc hw q)
  obtain ⟨j, rfl⟩ := (pairedPerm t.perm.val).surjective i
  change actionLinear (scalar z * t) x (pairedPerm t.perm.val j) =
    z.val.val * actionLinear t x (pairedPerm t.perm.val j)
  rw [actionLinear_apply]
  have hp : (scalar z * t).perm = t.perm := one_mul _
  conv_lhs => rw [← hp, actionLinear_apply]
  cases j <;> exact mul_assoc _ _ _

private theorem ring_points_apply (φ : K →+* S) (hm : 2 ≤ m) (hE : ∀ v, ¬ E v v)
    (hweights : ∀ v u, w v u ≠ 0 ↔ E v u) (d : RingPoints E w m S)
    (x : (V ⊕ V) → S) (i : V ⊕ V) :
    (ringPointsEquiv v₀ hc hw φ hm hE hweights d).val x i =
      ∑ q, d.idempotent q * (ringLift v₀ hc hw φ (by omega) q d.root).val x i := by
  change (assemble v₀ hc hw φ hm d).val x i = _
  conv_lhs => rw [← one_mul ((assemble v₀ hc hw φ hm d).val x i),
    ← d.complete.complete, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by
    rw [(assemble_spec v₀ hc hw φ hm d).2, ring_lift_apply]

/-- Base change sends each labelled idempotent and the scalar root through the
coefficient homomorphism. -/
def ringPointsMap {T : Type*} [CommRing T] (f : S →+* T) (d : RingPoints E w m S) :
    RingPoints E w m T :=
  ⟨f ∘ d.idempotent, d.complete.map f, mapRoot f d.root⟩

/-- Reconstruction commutes with every coefficient homomorphism on coordinates.
In particular it commutes with entrywise base change of the automorphism matrix. -/
theorem ring_points_basechange {T : Type*} [CommRing T] (φ : K →+* S) (f : S →+* T)
    (hm : 2 ≤ m) (hE : ∀ v, ¬ E v v) (hweights : ∀ v u, w v u ≠ 0 ↔ E v u)
    (d : RingPoints E w m S) (x : (V ⊕ V) → S) (i : V ⊕ V) :
    f ((ringPointsEquiv v₀ hc hw φ hm hE hweights d).val x i) =
      (ringPointsEquiv v₀ hc hw (f.comp φ) hm hE hweights (ringPointsMap f d)).val (f ∘ x) i := by
  rw [ring_points_apply, map_sum, ring_points_apply]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_mul, ring_lift_apply, ring_lift_apply, map_mul, actionLinear_map]
  rfl

/-- Multiplication on any coefficient ring is obtained on the common
refinement of the two partitions. On the piece indexed by a pair of labels,
the new label is their product and the scalar is the product of the input
roots and the image of the field multiplier. -/
theorem ring_points_mul (φ : K →+* S) (hm : 2 ≤ m) (hE : ∀ v, ¬ E v v)
    (hweights : ∀ v u, w v u ≠ 0 ↔ E v u) (d a : RingPoints E w m S)
    (x : (V ⊕ V) → S) (i : V ⊕ V) :
    let e := ringPointsEquiv v₀ hc hw φ hm hE hweights
    (e d * e a).val x i = ∑ q, ∑ r, (d.idempotent q * a.idempotent r) *
      (ringLift v₀ hc hw φ (by omega) (q * r)
        (d.root * a.root * mapRoot φ (multiplier v₀ hc hw q r))).val x i := by
  let e := ringPointsEquiv v₀ hc hw φ hm hE hweights
  let L := ringLift v₀ hc hw φ (by omega : 0 < m)
  change (e d).val ((e a).val x) i = _
  have ha : (e a).val x = ∑ r, a.idempotent r • (L r a.root).val x := by
    funext j
    rw [ring_points_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L]
  rw [ring_points_apply, ha]
  apply Finset.sum_congr rfl
  intro q _
  change d.idempotent q * (L q d.root).val (∑ r, a.idempotent r • (L r a.root).val x) i = _
  rw [map_sum, Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← ring_lift_mul]
  rfl

end D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedNormalizedAutomorphismCocycle
