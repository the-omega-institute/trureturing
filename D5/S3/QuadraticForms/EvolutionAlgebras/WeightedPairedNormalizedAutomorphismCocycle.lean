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
open DiagonalRingMonomial (cornerProjection permutationIdempotent)
open WeightedPairedDigraphEvolutionAlgebra
open WeightedPairedDigraphRingPoints
open WeightedPairedRationalDescent

variable {K S V : Type*} [Field K] [CommRing S]
variable {E : V → V → Prop} {w : V → V → K} {m : ℕ}

private abbrev Phase (K : Type*) [CommRing K] (m : ℕ) := rootsOfUnity (m - 1) K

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
      mul_comm ((t.phase (s.perm.val u)).val : K), mul_assoc, t.weight_mul_phase]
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

variable (v₀ : V) (hc : ∀ v, Relation.EqvGen E v₀ v)
variable (hw : ∀ v u, E v u → w v u ≠ 0)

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

private theorem section_one : normalizedSection v₀ hc hw 1 = 1 :=
  (section_unique v₀ hc hw 1 rfl rfl).symm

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
    change t.phase v = z * s.phase v at hz
    change t.phase v = t.phase v₀ * s.phase v
    rw [← hz₀, hz]

private theorem section_phase (q r : liftable E w m) (v : V) :
    (normalizedSection v₀ hc hw q).phase (r.val.val v) * (normalizedSection v₀ hc hw r).phase v =
      multiplier v₀ hc hw q r * (normalizedSection v₀ hc hw (q * r)).phase v := by
  let s := normalizedSection v₀ hc hw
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
    (∀ q, multiplier v₀ hc hw 1 q = 1 ∧ multiplier v₀ hc hw q 1 = 1) ∧
    ∀ q r t, multiplier v₀ hc hw q r * multiplier v₀ hc hw (q * r) t =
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
    (∀ q, liftableQuotient (normalizedSection v₀ hc hw q) = q ∧
      (normalizedSection v₀ hc hw q).phase v₀ = 1) ∧
    (∀ a : Parameters E w m,
      a = scalar (a.phase v₀) * normalizedSection v₀ hc hw (liftableQuotient a)) ∧
    ∀ (q r : liftable E w m) (z y : Phase K m),
      (scalar z * normalizedSection v₀ hc hw q) *
          (scalar y * normalizedSection v₀ hc hw r) =
        scalar (z * y * multiplier v₀ hc hw q r) * normalizedSection v₀ hc hw (q * r) := by
  let s := normalizedSection v₀ hc hw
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
        _ = _ := by rw [section_phase v₀ hc hw, mul_assoc]

variable [Fintype V]

/-- The parameter group is the full group of field-valued automorphisms. -/
def fieldAutomorphismEquiv (hm : 2 ≤ m) (hE : ∀ v, ¬ E v v)
    (hweights : ∀ v u, w v u ≠ 0 ↔ E v u) :
    Parameters E w m ≃* Aut (product w m) := by
  let A : GroupAction (Parameters E w m) E w m :=
    ⟨permHom, Parameters.phase, Parameters.weight_mul_phase, fun _ _ _ => rfl⟩
  let f := A.actionHom (by omega : 0 < m)
  let e := parametersEquiv hm hE hweights
  exact { e with map_mul' := f.map_mul }

variable [DecidableEq V]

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
    exact Prod.ext rfl (congrArg Prod.snd h)

end D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedNormalizedAutomorphismCocycle
