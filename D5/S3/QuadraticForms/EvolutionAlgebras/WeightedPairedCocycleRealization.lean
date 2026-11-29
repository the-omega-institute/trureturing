/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Terminal subdivision weights realize a normalized scalar cocycle. -/

import D5.S3.FiniteGroups.CayleyDigraph.Subdivision
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints

/-!
# Weighted paired realization of a normalized cocycle

For the subdivided right Cayley digraph, the terminal arrow of the path from
`x` to `x * t` carries the cocycle value at `(x, t)`. Left translations lift
with phase given by the cocycle evaluated at the start of each path.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization

open Function
open D5.S3.FiniteGroups.CayleyDigraph.Subdivision
open PairedDigraphEvolutionAlgebra (Coordinates)
open PairedDigraphRingPoints (Aut)
open WeightedPairedDigraphEvolutionAlgebra
open WeightedPairedDigraphRingPoints (UnitWeights mapParameters actionLinear_map)

variable {K S T Q : Type*} [CommRing K] [CommRing S] [CommRing T] [Group Q]
variable {m : ℕ} {code : Option Q → ℕ}

/-- A normalized cocycle with values in the scalar kernel. -/
structure Cocycle (K Q : Type*) [CommRing K] [Group Q] (m : ℕ) where
  value : Q → Q → rootsOfUnity (m - 1) K
  one_left : ∀ x, value 1 x = 1
  one_right : ∀ x, value x 1 = 1
  law : ∀ q r x, value q r * value (q * r) x = value r x * value q (r * x)

variable (c : Cocycle K Q m) (φ : K →+* S)

/-- The cocycle extension on a coefficient ring with a specified quotient element. -/
@[ext] structure Extension (_c : Cocycle K Q m) (_φ : K →+* S) where
  scalar : rootsOfUnity (m - 1) S
  quotient : Q

namespace Extension

instance : One (Extension c φ) := ⟨⟨1, 1⟩⟩

instance : Mul (Extension c φ) :=
  ⟨fun a b => ⟨a.scalar * b.scalar * restrictRootsOfUnity φ (m - 1) (c.value a.quotient b.quotient),
    a.quotient * b.quotient⟩⟩

instance : Inv (Extension c φ) :=
  ⟨fun a => ⟨(a.scalar *
    restrictRootsOfUnity φ (m - 1) (c.value a.quotient⁻¹ a.quotient))⁻¹, a.quotient⁻¹⟩⟩

instance : Group (Extension c φ) where
  mul_assoc a b d := by
    apply Extension.ext
    · let f := restrictRootsOfUnity φ (m - 1)
      change a.scalar * b.scalar * f (c.value a.quotient b.quotient) * d.scalar *
          f (c.value (a.quotient * b.quotient) d.quotient) =
        a.scalar * (b.scalar * d.scalar * f (c.value b.quotient d.quotient)) *
          f (c.value a.quotient (b.quotient * d.quotient))
      have h := congrArg f (c.law a.quotient b.quotient d.quotient)
      simp only [map_mul] at h
      calc
        _ = (a.scalar * b.scalar * d.scalar) *
            (f (c.value a.quotient b.quotient) *
              f (c.value (a.quotient * b.quotient) d.quotient)) := by ac_rfl
        _ = _ := by rw [h]; ac_rfl
    · exact mul_assoc _ _ _
  one_mul a := by
    apply Extension.ext
    · change 1 * a.scalar * restrictRootsOfUnity φ (m - 1) (c.value 1 a.quotient) = a.scalar
      rw [c.one_left, map_one, one_mul, mul_one]
    · exact one_mul _
  mul_one a := by
    apply Extension.ext
    · change a.scalar * 1 * restrictRootsOfUnity φ (m - 1) (c.value a.quotient 1) = a.scalar
      rw [c.one_right, map_one, mul_one, mul_one]
    · exact mul_one _
  inv_mul_cancel a := by
    apply Extension.ext
    · change (a.scalar * restrictRootsOfUnity φ (m - 1) (c.value a.quotient⁻¹ a.quotient))⁻¹ *
          a.scalar * restrictRootsOfUnity φ (m - 1) (c.value a.quotient⁻¹ a.quotient) = 1
      rw [mul_assoc, inv_mul_cancel]
    · exact inv_mul_cancel _

/-- Transport the scalar coordinate along a coefficient-ring map. -/
def map (f : S →+* T) : Extension c φ →* Extension c (f.comp φ) where
  toFun a := ⟨restrictRootsOfUnity f (m - 1) a.scalar, a.quotient⟩
  map_one' := by
    apply Extension.ext
    · exact map_one _
    · rfl
  map_mul' a b := by
    apply Extension.ext
    · apply rootsOfUnity.coe_injective
      change f (a.scalar.val.val * b.scalar.val.val * φ (c.value a.quotient b.quotient).val.val) =
        f a.scalar.val.val * f b.scalar.val.val * f (φ (c.value a.quotient b.quotient).val.val)
      simp only [map_mul]
    · rfl

end Extension

private def source : Vertex code → Q
  | .core x | .internal x _ _ => x

private def edgePhase : Vertex code → rootsOfUnity (m - 1) K
  | .core _ => 1
  | .internal x t j => if j.val = 0 then c.value x (labelValue t) else 1

/-- The weights are zero outside the graph, one on ordinary arrows, and the
cocycle value on the final arrow of each path. -/
def weight (v u : Vertex code) : K := by
  classical
  exact if adj v u then (edgePhase c v).val.val else 0

/-- Every support arrow carries a unit, with zero weights outside the support. -/
theorem unitWeights : UnitWeights (adj (code := code)) (weight c) := by
  classical
  intro v u
  constructor
  · intro h
    simpa only [weight, ite_eq_left h] using (edgePhase c v).val.isUnit
  · intro h
    exact ite_eq_right h

/-- The lift of a left translation with phase one at the identity core. -/
def normalizedParameters (q : Q) : Parameters (adj (code := code)) (weight c) m where
  perm := leftTranslation q
  phase v := c.value q (source v)
  weight_mul_phase v u := by
    classical
    change weight c v u * (c.value q (source u)).val.val =
      (c.value q (source v)).val.val *
        weight c (translateVertex q v) (translateVertex q u)
    by_cases h : adj v u
    · have ht : adj (translateVertex q v) (translateVertex q u) :=
        (leftTranslation (code := code) q).property v u |>.mpr h
      rw [weight, ite_eq_left h, weight, ite_eq_left ht]
      cases v with
      | core x =>
        obtain ⟨t, rfl⟩ := h
        simp [edgePhase, source, entry, translateVertex]
      | internal x t j =>
        change u = advance x t j at h
        subst u
        by_cases hj : j.val = 0
        · simpa [advance, edgePhase, source, translateVertex, hj] using
            congrArg (fun z : rootsOfUnity (m - 1) K => z.val.val)
              (c.law q x (labelValue t)).symm
        · simp [advance, edgePhase, source, translateVertex, hj]
    · have ht : ¬ adj (translateVertex q v) (translateVertex q u) :=
        fun ht => h ((leftTranslation (code := code) q).property v u |>.mp ht)
      simp [weight, h, ht]

@[simp] theorem normalizedParameters_root (q : Q) :
    (normalizedParameters c (code := code) q).phase (.core 1) = 1 :=
  c.one_right q

/-- Transport the normalized lift and multiply its phases by an independent ring root. -/
def pointParameters (a : Extension c φ) :
    Parameters (adj (code := code)) (fun v u => φ (weight c v u)) m where
  perm := leftTranslation a.quotient
  phase v := a.scalar * (mapParameters φ (normalizedParameters c a.quotient)).phase v
  weight_mul_phase v u := by
    have h := (mapParameters φ (normalizedParameters c a.quotient)).weight_mul_phase v u
    change φ (weight c v u) * (a.scalar.val.val * φ (c.value a.quotient (source u)).val.val) =
      (a.scalar.val.val * φ (c.value a.quotient (source v)).val.val) *
        φ (weight c (translateVertex a.quotient v) (translateVertex a.quotient u))
    rw [mul_left_comm, mul_assoc]
    exact congrArg (a.scalar.val.val * ·) h

@[simp] theorem pointParameters_root (a : Extension c φ) :
    (pointParameters c φ (code := code) a).phase (.core 1) = a.scalar := by
  change a.scalar * restrictRootsOfUnity φ (m - 1)
    ((normalizedParameters c (code := code) a.quotient).phase (.core 1)) = a.scalar
  rw [normalizedParameters_root, map_one, mul_one]

/-- The twisted multiplication composes the weighted translation lifts in the same order. -/
def groupAction (hcode : Injective code) :
    GroupAction (Extension c φ) (adj (code := code)) (fun v u => φ (weight c v u)) m where
  perm := (autEquiv hcode).toMonoidHom.comp
    { toFun := Extension.quotient, map_one' := rfl, map_mul' := fun _ _ => rfl }
  phase a := (pointParameters c φ a).phase
  weight_mul_phase a := (pointParameters c φ a).weight_mul_phase
  phase_mul a b v := by
    let f := restrictRootsOfUnity φ (m - 1)
    have hv : source (translateVertex b.quotient v) = b.quotient * source v := by
      cases v <;> rfl
    change a.scalar * b.scalar * f (c.value a.quotient b.quotient) *
        f (c.value (a.quotient * b.quotient) (source v)) =
      (a.scalar * f (c.value a.quotient (source (translateVertex b.quotient v)))) *
        (b.scalar * f (c.value b.quotient (source v)))
    have h := congrArg f (c.law a.quotient b.quotient (source v))
    simp only [map_mul] at h
    rw [hv, mul_assoc (a.scalar * b.scalar), h]
    ac_rfl

theorem pointAction_natural (f : S →+* T) (a : Extension c φ)
    (x : Coordinates S (Vertex code)) (i : Vertex code ⊕ Vertex code) :
    f (actionLinear (pointParameters c φ a) x i) =
      actionLinear (pointParameters c (f.comp φ) (Extension.map c φ f a)) (f ∘ x) i := by
  rw [actionLinear_map]
  suffices h : mapParameters f (pointParameters c φ (code := code) a) =
      pointParameters c (f.comp φ) (Extension.map c φ f a) by rw [h]
  generalize hl : mapParameters f (pointParameters c φ (code := code) a) = l
  generalize hr : pointParameters c (f.comp φ) (code := code) (Extension.map c φ f a) = r
  have hperm : l.perm = r.perm := by rw [← hl, ← hr]; rfl
  have hp : (mapParameters f (pointParameters c φ (code := code) a)).phase =
      (pointParameters c (f.comp φ) (Extension.map c φ f a)).phase := by
    funext v
    apply rootsOfUnity.coe_injective
    change f (a.scalar.val.val * φ (c.value a.quotient (source v)).val.val) =
      f a.scalar.val.val * f (φ (c.value a.quotient (source v)).val.val)
    exact map_mul _ _ _
  rw [hl, hr] at hp
  cases l with
  | mk p a ha =>
    cases r with
    | mk q b hb =>
      change p = q at hperm
      change a = b at hp
      subst q
      subst b
      rfl

section Field

variable {F : Type*} [Field F] [Fintype (Vertex code)]

/-- The cocycle extension exhausts the automorphisms of the constructed algebra over the field. -/
def fieldMulEquiv (c : Cocycle F Q m) (hm : 2 ≤ m) (hcode : Injective code) :
    Extension c (RingHom.id F) ≃* Aut (product (weight c (code := code)) m) := by
  let A := groupAction c (RingHom.id F) hcode
  apply A.automorphismMulEquiv hm adj_irrefl
    (fun v u => ⟨fun h => by
      by_contra hn
      exact h ((unitWeights c v u).2 hn),
      fun h => (unitWeights c v u).1 h |>.ne_zero⟩) (.core 1)
    (fun v => Relation.EqvGen.reflTransGen_le_eqvGen _ _ _
      (stronglyConnected (.core 1) v).to_reflTransGen)
  · intro a b hab
    apply Extension.ext
    · exact (pointParameters_root c (RingHom.id F) a).symm.trans
        ((congrArg (fun t : Parameters adj (weight c) m => t.phase (.core 1)) hab).trans
          (pointParameters_root c (RingHom.id F) b))
    · exact (autEquiv hcode).injective
        (congrArg (fun t : Parameters adj (weight c) m => t.perm) hab)
  · intro t
    obtain ⟨q, hq⟩ := (autEquiv hcode).surjective t.perm
    exact ⟨⟨1, q⟩, hq⟩
  · intro z
    refine ⟨⟨z, 1⟩, (autEquiv hcode).map_one, fun v => ?_⟩
    change z * restrictRootsOfUnity (RingHom.id F) (m - 1) (c.value 1 (source v)) = z
    rw [c.one_left, map_one, mul_one]

end Field

section FiniteQuotient

variable (Q) [Finite Q]

/-- Assign a distinct path length to every label of the finite quotient. -/
def labelCode (t : Option Q) : ℕ :=
  letI := Fintype.ofFinite (Option Q)
  (Fintype.equivFin (Option Q) t).val

private theorem labelCode_injective : Injective (labelCode Q) :=
  fun _ _ h => (@Fintype.equivFin (Option Q) (Fintype.ofFinite _)).injective (Fin.ext h)

local instance : Fintype (Vertex (labelCode Q)) := Fintype.ofFinite _

/-- Every normalized scalar cocycle on a finite quotient is realized on field points. -/
def finiteFieldRealization {F : Type*} [Field F] (c : Cocycle F Q m) (hm : 2 ≤ m) :
    Extension c (RingHom.id F) ≃* Aut (product (weight c (code := labelCode Q)) m) :=
  fieldMulEquiv c hm (labelCode_injective Q)

end FiniteQuotient

end D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
