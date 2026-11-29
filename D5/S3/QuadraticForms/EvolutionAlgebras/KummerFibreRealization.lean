/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Explicit central Kummer data realize the fibres of scaled paired graph automorphisms. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedConstantPoints
import D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphAutomorphismFunctor
import Mathlib.Algebra.Group.Pi.Units

/-!
# Central Kummer fibres of scaled paired products

A compatible power law for a unit-valued cocycle determines row scales on the
Cayley subdivision. The phase at the identity core is a Kummer coordinate.
It determines the entire paired action on each nonzero permutation corner.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.KummerFibreRealization

open Function DiagonalRingMonomial
open D5.S3.FiniteGroups.CayleyDigraph.Subdivision
open PairedDigraphEvolutionAlgebra (pairedPerm GraphAut)
open PairedDigraphRingPoints (Aut Coordinates rowPerm)
open ScaledWeightedPairedDigraph (Parameters actionLinear actionLinear_apply actionAut
  automorphismMatrix monomial)
open WeightedPairedCocycleRealization (source)
open WeightedPairedDigraphRingPoints (UnitWeights)

variable {K S T Q : Type*} [CommRing K] [CommRing S] [CommRing T] [Group Q]
variable {m : ℕ} {code : Option Q → ℕ}

/-- A normalized unit cocycle whose powers are the specified coboundary. -/
structure Data (K Q : Type*) [CommRing K] [Group Q] (m : ℕ) where
  s : Q → Kˣ
  c : Q → Q → Kˣ
  s_one : s 1 = 1
  one_left : ∀ q, c 1 q = 1
  one_right : ∀ q, c q 1 = 1
  law : ∀ q r x, c q r * c (q * r) x = c r x * c q (r * x)
  power : ∀ q r, c q r ^ (m - 1) = s (q * r) / (s q * s r)

variable (D : Data K Q m) (φ : K →+* S)

/-- At exponent zero every unit is permitted, so the existing weighted
subdivision applies to the unit cocycle without any power constraint. -/
private def Data.unitCocycle : WeightedPairedCocycleRealization.Cocycle K Q 1 where
  value q r := ⟨D.c q r, by simp⟩
  one_left q := Subtype.ext (D.one_left q)
  one_right q := Subtype.ext (D.one_right q)
  law q r x := Subtype.ext (D.law q r x)

/-- Zero outside the subdivision, one on ordinary arrows and the cocycle
value on each terminal arrow. -/
abbrev Data.weight (v u : Vertex code) : K :=
  WeightedPairedCocycleRealization.weight D.unitCocycle v u

/-- Both tagged products at a vertex use the inverse of the unit of its origin. -/
def Data.rowUnit (v : Vertex code) : Kˣ := (D.s (source v))⁻¹

local notation "V" => Vertex code
local notation "E" => adj (code := code)

/-- The Kummer fibre in units. In positive exponent a ring element satisfying
the same equation is automatically a unit. -/
abbrev Data.Fibre (q : Q) := {z : Sˣ // z ^ (m - 1) = Units.map φ (D.s q)}

private theorem source_translate (q : Q) (v : V) :
    source (translateVertex q v) = q * source v := by
  cases v <;> rfl

private theorem cocycle_weight (q : Q) (v u : V) :
    φ (D.weight v u) * (Units.map φ (D.c q (source u))).val =
      (Units.map φ (D.c q (source v))).val *
        φ (D.weight (translateVertex q v) (translateVertex q u)) := by
  have h := (WeightedPairedCocycleRealization.normalizedParameters D.unitCocycle q
      |>.weight_mul_phase v u)
  change D.weight v u * (D.c q (source u)).val =
    (D.c q (source v)).val * D.weight (translateVertex q v) (translateVertex q u) at h
  change φ (D.weight v u) * φ (D.c q (source u)).val =
    φ (D.c q (source v)).val * φ (D.weight (translateVertex q v) (translateVertex q u))
  simpa only [map_mul] using congrArg φ h

/-- The explicit phases satisfy the row power and all weighted edge equations. -/
def liftParameters (q : Q) (z : D.Fibre φ q) :
    Parameters E (fun v u : V => φ (D.weight v u))
      (fun v => Units.map φ (D.rowUnit v)) m where
  perm := leftTranslation q
  phase v := z.val * Units.map φ (D.c q (source v))
  phase_pow v := by
    change (z.val * Units.map φ (D.c q (source v))) ^ (m - 1) =
      Units.map φ (D.rowUnit v) / Units.map φ (D.rowUnit (translateVertex q v))
    rw [mul_pow, z.property, ← map_pow, D.power, Data.rowUnit, Data.rowUnit, source_translate,
      ← map_div, ← map_mul]
    congr 1
    simp [div_eq_mul_inv, mul_comm, mul_assoc]
  weight_mul_phase v u := by
    change φ (D.weight v u) * (z.val.val * (Units.map φ (D.c q (source u))).val) =
      (z.val.val * (Units.map φ (D.c q (source v))).val) *
        φ (D.weight (translateVertex q v) (translateVertex q u))
    rw [mul_left_comm, mul_assoc]
    exact congrArg (z.val.val * ·) (cocycle_weight D φ q v u)

variable [Finite Q]

local instance : Fintype V := Fintype.ofFinite V
local instance : DecidableEq V := Classical.decEq V

/-- The scaled product over a coefficient ring, with all constants transported
from the base ring. -/
def product : MultilinearMap S (fun _ : Fin m => Coordinates S V) (Coordinates S V) :=
  ScaledWeightedPairedDigraph.product (fun v u => φ (D.weight v u))
    (fun v => Units.map φ (D.rowUnit v)) m

/-- The Kummer point gives an actual product automorphism. -/
def lift (hm : 2 ≤ m) (q : Q) (z : D.Fibre φ q) :
    Aut (product (code := code) D φ) :=
  actionAut (by omega) (liftParameters (code := code) D φ q z)

/-- The cocycle gives the coefficient of the composite lift. -/
def mulFibre {q r : Q} (z : D.Fibre φ q) (y : D.Fibre φ r) : D.Fibre φ (q * r) :=
  ⟨z.val * y.val * Units.map φ (D.c q r), by
    rw [mul_pow, mul_pow, z.property, y.property, ← map_pow, D.power, ← map_mul,
      ← map_mul]
    congr 1
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]⟩

omit [Finite Q] in
private theorem paired_translate_mul (q r : Q) (i : V ⊕ V) :
    pairedPerm (leftTranslation (q * r)).val i =
      pairedPerm (leftTranslation q).val (pairedPerm (leftTranslation r).val i) := by
  have h (v : V) : translateVertex (q * r) v = translateVertex q (translateVertex r v) := by
    cases v <;> simp [translateVertex, mul_assoc]
  cases i with
  | inl v => exact congrArg Sum.inl (h v)
  | inr v => exact congrArg Sum.inr (h v)

/-- Composition of the actual lifts is the central Kummer multiplication. -/
theorem lift_mul (hm : 2 ≤ m) {q r : Q} (z : D.Fibre φ q) (y : D.Fibre φ r) :
    lift (code := code) D φ hm q z * lift D φ hm r y =
      lift D φ hm (q * r) (mulFibre D φ z y) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext j
  obtain ⟨i, rfl⟩ := (pairedPerm (leftTranslation (q * r)).val).surjective j
  let zq := liftParameters (code := code) D φ q z
  let yr := liftParameters (code := code) D φ r y
  let zy := liftParameters (code := code) D φ (q * r) (mulFibre D φ z y)
  change actionLinear zq (actionLinear yr x) (pairedPerm zy.perm.val i) =
    actionLinear zy x (pairedPerm zy.perm.val i)
  have hp : pairedPerm zy.perm.val i = pairedPerm zq.perm.val (pairedPerm yr.perm.val i) :=
    paired_translate_mul q r i
  conv_lhs => rw [hp, actionLinear_apply, actionLinear_apply]
  rw [actionLinear_apply]
  have hphase (v : V) :
      zq.phase (translateVertex r v) * yr.phase v = zy.phase v := by
    change (z.val * Units.map φ (D.c q (source (translateVertex r v)))) *
      (y.val * Units.map φ (D.c r (source v))) =
      (z.val * y.val * Units.map φ (D.c q r)) * Units.map φ (D.c (q * r) (source v))
    rw [source_translate, mul_assoc (z.val * y.val), ← map_mul, D.law, map_mul]
    ac_rfl
  cases i with
  | inl v =>
    exact (mul_assoc _ _ _).symm.trans
      (congrArg (fun a : Sˣ => a.val * x (.inl v)) (hphase v))
  | inr v =>
    exact (mul_assoc _ _ _).symm.trans
      (congrArg (fun a : Sˣ => a.val * x (.inr v)) (hphase v))

/-- Transport a Kummer coordinate by a ring map, including maps into the zero ring. -/
def mapFibre (f : S →+* T) {q : Q} (z : D.Fibre φ q) : D.Fibre (f.comp φ) q :=
  ⟨Units.map f z.val, by rw [← map_pow, z.property]; rfl⟩

/-- Entrywise coefficient maps commute with the explicit action. -/
theorem lift_natural (hm : 2 ≤ m) (f : S →+* T) {q : Q} (z : D.Fibre φ q)
    (x : Coordinates S V) (j : V ⊕ V) :
    f ((lift D φ hm q z).val x j) =
      (lift D (f.comp φ) hm q (mapFibre D φ f z)).val (f ∘ x) j := by
  obtain ⟨i, rfl⟩ := (pairedPerm (leftTranslation q).val).surjective j
  let t := liftParameters (code := code) D φ q z
  let t' := liftParameters (code := code) D (f.comp φ) q (mapFibre D φ f z)
  change f (actionLinear t x (pairedPerm t.perm.val i)) =
    actionLinear t' (f ∘ x) (pairedPerm t'.perm.val i)
  rw [actionLinear_apply, actionLinear_apply]
  cases i with
  | inl v =>
    change f ((z.val.val * φ (D.c q (source v)).val) * x (.inl v)) = _
    simp only [t', liftParameters, mapFibre, map_mul, RingHom.comp_apply, comp_apply]
    rfl
  | inr v =>
    change f ((z.val.val * φ (D.c q (source v)).val) * x (.inr v)) = _
    simp only [t', liftParameters, mapFibre, map_mul, RingHom.comp_apply, comp_apply]
    rfl

private def taggedRoot : V ⊕ V := .inl (.core 1)

omit [Finite Q] in
private theorem row_injective (hcode : Injective code) :
    Injective (fun q : Q => rowPerm E (leftTranslation q)) := by
  intro q r h
  apply (autEquiv hcode).injective
  apply Subtype.ext
  apply Equiv.ext
  intro v
  exact Sum.inl.inj (congrArg (fun p : Equiv.Perm (V ⊕ V) => p.symm (.inl v)) h)

private theorem lift_root (hm : 2 ≤ m) {q : Q} (z : D.Fibre φ q) :
    (lift D φ hm q z).val (fun _ => 1) (pairedPerm (leftTranslation (code := code) q).val
      taggedRoot) = z.val.val := by
  let t := liftParameters (code := code) D φ q z
  change actionLinear t (fun _ => 1) (pairedPerm t.perm.val taggedRoot) = _
  rw [actionLinear_apply]
  change (z.val * Units.map φ (D.c q 1)).val * 1 = _
  rw [D.one_right, map_one, mul_one, mul_one]

omit [Finite Q] in
private theorem parameters_ext {w : V → V → S} {d : V → Sˣ}
    {t u : Parameters E w d m} (hp : t.perm = u.perm) (ha : t.phase = u.phase) : t = u := by
  cases t
  cases u
  cases hp
  cases ha
  rfl

set_option maxHeartbeats 600000 in
-- The uniqueness proof elaborates over the dependent corner ring.
/-- Every nonzero permutation corner has a unique quotient label and a unique
Kummer coordinate. The recovered phase at each vertex is that coordinate times
the cocycle at its origin, on both tags. -/
theorem classify_fibre (hm : 2 ≤ m) (hcode : Injective code)
    (a : Aut (product (code := code) D φ)) (p : Equiv.Perm (V ⊕ V))
    (hp : permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p ≠ 0) :
    let h := monomial hm a
    let π := cornerProjection h.partition p
    ∃! b : Σ q : Q, D.Fibre (π.comp φ) q,
      p = rowPerm E (leftTranslation b.1) ∧
      ∀ x i, π (a.val x i) = (lift D (π.comp φ) hm b.1 b.2).val (π ∘ x) i := by
  classical
  let h := monomial hm a
  let π := cornerProjection h.partition p
  let C := (h.partition.idem p).Corner
  let ψ := π.comp φ
  have hw : UnitWeights E (D.weight (code := code)) :=
    WeightedPairedCocycleRealization.unitWeights D.unitCocycle
  obtain ⟨t, ht, ha⟩ :=
    ScaledWeightedPairedDigraph.classify_corner hm adj_irrefl (hw.map φ) a p hp
  obtain ⟨q, hq⟩ := (autEquiv hcode).surjective t.perm
  change leftTranslation q = t.perm at hq
  have hrow : p = rowPerm E (leftTranslation q) := ht.trans (congrArg (rowPerm E) hq.symm)
  let z : D.Fibre ψ q := ⟨t.phase (.core 1), by
    have he := t.phase_pow (.core 1)
    rw [← hq] at he
    change t.phase (.core 1) ^ (m - 1) =
      Units.map ψ ((D.s 1)⁻¹) / Units.map ψ ((D.s (q * 1))⁻¹) at he
    simpa [D.s_one] using he⟩
  let liftPar := liftParameters (code := code) D ψ q z
  -- Use exponent zero for the comparison: every unit is then a phase.
  let asUnitPhase (u : Cˣ) : rootsOfUnity (1 - 1) C :=
    ⟨u, by simp⟩
  let forgetPow (u : Parameters E (fun v w => ψ (D.weight v w))
      (fun v => Units.map ψ (D.rowUnit v)) m) :
      WeightedPairedDigraphEvolutionAlgebra.Parameters E (fun v w => ψ (D.weight v w)) 1 :=
    ⟨u.perm, fun v => asUnitPhase (u.phase v), u.weight_mul_phase⟩
  have hweak (v : V) : Relation.EqvGen E (.core 1) v :=
    Relation.EqvGen.transGen_le_eqvGen E _ _ (stronglyConnected (.core 1) v)
  obtain ⟨ζ, hζ, _⟩ := WeightedPairedDigraphEvolutionAlgebra.phase_fiber
    (.core 1) hweak (fun v u huv => ((hw v u).1 huv).map ψ)
    (forgetPow t) (forgetPow liftPar) hq.symm
  have hphase (v : V) : t.phase v = ζ.val * liftPar.phase v :=
    congrArg Subtype.val (hζ v)
  have hzeta : ζ.val = 1 := by
    have he := hphase (.core 1)
    change z.val = ζ.val * (z.val * Units.map ψ (D.c q 1)) at he
    rw [D.one_right, map_one, mul_one] at he
    exact mul_right_cancel (one_mul z.val |>.trans he) |>.symm
  have heq : t = liftPar := by
    have hph : t.phase = liftPar.phase := funext fun v => by rw [hphase, hzeta, one_mul]
    exact parameters_ext hq.symm hph
  have haction (x : Coordinates S V) (i : V ⊕ V) :
      π (a.val x i) = (lift D ψ hm q z).val (π ∘ x) i := by
    obtain ⟨j, rfl⟩ := (pairedPerm t.perm.val).surjective i
    exact (ha x j).trans (congrArg (fun s => actionLinear s (π ∘ x)
      (pairedPerm t.perm.val j)) heq)
  refine ⟨⟨q, z⟩, ⟨hrow, haction⟩, ?_⟩
  change ∀ b : Σ r, D.Fibre ψ r, _ → b = ⟨q, z⟩
  rintro ⟨r, y⟩ ⟨hr, hy⟩
  have hqr := row_injective hcode (hr.symm.trans hrow)
  dsimp at hqr
  subst r
  let j := pairedPerm (leftTranslation (code := code) q).val taggedRoot
  have hyz : (lift D ψ hm q y).val (π ∘ (fun _ => 1)) j =
      (lift D ψ hm q z).val (π ∘ (fun _ => 1)) j :=
    (hy (fun _ => 1) j).symm.trans (haction (fun _ => 1) j)
  have hone : π ∘ (fun _ : V ⊕ V => (1 : S)) = fun _ => (1 : C) :=
    funext fun _ => map_one π
  rw [hone, show j = _ from rfl, lift_root D ψ hm y, lift_root D ψ hm z] at hyz
  have : y = z := Subtype.ext (Units.ext hyz)
  subst y
  rfl

section Simplicity

open PairedDigraphRingPoints (naturalBasis diagonal_apply)
open WeightedPairedDigraphEvolutionAlgebra (IsSimple)
open scoped BigOperators

/-- The scaled paired product is simple over every field receiving the
coefficient map. -/
theorem simple_over {L : Type*} [Field L] (ψ : K →+* L) (hm : 2 ≤ m) :
    IsSimple (product (code := code) D ψ) := by
  classical
  let w (v u : V) := ψ (D.weight v u)
  let d (v : V) : Lˣ := Units.map ψ (D.rowUnit v)
  let B := WeightedPairedDigraphEvolutionAlgebra.productBasis w
  let B' := ScaledWeightedPairedDigraph.productBasis w d
  let μ := WeightedPairedDigraphEvolutionAlgebra.product w m
  let ν := product (code := code) D ψ
  let Ls := B.equiv B' (Equiv.refl _)
  have hLs (i : V ⊕ V) : Ls (B i) = B' i := by simp [Ls]
  have hscale (i : V ⊕ V) :
      B' i = (Sum.elim d d i).val • B i := by
    exact Module.Basis.unitsSMul_apply i
  have hproduct (x : Fin m → Coordinates L V) : ν x = Ls (μ x) := by
    change PairedDigraphRingPoints.diagonal naturalBasis B' m x =
      Ls (PairedDigraphRingPoints.diagonal naturalBasis B m x)
    simp only [diagonal_apply, map_sum, map_smul, hLs]
  have hspan : Submodule.span L (Set.range ν) = ⊤ := by
    rw [← B'.span_eq]
    apply le_antisymm (B'.span_eq ▸ le_top)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨fun _ => naturalBasis i,
      ScaledWeightedPairedDigraph.product_constant (by omega) i⟩
  have hw : UnitWeights E w :=
    (WeightedPairedCocycleRealization.unitWeights D.unitCocycle).map ψ
  have connected (v u : V) : Relation.ReflTransGen (fun a b => w a b ≠ 0) v u :=
    Relation.ReflTransGen.mono (fun a b hab => ((hw a b).1 hab).ne_zero) v u
      (stronglyConnected v u).to_reflTransGen
  have : Nonempty V := ⟨.core 1⟩
  have hsimple : IsSimple μ :=
    (WeightedPairedDigraphEvolutionAlgebra.simple_iff hm).mpr connected
  refine ⟨hspan ▸ top_ne_bot, fun I hI => hsimple.2 I ?_⟩
  rintro x ⟨j, hj⟩
  change PairedDigraphRingPoints.diagonal naturalBasis B m x ∈ I
  rw [diagonal_apply]
  apply Submodule.sum_mem
  intro i _
  by_cases hz : x j i = 0
  · have hp : (∏ k, naturalBasis.equivFun (x k) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hz
    rw [hp, zero_smul]
    exact I.zero_mem
  · let j₀ : Fin m := ⟨0, by omega⟩
    let y (k : Fin m) := if k = j₀ then x j else naturalBasis i
    have hy : ν y ∈ I := hI y ⟨j₀, by simpa [y] using hj⟩
    rw [hproduct, show μ y = x j i • B i from
      WeightedPairedDigraphEvolutionAlgebra.product_isolate hm (x j) i,
      map_smul, hLs, hscale] at hy
    exact I.smul_mem _ ((I.smul_mem_iff (Sum.elim d d i).ne_zero).mp
      ((I.smul_mem_iff hz).mp hy))

end Simplicity

section GlobalPoints

open scoped BigOperators

variable [Fintype Q]

/-- A complete quotient partition and one Kummer coordinate with its power
prescribed on each part. -/
@[ext] structure Points where
  e : Q → S
  partition : CompleteOrthogonalIdempotents e
  z : S
  power : z ^ (m - 1) = ∑ q, e q * φ (D.s q).val

private def taggedSource (i : V ⊕ V) : Q := Sum.elim source source i

private abbrev forward (q : Q) : Equiv.Perm (V ⊕ V) :=
  pairedPerm (leftTranslation (code := code) q).val

omit [Fintype Q] in
private theorem lift_apply_at (hm : 2 ≤ m) {q : Q} (z : D.Fibre φ q)
    (x : Coordinates S V) (i : V ⊕ V) :
    (lift D φ hm q z).val x (forward q i) =
      z.val.val * φ (D.c q (taggedSource i)).val * x i := by
  cases i <;> exact ScaledWeightedPairedDigraph.actionLinear_apply
    (liftParameters D φ q z) x _

omit [Finite Q] in
private theorem project_partition (P : Points D φ) (q r : Q) :
    letI := Classical.decEq Q
    cornerProjection P.partition q (P.e r) = if r = q then 1 else 0 := by
  classical
  by_cases h : r = q
  · subst r
    rw [ite_eq_left rfl]
    apply Subtype.ext
    rw [cornerProjection_val, (P.partition.idem q).eq]
    rfl
  · rw [ite_eq_right h]
    apply Subtype.ext
    rw [cornerProjection_val]
    exact P.partition.ortho (Ne.symm h)

private def localPoint (hm : 2 ≤ m) (P : Points D φ) (q : Q) :
    D.Fibre ((cornerProjection P.partition q).comp φ) q := by
  classical
  let π := cornerProjection P.partition q
  have hz : (π P.z) ^ (m - 1) = π (φ (D.s q).val) := by
    rw [← map_pow, P.power, map_sum, Finset.sum_eq_single q]
    · rw [map_mul, project_partition D φ P q q, ite_eq_left rfl, one_mul]
    · intro r _ hr
      rw [map_mul, project_partition D φ P q r, ite_eq_right hr, zero_mul]
    · simp
  have hu : IsUnit (π P.z) :=
    (isUnit_pow_iff (by omega : m - 1 ≠ 0)).mp
      (hz ▸ ((D.s q).isUnit.map (π.comp φ)))
  refine ⟨hu.unit, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, hu.unit_spec]
  exact hz

omit [Finite Q] in
private theorem localPoint_val (hm : 2 ≤ m) (P : Points D φ) (q : Q) :
    (localPoint D φ hm P q).val.val = cornerProjection P.partition q P.z :=
  IsUnit.unit_spec _

private def pointFormula (P : Points D φ) (x : Coordinates S V) (j : V ⊕ V) : S :=
  ∑ q, P.e q * (P.z * φ (D.c q (taggedSource ((forward q).symm j))).val *
    x ((forward q).symm j))

private theorem pointFormula_corner (hm : 2 ≤ m) (P : Points D φ)
    (q : Q) (x : Coordinates S V) (j : V ⊕ V) :
    let π := cornerProjection P.partition q
    π (pointFormula D φ P x j) =
      (lift D (π.comp φ) hm q (localPoint D φ hm P q)).val (π ∘ x) j := by
  classical
  let π := cornerProjection P.partition q
  change π (pointFormula D φ P x j) = _
  rw [pointFormula, map_sum, Finset.sum_eq_single q]
  · rw [map_mul, project_partition D φ P q q, ite_eq_left rfl, one_mul, map_mul, map_mul]
    obtain ⟨i, rfl⟩ := (forward q).surjective j
    rw [Equiv.symm_apply_apply, lift_apply_at, localPoint_val]
    rfl
  · intro r _ hr
    rw [map_mul, project_partition D φ P q r, ite_eq_right hr, zero_mul]
  · simp

/-- Assemble the corner lifts of a partition point using the product
decomposition of the coefficient ring. -/
def assemble (hm : 2 ≤ m) (P : Points D φ) : Aut (product (code := code) D φ) := by
  let C (q : Q) := (P.partition.idem q).Corner
  let π := cornerProjection P.partition
  let e := P.partition.ringEquivOfComm
  let F (q : Q) : Aut (product (code := code) D ((π q).comp φ)) :=
    lift D ((π q).comp φ) hm q (localPoint D φ hm P q)
  letI (q : Q) : Algebra S (C q) := (π q).toAlgebra
  let R : Coordinates S V ≃ₗ[S] (∀ q, Coordinates (C q) V) := {
    toFun x q i := π q (x i)
    invFun x i := e.symm (fun q => x q i)
    left_inv x := funext fun i => e.symm_apply_apply (x i)
    right_inv x := funext fun q => funext fun i => congrFun (e.apply_symm_apply (fun q => x q i)) q
    map_add' x y := funext fun q => funext fun i => map_add (π q) (x i) (y i)
    map_smul' s x := funext fun q => funext fun i => map_mul (π q) s (x i) }
  let A := (R.trans (LinearEquiv.piCongrRight
    (fun q => (F q).val.restrictScalars S))).trans R.symm
  have restrict (q : Q) (x : Coordinates S V) :
      π q ∘ (A x) = (F q).val (π q ∘ x) := by
    exact congrFun (R.apply_symm_apply ((LinearEquiv.piCongrRight
      (fun q => (F q).val.restrictScalars S)) (R x))) q
  have prod (q : Q) (x : Fin m → Coordinates S V) :
      π q ∘ (product D φ x) = product D ((π q).comp φ) (fun k => π q ∘ x k) :=
    funext fun j => ScaledWeightedPairedDigraph.product_map (π q) x j
  refine ⟨A, fun x => R.injective (funext fun q => ?_)⟩
  change π q ∘ A (product D φ x) = π q ∘ product D φ (A ∘ x)
  rw [restrict, prod, prod, (F q).property]
  exact congrArg (product D ((π q).comp φ)) (funext fun k => (restrict q (x k)).symm)

private theorem assemble_apply (hm : 2 ≤ m) (P : Points D φ) (x : Coordinates S V) (j : V ⊕ V) :
    (assemble D φ hm P).val x j = pointFormula D φ P x j := by
  let e := P.partition.ringEquivOfComm
  apply e.injective
  funext q
  exact (congrFun (e.apply_symm_apply _) q).trans
    (pointFormula_corner D φ hm P q x j).symm

/-- Entrywise change of coefficient ring on the partition and scalar. -/
def mapPoints (f : S →+* T) (P : Points D φ) : Points D (f.comp φ) where
  e := f ∘ P.e
  partition := P.partition.map f
  z := f P.z
  power := by rw [← map_pow, P.power, map_sum]; simp only [map_mul, comp_apply, RingHom.comp_apply]

/-- Assembly commutes with arbitrary homomorphisms of coefficient rings. -/
theorem assemble_natural (hm : 2 ≤ m) (f : S →+* T) (P : Points D φ)
    (x : Coordinates S V) (j : V ⊕ V) :
    f ((assemble D φ hm P).val x j) =
      (assemble D (f.comp φ) hm (mapPoints D φ f P)).val (f ∘ x) j := by
  rw [assemble_apply, assemble_apply]
  simp only [pointFormula, map_sum, map_mul, mapPoints, comp_apply, RingHom.comp_apply]

omit [Finite Q] [Fintype Q] in
private theorem forward_root (q : Q) :
    forward (code := code) q taggedRoot = .inl (.core q) := by
  change (Sum.inl (Vertex.core (q * 1)) : V ⊕ V) = _
  rw [mul_one]

private theorem assemble_root (hm : 2 ≤ m) (P : Points D φ) (q : Q) :
    (assemble D φ hm P).val (Pi.single taggedRoot 1)
      (.inl (.core q) : V ⊕ V) = P.e q * P.z := by
  classical
  rw [assemble_apply, pointFormula, Finset.sum_eq_single q]
  · rw [← forward_root (code := code) q, Equiv.symm_apply_apply]
    simp [taggedSource, taggedRoot, source, D.one_right]
  · intro r _ hr
    have hne : (forward r).symm (.inl (.core q) : V ⊕ V) ≠ taggedRoot := by
      intro h
      have he := congrArg (forward r) h
      rw [Equiv.apply_symm_apply, forward_root] at he
      exact hr (Vertex.core.inj (Sum.inl.inj he.symm))
    rw [Pi.single_eq_of_ne hne, mul_zero, mul_zero]
  · simp

private theorem assemble_injective (hm : 2 ≤ m) :
    Injective (assemble (code := code) D φ hm) := by
  intro P U h
  have he (q : Q) : P.e q * P.z = U.e q * U.z := by
    rw [← assemble_root D φ hm P q, ← assemble_root D φ hm U q, h]
  have hz : P.z = U.z := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun q _ => he q)
    rw [← Finset.sum_mul, ← Finset.sum_mul, P.partition.complete, U.partition.complete,
      one_mul, one_mul] at hs
    exact hs
  have hu : IsUnit P.z := by
    let e := P.partition.ringEquivOfComm
    have hunit : IsUnit (e P.z) := Pi.isUnit_iff.mpr fun q => by
      change IsUnit (cornerProjection P.partition q P.z)
      rw [← localPoint_val D φ hm P q]
      exact (localPoint D φ hm P q).val.isUnit
    simpa only [RingEquiv.symm_apply_apply] using hunit.map e.symm
  exact Points.ext (funext fun q => hu.mul_right_cancel ((he q).trans
    (congrArg (U.e q * ·) hz.symm))) hz

private theorem assemble_surjective (hm : 2 ≤ m) (hcode : Injective code) :
    Surjective (assemble (code := code) D φ hm) := by
  classical
  intro a
  let pData := monomial hm a
  let parts := pData.partition
  let label (q : Q) := rowPerm E (leftTranslation q)
  let ep (p : Equiv.Perm (V ⊕ V)) :=
    permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p
  let π := cornerProjection parts
  let split := parts.ringEquivOfComm
  have classified (p : Equiv.Perm (V ⊕ V)) (hp : ep p ≠ 0) :
      ∃ b : Σ q : Q, D.Fibre ((π p).comp φ) q, p = label b.1 ∧
        ∀ x i, π p (a.val x i) = (lift D ((π p).comp φ) hm b.1 b.2).val (π p ∘ x) i :=
    (classify_fibre D φ hm hcode a p hp).exists
  choose b hlabel hlift using classified
  let e (q : Q) := ep (label q)
  have he : CompleteOrthogonalIdempotents e := by
    apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    refine ⟨fun q r h => parts.ortho (fun heq => h (row_injective hcode heq)), ?_⟩
    let emb : Q ↪ Equiv.Perm (V ⊕ V) := ⟨label, row_injective hcode⟩
    change (∑ q, ep (emb q)) = 1
    rw [← Finset.sum_map, ← parts.complete]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    by_contra hn
    exact hp (Finset.mem_map.mpr ⟨(b p hn).1, Finset.mem_univ _, (hlabel p hn).symm⟩)
  let localZ (p : Equiv.Perm (V ⊕ V)) : (parts.idem p).Corner :=
    if hp : ep p ≠ 0 then (b p hp).2.val.val else 0
  let z := split.symm localZ
  have hz (p : Equiv.Perm (V ⊕ V)) : π p z = localZ p :=
    congrFun (split.apply_symm_apply localZ) p
  have hzero (p : Equiv.Perm (V ⊕ V)) (hp : ep p = 0) (u v : S) :
      π p u = π p v := by
    apply Subtype.ext
    change (cornerProjection parts p u).val = (cornerProjection parts p v).val
    rw [cornerProjection_val, cornerProjection_val]
    change ep p * u = ep p * v
    rw [hp, zero_mul, zero_mul]
  have hpart (p : Equiv.Perm (V ⊕ V)) (hp : ep p ≠ 0) (r : Q) :
      π p (e r) = if r = (b p hp).1 then 1 else 0 := by
    by_cases hr : r = (b p hp).1
    · rw [ite_eq_left hr]
      apply Subtype.ext
      rw [cornerProjection_val]
      have hh : ep p = e r := congrArg ep ((hlabel p hp).trans (congrArg label hr.symm))
      rw [← hh]
      exact (parts.idem p).eq
    · rw [ite_eq_right hr]
      apply Subtype.ext
      rw [cornerProjection_val]
      exact parts.ortho (fun h => hr (row_injective hcode (h.symm.trans (hlabel p hp))))
  have hpow : z ^ (m - 1) = ∑ q, e q * φ (D.s q).val := by
    apply split.injective
    funext p
    change π p (z ^ (m - 1)) = π p (∑ q, e q * φ (D.s q).val)
    by_cases hp : ep p = 0
    · exact hzero p hp _ _
    have hb := congrArg Units.val (b p hp).2.property
    have hscalar : π p z = (b p hp).2.val.val := (hz p).trans (dite_eq_left hp)
    rw [map_pow, hscalar, map_sum, Finset.sum_eq_single (b p hp).1]
    · rw [map_mul, hpart p hp, ite_eq_left rfl, one_mul]
      exact hb
    · intro r _ hr
      rw [map_mul, hpart p hp, ite_eq_right hr, zero_mul]
    · simp
  let P : Points D φ := ⟨e, he, z, hpow⟩
  refine ⟨P, ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext i
  rw [assemble_apply]
  apply split.injective
  funext p
  change π p (pointFormula D φ P x i) = π p (a.val x i)
  by_cases hp : ep p = 0
  · exact hzero p hp _ _
  rw [pointFormula, map_sum, Finset.sum_eq_single (b p hp).1]
  · let q := (b p hp).1
    rw [map_mul, show π p (P.e q) = 1 from (hpart p hp q).trans (ite_eq_left rfl),
      one_mul, map_mul, map_mul, show π p P.z = (b p hp).2.val.val from
        (hz p).trans (dite_eq_left hp), hlift p hp]
    obtain ⟨j, rfl⟩ := (forward ((b p hp).1)).surjective i
    rw [Equiv.symm_apply_apply, lift_apply_at]
    rfl
  · intro r _ hr
    rw [map_mul, show π p (P.e r) = 0 from (hpart p hp r).trans (ite_eq_right hr), zero_mul]
  · simp

/-- Every automorphism over a coefficient ring is assembled from exactly one
quotient partition and scalar with the prescribed Kummer power. -/
def pointsEquiv (hm : 2 ≤ m) (hcode : Injective code) :
    Points D φ ≃ Aut (product (code := code) D φ) :=
  Equiv.ofBijective (assemble D φ hm)
    ⟨assemble_injective D φ hm, assemble_surjective D φ hm hcode⟩

open WeightedPairedConstantPoints (Partition convolution product_partition)

omit [Finite Q] in
private def Points.asPartition (P : Points D φ) : Partition Q S := ⟨P.e, P.partition⟩

omit [Finite Q] in
private theorem map_supported_sum {I : Type*} [Fintype I]
    {C : Type*} [CommRing C] (π : S →+* C) (e a : I → S) (i : I)
    (hi : π (e i) = 1) (hj : ∀ j, j ≠ i → π (e j) = 0) :
    π (∑ j, e j * a j) = π (a i) := by
  classical
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_mul, hi, one_mul]
  · intro j _ hj'
    rw [map_mul, hj j hj', zero_mul]
  · simp

omit [Finite Q] in
private theorem refined_left (P U : Points D φ) (p : Q × Q) (q : Q) :
    letI := Classical.decEq Q
    cornerProjection (product_partition (P.asPartition) (U.asPartition)) p (P.e q) =
      if q = p.1 then 1 else 0 := by
  classical
  by_cases h : q = p.1
  · rw [ite_eq_left h]
    apply Subtype.ext
    rw [cornerProjection_val]
    change P.e p.1 * U.e p.2 * P.e q = P.e p.1 * U.e p.2
    rw [h, mul_right_comm, (P.partition.idem p.1).eq]
  · rw [ite_eq_right h]
    apply Subtype.ext
    rw [cornerProjection_val]
    change P.e p.1 * U.e p.2 * P.e q = 0
    rw [mul_right_comm, P.partition.ortho (Ne.symm h), zero_mul]

omit [Finite Q] in
private theorem refined_right (P U : Points D φ) (p : Q × Q) (q : Q) :
    letI := Classical.decEq Q
    cornerProjection (product_partition (P.asPartition) (U.asPartition)) p (U.e q) =
      if q = p.2 then 1 else 0 := by
  classical
  by_cases h : q = p.2
  · rw [ite_eq_left h]
    apply Subtype.ext
    rw [cornerProjection_val]
    change P.e p.1 * U.e p.2 * U.e q = P.e p.1 * U.e p.2
    rw [h, mul_assoc, (U.partition.idem p.2).eq]
  · rw [ite_eq_right h]
    apply Subtype.ext
    rw [cornerProjection_val]
    change P.e p.1 * U.e p.2 * U.e q = 0
    rw [mul_assoc, U.partition.ortho (Ne.symm h), mul_zero]

omit [Finite Q] in
private theorem refined_convolution (P U : Points D φ) (p : Q × Q) (q : Q) :
    letI := Classical.decEq Q
    cornerProjection (product_partition (P.asPartition) (U.asPartition)) p
      ((convolution (P.asPartition) (U.asPartition)).val q) =
      if q = p.1 * p.2 then 1 else 0 := by
  classical
  let h := product_partition (P.asPartition) (U.asPartition)
  let π := cornerProjection h p
  let e (r : Q × Q) := P.e r.1 * U.e r.2
  let f (r : Q × Q) : S := if q = r.1 * r.2 then 1 else 0
  have hconv : (convolution P.asPartition U.asPartition).val q = ∑ r, e r * f r := by
    change (∑ r : Q × Q, if r.1 * r.2 = q then e r else 0) = _
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : q = r.1 * r.2 <;> simp [f, hr, eq_comm]
  change π ((convolution P.asPartition U.asPartition).val q) = _
  rw [hconv, map_supported_sum π e f p]
  · by_cases hr : q = p.1 * p.2 <;> simp [f, hr]
  · apply Subtype.ext
    rw [cornerProjection_val]
    exact (h.idem p).eq
  · intro r hr
    apply Subtype.ext
    rw [cornerProjection_val]
    exact h.ortho (Ne.symm hr)

omit [Finite Q] in
private def refinementMultiplier (P U : Points D φ) : S :=
  ∑ p : Q × Q, (P.e p.1 * U.e p.2) * φ (D.c p.1 p.2).val

omit [Finite Q] in
private theorem refined_multiplier (P U : Points D φ) (p : Q × Q) :
    let π := cornerProjection (product_partition (P.asPartition) (U.asPartition)) p
    π (refinementMultiplier D φ P U) = π (φ (D.c p.1 p.2).val) := by
  let h := product_partition (P.asPartition) (U.asPartition)
  apply map_supported_sum
  · apply Subtype.ext
    rw [cornerProjection_val]
    exact (h.idem p).eq
  · intro r hr
    apply Subtype.ext
    rw [cornerProjection_val]
    exact h.ortho (Ne.symm hr)

omit [Finite Q] in
private theorem projected_power {C : Type*} [CommRing C] (π : S →+* C)
    (P : Points D φ) (q : Q) (hq : π (P.e q) = 1)
    (hoff : ∀ r, r ≠ q → π (P.e r) = 0) :
    (π P.z) ^ (m - 1) = π (φ (D.s q).val) := by
  rw [← map_pow, P.power]
  exact map_supported_sum π P.e _ q hq hoff

omit [Finite Q] in
/-- Multiplication convolves the quotient partition and multiplies the scalar
coordinates by the cocycle on the common refinement. -/
def mulPoints (P U : Points D φ) : Points D φ := by
  let part := convolution (P.asPartition) (U.asPartition)
  let h := product_partition (P.asPartition) (U.asPartition)
  refine ⟨part.val, part.property, P.z * U.z * refinementMultiplier D φ P U, ?_⟩
  apply h.ringEquivOfComm.injective
  funext p
  let π := cornerProjection h p
  change π ((P.z * U.z * refinementMultiplier D φ P U) ^ (m - 1)) =
    π (∑ q, part.val q * φ (D.s q).val)
  classical
  have hP := projected_power D φ π P p.1
    ((refined_left D φ P U p p.1).trans (ite_eq_left rfl))
    (fun r hr => (refined_left D φ P U p r).trans (ite_eq_right hr))
  have hU := projected_power D φ π U p.2
    ((refined_right D φ P U p p.2).trans (ite_eq_left rfl))
    (fun r hr => (refined_right D φ P U p r).trans (ite_eq_right hr))
  rw [map_pow, map_mul, map_mul, mul_pow, mul_pow, hP, hU, refined_multiplier D φ P U p,
    ← map_pow, ← map_mul, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
  rw [map_supported_sum π part.val _ (p.1 * p.2)
    ((refined_convolution D φ P U p _).trans (ite_eq_left rfl))
    (fun r hr => (refined_convolution D φ P U p r).trans (ite_eq_right hr))]
  change π (φ (D.s p.1 * D.s p.2 * D.c p.1 p.2 ^ (m - 1)).val) = _
  exact congrArg (fun a : Kˣ => π (φ a.val)) (by
    rw [D.power]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc])

private def fibreOfValue {C : Type*} [CommRing C] (ψ : K →+* C)
    (hm : 2 ≤ m) (q : Q) (v : C) (hv : v ^ (m - 1) = ψ (D.s q).val) :
    D.Fibre ψ q := by
  have hu := (isUnit_pow_iff (by omega : m - 1 ≠ 0)).mp (hv ▸ (D.s q).isUnit.map ψ)
  refine ⟨hu.unit, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, hu.unit_spec]
  exact hv

private theorem projected_assemble {C : Type*} [CommRing C] (π : S →+* C)
    (hm : 2 ≤ m) (P : Points D φ) (q : Q)
    (hq : π (P.e q) = 1) (hoff : ∀ r, r ≠ q → π (P.e r) = 0)
    (z : D.Fibre (π.comp φ) q) (hz : π P.z = z.val.val)
    (x : Coordinates S V) (i : V ⊕ V) :
    π ((assemble D φ hm P).val x i) =
      (lift D (π.comp φ) hm q z).val (π ∘ x) i := by
  rw [assemble_apply, pointFormula, map_supported_sum π P.e _ q hq hoff]
  obtain ⟨j, rfl⟩ := (forward q).surjective i
  rw [Equiv.symm_apply_apply, lift_apply_at, map_mul, map_mul, hz]
  rfl

/-- The explicit refinement formula agrees with composition over the
coefficient ring. -/
theorem assemble_mul (hm : 2 ≤ m) (P U : Points D φ) :
    assemble (code := code) D φ hm (mulPoints D φ P U) =
      assemble D φ hm P * assemble D φ hm U := by
  classical
  let h := product_partition P.asPartition U.asPartition
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext i
  apply h.ringEquivOfComm.injective
  funext p
  let π := cornerProjection h p
  let ψ := π.comp φ
  let M := mulPoints D φ P U
  have hP : π (P.e p.1) = 1 := (refined_left D φ P U p p.1).trans (ite_eq_left rfl)
  have hP' (r : Q) (hr : r ≠ p.1) : π (P.e r) = 0 :=
    (refined_left D φ P U p r).trans (ite_eq_right hr)
  have hU : π (U.e p.2) = 1 := (refined_right D φ P U p p.2).trans (ite_eq_left rfl)
  have hU' (r : Q) (hr : r ≠ p.2) : π (U.e r) = 0 :=
    (refined_right D φ P U p r).trans (ite_eq_right hr)
  have hM : π (M.e (p.1 * p.2)) = 1 :=
    (refined_convolution D φ P U p _).trans (ite_eq_left rfl)
  have hM' (r : Q) (hr : r ≠ p.1 * p.2) : π (M.e r) = 0 :=
    (refined_convolution D φ P U p r).trans (ite_eq_right hr)
  let z := fibreOfValue D ψ hm p.1 (π P.z) (projected_power D φ π P p.1 hP hP')
  let y := fibreOfValue D ψ hm p.2 (π U.z) (projected_power D φ π U p.2 hU hU')
  have hz : z.val.val = π P.z := IsUnit.unit_spec _
  have hy : y.val.val = π U.z := IsUnit.unit_spec _
  have hzMul : π M.z = (mulFibre D ψ z y).val.val := by
    change π (P.z * U.z * refinementMultiplier D φ P U) =
      z.val.val * y.val.val * π (φ (D.c p.1 p.2).val)
    rw [map_mul, map_mul, hz, hy, refined_multiplier D φ P U p]
  change π ((assemble D φ hm M).val x i) =
    π ((assemble D φ hm P).val ((assemble D φ hm U).val x) i)
  rw [projected_assemble D φ π hm M (p.1 * p.2) hM hM' _ hzMul,
    projected_assemble D φ π hm P p.1 hP hP' z hz.symm]
  have hau : π ∘ (assemble D φ hm U).val x = (lift D ψ hm p.2 y).val (π ∘ x) :=
    funext (projected_assemble D φ π hm U p.2 hU hU' y hy.symm x)
  rw [hau]
  exact congrArg (fun a : Aut (product (code := code) D ψ) => a.val (π ∘ x) i)
    (lift_mul D ψ hm z y).symm

end GlobalPoints

section AffinePoints

open Polynomial
open scoped Polynomial BigOperators

variable [Fintype Q] [Algebra K S]

private def kummerPolynomial : (Q → K)[X] :=
  X ^ (m - 1) - Polynomial.C (fun q => (D.s q).val)

/-- The coordinate algebra obtained by adjoining a root to the algebra of
functions on the constant quotient. -/
abbrev CoordinateRing := AdjoinRoot (kummerPolynomial D)

private def coefficients (f : CoordinateRing D →ₐ[K] S) : (Q → K) →ₐ[K] S :=
  f.comp (IsScalarTower.toAlgHom K (Q → K) (CoordinateRing D))

private def ringToPoint (f : CoordinateRing D →ₐ[K] S) :
    Points D (algebraMap K S) := by
  classical
  let C := PairedDigraphAutomorphismFunctor.constantPoints (K := K) (H := Q) (S := S)
  let e := C (coefficients D f)
  let z := f (AdjoinRoot.root (kummerPolynomial D))
  refine ⟨e.val, e.property, z, ?_⟩
  have h := congrArg f (AdjoinRoot.eval₂_root (kummerPolynomial D))
  change f ((X ^ (m - 1) - Polynomial.C (fun q => (D.s q).val)).eval₂
    (AdjoinRoot.of (kummerPolynomial D)) (AdjoinRoot.root (kummerPolynomial D))) = f 0 at h
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_zero, map_sub, map_pow, sub_eq_zero] at h
  have hc : PairedDigraphAutomorphismFunctor.sumAlgHom e = coefficients D f :=
    C.symm_apply_apply _
  change z ^ (m - 1) = ∑ q, e.val q * algebraMap K S (D.s q).val
  rw [show z ^ (m - 1) = coefficients D f (fun q => (D.s q).val) from h, ← hc]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private def pointToRing (P : Points D (algebraMap K S)) :
    CoordinateRing D →ₐ[K] S :=
  AdjoinRoot.liftAlgHom (kummerPolynomial D)
    (PairedDigraphAutomorphismFunctor.sumAlgHom P.asPartition) P.z (by
      change (X ^ (m - 1) - Polynomial.C (fun q => (D.s q).val)).eval₂
        (PairedDigraphAutomorphismFunctor.sumAlgHom P.asPartition).toRingHom P.z = 0
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, sub_eq_zero]
      rw [P.power]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private theorem coefficients_lift (P : Points D (algebraMap K S)) :
    coefficients D (pointToRing D P) =
      PairedDigraphAutomorphismFunctor.sumAlgHom P.asPartition := by
  ext a
  change (pointToRing D P) (AdjoinRoot.of (kummerPolynomial D) a) = _
  simp only [pointToRing, AdjoinRoot.liftAlgHom_of]

/-- Maps out of the Kummer coordinate algebra are exactly the partition
points, including over rings with nilpotents or with zero equal to one. -/
def affinePoints : (CoordinateRing D →ₐ[K] S) ≃ Points D (algebraMap K S) where
  toFun := ringToPoint D
  invFun := pointToRing D
  left_inv f := by
    classical
    apply AdjoinRoot.algHom_ext'
    · change (coefficients D (pointToRing D (ringToPoint D f))) = coefficients D f
      rw [coefficients_lift]
      exact (PairedDigraphAutomorphismFunctor.constantPoints (K := K) (H := Q)
        (S := S)).symm_apply_apply _
    · exact AdjoinRoot.liftAlgHom_root _ _ _ _
  right_inv P := by
    classical
    apply Points.ext
    · change ((PairedDigraphAutomorphismFunctor.constantPoints (K := K) (H := Q)
        (S := S)) (coefficients D (pointToRing D P))).val = P.e
      rw [coefficients_lift]
      exact congrArg Subtype.val ((PairedDigraphAutomorphismFunctor.constantPoints (K := K)
        (H := Q) (S := S)).apply_symm_apply P.asPartition)
    · exact AdjoinRoot.liftAlgHom_root _ _ _ _

variable [Algebra K T]

private theorem mappedCoefficients (g : S →ₐ[K] T) :
    g.toRingHom.comp (algebraMap K S) = algebraMap K T :=
  RingHom.ext (fun a => g.commutes a)

omit [Finite Q] in
private theorem cast_point_coordinates {ψ ψ' : K →+* T} (he : ψ = ψ') (P : Points D ψ) :
    (he ▸ P : Points D ψ').e = P.e ∧ (he ▸ P : Points D ψ').z = P.z := by
  cases he
  exact ⟨rfl, rfl⟩

private theorem affinePoints_map (f : CoordinateRing D →ₐ[K] S) (g : S →ₐ[K] T) :
    (mappedCoefficients g ▸ mapPoints D (algebraMap K S) g.toRingHom (affinePoints D f)) =
      affinePoints D (g.comp f) := by
  classical
  obtain ⟨he, hz⟩ := cast_point_coordinates D (mappedCoefficients g)
    (mapPoints D (algebraMap K S) g.toRingHom (affinePoints D f))
  exact Points.ext (he.trans rfl) (hz.trans rfl)

private theorem cast_assemble {ψ ψ' : K →+* T} (he : ψ = ψ') (P : Points D ψ)
    (hm : 2 ≤ m) (x : Coordinates T V) (i : V ⊕ V) :
    (assemble D ψ hm P).val x i = (assemble D ψ' hm (he ▸ P)).val x i := by
  cases he
  rfl

/-- Evaluation on the coordinate algebra represents the automorphism points. -/
def affineAut (hm : 2 ≤ m) (hcode : Injective code) :
    (CoordinateRing D →ₐ[K] S) ≃ Aut (product (code := code) D (algebraMap K S)) :=
  (affinePoints D).trans (pointsEquiv D (algebraMap K S) hm hcode)

/-- The affine point identification commutes with maps of coefficient algebras
on every input and output coordinate. -/
theorem affineAut_natural (hm : 2 ≤ m) (hcode : Injective code)
    (f : CoordinateRing D →ₐ[K] S) (g : S →ₐ[K] T)
    (x : Coordinates S V) (i : V ⊕ V) :
    g ((affineAut D hm hcode f).val x i) =
      (affineAut D hm hcode (g.comp f)).val (g ∘ x) i := by
  have hn := assemble_natural D (algebraMap K S) hm g.toRingHom (affinePoints D f) x i
  have hp := cast_assemble D (mappedCoefficients g)
    (mapPoints D (algebraMap K S) g.toRingHom (affinePoints D f)) hm (g ∘ x) i
  rw [affinePoints_map D f g] at hp
  exact hn.trans hp

omit [Finite Q] in
/-- Convolution of coordinate algebra maps using the common refinement of the
two quotient partitions. -/
def affineMul (f g : CoordinateRing D →ₐ[K] S) : CoordinateRing D →ₐ[K] S :=
  (affinePoints D).symm (mulPoints D (algebraMap K S) (affinePoints D f) (affinePoints D g))

/-- Convolution of affine points represents composition of automorphisms. -/
theorem affineAut_mul (hm : 2 ≤ m) (hcode : Injective code)
    (f g : CoordinateRing D →ₐ[K] S) :
    affineAut D hm hcode (affineMul D f g) = affineAut D hm hcode f * affineAut D hm hcode g := by
  change assemble D (algebraMap K S) hm (affinePoints D (affineMul D f g)) =
    assemble D (algebraMap K S) hm (affinePoints D f) *
      assemble D (algebraMap K S) hm (affinePoints D g)
  rw [affineMul, Equiv.apply_symm_apply, assemble_mul]

end AffinePoints

end D5.S3.QuadraticForms.EvolutionAlgebras.KummerFibreRealization
