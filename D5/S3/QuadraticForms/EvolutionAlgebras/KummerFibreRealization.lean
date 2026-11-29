/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Explicit central Kummer data realize the fibres of scaled paired graph automorphisms. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization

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

end D5.S3.QuadraticForms.EvolutionAlgebras.KummerFibreRealization
