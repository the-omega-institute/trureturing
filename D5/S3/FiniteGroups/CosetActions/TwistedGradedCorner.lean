/- GID: D5/S3/FiniteGroups/CosetActions/TwistedGradedCorner
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CosetActions/TwistedGradedCorner
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nondegenerate inverse-degree products force one-dimensional saturated grades. -/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Etale.Basic
import D5.S3.FiniteGroups.CosetActions.TransitiveEtaleAction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Etale.Field
import OmegaBuild.Commands

/-!
The homogeneous spanning argument comes from Davydov–Simmons, *On Lagrangian algebras in
group-theoretical modular categories*, [Lemma 2.14](https://arxiv.org/abs/1603.04650).
When the neutral grade is a line, equality of the total dimension with the grading group
order forces every grade to occur.

For a transitive action on the neutral coordinates, orthogonal projections confine
each homogeneous component to the coordinates fixed by its degree. The count of
fixed pairs and equality of total dimensions force each such coordinate to occur.
The ordinary regular trace pairing supplies the étale neutral algebra, whose scalar
invariants identify these coordinates with one coset space.
-/

compile_only_with_mathlib

public section

set_option autoImplicit false

namespace D5.S3.FiniteGroups.CosetActions.TwistedGradedCorner

open scoped BigOperators

variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B]
variable {grade : K → Submodule ℂ B} {μ : B →ₗ[ℂ] B →ₗ[ℂ] B} {e : B}
variable {α : K → K → K → ℂˣ}

/-- The ordinary trace of left multiplication pairs a nonzero homogeneous vector
with a vector of inverse degree. This is the regular-trace version of the
degree argument in Davydov–Simmons, [Proposition 2.9](https://arxiv.org/html/1603.04650#S2.Thmtheo9). -/
theorem exists_inverse_degree_of_nondegenerate_regular_trace [DecidableEq K] [FiniteDimensional ℂ B]
    (decomposition : DirectSum.IsInternal grade)
    (mul_mem : ∀ {g h : K} {a b : B}, a ∈ grade g → b ∈ grade h → μ a b ∈ grade (g * h))
    (trace_pairing : ∀ a : B, a ≠ 0 → ∃ b : B, LinearMap.trace ℂ B (μ (μ a b)) ≠ 0)
    {g : K} {a : B} (ha : a ∈ grade g) (ha₀ : a ≠ 0) :
    ∃ b ∈ grade g⁻¹, LinearMap.trace ℂ B (μ (μ a b)) ≠ 0 := by
  classical
  have trace_zero {d : K} {c : B} (hc : c ∈ grade d) (hd : d ≠ 1) :
      LinearMap.trace ℂ B (μ c) = 0 :=
    LinearMap.trace_eq_zero_of_mapsTo_ne decomposition (d * ·)
      (fun h => mul_ne_right.mpr hd) (fun _ _ hv => mul_mem hc hv)
  obtain ⟨y, hy⟩ := trace_pairing a ha₀
  obtain ⟨parts, hparts⟩ := decomposition.surjective y
  change DirectSum.coeLinearMap grade parts = y at hparts
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum] at hparts
  change (∑ h ∈ parts.support, (parts h : B)) = y at hparts
  let tr : B →ₗ[ℂ] ℂ := (LinearMap.trace ℂ B).comp (μ.comp (μ a))
  change tr y ≠ 0 at hy
  rw [← hparts, map_sum, Finset.sum_eq_single g⁻¹] at hy
  · exact ⟨parts g⁻¹, (parts g⁻¹).property, hy⟩
  · intro h _ hne
    have hd : g * h ≠ 1 := fun heq => hne (mul_left_cancel (heq.trans (mul_inv_cancel g).symm))
    exact trace_zero (mul_mem ha (parts h).property) hd
  · intro h
    rw [DFinsupp.notMem_support_iff.mp h]
    exact tr.map_zero

section Multiplication

variable (mul_mem : ∀ {g h : K} {x y : B},
  x ∈ grade g → y ∈ grade h → μ x y ∈ grade (g * h))
variable (unit_grade : grade 1 = Submodule.span ℂ {e})
variable (pairing : ∀ {g : K} {x : B}, x ∈ grade g → x ≠ 0 →
  ∃ y ∈ grade g⁻¹, μ x y ≠ 0)
variable (twisted_assoc : ∀ {g h k : K} {x y z : B},
  x ∈ grade g → y ∈ grade h → z ∈ grade k →
    (α g h k : ℂ) • μ (μ x y) z = μ x (μ y z))
variable (left_unit : ∀ x : B, μ e x = x) (right_unit : ∀ x : B, μ x e = x)

include mul_mem unit_grade pairing in
private theorem exists_inverse_product {g : K} {x : B} (hx : x ∈ grade g) (hx₀ : x ≠ 0) :
    ∃ y ∈ grade g⁻¹, ∃ t : ℂ, t ≠ 0 ∧ μ x y = t • e := by
  obtain ⟨y, hy, hxy⟩ := pairing hx hx₀
  have hmem : μ x y ∈ grade 1 := by simpa only [mul_inv_cancel] using mul_mem hx hy
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (unit_grade ▸ hmem)
  refine ⟨y, hy, t, ?_, ht.symm⟩
  intro ht₀
  exact hxy (by rw [← ht, ht₀, zero_smul])

include twisted_assoc in
private theorem mem_span_singleton_of_inverse_products {g : K} {a b c p : B} {t u : ℂ}
    (ha : a ∈ grade g) (hb : b ∈ grade g⁻¹) (hc : c ∈ grade g)
    (hab : μ a b = t • p) (hbc : μ b c = u • p) (ht₀ : t ≠ 0)
    (hpc : μ p c = c) (hap : μ a p = a) : c ∈ Submodule.span ℂ {a} := by
  have h := twisted_assoc ha hb hc
  rw [hab, map_smul, LinearMap.smul_apply, hpc, hbc, map_smul, hap, smul_smul] at h
  have hs : (↑(α g g⁻¹ g) : ℂ) * t ≠ 0 := mul_ne_zero (Units.ne_zero _) ht₀
  have hsmul : ((↑(α g g⁻¹ g) : ℂ) * t) • c ∈ Submodule.span ℂ {a} :=
    Submodule.mem_span_singleton.mpr ⟨u, h.symm⟩
  exact (Submodule.smul_mem_iff _ hs).mp hsmul

include mul_mem unit_grade pairing twisted_assoc left_unit right_unit in
/-- Any nonzero homogeneous vector spans its grade. -/
theorem grade_eq_span_singleton {g : K} {a : B} (ha : a ∈ grade g) (ha₀ : a ≠ 0) :
    grade g = Submodule.span ℂ {a} := by
  obtain ⟨b, hb, t, ht₀, hab⟩ := exists_inverse_product mul_mem unit_grade pairing ha ha₀
  apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
  intro c hc
  have hbc_mem : μ b c ∈ grade 1 := by simpa only [inv_mul_cancel] using mul_mem hb hc
  obtain ⟨u, hbc⟩ := Submodule.mem_span_singleton.mp (unit_grade ▸ hbc_mem)
  exact mem_span_singleton_of_inverse_products (grade := grade) (α := α) twisted_assoc
    ha hb hc hab hbc.symm ht₀ (left_unit c) (right_unit a)

include mul_mem unit_grade pairing twisted_assoc right_unit in
/-- Multiplication of two nonzero homogeneous vectors gives a nonzero vector. -/
theorem homogeneous_mul_ne_zero {g h : K} {x y : B}
    (hx : x ∈ grade g) (hy : y ∈ grade h) (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) : μ x y ≠ 0 := by
  obtain ⟨z, hz, t, ht₀, hyz⟩ := exists_inverse_product mul_mem unit_grade pairing hy hy₀
  intro hxy
  have h := twisted_assoc hx hy hz
  rw [hxy, map_zero, LinearMap.zero_apply, smul_zero, hyz, map_smul, right_unit] at h
  exact smul_ne_zero ht₀ hx₀ h.symm

include mul_mem unit_grade pairing twisted_assoc left_unit right_unit in
/-- Under the inverse-degree pairing and twisted associativity hypotheses, an
internal grading of total dimension `|K|` has a line in every degree. -/
theorem finrank_grade_eq_one [Fintype K] [DecidableEq K]
    (decomposition : DirectSum.IsInternal grade) (dimension : Module.finrank ℂ B = Fintype.card K)
    (g : K) : Module.finrank ℂ (grade g) = 1 := by
  have : FiniteDimensional ℂ B := Module.finite_of_finrank_pos (by
    rw [dimension]
    exact Fintype.card_pos)
  have hle (h : K) : Module.finrank ℂ (grade h) ≤ 1 := by
    by_cases hbot : grade h = ⊥
    · rw [hbot, finrank_bot]
      exact Nat.zero_le _
    · obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      rw [grade_eq_span_singleton mul_mem unit_grade pairing twisted_assoc left_unit right_unit
        ha ha₀, finrank_span_singleton ha₀]
  have hsum : (∑ h : K, Module.finrank ℂ (grade h)) = Fintype.card K := by
    rw [← Module.finrank_directSum, (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap grade) decomposition).finrank_eq, dimension]
  by_contra hne
  have hlt : (∑ h : K, Module.finrank ℂ (grade h)) < ∑ _ : K, (1 : ℕ) :=
    Finset.sum_lt_sum (fun h _ => hle h) ⟨g, Finset.mem_univ g, (hle g).lt_of_ne hne⟩
  simp [hsum] at hlt

end Multiplication

section NeutralProjection

variable (mul_mem : ∀ {g h : K} {x y : B},
  x ∈ grade g → y ∈ grade h → μ x y ∈ grade (g * h))
variable (pairing : ∀ {g : K} {x : B}, x ∈ grade g → x ≠ 0 →
  ∃ y ∈ grade g⁻¹, μ x y ≠ 0)
variable (twisted_assoc : ∀ {g h k : K} {x y z : B},
  x ∈ grade g → y ∈ grade h → z ∈ grade k →
    (α g h k : ℂ) • μ (μ x y) z = μ x (μ y z))
variable (normalized : ∀ g h k : K, g = 1 ∨ h = 1 ∨ k = 1 → α g h k = 1)

variable (μ) in
/-- Left multiplication by a neutral element, restricted to a homogeneous degree. -/
def neutralProjection {p : B} (hp : p ∈ grade 1) (g : K) : grade g →ₗ[ℂ] grade g :=
  ((μ p).comp (grade g).subtype).codRestrict (grade g) fun b => by
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, one_mul] using mul_mem hp b.property

include twisted_assoc normalized in
private theorem neutral_mul_assoc {g h : K} {p a b : B}
    (hp : p ∈ grade 1) (ha : a ∈ grade g) (hb : b ∈ grade h) :
    μ (μ p a) b = μ p (μ a b) := by
  simpa only [normalized 1 g h (Or.inl rfl), Units.val_one, one_smul] using twisted_assoc hp ha hb

include mul_mem twisted_assoc normalized in
/-- The commutative neutral algebra, identified with degree one with its induced
multiplication and unit, is finite étale if the ordinary trace pairing on `B`
is left nondegenerate. -/
theorem neutral_finite_etale_of_nondegenerate_regular_trace
    [DecidableEq K] [FiniteDimensional ℂ B] {A : Type*} [CommRing A] [Algebra ℂ A]
    (decomposition : DirectSum.IsInternal grade)
    (trace_pairing : ∀ a : B, a ≠ 0 → ∃ b : B, LinearMap.trace ℂ B (μ (μ a b)) ≠ 0)
    (neutral : A ≃ₗ[ℂ] grade 1)
    (neutral_mul : ∀ a b : A, (neutral (a * b) : B) = μ (neutral a : B) (neutral b : B))
    (neutral_one : ∀ b : B, μ (neutral 1 : B) b = b) :
    Module.Finite ℂ A ∧ Algebra.Etale ℂ A := by
  let leftMul : A →*₀ Module.End ℂ B :=
    { toFun := fun a => μ (neutral a : B)
      map_zero' := by simp
      map_one' := LinearMap.ext neutral_one
      map_mul' := fun a b => by
        let f : Module.End ℂ B := μ (neutral (a * b) : B)
        let q : Module.End ℂ B := μ (neutral a : B) * μ (neutral b : B)
        have h : f.comp (DirectSum.coeLinearMap grade) = q.comp (DirectSum.coeLinearMap grade) := by
          apply DirectSum.linearMap_ext
          intro g
          apply LinearMap.ext
          intro v
          simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
          change μ (neutral (a * b) : B) (v : B) = μ (neutral a : B) (μ (neutral b : B) v)
          rw [neutral_mul]
          exact neutral_mul_assoc twisted_assoc normalized (neutral a).property
            (neutral b).property v.property
        apply LinearMap.ext
        intro v
        obtain ⟨w, rfl⟩ := decomposition.surjective v
        exact LinearMap.congr_fun h w }
  let finite : Module.Finite ℂ A := Module.Finite.of_surjective neutral.symm.toLinearMap
    neutral.symm.surjective
  let reduced : IsReduced A := ⟨fun a ha => by
    by_contra ha₀
    have hne : (neutral a : B) ≠ 0 := by
      intro hzero
      apply ha₀
      exact neutral.injective (by simpa using (Subtype.ext hzero : neutral a = 0))
    obtain ⟨b, hb, htrace⟩ :=
      exists_inverse_degree_of_nondegenerate_regular_trace decomposition mul_mem trace_pairing
        (neutral a).property hne
    obtain ⟨c, hc⟩ := neutral.surjective ⟨b, by simpa only [inv_one] using hb⟩
    have hbc : (neutral c : B) = b := congrArg Subtype.val hc
    have hnil := ((Commute.all a c).isNilpotent_mul_right ha).map leftMul
    have hz := (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    change LinearMap.trace ℂ B (μ (neutral (a * c) : B)) = 0 at hz
    rw [neutral_mul, hbc] at hz
    exact htrace hz⟩
  have : IsArtinianRing A := .of_finite ℂ A
  let (m : MaximalSpectrum A) : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  exact ⟨finite, (Algebra.Etale.iff_exists_algEquiv_prod ℂ A).mpr
    ⟨MaximalSpectrum A, inferInstance, _, _, _,
      (IsArtinianRing.equivPi A).restrictScalars ℂ, fun _ => ⟨inferInstance, inferInstance⟩⟩⟩

include pairing twisted_assoc normalized in
/-- A neutral idempotent with a one-dimensional neutral range has at most a line
in each homogeneous degree, provided it commutes with homogeneous vectors. -/
theorem finrank_neutralProjection_range_le_one {p : B} (hp : p ∈ grade 1)
    (idem : μ p p = p)
    (neutral_line : ∀ {b : B}, b ∈ grade 1 → μ p b ∈ Submodule.span ℂ {p})
    (commute : ∀ {g : K} {b : B}, b ∈ grade g → μ p b = μ b p)
    (g : K) : Module.finrank ℂ (LinearMap.range (neutralProjection μ mul_mem hp g)) ≤ 1 := by
  have fixed {h : K} (v : grade h) : μ p (neutralProjection μ mul_mem hp h v : B) =
      (neutralProjection μ mul_mem hp h v : B) := by
    change μ p (μ p (v : B)) = μ p (v : B)
    rw [← neutral_mul_assoc twisted_assoc normalized hp hp v.property, idem]
  have fixed_of_mem_range {h : K} {v : grade h}
      (hv : v ∈ LinearMap.range (neutralProjection μ mul_mem hp h)) : μ p (v : B) = v := by
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    exact fixed w
  have mul_mem_line {h k : K} {u v : B} (hu : u ∈ grade h) (hv : v ∈ grade k)
      (hpu : μ p u = u) (hdeg : h * k = 1) : μ u v ∈ Submodule.span ℂ {p} := by
    have hmem : μ u v ∈ grade 1 := hdeg ▸ mul_mem hu hv
    simpa only [← neutral_mul_assoc twisted_assoc normalized hp hu hv, hpu] using neutral_line hmem
  let P := neutralProjection μ mul_mem hp g
  change Module.finrank ℂ (LinearMap.range P) ≤ 1
  by_cases hbot : LinearMap.range P = ⊥
  · rw [hbot, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hpa := fixed_of_mem_range ha
  have hap : μ (a : B) p = a := (commute a.property).symm.trans hpa
  obtain ⟨y, hy, hay⟩ := pairing a.property (fun h => ha₀ (Subtype.ext h))
  let b : grade g⁻¹ := neutralProjection μ mul_mem hp g⁻¹ ⟨y, hy⟩
  have hab : μ (a : B) (b : B) = μ (a : B) y := by
    change μ (a : B) (μ p y) = μ (a : B) y
    simpa only [normalized g 1 g⁻¹ (Or.inr (Or.inl rfl)), Units.val_one, one_smul, hap] using
      (twisted_assoc a.property hp hy).symm
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (mul_mem_line a.property b.property hpa (mul_inv_cancel g))
  have ht₀ : t ≠ 0 := fun h => hay (by rw [← hab, ← ht, h, zero_smul])
  have hrange : LinearMap.range P = Submodule.span ℂ {a} := by
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
    intro c hc
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp
      (mul_mem_line b.property c.property (fixed ⟨y, hy⟩) (inv_mul_cancel g))
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp
      (mem_span_singleton_of_inverse_products (grade := grade) (α := α) twisted_assoc
        a.property b.property c.property ht.symm hu.symm ht₀ (fixed_of_mem_range hc) hap)
    exact Submodule.mem_span_singleton.mpr ⟨s, Subtype.ext hs⟩
  rw [hrange, finrank_span_singleton ha₀]

end NeutralProjection

private theorem finrank_eq_sum_finrank_range {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : ι → V →ₗ[ℂ] V)
    (hidem : ∀ i v, P i (P i v) = P i v)
    (horth : ∀ i j, i ≠ j → ∀ v, P i (P j v) = 0)
    (hsum : ∀ v, (∑ i, P i v) = v) :
    Module.finrank ℂ V = ∑ i, Module.finrank ℂ (LinearMap.range (P i)) := by
  let coordinates : V →ₗ[ℂ] (∀ i, LinearMap.range (P i)) :=
    LinearMap.pi fun i => (P i).rangeRestrict
  have hinj : Function.Injective coordinates := by
    intro v w h
    calc
      v = ∑ i, P i v := (hsum v).symm
      _ = ∑ i, P i w := Finset.sum_congr rfl fun i _ =>
        congrArg (fun a : ∀ j, LinearMap.range (P j) => (a i : V)) h
      _ = w := hsum w
  have hsurj : Function.Surjective coordinates := by
    intro a
    refine ⟨∑ j, (a j : V), ?_⟩
    funext i
    apply Subtype.ext
    change P i (∑ j, (a j : V)) = (a i : V)
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · obtain ⟨v, hv⟩ := LinearMap.mem_range.mp (a i).property
      rw [← hv]
      exact hidem i v
    · intro j _ hji
      obtain ⟨v, hv⟩ := LinearMap.mem_range.mp (a j).property
      rw [← hv]
      exact horth i j hji.symm v
  exact (LinearEquiv.ofBijective coordinates ⟨hinj, hsurj⟩).finrank_eq.trans
    (Module.finrank_pi_fintype ℂ)

/-- The finrank of degree `g` counts the neutral coordinates fixed by `g`.
Every fixed corner range is a line, and every moved corner range has dimension zero.

For a twisted graded algebra take `P g x` to be left multiplication by the
neutral idempotent at `x`, restricted to degree `g`. In `htwist`, the two
projections agree because both products equal right multiplication by the
idempotent at `x` on degree `g`. -/
theorem finrank_grade_eq_card_fixedBy {G X V : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Nonempty X] [MulAction G X] [MulAction.IsPretransitive G X]
    [AddCommGroup V] [Module ℂ V] (grading : G → Submodule ℂ V)
    (decomposition : DirectSum.IsInternal grading)
    (dimension : Module.finrank ℂ V = Fintype.card G)
    (P : ∀ g : G, X → grading g →ₗ[ℂ] grading g)
    (horth : ∀ (g : G) (x y : X), x ≠ y → ∀ b, P g x (P g y b) = 0)
    (hsum : ∀ (g : G) (b : grading g), (∑ x : X, P g x b) = b)
    (htwist : ∀ (g : G) (x : X) (b : grading g), P g x b = P g (g • x) b)
    (hline : ∀ (g : G) (x : X), g • x = x →
      Module.finrank ℂ (LinearMap.range (P g x)) ≤ 1)
    (g : G) :
    Module.finrank ℂ (grading g) = Nat.card (MulAction.fixedBy X g) ∧
      ∀ x : X, Module.finrank ℂ (LinearMap.range (P g x)) = (if g • x = x then 1 else 0) := by
  letI : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by
    rw [dimension]
    exact Fintype.card_pos)
  -- Orthogonality and the resolution of the identity imply idempotence.
  have hidem (h : G) (x : X) (b : grading h) : P h x (P h x b) = P h x b := by
    calc
      P h x (P h x b) = ∑ y : X, P h x (P h y b) :=
        (Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
          (fun y _ hy => horth h x y hy.symm b)).symm
      _ = P h x b := by rw [← map_sum (P h x), hsum h b]
  have hzero (h : G) (x : X) (hx : h • x ≠ x) :
      Module.finrank ℂ (LinearMap.range (P h x)) = 0 := by
    have hmap : P h x = 0 := by
      apply LinearMap.ext
      intro b
      change P h x b = 0
      calc
        P h x b = P h x (P h x b) := (hidem h x b).symm
        _ = P h x (P h (h • x) b) := congrArg (P h x) (htwist h x b)
        _ = 0 := horth h x (h • x) hx.symm b
    rw [hmap, LinearMap.range_zero, finrank_bot]
  have hgrade (h : G) :
      Module.finrank ℂ (grading h) = ∑ x : X, Module.finrank ℂ (LinearMap.range (P h x)) :=
    finrank_eq_sum_finrank_range (P h) (hidem h) (horth h) (hsum h)
  have hcount (h : G) :
      (∑ x : X, if h • x = x then (1 : ℕ) else 0) = Nat.card (MulAction.fixedBy X h) := by
    letI : Fintype (MulAction.fixedBy X h) := Fintype.ofFinite _
    rw [Finset.sum_boole, Nat.card_eq_fintype_card]
    exact (Fintype.card_of_finset' (p := MulAction.fixedBy X h) _ (by simp)).symm
  have hcorner_le (h : G) (x : X) :
      Module.finrank ℂ (LinearMap.range (P h x)) ≤ (if h • x = x then 1 else 0) := by
    by_cases hx : h • x = x
    · simpa only [if_pos hx] using hline h x hx
    · simp [if_neg hx, hzero h x hx]
  have hgrade_le (h : G) : Module.finrank ℂ (grading h) ≤ Nat.card (MulAction.fixedBy X h) := by
    rw [hgrade h, ← hcount h]
    exact Finset.sum_le_sum fun x _ => hcorner_le h x
  -- Burnside's bijection counts all the fixed pairs at once.
  have hfixed_total : (∑ h : G, Nat.card (MulAction.fixedBy X h)) = Fintype.card G := by
    letI : Unique (MulAction.orbitRel.Quotient G X) :=
      Classical.choice ((MulAction.pretransitive_iff_unique_quotient_of_nonempty G X).mp
        inferInstance)
    calc
      _ = Nat.card (Σ h : G, MulAction.fixedBy X h) := Nat.card_sigma.symm
      _ = Nat.card (MulAction.orbitRel.Quotient G X × G) :=
        Nat.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup G X)
      _ = _ := by rw [Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card]
  have hgrade_total : (∑ h : G, Module.finrank ℂ (grading h)) = Fintype.card G := by
    rw [← Module.finrank_directSum, (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap grading) decomposition).finrank_eq, dimension]
  have hgrade_eq : Module.finrank ℂ (grading g) = Nat.card (MulAction.fixedBy X g) :=
    (Finset.sum_eq_sum_iff_of_le (fun h _ => hgrade_le h)).mp
      (hgrade_total.trans hfixed_total.symm) g (Finset.mem_univ g)
  refine ⟨hgrade_eq, ?_⟩
  have hcorner_total :
      (∑ x : X, Module.finrank ℂ (LinearMap.range (P g x))) =
        ∑ x : X, if g • x = x then (1 : ℕ) else 0 :=
    (hgrade g).symm.trans (hgrade_eq.trans (hcount g).symm)
  intro x
  exact (Finset.sum_eq_sum_iff_of_le (fun y _ => hcorner_le g y)).mp
    hcorner_total x (Finset.mem_univ x)

section NeutralCoordinates

variable {X : Type*} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X]
    [MulAction K X] [MulAction.IsPretransitive K X]

/-- For a twisted graded algebra with nondegenerate regular trace, the occupied
corners of each degree are exactly the neutral coordinates fixed by that degree. -/
theorem finrank_grade_eq_card_fixedBy_of_multiplication
    (decomposition : DirectSum.IsInternal grade)
    (dimension : Module.finrank ℂ B = Fintype.card K)
    (mul_mem : ∀ {g h : K} {a b : B}, a ∈ grade g → b ∈ grade h → μ a b ∈ grade (g * h))
    (trace_pairing : ∀ a : B, a ≠ 0 → ∃ b : B, LinearMap.trace ℂ B (μ (μ a b)) ≠ 0)
    (twisted_assoc : ∀ {g h k : K} {a b c : B}, a ∈ grade g → b ∈ grade h → c ∈ grade k →
      (α g h k : ℂ) • μ (μ a b) c = μ a (μ b c))
    (normalized : ∀ g h k : K, g = 1 ∨ h = 1 ∨ k = 1 → α g h k = 1)
    (left_unit : ∀ b : B, μ e b = b)
    (p : X → B) (neutral_mem : ∀ x, p x ∈ grade 1)
    (orthogonal : ∀ x y, x ≠ y → μ (p x) (p y) = 0)
    (sum_eq_unit : (∑ x : X, p x) = e)
    (neutral_line : ∀ (x : X) {b : B}, b ∈ grade 1 → μ (p x) b ∈ Submodule.span ℂ {p x})
    (commute : ∀ (x : X) {g : K} {b : B}, b ∈ grade g → μ (p x) b = μ b (p x))
    (braid : ∀ (x : X) {g : K} {b : B}, b ∈ grade g → μ b (p x) = μ (p (g • x)) b)
    (g : K) :
    Module.finrank ℂ (grade g) = Nat.card (MulAction.fixedBy X g) ∧
      ∀ x : X, Module.finrank ℂ (LinearMap.range (neutralProjection μ mul_mem (neutral_mem x) g)) =
        (if g • x = x then 1 else 0) := by
  let : FiniteDimensional ℂ B := Module.finite_of_finrank_pos (by
    rw [dimension]
    exact Fintype.card_pos)
  have pairing {h : K} {a : B} (ha : a ∈ grade h) (ha₀ : a ≠ 0) :
      ∃ b ∈ grade h⁻¹, μ a b ≠ 0 := by
    obtain ⟨b, hb, htrace⟩ :=
      exists_inverse_degree_of_nondegenerate_regular_trace decomposition mul_mem trace_pairing
        ha ha₀
    exact ⟨b, hb, fun hab => htrace (by rw [hab, map_zero, map_zero])⟩
  let P (h : K) (x : X) := neutralProjection μ mul_mem (neutral_mem x) h
  have sum_mul (b : B) : (∑ x : X, μ (p x) b) = b := by
    simpa only [map_sum, LinearMap.sum_apply, left_unit] using
      congrArg (fun a : B => μ a b) sum_eq_unit
  have idem (x : X) : μ (p x) (p x) = p x := by
    calc
      μ (p x) (p x) = ∑ y : X, μ (p y) (p x) :=
        (Finset.sum_eq_single_of_mem x (Finset.mem_univ x) (fun y _ hy => orthogonal y x hy)).symm
      _ = p x := sum_mul (p x)
  apply finrank_grade_eq_card_fixedBy grade decomposition dimension P _ _ _ _ g
  · intro h x y hxy b
    apply Subtype.ext
    change μ (p x) (μ (p y) (b : B)) = 0
    rw [← neutral_mul_assoc twisted_assoc normalized (neutral_mem x) (neutral_mem y) b.property,
      orthogonal x y hxy, map_zero, LinearMap.zero_apply]
  · intro h b
    apply Subtype.ext
    change (grade h).subtype (∑ x : X, P h x b) = (b : B)
    rw [map_sum]
    exact sum_mul b
  · intro h x b
    exact Subtype.ext ((commute x b.property).trans (braid x b.property))
  · intro h x _
    exact finrank_neutralProjection_range_le_one (grade := grade) (α := α) mul_mem pairing
      twisted_assoc normalized (neutral_mem x) (idem x) (neutral_line x) (commute x) h

end NeutralCoordinates

open scoped Classical in
/-- Nondegeneracy of the regular trace yields the equivariant neutral coset algebra.
The same stabilizer determines the dimension of every degree and the occupied
corners cut out by the neutral delta idempotents. -/
theorem exists_coset_algEquiv_and_finrank_grade_eq_card_fixedBy
    [Fintype K] [DecidableEq K] {A : Type*} [CommRing A] [Algebra ℂ A]
    (decomposition : DirectSum.IsInternal grade)
    (dimension : Module.finrank ℂ B = Fintype.card K)
    (mul_mem : ∀ {g h : K} {a b : B}, a ∈ grade g → b ∈ grade h → μ a b ∈ grade (g * h))
    (trace_pairing : ∀ a : B, a ≠ 0 → ∃ b : B, LinearMap.trace ℂ B (μ (μ a b)) ≠ 0)
    (twisted_assoc : ∀ {g h k : K} {a b c : B}, a ∈ grade g → b ∈ grade h → c ∈ grade k →
      (α g h k : ℂ) • μ (μ a b) c = μ a (μ b c))
    (normalized : ∀ g h k : K, g = 1 ∨ h = 1 ∨ k = 1 → α g h k = 1)
    (neutral : A ≃ₗ[ℂ] grade 1)
    (neutral_mul : ∀ a b : A, (neutral (a * b) : B) = μ (neutral a : B) (neutral b : B))
    (neutral_one : ∀ b : B, μ (neutral 1 : B) b = b)
    (ρ : K →* (A ≃ₐ[ℂ] A))
    (hfixed : ∀ a : A, (∀ g : K, ρ g a = a) → ∃ z : ℂ, a = algebraMap ℂ A z)
    (hCommute : ∀ (a : A) {g : K} {b : B}, b ∈ grade g →
      μ (neutral a : B) b = μ b (neutral a : B))
    (hBraiding : ∀ (a : A) {g : K} {b : B}, b ∈ grade g →
      μ b (neutral a : B) = μ (neutral (ρ g a) : B) b) :
    ∃ (H : Subgroup K) (coord : A ≃ₐ[ℂ] ((K ⧸ H) → ℂ)),
      (∀ (g : K) (a : A) (q : K ⧸ H), coord (ρ g a) q = coord a (g⁻¹ • q)) ∧
      ∀ g : K,
        Module.finrank ℂ (grade g) = Nat.card (MulAction.fixedBy (K ⧸ H) g) ∧
        (grade g ≠ ⊥ ↔ ∃ x : K, x⁻¹ * g * x ∈ H) ∧
        ∀ q : K ⧸ H,
          let p : grade 1 := neutral (coord.symm (Pi.single q 1))
          Module.finrank ℂ (LinearMap.range (neutralProjection μ mul_mem p.property g)) =
            (if g • q = q then 1 else 0) := by
  have hdim : 0 < Module.finrank ℂ B := by
    rw [dimension]
    exact Fintype.card_pos
  letI : FiniteDimensional ℂ B := Module.finite_of_finrank_pos hdim
  letI : Nontrivial B := Module.nontrivial_of_finrank_pos hdim
  letI : Nontrivial A := nontrivial_of_ne (1 : A) 0 (by
    intro h
    obtain ⟨b, hb⟩ := exists_ne (0 : B)
    exact hb (by simpa only [h, map_zero, Submodule.coe_zero, LinearMap.zero_apply]
      using (neutral_one b).symm))
  obtain ⟨hfinite, hetale⟩ := neutral_finite_etale_of_nondegenerate_regular_trace
    (grade := grade) (μ := μ) (α := α) mul_mem twisted_assoc normalized decomposition
    trace_pairing neutral neutral_mul neutral_one
  letI : Module.Finite ℂ A := hfinite
  letI : Algebra.Etale ℂ A := hetale
  obtain ⟨H, coord, hcoord⟩ := TransitiveEtaleAction.exists_coset_algEquiv ρ hfixed
  letI : Fintype (K ⧸ H) := Fintype.ofFinite _
  let intoB : ((K ⧸ H) → ℂ) →ₗ[ℂ] B :=
    (grade 1).subtype.comp (neutral.toLinearMap.comp coord.symm.toLinearMap)
  let p (q : K ⧸ H) : B := intoB (Pi.single q 1)
  have hp (q : K ⧸ H) : p q ∈ grade 1 :=
    (neutral (coord.symm (Pi.single q 1))).property
  have hmul (f t : (K ⧸ H) → ℂ) : μ (intoB f) (intoB t) = intoB (f * t) := by
    change μ (neutral (coord.symm f) : B) (neutral (coord.symm t) : B) =
      (neutral (coord.symm (f * t)) : B)
    rw [map_mul, neutral_mul]
  have horth (q r : K ⧸ H) (hne : q ≠ r) : μ (p q) (p r) = 0 := by
    change μ (intoB (Pi.single q 1)) (intoB (Pi.single r 1)) = 0
    rw [hmul, ← Pi.single_mul_left, Pi.single_eq_of_ne hne, mul_zero, Pi.single_zero, map_zero]
  have hsum : (∑ q : K ⧸ H, p q) = (neutral 1 : B) := by
    change (∑ q : K ⧸ H, intoB (Pi.single q 1)) = _
    rw [← map_sum]
    have hsingle := Finset.univ_sum_single (1 : (K ⧸ H) → ℂ)
    simp only [Pi.one_apply] at hsingle
    rw [hsingle]
    change (neutral (coord.symm 1) : B) = (neutral 1 : B)
    rw [map_one]
  have hline (q : K ⧸ H) {b : B} (hb : b ∈ grade 1) :
      μ (p q) b ∈ Submodule.span ℂ {p q} := by
    obtain ⟨a, ha⟩ := neutral.surjective ⟨b, hb⟩
    have hb' : intoB (coord a) = b := by
      change (neutral (coord.symm (coord a)) : B) = b
      rw [coord.symm_apply_apply]
      exact congrArg Subtype.val ha
    have hs : coord a q • (Pi.single q 1 : (K ⧸ H) → ℂ) = Pi.single q (coord a q) := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    refine Submodule.mem_span_singleton.mpr ⟨coord a q, ?_⟩
    change coord a q • intoB (Pi.single q 1) = μ (intoB (Pi.single q 1)) b
    rw [← hb', ← map_smul, hs, hmul, ← Pi.single_mul_left, one_mul]
  have htransport (g : K) (q : K ⧸ H) :
      ρ g (coord.symm (Pi.single q 1)) = coord.symm (Pi.single (g • q) 1) := by
    apply coord.injective
    funext r
    rw [hcoord, coord.apply_symm_apply, coord.apply_symm_apply]
    by_cases hr : r = g • q
    · subst r
      simp only [inv_smul_smul, Pi.single_eq_same]
    · have hne : g⁻¹ • r ≠ q := fun h => hr (inv_smul_eq_iff.mp h)
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hr]
  have hcommute (q : K ⧸ H) {g : K} {b : B} (hb : b ∈ grade g) :
      μ (p q) b = μ b (p q) := hCommute (coord.symm (Pi.single q 1)) hb
  have hbraid (q : K ⧸ H) {g : K} {b : B} (hb : b ∈ grade g) :
      μ b (p q) = μ (p (g • q)) b := by
    change μ b (neutral (coord.symm (Pi.single q 1)) : B) =
      μ (neutral (coord.symm (Pi.single (g • q) 1)) : B) b
    rw [hBraiding _ hb, htransport]
  refine ⟨H, coord, hcoord, fun g => ?_⟩
  obtain ⟨hgrade, hcorner⟩ := finrank_grade_eq_card_fixedBy_of_multiplication
    (grade := grade) (μ := μ) (α := α) (e := (neutral 1 : B)) decomposition dimension
    mul_mem trace_pairing twisted_assoc normalized neutral_one p hp horth hsum hline
    hcommute hbraid g
  refine ⟨hgrade, ?_, hcorner⟩
  have hpos : grade g ≠ ⊥ ↔ Module.finrank ℂ (grade g) ≠ 0 :=
    not_congr (Submodule.finrank_eq_zero (S := grade g)).symm
  rw [hpos, hgrade, ← Nat.pos_iff_ne_zero, Nat.card_pos_iff,
    and_iff_left (inferInstance : Finite (MulAction.fixedBy (K ⧸ H) g))]
  change Nonempty {q : K ⧸ H // g • q = q} ↔ _
  rw [nonempty_subtype, QuotientGroup.exists_mk]
  apply exists_congr
  intro x
  change ((QuotientGroup.mk (g * x) : K ⧸ H) = QuotientGroup.mk x) ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

#print axioms exists_inverse_degree_of_nondegenerate_regular_trace
#print axioms neutral_finite_etale_of_nondegenerate_regular_trace
#print axioms grade_eq_span_singleton
#print axioms homogeneous_mul_ne_zero
#print axioms finrank_grade_eq_one
#print axioms finrank_grade_eq_card_fixedBy
#print axioms finrank_neutralProjection_range_le_one
#print axioms finrank_grade_eq_card_fixedBy_of_multiplication
#print axioms exists_coset_algEquiv_and_finrank_grade_eq_card_fixedBy

end D5.S3.FiniteGroups.CosetActions.TwistedGradedCorner
