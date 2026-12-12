/- GID: D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/HKPOpenProblem3
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact non-hitting means and the common asymptotic constant of HKP Open problem 3. -/

import D5.S3.Arith.Congruence.ConditionalComparison.FiniteProbability
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The mean number of external lines in a finite projective plane

Open problem 3 of Huczynska–Klawuhn–Paterson concerns two uniform distributions.
For each line, count the samples contained in its complement. For a graph with
the common point at infinity, each remaining line forbids exactly one value
of the function at each input. A product bound gives the asymptotic constant
for sampling without replacement.

The escape audit for `exactMeans` awaits source-bound registration
(https://github.com/the-omega-institute/trureturing/issues/43791).
-/

set_option autoImplicit false

open Erdos7 Filter Finset
open scoped BigOperators LinearAlgebra.Projectivization Topology

namespace D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3

noncomputable section

/-- A line misses a sample when it is incident with none of its points. -/
private def Misses {P L : Type*} (inc : P → L → Prop) (s : Finset P) (l : L) : Prop :=
  ∀ p ∈ s, ¬ inc p l

/-- The number of external lines of a point set. -/
private def nonHittingIndex {P L : Type*} [Fintype L] (inc : P → L → Prop) (s : Finset P) : ℕ := by
  classical
  exact ((univ : Finset L).filter (Misses inc s)).card

open Classical in
private theorem expect_nonHittingIndex {P L S : Type*} [Fintype L] [Fintype S]
    (inc : P → L → Prop) (sample : S → Finset P) (μ : FiniteLaw S) :
    μ.expect (fun s ↦ (nonHittingIndex inc (sample s) : ℚ)) =
      ∑ l : L, μ.prob (fun s ↦ Misses inc (sample s) l) := by
  classical
  simp only [FiniteLaw.prob, ← FiniteLaw.expect_finset_sum]
  apply FiniteLaw.expect_congr
  intro s
  unfold nonHittingIndex
  rw [← Finset.sum_boole]

/-- Each element represents one unordered sample of exactly `k` distinct points. -/
private abbrev PointSamples (P : Type*) [Fintype P] (k : ℕ) :=
  ↥((univ : Finset P).powersetCard k)

private theorem pointSamples_nonempty {P : Type*} [Fintype P] {k : ℕ}
    (hk : k ≤ Fintype.card P) : Nonempty (PointSamples P k) := by
  obtain ⟨s, hs⟩ := (Finset.nonempty_iff_ne_empty.mpr
    (fun h ↦ (not_lt_of_ge (by simpa using hk)) (Finset.powersetCard_eq_empty.mp h)) :
    ((univ : Finset P).powersetCard k).Nonempty)
  exact ⟨⟨s, hs⟩⟩

private theorem prob_uniform_pointSamples_subset {P : Type*} [Fintype P] [DecidableEq P]
    (k : ℕ) [Nonempty (PointSamples P k)] (A : Finset P) :
    (FiniteLaw.uniform (PointSamples P k)).prob (fun s ↦ s.val ⊆ A) =
      (A.card.choose k : ℚ) / (Fintype.card P).choose k := by
  classical
  rw [FiniteLaw.uniform_prob_eq_card]
  have hc : Fintype.card {s : PointSamples P k // s.val ⊆ A} =
      (A.powersetCard k).card := by
    refine (Fintype.card_congr ?_).trans (Fintype.card_coe _)
    exact
      { toFun := fun s ↦ ⟨s.val.val, Finset.mem_powersetCard.mpr
          ⟨s.property, (Finset.mem_powersetCard.mp s.val.property).2⟩⟩
        invFun := fun s ↦ ⟨⟨s.val, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp s.property).2⟩⟩,
          (Finset.mem_powersetCard.mp s.property).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hc, Fintype.card_coe]
  simp [Finset.card_powersetCard]

/-- Uniform sampling from the `k`-subsets, in any finite incidence structure
where every line has a complement of the same size. -/
private theorem expect_uniform_pointSamples {P L : Type*} [Fintype P] [Fintype L]
    (inc : P → L → Prop) (k m : ℕ) [Nonempty (PointSamples P k)]
    (h : ∀ l, Nat.card {p : P // ¬ inc p l} = m) :
    (FiniteLaw.uniform (PointSamples P k)).expect
        (fun s ↦ (nonHittingIndex inc s.val : ℚ)) =
      (Fintype.card L : ℚ) * ((m.choose k : ℚ) / (Fintype.card P).choose k) := by
  classical
  rw [expect_nonHittingIndex inc Subtype.val]
  trans ∑ _l : L, ((m.choose k : ℚ) / (Fintype.card P).choose k)
  · apply Finset.sum_congr rfl
    intro l _
    let A : Finset P := univ.filter (fun p ↦ ¬ inc p l)
    trans (FiniteLaw.uniform (PointSamples P k)).prob (fun s ↦ s.val ⊆ A)
    · apply FiniteLaw.prob_congr
      intro s
      simp [Misses, A, Finset.subset_iff]
    rw [prob_uniform_pointSamples_subset]
    have hA : A.card = m := by
      rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
      exact h l
    rw [hA]
  · simp

open Classical in
/-- For a uniform function, forbidding one value at every input imposes
independent constraints of equal probability. -/
private theorem prob_uniform_function_avoids {I A : Type*} [Fintype I] [Fintype A]
    [Nonempty A] (g : I → A) [DecidableEq I] [DecidableEq A] :
    (FiniteLaw.uniform (I → A)).prob (fun f ↦ ∀ i, f i ≠ g i) =
      (1 - 1 / (Fintype.card A : ℚ)) ^ Fintype.card I := by
  classical
  have hUnif : FiniteLaw.uniform (I → A) =
      FiniteLaw.piLaw (fun _ : I ↦ FiniteLaw.uniform A) := by
    have weight_eq (μ ν : FiniteLaw (I → A)) (h : μ.weight = ν.weight) : μ = ν := by
      cases μ
      cases ν
      cases h
      rfl
    apply weight_eq
    funext f
    simp [FiniteLaw.piLaw, Fintype.card_pi, Finset.prod_const]
  rw [hUnif]
  let test (i : I) (y : A) : Bool := decide (y ≠ g i)
  rw [FiniteLaw.prob_congr _ _ (fun f ↦ ∀ i, test i (f i) = true) (by simp [test])]
  rw [FiniteLaw.piLaw_prob_forall_bool_with_decider]
  have hProb (i : I) : (FiniteLaw.uniform A).prob (fun y ↦ test i y = true) =
      1 - 1 / (Fintype.card A : ℚ) := by
    rw [FiniteLaw.prob_congr _ _ (fun y ↦ y ≠ g i) (by simp [test])]
    rw [FiniteLaw.uniform_prob_eq_card]
    rw [Fintype.card_subtype_compl (fun y ↦ y = g i), Fintype.card_subtype_eq]
    rw [Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_one]
    have hA : (Fintype.card A : ℚ) ≠ 0 := by positivity
    field_simp
  simp_rw [hProb]
  simp

section ProjectivePlane

private abbrev Point (K : Type*) [Field K] := ℙ K (Fin 3 → K)

/-- A line is a nonzero triple of homogeneous equation coefficients up to scale. -/
private abbrev Line (K : Type*) [Field K] := ℙ K (Fin 3 → K)

/-- The line with coefficients `(a,b,c)` contains `[x:y:z]` iff
`a*x + b*y + c*z = 0`. -/
private abbrev Incident {K : Type*} [Field K] (p : Point K) (l : Line K) : Prop :=
  Projectivization.orthogonal l p

variable {K : Type*} [Field K]

private theorem card_points [Finite K] :
    Nat.card (Point K) = Nat.card K ^ 2 + Nat.card K + 1 := by
  rw [Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)]
  simp [Finset.sum_range_succ]
  ring

/-- The points on a homogeneous line are the projectivization of the
kernel of its nonzero linear equation. -/
private def incidentEquiv (l : Line K) :
    ℙ K (LinearMap.ker (dotProductEquiv K (Fin 3) l.rep)) ≃
      {p : Point K // Incident p l} := by
  let W := LinearMap.ker (dotProductEquiv K (Fin 3) l.rep)
  let incl := Projectivization.map W.subtype Subtype.val_injective
  have hinc (v : Fin 3 → K) (hv : v ≠ 0) :
      Incident (Projectivization.mk K v hv) l ↔ v ∈ W := by
    calc
      Incident (Projectivization.mk K v hv) l ↔
          Incident (Projectivization.mk K v hv)
            (Projectivization.mk K l.rep l.rep_nonzero) := by rw [Projectivization.mk_rep]
      _ ↔ v ∈ W := Projectivization.orthogonal_mk l.rep_nonzero hv
  have hmap (p : ℙ K W) : Incident (incl p) l := by
    induction p using Projectivization.ind with
    | h v hv =>
      rw [show incl (Projectivization.mk K v hv) =
        Projectivization.mk K v.val (by exact Subtype.val_injective.ne hv) by rfl]
      exact (hinc _ _).2 v.property
  refine Equiv.ofBijective (fun p ↦ ⟨incl p, hmap p⟩) ⟨?_, ?_⟩
  · intro a b hab
    exact (Projectivization.map_injective (τ := RingHom.id K) W.subtype
      Subtype.val_injective) (congrArg Subtype.val hab)
  · intro p
    have hp : p.val.rep ∈ W := (hinc _ _).1 (by rw [Projectivization.mk_rep]; exact p.property)
    let v : W := ⟨p.val.rep, hp⟩
    have hv : v ≠ 0 := fun h ↦ p.val.rep_nonzero (congrArg Subtype.val h)
    refine ⟨Projectivization.mk K v hv, Subtype.ext ?_⟩
    exact Projectivization.mk_rep p.val

private theorem card_incident [Fintype K] (l : Line K) :
    Nat.card {p : Point K // Incident p l} = Fintype.card K + 1 := by
  rw [← Nat.card_congr (incidentEquiv l)]
  have hn : dotProductEquiv K (Fin 3) l.rep ≠ 0 := by
    intro h
    apply l.rep_nonzero
    exact (dotProductEquiv K (Fin 3)).injective (by simpa using h)
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  have hd : Module.finrank K (Fin 3 → K) = 3 := by simp
  rw [hd] at hr
  rw [Projectivization.card_of_finrank_two K _ (by omega), Nat.card_eq_fintype_card]

local instance [Fintype K] : Fintype (Point K) := Fintype.ofFinite _

private theorem card_avoiding [Fintype K] (l : Line K) :
    Nat.card {p : Point K // ¬ Incident p l} = Fintype.card K ^ 2 := by
  classical
  rw [← Fintype.card_eq_nat_card, Fintype.card_subtype_compl (fun p ↦ Incident p l)]
  rw [Fintype.card_eq_nat_card (α := Point K), card_points,
    Fintype.card_eq_nat_card (α := {p : Point K // Incident p l}), card_incident,
    Nat.card_eq_fintype_card]
  omega

/-- The affine point `(x,y)` in the chart `z=1`. -/
private def affinePoint (xy : K × K) : Point K :=
  Projectivization.mk K ![xy.1, xy.2, 1] (by
    intro h
    have e := congrFun h (2 : Fin 3)
    simp at e)

/-- The point common to the projective closures of all vertical lines. -/
private def verticalInfinity : Point K :=
  Projectivization.mk K ![0, 1, 0] (by
    intro h
    have e := congrFun h (1 : Fin 3)
    simp at e)

/-- The projective closure of `y = a*x + b`. -/
private def affineLine (ab : K × K) : Line K :=
  Projectivization.mk K ![-ab.1, 1, -ab.2] (by
    intro h
    have e := congrFun h (1 : Fin 3)
    simp at e)

private theorem affinePoint_injective : Function.Injective (affinePoint (K := K)) := by
  intro u v huv
  unfold affinePoint at huv
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp huv
  have h2 := congrFun ha (2 : Fin 3)
  have ha1 : a = 1 := by simpa using h2
  rw [ha1, one_smul] at ha
  exact Prod.ext (by simpa using (congrFun ha (0 : Fin 3)).symm)
    (by simpa using (congrFun ha (1 : Fin 3)).symm)

private theorem affinePoint_ne_verticalInfinity (xy : K × K) :
    affinePoint xy ≠ verticalInfinity := by
  intro h
  unfold affinePoint verticalInfinity at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
  have h2 := congrFun ha (2 : Fin 3)
  simp at h2

private theorem affineLine_injective : Function.Injective (affineLine (K := K)) := by
  intro u v huv
  unfold affineLine at huv
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp huv
  have h1 := congrFun ha (1 : Fin 3)
  have ha1 : a = 1 := by simpa using h1
  rw [ha1, one_smul] at ha
  exact Prod.ext (by simpa using (congrFun ha (0 : Fin 3)).symm)
    (by simpa using (congrFun ha (2 : Fin 3)).symm)

private theorem incident_verticalInfinity_mk (v : Fin 3 → K) (hv : v ≠ 0) :
    Incident verticalInfinity (Projectivization.mk K v hv) ↔ v 1 = 0 := by
  unfold verticalInfinity
  simp only [Incident, Projectivization.orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

private theorem not_incident_verticalInfinity_affineLine (ab : K × K) :
    ¬ Incident verticalInfinity (affineLine ab) := by
  unfold affineLine
  rw [incident_verticalInfinity_mk]
  simp

private theorem incident_affine (xy ab : K × K) :
    Incident (affinePoint xy) (affineLine ab) ↔ xy.2 = ab.1 * xy.1 + ab.2 := by
  unfold affinePoint affineLine
  simp only [Incident, Projectivization.orthogonal_mk]
  rw [dotProduct, Fin.sum_univ_three]
  change (-ab.1) * xy.1 + (1 : K) * xy.2 + (-ab.2) * 1 = 0 ↔ _
  simp only [one_mul, mul_one, neg_mul]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-- Every line avoiding `[0:1:0]` has a unique slope and intercept. -/
private def nonverticalEquiv :
    (K × K) ≃ {l : Line K // ¬ Incident verticalInfinity l} := by
  refine Equiv.ofBijective
    (fun ab ↦ ⟨affineLine ab, not_incident_verticalInfinity_affineLine ab⟩) ⟨?_, ?_⟩
  · intro a b h
    exact affineLine_injective (congrArg Subtype.val h)
  · intro l
    let v := l.val.rep
    have hv : v ≠ 0 := l.val.rep_nonzero
    have hy : v 1 ≠ 0 := by
      intro hy
      apply l.property
      rw [← Projectivization.mk_rep l.val]
      exact (incident_verticalInfinity_mk v hv).2 hy
    refine ⟨(-(v 0 / v 1), -(v 2 / v 1)), Subtype.ext ?_⟩
    change affineLine _ = l.val
    rw [← Projectivization.mk_rep l.val]
    unfold affineLine
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
    refine ⟨(v 1)⁻¹, ?_⟩
    change (v 1)⁻¹ • v = _
    ext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm, hy]

variable [Fintype K]

/-- The paper's sample `S_f` consists of the graph and the common point at infinity. -/
private def graphWithInfinity (f : K → K) : Finset (Point K) := by
  classical
  exact insert verticalInfinity (Finset.univ.map ⟨fun x ↦ affinePoint (x, f x),
    fun _ _ h ↦ congrArg Prod.fst (affinePoint_injective h)⟩)

private theorem mem_functionSample (f : K → K) (p : Point K) :
    p ∈ graphWithInfinity f ↔ p = verticalInfinity ∨ ∃ x : K, affinePoint (x, f x) = p := by
  classical
  unfold graphWithInfinity
  rw [Finset.mem_insert]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact Finset.mem_map.mpr ⟨x, Finset.mem_univ _, hx⟩

private theorem card_functionSample (f : K → K) :
    (graphWithInfinity f).card = Fintype.card K + 1 := by
  classical
  unfold graphWithInfinity
  rw [Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ]
  simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
  exact fun x ↦ affinePoint_ne_verticalInfinity (x, f x)

private theorem misses_functionSample_iff (f : K → K) (l : Line K) :
    Misses Incident (graphWithInfinity f) l ↔
      (¬ Incident verticalInfinity l) ∧
        ∀ x, ¬ Incident (affinePoint (x, f x)) l := by
  unfold Misses
  simp only [mem_functionSample]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun x ↦ h _ (Or.inr ⟨x, rfl⟩)⟩
  · rintro ⟨hInf, hGraph⟩ p (rfl | ⟨x, rfl⟩)
    · exact hInf
    · exact hGraph x

private theorem misses_functionSample_affineLine
    (f : K → K) (ab : K × K) :
    Misses Incident (graphWithInfinity f) (affineLine ab) ↔
      ∀ x, f x ≠ ab.1 * x + ab.2 := by
  simp [misses_functionSample_iff, incident_affine, not_incident_verticalInfinity_affineLine]

end ProjectivePlane

private def planeSize (q : ℕ) : ℕ := q ^ 2 + q + 1

private def subsetAvoidance (q : ℕ) : ℝ :=
  (((q ^ 2 : ℕ).choose (q + 1)) : ℝ) / (planeSize q).choose (q + 1)

private def functionAvoidance (q : ℕ) : ℝ := (1 - 1 / (q : ℝ)) ^ q

private def normalization (q : ℕ) : ℝ := (q : ℝ) * ((q : ℝ) - 1) / 2

private theorem choose_ratio_product {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) :
    (m.choose k : ℝ) / n.choose k =
      ∏ i ∈ range k, (((m : ℝ) - i) / ((n : ℝ) - i)) := by
  have hprod (a : ℕ) (ha : k ≤ a) :
      (∏ i ∈ range k, ((a : ℝ) - i)) = (k.factorial : ℝ) * a.choose k := by
    have hcast : ∀ i ∈ range k, ((a : ℝ) - i) = ((a - i : ℕ) : ℝ) := by
      intro i hi
      rw [Nat.cast_sub ((Nat.le_of_lt (Finset.mem_range.mp hi)).trans ha)]
    rw [Finset.prod_congr rfl hcast, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [Finset.prod_div_distrib, hprod m hm, hprod n hn,
    mul_div_mul_left _ _ (by positivity : (k.factorial : ℝ) ≠ 0)]

/-- Bound every factor of the without-replacement avoidance probability. -/
private theorem subsetAvoidance_bounds {q : ℕ} (hq : 2 ≤ q) :
    (1 - 1 / ((q : ℝ) - 1)) ^ (q + 1) ≤ subsetAvoidance q ∧
    subsetAvoidance q ≤ (1 - 1 / ((q : ℝ) + 1)) ^ (q + 1) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hm : q + 1 ≤ q ^ 2 := by nlinarith
  have hn : q + 1 ≤ planeSize q := by unfold planeSize; omega
  rw [subsetAvoidance, choose_ratio_product hm hn]
  simp only [planeSize, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  have factors (i : ℕ) (hi : i ∈ range (q + 1)) :
      1 - 1 / ((q : ℝ) - 1) ≤
        ((q : ℝ)^2 - i) / ((q : ℝ)^2 + q + 1 - i) ∧
      ((q : ℝ)^2 - i) / ((q : ℝ)^2 + q + 1 - i) ≤
        1 - 1 / ((q : ℝ) + 1) := by
    have hiN : i ≤ q := by simpa using Finset.mem_range.mp hi
    have hiR : (i : ℝ) ≤ q := by exact_mod_cast hiN
    have hd : 0 < (q : ℝ)^2 + q + 1 - i := by nlinarith [sq_nonneg (q : ℝ)]
    have hEq : ((q : ℝ)^2 - i) / ((q : ℝ)^2 + q + 1 - i) =
        1 - ((q : ℝ) + 1) / ((q : ℝ)^2 + q + 1 - i) := by
      let d : ℝ := (q : ℝ)^2 + q + 1 - i
      change ((q : ℝ)^2 - i) / d = 1 - ((q : ℝ) + 1) / d
      have hd0 : d ≠ 0 := ne_of_gt hd
      field_simp [hd0]
      dsimp only [d]
      ring
    rw [hEq]
    constructor
    · apply sub_le_sub_left
      apply (div_le_div_iff₀ hd (by linarith : 0 < (q : ℝ) - 1)).2
      nlinarith
    · apply sub_le_sub_left
      apply (div_le_div_iff₀ (by positivity : 0 < (q : ℝ) + 1) hd).2
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
  constructor
  · calc
      _ = ∏ _i ∈ range (q + 1), (1 - 1 / ((q : ℝ) - 1)) := by simp
      _ ≤ _ := ?_
    apply Finset.prod_le_prod₀
    · intro i hi
      have hf : 1 / ((q : ℝ) - 1) ≤ 1 :=
        (div_le_iff₀ (by linarith)).2 (by linarith)
      linarith
    · exact fun i hi ↦ (factors i hi).1
  · calc
      _ ≤ ∏ _i ∈ range (q + 1), (1 - 1 / ((q : ℝ) + 1)) := ?_
      _ = _ := by simp
    apply Finset.prod_le_prod₀
    · intro i hi
      have hLow : 0 ≤ 1 - 1 / ((q : ℝ) - 1) := by
        apply sub_nonneg.mpr
        exact (div_le_iff₀ (by linarith)).2 (by linarith)
      exact hLow.trans (factors i hi).1
    · intro i hi
      exact (factors i hi).2

private theorem tendsto_functionAvoidance :
    Tendsto functionAvoidance atTop (𝓝 (Real.exp (-1))) := by
  unfold functionAvoidance
  simpa only [neg_div, sub_eq_add_neg] using
    Real.tendsto_one_add_div_pow_exp (-1)

private theorem tendsto_subsetAvoidance :
    Tendsto subsetAvoidance atTop (𝓝 (Real.exp (-1))) := by
  have hUpper : Tendsto (fun q : ℕ ↦ (1 - 1 / ((q : ℝ) + 1)) ^ (q + 1))
      atTop (𝓝 (Real.exp (-1))) := by
    simpa [Function.comp_def, functionAvoidance] using
      tendsto_functionAvoidance.comp (tendsto_add_atTop_nat 1)
  have hPred : Tendsto (fun q : ℕ ↦ q - 1) atTop atTop := by
    exact tendsto_atTop.2 fun b ↦
      (eventually_ge_atTop (b + 1)).mono fun q hq ↦ by omega
  have hBase : Tendsto (fun q : ℕ ↦ 1 - 1 / ((q : ℝ) - 1)) atTop (𝓝 1) := by
    have hInf : Tendsto (fun q : ℕ ↦ (q : ℝ) - 1) atTop atTop :=
      tendsto_atTop.2 fun b ↦
        ((tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) (b + 1)).mono
          fun q hq ↦ by linarith
    simpa [one_div] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hInf)
  have hLower : Tendsto (fun q : ℕ ↦ (1 - 1 / ((q : ℝ) - 1)) ^ (q + 1))
      atTop (𝓝 (Real.exp (-1))) := by
    have h := (tendsto_functionAvoidance.comp hPred).mul (hBase.pow 2)
    simp only [one_pow, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with q hq
    have he : q + 1 = q - 1 + 2 := by omega
    rw [he, pow_add]
    simp [functionAvoidance, Nat.cast_sub (by omega : 1 ≤ q)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
  · exact (eventually_ge_atTop 2).mono fun _ hq ↦ (subsetAvoidance_bounds hq).1
  · exact (eventually_ge_atTop 2).mono fun _ hq ↦ (subsetAvoidance_bounds hq).2

private theorem tendsto_normalized_coefficients :
    Tendsto (fun q : ℕ ↦ (planeSize q : ℝ) / normalization q) atTop (𝓝 2) ∧
    Tendsto (fun q : ℕ ↦ (q : ℝ)^2 / normalization q) atTop (𝓝 2) := by
  have hz : Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hDenom : Tendsto (fun q : ℕ ↦ 1 - (q : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  have hNum : Tendsto (fun q : ℕ ↦ 1 + (q : ℝ)⁻¹ + ((q : ℝ)⁻¹)^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hz).add (hz.pow 2)
  constructor
  · have h := (hNum.div hDenom one_ne_zero).const_mul (2 : ℝ)
    simp only [div_one, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with q hq
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    change 2 * ((1 + (q : ℝ)⁻¹ + ((q : ℝ)⁻¹)^2) / (1 - (q : ℝ)⁻¹)) =
      (planeSize q : ℝ) / normalization q
    simp only [planeSize, Nat.cast_add, Nat.cast_pow, Nat.cast_one, normalization]
    have h0 : (q : ℝ) ≠ 0 := by linarith
    have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp [h0, h1]
  · have h := (tendsto_const_nhds (x := (2 : ℝ))).div hDenom one_ne_zero
    simp only [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with q hq
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    change 2 / (1 - (q : ℝ)⁻¹) = (q : ℝ)^2 / normalization q
    unfold normalization
    have h0 : (q : ℝ) ≠ 0 := by linarith
    have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp [h0, h1]

private theorem tendsto_normalized_subsetFormula :
    Tendsto (fun q : ℕ ↦ (planeSize q : ℝ) * subsetAvoidance q / normalization q)
      atTop (𝓝 (2 / Real.exp 1)) := by
  simpa only [Real.exp_neg, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    tendsto_normalized_coefficients.1.mul tendsto_subsetAvoidance

private theorem tendsto_normalized_functionFormula :
    Tendsto (fun q : ℕ ↦ (q : ℝ)^2 * functionAvoidance q / normalization q)
      atTop (𝓝 (2 / Real.exp 1)) := by
  simpa only [Real.exp_neg, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    tendsto_normalized_coefficients.2.mul tendsto_functionAvoidance

variable (K : Type*) [Field K] [Fintype K]

local instance : Fintype (Point K) := Fintype.ofFinite _

private theorem fintype_card_points : Fintype.card (Point K) = planeSize (Fintype.card K) := by
  rw [Fintype.card_eq_nat_card (α := Point K), card_points, Nat.card_eq_fintype_card]
  rfl

/-- All unordered sets of exactly `q + 1` points of the projective plane. -/
private abbrev ProjectiveSamples := PointSamples (Point K) (Fintype.card K + 1)

local instance : Nonempty (ProjectiveSamples K) :=
  pointSamples_nonempty (by rw [fintype_card_points]; unfold planeSize; omega)

/-- The paper's graph with its distinguished point is a projective sample. -/
private def functionSample (f : K → K) : ProjectiveSamples K :=
  ⟨graphWithInfinity f, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, card_functionSample f⟩⟩

/-- Expected number of external lines for a uniformly sampled `(q+1)`-point set. -/
def pointMean : ℚ :=
  (FiniteLaw.uniform (ProjectiveSamples K)).expect (fun s ↦ (nonHittingIndex Incident s.val : ℚ))

/-- Expected number of external lines for the paper's `S_f`, with `f`
uniform over all functions from the field to itself. -/
def functionMean : ℚ := by
  classical
  exact (FiniteLaw.uniform (K → K)).expect
    (fun f ↦ (nonHittingIndex Incident (functionSample K f).val : ℚ))

private theorem pointMean_eq :
    let q := Fintype.card K
    pointMean K = (planeSize q : ℚ) *
      (((q ^ 2).choose (q + 1) : ℚ) / (planeSize q).choose (q + 1)) := by
  dsimp only
  unfold pointMean
  rw [expect_uniform_pointSamples Incident _ (Fintype.card K ^ 2) card_avoiding]
  rw [fintype_card_points K]

private theorem functionMean_eq :
    let q := Fintype.card K
    functionMean K = (q : ℚ)^2 * (1 - 1 / (q : ℚ))^q := by
  classical
  dsimp only
  unfold functionMean
  change (FiniteLaw.uniform (K → K)).expect
    (fun f ↦ (nonHittingIndex Incident (graphWithInfinity f) : ℚ)) = _
  rw [expect_nonHittingIndex Incident graphWithInfinity]
  let r : ℚ := (1 - 1 / (Fintype.card K : ℚ)) ^ Fintype.card K
  have lineProb (l : Line K) :
      (FiniteLaw.uniform (K → K)).prob (fun f ↦ Misses Incident (graphWithInfinity f) l) =
        if ¬ Incident verticalInfinity l then r else 0 := by
    by_cases hl : Incident verticalInfinity l
    · rw [ite_eq_right (not_not_intro hl)]
      calc
        _ = (FiniteLaw.uniform (K → K)).prob (fun _ ↦ False) := by
          apply FiniteLaw.prob_congr
          simp [misses_functionSample_iff, hl]
        _ = 0 := by simp [FiniteLaw.prob]
    · rw [ite_eq_left hl]
      let ab := (nonverticalEquiv (K := K)).symm ⟨l, hl⟩
      have he : affineLine ab = l :=
        congrArg Subtype.val ((nonverticalEquiv (K := K)).apply_symm_apply ⟨l, hl⟩)
      calc
        _ = (FiniteLaw.uniform (K → K)).prob (fun f ↦ ∀ x, f x ≠ ab.1 * x + ab.2) := by
          apply FiniteLaw.prob_congr
          intro f
          rw [← he]
          exact misses_functionSample_affineLine f ab
        _ = _ := prob_uniform_function_avoids (fun x ↦ ab.1 * x + ab.2)
  simp_rw [lineProb, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  have hcard : Fintype.card {l : Line K // ¬ Incident verticalInfinity l} = Fintype.card K ^ 2 := by
    rw [← Fintype.card_congr (nonverticalEquiv (K := K)), Fintype.card_prod, pow_two]
  rw [hcard, Nat.cast_pow]

/-- The two uniform sampling laws have exact means at every finite field order. -/
theorem exactMeans :
    let q := Fintype.card K
    let n : ℕ := q ^ 2 + q + 1
    pointMean K = (n : ℚ) * (((q ^ 2).choose (q + 1) : ℚ) / n.choose (q + 1)) ∧
    functionMean K = (q : ℚ)^2 * (1 - 1 / (q : ℚ))^q :=
  ⟨pointMean_eq K, functionMean_eq K⟩

/-- Both expectations divided by `q(q-1)/2` tend to `2/e` along any family of
finite fields whose orders tend to infinity. -/
theorem openProblem3 {ι : Type*} (l : Filter ι) (F : ι → Type*)
    [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (hq : Tendsto (fun i ↦ Fintype.card (F i)) l atTop) :
    Tendsto (fun i ↦ (pointMean (F i) : ℝ) /
        ((Fintype.card (F i) : ℝ) * ((Fintype.card (F i) : ℝ) - 1) / 2))
      l (𝓝 (2 / Real.exp 1)) ∧
    Tendsto (fun i ↦ (functionMean (F i) : ℝ) /
        ((Fintype.card (F i) : ℝ) * ((Fintype.card (F i) : ℝ) - 1) / 2))
      l (𝓝 (2 / Real.exp 1)) := by
  constructor
  · refine (tendsto_normalized_subsetFormula.comp hq).congr fun i ↦ ?_
    rw [(exactMeans (F i)).1]
    push_cast
    simp only [Function.comp_apply, planeSize, subsetAvoidance, normalization,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  · refine (tendsto_normalized_functionFormula.comp hq).congr fun i ↦ ?_
    rw [(exactMeans (F i)).2]
    push_cast
    rfl

end
end D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3
