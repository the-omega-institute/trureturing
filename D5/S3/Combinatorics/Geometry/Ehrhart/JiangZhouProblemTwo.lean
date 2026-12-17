/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact ordered and unordered integral decomposition counts for Jiang–Zhou Problem 2. -/

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import D5.S3.Combinatorics.Poset.EhrhartZeta.MatrixEhrhartZeta
import Mathlib.Analysis.Convex.Segment
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.SetTheory.Cardinal.Finite

/-!
Admission for the settlement of Jiang–Zhou Problem 2.

admission_basis: open-problem-resolution (#43975; Proved).
-/

section

open scoped BigOperators

namespace D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts

variable {V : Type*}

/-- The polynomial assigning one monomial to each vector of the finite set. -/
noncomputable def indicatorPolynomial (A : Finset (V →₀ ℕ)) : MvPolynomial V ℕ :=
  ∑ a ∈ A, MvPolynomial.monomial a 1

/-- The ordered tuples with entries in `A` and prescribed sum. -/
noncomputable def orderedTuples [DecidableEq V] (A : Finset (V →₀ ℕ)) (k : ℕ) (x : V →₀ ℕ) :
    Finset (Fin k → V →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin k => A).filter fun t => (∑ i, t i) = x

theorem coeff_pow_eq_card_orderedTuples [DecidableEq V] (A : Finset (V →₀ ℕ)) (k : ℕ) (x : V →₀ ℕ) :
    (indicatorPolynomial A ^ k).coeff x = (orderedTuples A k x).card := by
  rw [indicatorPolynomial, Finset.sum_pow', MvPolynomial.coeff_sum]
  simp only [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial,
    orderedTuples, Finset.card_filter]

variable {α : Type*}

/-- Multisets of size `k` whose weights sum to `x`. -/
def WeightedMultisets {M : Type*} [AddCommMonoid M] (w : α → M) (k : ℕ) (x : M) :=
  {s : Sym α k // ((s : Multiset α).map w).sum = x}

/-- Transport a weight fiber along an equivalence of summands and an injective
additive map of weights. -/
def weightedMultisetsCongr {β M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {w : α → M} {v : β → N} (e : α ≃ β) (f : M →+ N) (hf : Function.Injective f)
    (hweight : ∀ a, f (w a) = v (e a)) (k : ℕ) (x : M) :
    WeightedMultisets w k x ≃ WeightedMultisets v k (f x) := by
  apply (Sym.equivCongr e).subtypeEquiv
  intro s
  change ((s : Multiset α).map w).sum = x ↔
    (((s.map e : Sym β k) : Multiset β).map v).sum = f x
  rw [Sym.coe_map, Multiset.map_map, ← hf.eq_iff, f.map_multiset_sum,
    Multiset.map_map]
  rw [show f ∘ w = v ∘ e from funext hweight]

/-- One multiplicity in `0, …, k` for each element, with prescribed size and weight. -/
def MultiplicityFiber {M : Type*} [AddCommMonoid M] [Fintype α]
    (w : α → M) (k : ℕ) (x : M) :=
  {m : α → Fin (k + 1) // (∑ a, (m a).val) = k ∧ (∑ a, (m a).val • w a) = x}

/-- The multiplicity map, with inverse given by taking the indicated copies. -/
noncomputable def multisetMultiplicityEquiv {M : Type*} [AddCommMonoid M] [Fintype α]
    (w : α → M) (k : ℕ) (x : M) : WeightedMultisets w k x ≃ MultiplicityFiber w k x := by
  classical
  let e := Sym.equivNatSumOfFintype α k
  have weight_eq (s : Sym α k) :
      ((s : Multiset α).map w).sum = ∑ a, (e s).val a • w a := by
    have h := Sym.coe_equivNatSumOfFintype_symm_apply α k (e s)
    rw [e.symm_apply_apply] at h
    let weight := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom w)
    simpa [weight, map_sum, map_nsmul] using congrArg weight h
  have bound (s : Sym α k) (a : α) : (e s).val a < k + 1 := by
    change (s : Multiset α).count a < k + 1
    exact Nat.lt_succ_of_le ((Multiset.count_le_card a _).trans_eq (Sym.card_coe (s := s)))
  refine
    { toFun := fun s => ⟨fun a => ⟨(e s.val).val a, bound s.val a⟩, (e s.val).property,
          (weight_eq s.val).symm.trans s.property⟩
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro m
    let counts : {f : α → ℕ // (∑ a, f a) = k} :=
      ⟨fun a => (m.val a).val, m.property.1⟩
    refine ⟨e.symm counts, ?_⟩
    rw [weight_eq, e.apply_symm_apply]
    exact m.property.2
  · intro s
    exact Subtype.ext (e.symm_apply_apply _)
  · intro m
    apply Subtype.ext
    funext a
    exact Fin.ext (congrArg (fun f : {f : α → ℕ // (∑ a, f a) = k} => f.val a)
      (e.apply_symm_apply _))

/-- Each distinct support vector contributes a geometric factor through degree `k`.
The variables indexed by `none` and `some v` represent the size and vertex weights. -/
noncomputable def unorderedPolynomial (A : Finset (V →₀ ℕ)) (k : ℕ) :
    MvPolynomial (Option V) ℕ :=
  ∏ a ∈ A, ∑ j : Fin (k + 1), MvPolynomial.monomial (a.optionElim 1) (1 : ℕ) ^ j.val

/-- The generating product counts the multiplicity maps of the specified size and weight. -/
theorem coeff_unordered_eq_card_multiplicities (A : Finset (V →₀ ℕ)) (k : ℕ) (x : V →₀ ℕ) :
    (unorderedPolynomial A k).coeff (x.optionElim k) =
      Nat.card (MultiplicityFiber (α := ↥A) Subtype.val k x) := by
  classical
  unfold unorderedPolynomial
  rw [← Finset.prod_attach A, ← Finset.univ_eq_attach A, Fintype.prod_sum,
    MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.monomial_pow, one_pow, ← MvPolynomial.monomial_sum_one,
    MvPolynomial.coeff_monomial]
  have exponent_iff (m : ↥A → Fin (k + 1)) :
      (∑ a, (m a).val • a.val.optionElim 1) = x.optionElim k ↔
        (∑ a, (m a).val) = k ∧ (∑ a, (m a).val • a.val) = x := by
    have exponent_sum :
        (∑ a, (m a).val • a.val.optionElim 1) =
          (∑ a, (m a).val • a.val).optionElim (∑ a, (m a).val) := by
      ext v
      cases v <;> simp [Finsupp.finsetSum_apply, nsmul_eq_mul]
    rw [exponent_sum]
    constructor
    · intro h
      exact ⟨by simpa using congrArg (fun f : Option V →₀ ℕ => f none) h,
        by simpa using congrArg Finsupp.some h⟩
    · rintro ⟨hsize, hweight⟩
      rw [hsize, hweight]
  simp_rw [exponent_iff]
  unfold MultiplicityFiber
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- The same coefficient counts unordered decompositions into members of the support. -/
theorem coeff_unordered_eq_card_multisets (A : Finset (V →₀ ℕ)) (k : ℕ) (x : V →₀ ℕ) :
    (unorderedPolynomial A k).coeff (x.optionElim k) =
      Nat.card (WeightedMultisets (α := ↥A) Subtype.val k x) :=
  (coeff_unordered_eq_card_multiplicities A k x).trans
    (Nat.card_congr (multisetMultiplicityEquiv Subtype.val k x).symm)

end D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts

end

section

open scoped BigOperators Pointwise
open MatrixEhrhartZeta

namespace D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance (G : SimpleGraph V) : Fintype G.edgeSet := Fintype.ofFinite _

/-- The standard unit vector at a vertex in the real coordinate space. -/
def unit (v : V) : V → ℝ := fun w => if v = w then 1 else 0

/-- The closed real segment joining the unit vectors at an edge's two endpoints. -/
def edgeSegment : Sym2 V → Set (V → ℝ) :=
  Sym2.lift ⟨fun u v => segment ℝ (unit u) (unit v),
    fun u v => segment_symm ℝ (unit u) (unit v)⟩

/-- The graphical zonotope is the Minkowski sum over the edge set. -/
noncomputable def zonotope (G : SimpleGraph V) : Set (V → ℝ) :=
  ∑ e : G.edgeSet, edgeSegment e.val

omit [Fintype V] in
private theorem edgeSegment_nonneg {e : Sym2 V} {y : V → ℝ}
    (hy : y ∈ edgeSegment e) (w : V) : 0 ≤ y w := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨a, b, ha, hb, _, rfl⟩ := hy
    change 0 ≤ a * unit u w + b * unit v w
    apply add_nonneg <;> apply mul_nonneg
    · exact ha
    · simp [unit, apply_ite]
    · exact hb
    · simp [unit, apply_ite]

private theorem edgeSegment_mass {e : Sym2 V} {y : V → ℝ}
    (hy : y ∈ edgeSegment e) : ∑ w, y w = 1 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨a, b, _, _, hab, rfl⟩ := hy
    change (∑ w, (a * unit u w + b * unit v w)) = 1
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, unit, eq_comm] using hab

omit [Fintype V] in
private theorem edgeSegment_zero {e : Sym2 V} {y : V → ℝ}
    (hy : y ∈ edgeSegment e) {w : V} (hw : w ∉ e) : y w = 0 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨a, b, _, _, _, rfl⟩ := hy
    rw [Sym2.mem_iff, not_or] at hw
    change a * unit u w + b * unit v w = 0
    simp [unit, Ne.symm hw.1, Ne.symm hw.2]

omit [Fintype V] in
private theorem unit_mem_edgeSegment {e : Sym2 V} {w : V} (hw : w ∈ e) :
    unit w ∈ edgeSegment e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- All ways to select an endpoint at each edge. -/
noncomputable def endpointChoices (G : SimpleGraph V) : Finset (G.edgeSet → V) :=
  Fintype.piFinset fun e => e.val.toFinset

/-- Incidence vector counting how many edges select each vertex. -/
noncomputable def endpointVector {G : SimpleGraph V} (f : G.edgeSet → V) : V →₀ ℕ :=
  ∑ e, Finsupp.single (f e) 1

/-- Distinct endpoint-incidence vectors, with all repeated realizations collapsed. -/
noncomputable def endpointVectors (G : SimpleGraph V) : Finset (V →₀ ℕ) :=
  (endpointChoices G).image endpointVector

/-- The edge product, whose support forgets the number of realizations. -/
noncomputable def graphPolynomial (G : SimpleGraph V) : MvPolynomial V ℕ :=
  ∏ e : G.edgeSet, ∑ v ∈ e.val.toFinset, MvPolynomial.X v

theorem support_graphPolynomial (G : SimpleGraph V) :
    (graphPolynomial G).support = endpointVectors G := by
  classical
  ext x
  rw [MvPolynomial.mem_support_iff, graphPolynomial, Finset.prod_univ_sum,
    MvPolynomial.coeff_sum]
  simp only [MvPolynomial.X, ← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  change (∑ f ∈ endpointChoices G, if endpointVector f = x then 1 else 0) ≠ 0 ↔ _
  rw [← Finset.card_filter]
  exact Finset.fiber_card_ne_zero_iff_mem_image _ _ _

theorem nat_mem_zonotope_iff (G : SimpleGraph V) (x : V →₀ ℕ) :
    (fun v => (x v : ℝ)) ∈ zonotope G ↔ x ∈ endpointVectors G := by
  classical
  let r : G.edgeSet → V → Prop := fun e v => v ∈ e.val
  constructor
  · intro hx
    obtain ⟨y, hy, hsum⟩ := (Set.mem_finsetSum _ _ _).mp hx
    have hy' (e : G.edgeSet) : y e ∈ edgeSegment e.val := hy (Finset.mem_univ e)
    have hxv (v : V) : (x v : ℝ) = ∑ e, y e v := by
      simpa only [Finset.sum_apply] using (congrFun hsum v).symm
    have htotal : ∑ v, x v = Fintype.card G.edgeSet := by
      exact_mod_cast (show (∑ v, (x v : ℝ)) = (Fintype.card G.edgeSet : ℝ) from by
        simp_rw [hxv]
        rw [Finset.sum_comm]
        simp [edgeSegment_mass (hy' _)])
    have hHall (S : Finset V) : ∑ v ∈ S, x v ≤ (neighbors r S).card := by
      exact_mod_cast (show (∑ v ∈ S, (x v : ℝ)) ≤ ((neighbors r S).card : ℝ) from by
        simp_rw [hxv]
        rw [Finset.sum_comm]
        calc
          (∑ e, ∑ v ∈ S, y e v) ≤ ∑ e, if e ∈ neighbors r S then (1 : ℝ) else 0 := by
            apply Finset.sum_le_sum
            intro e _
            split_ifs with he
            · rw [← edgeSegment_mass (hy' e)]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun v _ _ => edgeSegment_nonneg (hy' e) v)
            · apply le_of_eq
              apply Finset.sum_eq_zero
              intro v hv
              exact edgeSegment_zero (hy' e)
                (fun huv => he ((mem_neighbors r S e).mpr ⟨v, hv, huv⟩))
          _ = _ := by
            rw [← Finset.sum_filter]
            have hs : (Finset.univ.filter fun e => e ∈ neighbors r S) = neighbors r S :=
              by rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [hs]
            simp)
    obtain ⟨f, hf, hr⟩ := (hallDemands_iff_match r x).mp hHall
    have hcard : Fintype.card (DemandCopy x) = Fintype.card G.edgeSet := by
      simpa [Fintype.card_sigma] using htotal
    let m := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)
    let pick : G.edgeSet → V := fun e => (m.symm e).1
    have hpick (e : G.edgeSet) : pick e ∈ e.val := by
      have he : f (m.symm e) = e := m.apply_symm_apply e
      have h := hr (m.symm e)
      rw [he] at h
      exact h
    refine Finset.mem_image.mpr ⟨pick, Fintype.mem_piFinset.mpr
      (fun e => Sym2.mem_toFinset.mpr (hpick e)), ?_⟩
    ext v
    simp only [endpointVector, Finsupp.finsetSum_apply, Finsupp.single_apply]
    calc
      (∑ e, if pick e = v then 1 else 0) =
          ∑ z : DemandCopy x, if z.1 = v then 1 else 0 :=
        Equiv.sum_comp m.symm (fun z => if z.1 = v then 1 else 0)
      _ = x v := by
        rw [Fintype.sum_sigma]
        simp [eq_comm]
  · intro hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    refine (Set.mem_finsetSum _ _ _).mpr ⟨fun e => unit (f e), ?_, ?_⟩
    · intro e _
      exact unit_mem_edgeSegment (Sym2.mem_toFinset.mp (Fintype.mem_piFinset.mp hf e))
    · funext v
      simp only [Finset.sum_apply, endpointVector, Finsupp.finsetSum_apply,
        Nat.cast_sum, Finsupp.single_apply, unit]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp

/-- Every point in every nonnegative real dilation has nonnegative coordinates. -/
theorem nonneg_of_mem_dilate (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c)
    {y : V → ℝ} (hy : y ∈ c • zonotope G) (v : V) : 0 ≤ y v := by
  obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hy
  obtain ⟨w, hw, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hz
  change 0 ≤ c * (∑ e : G.edgeSet, w e) v
  rw [Finset.sum_apply]
  exact mul_nonneg hc (Finset.sum_nonneg fun e he => edgeSegment_nonneg (hw he) v)

end

end D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport

end

section

open scoped BigOperators Pointwise

open _root_.D5.S3.Combinatorics.Geometry.Ehrhart.GraphicalZonotopeSupport
  (zonotope endpointVectors graphPolynomial support_graphPolynomial
    nat_mem_zonotope_iff nonneg_of_mem_dilate)
open _root_.D5.S3.Combinatorics.Polynomials.FiniteSupportDecompositionCounts
  (indicatorPolynomial orderedTuples coeff_pow_eq_card_orderedTuples WeightedMultisets
    unorderedPolynomial coeff_unordered_eq_card_multisets weightedMultisetsCongr)

namespace D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The coordinate embedding of the integral lattice in the real vertex space. -/
def latticeEmbed (x : V → ℤ) : V → ℝ := fun v => x v

/-- The exponent corresponding to a nonnegative integral vector. -/
noncomputable def latticeExponent (x : V → ℤ) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (x v).toNat

private def integralWeight : (V →₀ ℕ) →+ (V → ℤ) where
  toFun a v := a v
  map_zero' := by
    ext v
    simp
  map_add' a b := by
    ext v
    simp [Finsupp.add_apply]

omit [Fintype V] [DecidableEq V] in
private theorem integralWeight_injective : Function.Injective (integralWeight (V := V)) := by
  intro a b h
  ext v
  exact Int.ofNat_inj.mp (congrFun h v)

omit [DecidableEq V] in
private theorem integralWeight_latticeExponent (x : V → ℤ) (hx : ∀ v, 0 ≤ x v) :
    integralWeight (latticeExponent x) = x := by
  funext v
  exact Int.toNat_of_nonneg (hx v)

omit [Fintype V] [DecidableEq V] in
private theorem integralWeight_sum {k : ℕ} (t : Fin k → V →₀ ℕ) :
    integralWeight (∑ i, t i) = ∑ i, integralWeight (t i) := by
  exact map_sum integralWeight _ _

omit [Fintype V] [DecidableEq V] in
private theorem latticeEmbed_integralWeight (a : V →₀ ℕ) :
    latticeEmbed (integralWeight a) = fun v => (a v : ℝ) := by
  funext v
  change ((a v : ℤ) : ℝ) = (a v : ℝ)
  exact Int.cast_natCast _

/-- Exactly the integral points of the real Minkowski sum, as distinct incidence vectors. -/
private theorem lattice_mem_zonotope_iff (G : SimpleGraph V) (x : V → ℤ) :
    latticeEmbed x ∈ zonotope G ↔
      (∀ v, 0 ≤ x v) ∧ latticeExponent x ∈ endpointVectors G := by
  have bridge (a : V →₀ ℕ) :
      latticeEmbed (integralWeight a) ∈ zonotope G ↔ a ∈ endpointVectors G := by
    rw [latticeEmbed_integralWeight]
    exact nat_mem_zonotope_iff G a
  constructor
  · intro hx
    have hn (v : V) : 0 ≤ x v := by
      have hv := nonneg_of_mem_dilate G zero_le_one (by simpa using hx) v
      change (0 : ℝ) ≤ (x v : ℝ) at hv
      exact_mod_cast hv
    refine ⟨hn, (bridge _).mp ?_⟩
    rwa [integralWeight_latticeExponent _ hn]
  · rintro ⟨hx, ha⟩
    have h := (bridge _).mpr ha
    rwa [integralWeight_latticeExponent _ hx] at h

/-- Decompositions into (k) lattice points, indexed by their positions in the tuple. -/
def OrderedDecompositions (G : SimpleGraph V) (k : ℕ) (x : V → ℤ) :=
  {t : Fin k → V → ℤ // (∀ i, latticeEmbed (t i) ∈ zonotope G) ∧ (∑ i, t i) = x}

private noncomputable def orderedDecompositionsEquiv (G : SimpleGraph V) (k : ℕ)
    (x : V → ℤ) (hx : ∀ v, 0 ≤ x v) :
    ↥(orderedTuples (endpointVectors G) k (latticeExponent x)) ≃
      OrderedDecompositions G k x := by
  classical
  let f (t : ↥(orderedTuples (endpointVectors G) k (latticeExponent x))) :
      OrderedDecompositions G k x := by
    obtain ⟨ht, hsum⟩ := Finset.mem_filter.mp t.property
    refine ⟨fun i => integralWeight (t.val i), fun i => ?_, ?_⟩
    · rw [latticeEmbed_integralWeight]
      exact (nat_mem_zonotope_iff G _).mpr (Fintype.mem_piFinset.mp ht i)
    · rw [← integralWeight_sum, hsum, integralWeight_latticeExponent _ hx]
  apply Equiv.ofBijective f
  constructor
  · intro s t h
    apply Subtype.ext
    funext i
    exact integralWeight_injective
      (congrFun (congrArg Subtype.val h) i)
  · intro t
    have ht (i : Fin k) :=
      (lattice_mem_zonotope_iff G (t.val i)).mp (t.property.1 i)
    let u (i : Fin k) := latticeExponent (t.val i)
    have hu (i : Fin k) : integralWeight (u i) = t.val i :=
      integralWeight_latticeExponent _ (ht i).1
    refine ⟨⟨u, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (ht i).2), ?_⟩⟩, ?_⟩
    · apply integralWeight_injective
      rw [integralWeight_sum, integralWeight_latticeExponent _ hx]
      simpa only [hu] using t.property.2
    · exact Subtype.ext (funext hu)

/-- The normalized graph polynomial counts ordered integral decompositions at a
nonnegative target. -/
private theorem ordered_count_of_nonneg (G : SimpleGraph V) (k : ℕ) (x : V → ℤ)
    (hnonneg : ∀ v, 0 ≤ x v) :
    Nat.card (OrderedDecompositions G k x) =
      (indicatorPolynomial (graphPolynomial G).support ^ k).coeff (latticeExponent x) := by
  rw [support_graphPolynomial, coeff_pow_eq_card_orderedTuples,
    ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (orderedDecompositionsEquiv G k x hnonneg).symm

/-- The integral points of the real graphical zonotope. -/
abbrev ZonotopeLatticePoint (G : SimpleGraph V) :=
  {a : V → ℤ // latticeEmbed a ∈ zonotope G}

/-- Unordered decompositions of an integral target into `k` zonotope lattice points. -/
def UnorderedDecompositions (G : SimpleGraph V) (k : ℕ) (x : V → ℤ) :=
  WeightedMultisets (α := ZonotopeLatticePoint G) Subtype.val k x

private noncomputable def endpointLatticeEquiv (G : SimpleGraph V) :
    ↥(endpointVectors G) ≃ ZonotopeLatticePoint G := by
  let toPoint (a : ↥(endpointVectors G)) : ZonotopeLatticePoint G := by
    refine ⟨integralWeight a.val, ?_⟩
    rw [latticeEmbed_integralWeight]
    exact (nat_mem_zonotope_iff G _).mpr a.property
  apply Equiv.ofBijective toPoint
  refine ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (integralWeight_injective (congrArg Subtype.val h))
  · intro a
    obtain ⟨hn, hm⟩ := (lattice_mem_zonotope_iff G a.val).mp a.property
    exact ⟨⟨latticeExponent a.val, hm⟩, Subtype.ext (integralWeight_latticeExponent a.val hn)⟩

/-- The graph coefficient counts zonotope lattice multisets at every nonnegative
integral target. The coefficient may be zero. -/
private theorem unordered_count_of_nonneg (G : SimpleGraph V) (k : ℕ) (x : V → ℤ)
    (hx : ∀ v, 0 ≤ x v) :
    Nat.card (UnorderedDecompositions G k x) =
      (unorderedPolynomial (graphPolynomial G).support k).coeff
        ((latticeExponent x).optionElim k) := by
  rw [support_graphPolynomial, coeff_unordered_eq_card_multisets]
  have e := weightedMultisetsCongr (w := Subtype.val) (v := Subtype.val)
    (endpointLatticeEquiv G) integralWeight integralWeight_injective (fun _ => rfl)
    k (latticeExponent x)
  rw [integralWeight_latticeExponent x hx] at e
  exact Nat.card_congr e.symm

/-- Jiang–Zhou, arXiv:2612.14165v1, §4, Problem 2. At each integral point of
the dilate, the normalized power counts ordered decompositions and the truncated
geometric product counts unordered decompositions. -/
theorem result (G : SimpleGraph V) (k : ℕ) (x : V → ℤ)
    (hx : latticeEmbed x ∈ (k : ℝ) • zonotope G) :
    Nat.card (OrderedDecompositions G k x) =
        (indicatorPolynomial (graphPolynomial G).support ^ k).coeff (latticeExponent x) ∧
      Nat.card (UnorderedDecompositions G k x) =
        (unorderedPolynomial (graphPolynomial G).support k).coeff
          ((latticeExponent x).optionElim k) := by
  have hnonneg (v : V) : 0 ≤ x v := by
    have h := nonneg_of_mem_dilate G (Nat.cast_nonneg k) hx v
    change (0 : ℝ) ≤ (x v : ℝ) at h
    exact_mod_cast h
  exact ⟨ordered_count_of_nonneg G k x hnonneg, unordered_count_of_nonneg G k x hnonneg⟩

end D5.S3.Combinatorics.Geometry.Ehrhart.JiangZhouProblemTwo

end
