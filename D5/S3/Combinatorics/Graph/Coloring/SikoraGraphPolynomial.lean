/- GID: D5/S3/Combinatorics/Graph/Coloring/SikoraGraphPolynomial
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/SikoraGraphPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Graph polynomial coefficients characterize Alon–Tarsi equality after a clique join. -/

import D5.S3.Combinatorics.Graph.Coloring.SikoraCollapseTransfer
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.Sigma
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Graph polynomials and joins with a clique

The polynomial has one factor for each edge, oriented from the smaller vertex
to the larger vertex. The cap is inclusive in every coordinate.
-/

namespace D5.S3.Combinatorics.Graph.Coloring.SikoraGraphPolynomial

section GraphPolynomialModel

open scoped BigOperators
open MvPolynomial

noncomputable section

/-- A polynomial has a nonzero coefficient with each exponent at most the cap. -/
def HasBoundedCoefficient {V R : Type*} [CommSemiring R]
    (P : MvPolynomial V R) (d : ℕ) : Prop :=
  ∃ a : V →₀ ℕ, (∀ v, a v ≤ d) ∧ P.coeff a ≠ 0

/-- If a product has a bounded nonzero coefficient, its left factor does too. -/
private theorem noBoundedCoefficient_mul {V R : Type*} [CommSemiring R]
    {P Q : MvPolynomial V R} {d : ℕ} (hP : ¬ HasBoundedCoefficient P d) :
    ¬ HasBoundedCoefficient (P * Q) d := by
  classical
  rintro ⟨a, ha, hcoeff⟩
  apply hcoeff
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro bc hbc
  have hab : bc.1 + bc.2 = a := Finset.mem_antidiagonal.mp hbc
  have hb (v : V) : bc.1 v ≤ d := by
    have hv := congrArg (fun b : V →₀ ℕ => b v) hab
    rw [Finsupp.add_apply] at hv
    exact (Nat.le_add_right _ _).trans (hv.symm ▸ ha v)
  have hz : P.coeff bc.1 = 0 := not_ne_iff.mp fun h => hP ⟨bc.1, hb, h⟩
  simp [hz]

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Each undirected edge appears as the unique ordered pair with increasing endpoints. -/
def upperEdges (G : SimpleGraph V) : Finset (V × V) :=
  open Classical in
  Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

@[simp] private theorem mem_upperEdges {G : SimpleGraph V} {p : V × V} :
    p ∈ upperEdges G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  classical
  simp [upperEdges]

/-- The oriented graph polynomial over a commutative ring. -/
def graphPolynomial (R : Type*) [CommRing R] (G : SimpleGraph V) : MvPolynomial V R :=
  ∏ p ∈ upperEdges G, (X p.1 - X p.2)

/-- A larger graph contributes exactly the factors for its additional edges. -/
private theorem graphPolynomial_factor (R : Type*) [CommRing R] {G H : SimpleGraph V}
    (hGH : G ≤ H) :
    graphPolynomial R H =
      graphPolynomial R G * ∏ p ∈ upperEdges H \ upperEdges G, (X p.1 - X p.2) := by
  classical
  have hs : upperEdges G ⊆ upperEdges H := by
    intro p hp
    obtain ⟨hlt, hadj⟩ := mem_upperEdges.mp hp
    exact mem_upperEdges.mpr ⟨hlt, hGH hadj⟩
  unfold graphPolynomial
  rw [mul_comm, Finset.prod_sdiff hs]

/-- Adding edges preserves failure of the bounded coefficient condition. -/
private theorem noBoundedCoefficient_of_le {R : Type*} [CommRing R] {G H : SimpleGraph V}
    {d : ℕ} (hGH : G ≤ H) (hG : ¬ HasBoundedCoefficient (graphPolynomial R G) d) :
    ¬ HasBoundedCoefficient (graphPolynomial R H) d := by
  rw [graphPolynomial_factor R hGH]
  exact noBoundedCoefficient_mul hG

/-- Each edge contributes one to the homogeneous degree. -/
theorem graphPolynomial_homogeneous (R : Type*) [CommRing R] (G : SimpleGraph V) :
    (graphPolynomial R G).IsHomogeneous (upperEdges G).card := by
  unfold graphPolynomial
  simpa using IsHomogeneous.prod (upperEdges G)
    (fun p => (X p.1 - X p.2 : MvPolynomial V R)) (fun _ => 1)
    (fun p _ => (isHomogeneous_X R p.1).sub (isHomogeneous_X R p.2))

/-- A nonzero evaluation gives distinct labels on adjacent vertices. -/
theorem ne_of_adj_of_eval_ne_zero {R : Type*} [CommRing R] {G : SimpleGraph V}
    {x : V → R} (hx : eval x (graphPolynomial R G) ≠ 0)
    {v w : V} (hvw : G.Adj v w) : x v ≠ x w := by
  have different {u t : V} (hut : u < t) (h : G.Adj u t) : x u ≠ x t := by
    intro heq
    apply hx
    simp only [graphPolynomial, map_prod, map_sub, eval_X]
    exact Finset.prod_eq_zero (i := (u, t)) (mem_upperEdges.mpr ⟨hut, h⟩)
      (sub_eq_zero.mpr heq)
  rcases lt_or_gt_of_ne hvw.ne with hlt | hgt
  · exact different hlt hvw
  · exact (different hgt hvw.symm).symm

/-- The inclusive cap d gives a proper colouring with colours in Fin (d + 1). -/
private theorem colorable_of_hasBoundedCoefficient {G : SimpleGraph V} {d : ℕ}
    (h : HasBoundedCoefficient (graphPolynomial ℚ G) d) : G.Colorable (d + 1) := by
  classical
  obtain ⟨a, ha, hcoeff⟩ := h
  have hP : graphPolynomial ℚ G ≠ 0 := by
    intro heq
    exact hcoeff (by simp [heq])
  have hhom := graphPolynomial_homogeneous ℚ G
  have hdegree : (graphPolynomial ℚ G).totalDegree = a.degree := by
    rw [hhom.totalDegree hP, hhom.degree_eq_sum_deg_support (mem_support_iff.mpr hcoeff)]
    rfl
  let S : Finset ℚ := Finset.univ.image (fun i : Fin (d + 1) => (i.val : ℚ))
  have hS : S.card = d + 1 := by
    unfold S
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j hij
    change (i.val : ℚ) = (j.val : ℚ) at hij
    exact Fin.ext (by exact_mod_cast hij)
  obtain ⟨x, hxS, hx⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    (graphPolynomial ℚ G) a hcoeff hdegree (fun _ => S)
    (by intro v; rw [hS]; exact Nat.lt_succ_of_le (ha v))
  let e : S ≃ Fin (d + 1) := Fintype.equivOfCardEq (by simp [hS])
  refine ⟨SimpleGraph.Coloring.mk (fun v => e ⟨x v, hxS v⟩) ?_⟩
  intro v w hvw heq
  exact ne_of_adj_of_eval_ne_zero hx hvw (congrArg Subtype.val (e.injective heq))


/-- Extension along an injective ring homomorphism preserves all bounded coefficients'
vanishing and nonvanishing. -/
private theorem hasBoundedCoefficient_map_iff {W R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (hf : Function.Injective f) (P : MvPolynomial W R) (d : ℕ) :
    HasBoundedCoefficient (map f P) d ↔ HasBoundedCoefficient P d := by
  unfold HasBoundedCoefficient
  simp only [coeff_map, ← map_zero f, hf.ne_iff]

/-- Applying a ring homomorphism to the coefficients changes only the coefficient ring. -/
theorem map_graphPolynomial {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (G : SimpleGraph V) :
    map f (graphPolynomial R G) = graphPolynomial S G := by
  simp only [graphPolynomial, map_prod, map_sub, map_X]

/-- The integral and rational versions use exactly the same cap. -/
theorem hasBoundedCoefficient_rat_iff_int (G : SimpleGraph V) (d : ℕ) :
    HasBoundedCoefficient (graphPolynomial ℚ G) d ↔
    HasBoundedCoefficient (graphPolynomial ℤ G) d := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := by
    intro x y h
    change (x : ℚ) = (y : ℚ) at h
    exact_mod_cast h
  rw [← map_graphPolynomial (Int.castRingHom ℚ) G]
  exact hasBoundedCoefficient_map_iff _ hinj _ _

private theorem colorable_of_hasBoundedCoefficient_int {G : SimpleGraph V} {d : ℕ}
    (h : HasBoundedCoefficient (graphPolynomial ℤ G) d) : G.Colorable (d + 1) :=
  colorable_of_hasBoundedCoefficient ((hasBoundedCoefficient_rat_iff_int G d).mpr h)

section Relabelling

variable {W : Type*} [Fintype W] [LinearOrder W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

private def orderedPair {U : Type*} [LinearOrder U] (u v : U) : U × U :=
  (min u v, max u v)

private theorem orderedPair_comm {U : Type*} [LinearOrder U] (u v : U) :
    orderedPair u v = orderedPair v u := by
  simp only [orderedPair, min_comm, max_comm]

private theorem orderedPair_of_le {U : Type*} [LinearOrder U] {u v : U} (h : u ≤ v) :
    orderedPair u v = (u, v) := by
  simp [orderedPair, min_eq_left h, max_eq_right h]

private def relabelPair (f : G ≃g H) (p : V × V) : W × W :=
  orderedPair (f p.1) (f p.2)

private theorem relabelPair_mem (f : G ≃g H) {p : V × V} (hp : p ∈ upperEdges G) :
    relabelPair f p ∈ upperEdges H := by
  have hadj := f.map_adj_iff.mpr (mem_upperEdges.mp hp).2
  rw [mem_upperEdges]
  rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
  · simpa [relabelPair, orderedPair_of_le hlt.le] using (And.intro hlt hadj)
  · simpa [relabelPair, orderedPair_comm (f p.1), orderedPair_of_le hgt.le] using
      (And.intro hgt hadj.symm)

omit [Fintype W] in
private theorem relabelPair_symm (f : G ≃g H) {p : V × V} (hp : p ∈ upperEdges G) :
    relabelPair f.symm (relabelPair f p) = p := by
  obtain ⟨hlt, hadj⟩ := mem_upperEdges.mp hp
  have hne := (f.map_adj_iff.mpr hadj).ne
  rcases lt_or_gt_of_ne hne with h | h
  · simp [relabelPair, orderedPair_of_le h.le, orderedPair_of_le hlt.le]
  · have hpair : relabelPair f p = (f p.2, f p.1) := by
      simp [relabelPair, orderedPair_comm (f p.1), orderedPair_of_le h.le]
    rw [hpair]
    simp [relabelPair, orderedPair_comm p.2 p.1, orderedPair_of_le hlt.le]

/-- The original upper edges whose endpoints change order under a graph isomorphism. -/
private def reversedEdges (f : G ≃g H) : Finset (V × V) :=
  (upperEdges G).filter fun p => ¬ f p.1 < f p.2

/-- Renaming the variables transports the graph polynomial up to one minus sign
for each edge whose endpoints change order. -/
private theorem rename_graphPolynomial (R : Type*) [CommRing R] (f : G ≃g H) :
    rename f (graphPolynomial R G) =
      C ((-1 : R) ^ (reversedEdges f).card) * graphPolynomial R H := by
  classical
  have factor (p : V × V) :
      (X (f p.1) - X (f p.2) : MvPolynomial W R) =
        (if f p.1 < f p.2 then 1 else -1) *
          (X (relabelPair f p).1 - X (relabelPair f p).2) := by
    by_cases h : f p.1 < f p.2
    · simp [relabelPair, orderedPair_of_le h.le, h]
    · have hle : f p.2 ≤ f p.1 := le_of_not_gt h
      simp [relabelPair, orderedPair_comm (f p.1), orderedPair_of_le hle, h, neg_sub]
  simp only [graphPolynomial, map_prod, map_sub, rename_X, factor, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_ite]
    simp [reversedEdges]
  · refine Finset.prod_bij' (fun p _ => relabelPair f p)
      (fun p _ => relabelPair f.symm p) (fun _ => relabelPair_mem f)
      (fun _ => relabelPair_mem f.symm) (fun _ => relabelPair_symm f)
      (fun p hp => ?_) (fun _ _ => rfl)
    exact relabelPair_symm f.symm hp

/-- A relabelled exponent has the same coefficient up to the orientation sign. -/
private theorem coeff_graphPolynomial_relabel (R : Type*) [CommRing R] (f : G ≃g H)
    (a : V →₀ ℕ) :
    (graphPolynomial R G).coeff a =
      (-1 : R) ^ (reversedEdges f).card *
        (graphPolynomial R H).coeff (a.mapDomain f) := by
  rw [← coeff_rename_mapDomain f f.injective (graphPolynomial R G) a,
    rename_graphPolynomial R f, coeff_C_mul]

private theorem hasBoundedCoefficient_of_iso (R : Type*) [CommRing R] (f : G ≃g H)
    {d : ℕ} (h : HasBoundedCoefficient (graphPolynomial R G) d) :
    HasBoundedCoefficient (graphPolynomial R H) d := by
  obtain ⟨a, ha, hcoeff⟩ := h
  refine ⟨a.mapDomain f, ?_, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := f.surjective v
    rw [Finsupp.mapDomain_apply_of_injective f.injective]
    exact ha u
  · intro hz
    exact hcoeff (by rw [coeff_graphPolynomial_relabel R f, hz, mul_zero])

/-- The existence of a bounded nonzero coefficient is invariant under graph isomorphism. -/
theorem hasBoundedCoefficient_iso_iff (R : Type*) [CommRing R] (f : G ≃g H) (d : ℕ) :
    HasBoundedCoefficient (graphPolynomial R G) d ↔
      HasBoundedCoefficient (graphPolynomial R H) d :=
  ⟨hasBoundedCoefficient_of_iso R f, hasBoundedCoefficient_of_iso R f.symm⟩

end Relabelling


section Multipartite

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Order vertices by their part first, then by their position in that part. -/
abbrev partLexOrder (m : I → ℕ) : LinearOrder (SikoraCollapseTransfer.Vertex m) :=
  inferInstanceAs (LinearOrder (Lex (SikoraCollapseTransfer.Vertex m)))

private theorem mem_multipartite_upperEdges (m : I → ℕ)
    (p : SikoraCollapseTransfer.Vertex m × SikoraCollapseTransfer.Vertex m) :
    p ∈ @upperEdges _ _ (partLexOrder m) (SimpleGraph.completeMultipartiteGraph _) ↔
      p.1.1 < p.2.1 := by
  rw [@mem_upperEdges _ _ (partLexOrder m)]
  change (Sigma.Lex (· < ·) (fun _ => (· < ·)) p.1 p.2 ∧ p.1.1 ≠ p.2.1) ↔ _
  rw [Sigma.lex_iff]
  constructor
  · rintro ⟨h | ⟨heq, _⟩, hne⟩
    · exact h
    · exact (hne heq).elim
  · exact fun h => ⟨Or.inl h, h.ne⟩

/-- With the parts ordered lexicographically, the ordinary graph polynomial is
exactly the grouped product used by SikoraCollapseTransfer. -/
private theorem graphPolynomial_completeMultipartite (m : I → ℕ) :
    @graphPolynomial _ _ (partLexOrder m) ℚ _ (SimpleGraph.completeMultipartiteGraph _) =
      SikoraCollapseTransfer.graph m := by
  classical
  let fibers (p : I × I) : Finset (Fin (m p.1) × Fin (m p.2)) :=
    Finset.univ.product Finset.univ
  let index : Finset (Σ p : I × I, Fin (m p.1) × Fin (m p.2)) :=
    SikoraCollapseTransfer.upperPairs.sigma fibers
  let endpoints (a : Σ p : I × I, Fin (m p.1) × Fin (m p.2)) :
      SikoraCollapseTransfer.Vertex m × SikoraCollapseTransfer.Vertex m :=
    (⟨a.1.1, a.2.1⟩, ⟨a.1.2, a.2.2⟩)
  let parts (p : SikoraCollapseTransfer.Vertex m × SikoraCollapseTransfer.Vertex m) :
      Σ ij : I × I, Fin (m ij.1) × Fin (m ij.2) :=
    ⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩
  unfold graphPolynomial
  calc
    _ = ∏ a ∈ index, (X (endpoints a).1 - X (endpoints a).2) := by
      refine Finset.prod_bij' (fun p _ => parts p) (fun a _ => endpoints a) ?_ ?_
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      · intro p hp
        have hlt := (mem_multipartite_upperEdges m p).mp hp
        simp [index, parts, fibers, SikoraCollapseTransfer.upperPairs, hlt]
      · intro a ha
        apply (mem_multipartite_upperEdges m (endpoints a)).mpr
        simpa [index, fibers, SikoraCollapseTransfer.upperPairs, endpoints] using ha
    _ = SikoraCollapseTransfer.graph m := by
      unfold SikoraCollapseTransfer.graph
      simp only [index, Finset.prod_sigma, fibers, endpoints]
      apply Finset.prod_congr rfl
      intro p _
      exact Finset.prod_product _ _ _

/-- The bounded coefficient condition for an arbitrary vertex order agrees with
the condition for the grouped multipartite product. -/
private theorem hasBoundedCoefficient_completeMultipartite_iff (m : I → ℕ)
    [order : LinearOrder (SikoraCollapseTransfer.Vertex m)] (d : ℕ) :
    HasBoundedCoefficient (graphPolynomial ℚ (SimpleGraph.completeMultipartiteGraph
      (fun i => Fin (m i)))) d ↔
      HasBoundedCoefficient (SikoraCollapseTransfer.graph m) d := by
  let G := SimpleGraph.completeMultipartiteGraph (fun i => Fin (m i))
  rw [← graphPolynomial_completeMultipartite m]
  exact @hasBoundedCoefficient_iso_iff _ _ order _ _ (partLexOrder m) G G ℚ _
    SimpleGraph.Iso.refl d

/-- At the chromatic cap, the ordinary multipartite graph polynomial has a
bounded coefficient exactly when its collapsed polynomial does. -/
theorem hasBoundedCoefficient_completeMultipartite_iff_collapsed (m : I → ℕ)
    (hm : ∀ i, 0 < m i) [LinearOrder (SikoraCollapseTransfer.Vertex m)] :
    HasBoundedCoefficient (graphPolynomial ℚ (SimpleGraph.completeMultipartiteGraph
      (fun i => Fin (m i)))) (Fintype.card I - 1) ↔
      HasBoundedCoefficient (SikoraCollapseTransfer.collapsed m) (Fintype.card I - 1) :=
  (hasBoundedCoefficient_completeMultipartite_iff m _).trans
    (SikoraCollapseTransfer.exists_coeff_at_cap_iff m hm)


/-- The size of each colour class. -/
def colorClassSizes {G : SimpleGraph V} (c : G.Coloring I) (i : I) : ℕ :=
  Fintype.card {v : V // c v = i}

omit [LinearOrder V] [Fintype I] in
private theorem colorClassSizes_pos {G : SimpleGraph V} (c : G.Coloring I)
    (hc : Function.Surjective c) (i : I) : 0 < colorClassSizes c i := by
  obtain ⟨v, hv⟩ := hc i
  exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩

/-- A graph is a spanning subgraph of the complete multipartite graph on its
colour classes. A bounded coefficient for the collapsed polynomial therefore
gives a bounded coefficient for the original graph at the same cap. -/
theorem hasBoundedCoefficient_of_collapsed_coloring {G : SimpleGraph V}
    (c : G.Coloring I) (hc : Function.Surjective c)
    (h : HasBoundedCoefficient (SikoraCollapseTransfer.collapsed (colorClassSizes c))
      (Fintype.card I - 1)) :
    HasBoundedCoefficient (graphPolynomial ℤ G) (Fintype.card I - 1) := by
  let m := colorClassSizes c
  have hm : ∀ i, 0 < m i := colorClassSizes_pos c hc
  let H := SimpleGraph.comap (fun v => c v) (⊤ : SimpleGraph I)
  have hGH : G ≤ H := fun _ _ hadj => c.valid hadj
  let e : V ≃ SikoraCollapseTransfer.Vertex m :=
    (Equiv.sigmaFiberEquiv fun v => c v).symm.trans
      (Equiv.sigmaCongrRight fun i => Fintype.equivFin {v : V // c v = i})
  let f : H ≃g SimpleGraph.completeMultipartiteGraph (fun i => Fin (m i)) :=
    { toEquiv := e
      map_rel_iff' := by
        intro v w
        change c v ≠ c w ↔ c v ≠ c w
        rfl }
  let order := partLexOrder m
  have hMultipartite :=
    (hasBoundedCoefficient_completeMultipartite_iff_collapsed m hm).mpr h
  have hH := (hasBoundedCoefficient_iso_iff ℚ f _).mpr hMultipartite
  apply (hasBoundedCoefficient_rat_iff_int G _).mp
  by_contra hG
  exact noBoundedCoefficient_of_le hGH hG hH

end Multipartite

end

end GraphPolynomialModel

section GraphJoinModel

variable {V I : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Join a graph to a clique of size `k`, keeping the two vertex sets disjoint. -/
def join (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl v, .inl w => G.Adj v w
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr i, .inr j => i ≠ j
  symm := by
    constructor
    intro v w h
    cases v <;> cases w
    · exact G.adj_symm h
    · trivial
    · trivial
    · exact Ne.symm h
  loopless := by
    constructor
    intro v
    cases v with
    | inl v => exact G.irrefl
    | inr i => exact fun h => h rfl

/-- Extend a colouring by giving each clique vertex its own fresh colour. -/
def extendColoring (c : G.Coloring I) : (join G k).Coloring (I ⊕ Fin k) :=
  SimpleGraph.Coloring.mk (Sum.map c id) (by
    intro v w h
    cases v with
    | inl v =>
      cases w with
      | inl w => exact fun e => c.valid h (Sum.inl.inj e)
      | inr j => exact fun e => nomatch e
    | inr i =>
      cases w with
      | inl w => exact fun e => nomatch e
      | inr j => exact fun e => h (Sum.inr.inj e))

theorem extendColoring_surjective (c : G.Coloring I) (hc : Function.Surjective c) :
    Function.Surjective (extendColoring (k := k) c) := by
  rintro (i | j)
  · obtain ⟨v, rfl⟩ := hc i
    exact ⟨Sum.inl v, rfl⟩
  · exact ⟨Sum.inr j, rfl⟩

/-- The clique colours occupy exactly `k` labels. The original graph can
use only the complementary palette. -/
private theorem colorable_complement_of_join_coloring {m : ℕ}
    (c : (join G k).Coloring (Fin m)) : k ≤ m ∧ G.Colorable (m - k) := by
  let cliqueColors : Fin k ↪ Fin m :=
    ⟨fun i => c (Sum.inr i),
      c.injective_comp_of_pairwise_adj Sum.inr (fun _ _ hij => hij)⟩
  let B : Finset (Fin m) := Finset.univ.map cliqueColors
  have hB : B.card = k := by simp [B]
  have hk : k ≤ m := by
    simpa only [hB, Fintype.card_fin] using B.card_le_univ
  have hold (v : V) : c (Sum.inl v) ∈ Bᶜ := by
    apply Finset.mem_compl.mpr
    intro hv
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hv
    exact c.valid (show (join G k).Adj (Sum.inl v) (Sum.inr i) from True.intro) hi.symm
  let old : G.Coloring (↥Bᶜ) :=
    SimpleGraph.Coloring.mk (fun v => ⟨c (Sum.inl v), hold v⟩)
      (fun {v w} h e =>
        c.valid (show (join G k).Adj (Sum.inl v) (Sum.inl w) from h)
          (congrArg Subtype.val e))
  have hcard : Fintype.card (↥Bᶜ) = m - k := by
    rw [Fintype.card_coe, Finset.card_compl, hB, Fintype.card_fin]
  exact ⟨hk, hcard ▸ old.colorable⟩

private theorem chromaticNumber_join {r : ℕ} (hχ : G.chromaticNumber = r) :
    (join G k).chromaticNumber = ((r + k : ℕ) : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ.le
    apply SimpleGraph.Colorable.chromaticNumber_le
    simpa using (extendColoring (k := k) c).colorable
  · apply SimpleGraph.le_chromaticNumber_iff_coloring.mpr
    intro m c
    obtain ⟨hk, hOld⟩ := colorable_complement_of_join_coloring c
    have hr : r ≤ m - k := by
      have h := hOld.chromaticNumber_le
      rwa [hχ, Nat.cast_le] at h
    omega

section Sizes

variable [Fintype V]

variable [LinearOrder I] [LinearOrder (I ⊕ Fin k)]

theorem colorClassSizes_extendColoring_inl (c : G.Coloring I) (i : I) :
    colorClassSizes (extendColoring (k := k) c) (Sum.inl i) = colorClassSizes c i := by
  let : DecidableEq (I ⊕ Fin k) := LinearOrder.toDecidableEq
  unfold colorClassSizes
  apply Fintype.card_congr
  refine
    { toFun := by
        rintro ⟨v | j, h⟩
        · exact ⟨v, Sum.inl.inj h⟩
        · nomatch h
      invFun := fun v => ⟨Sum.inl v.val, congrArg Sum.inl v.property⟩
      left_inv := by
        rintro ⟨v | j, h⟩
        · rfl
        · nomatch h
      right_inv := fun _ => rfl }

omit [LinearOrder I] in
theorem colorClassSizes_extendColoring_inr (c : G.Coloring I) (i : Fin k) :
    colorClassSizes (extendColoring c) (Sum.inr i) = 1 := by
  let : DecidableEq (I ⊕ Fin k) := LinearOrder.toDecidableEq
  unfold colorClassSizes
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨Sum.inr i, rfl⟩, ?_⟩
  rintro ⟨v | j, h⟩
  · nomatch h
  · exact Subtype.ext (congrArg Sum.inr (Sum.inr.inj h))

end Sizes

section AlonTarsi

open MvPolynomial

variable {W : Type*} [Fintype W] [LinearOrder W]

/-- A nonzero graph-polynomial coefficient has all exponents strictly below
the given threshold. -/
def HasCoefficientBelow (H : SimpleGraph W) (t : ℕ) : Prop :=
  ∃ a : W →₀ ℕ, (∀ v, a v < t) ∧ (graphPolynomial ℤ H).coeff a ≠ 0

private theorem hasCoefficientBelow_iff {H : SimpleGraph W} {t : ℕ} (ht : 0 < t) :
    HasCoefficientBelow H t ↔ HasBoundedCoefficient (graphPolynomial ℤ H) (t - 1) := by
  have htSucc : (t - 1).succ = t := Nat.sub_add_cancel ht
  simp only [HasCoefficientBelow, HasBoundedCoefficient, ← Nat.lt_succ_iff, htSucc]

private theorem exists_coefficient_threshold (H : SimpleGraph W) :
    ∃ t, HasCoefficientBelow H t := by
  have hPoly : graphPolynomial ℤ H ≠ 0 := by
    unfold graphPolynomial
    apply Finset.prod_ne_zero_iff.mpr
    intro e he
    have hlt := (mem_upperEdges.mp he).1
    exact sub_ne_zero.mpr (fun h => hlt.ne (X_injective h))
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero hPoly
  exact ⟨Finset.univ.sup a + 1, a,
    fun v => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v)), ha⟩

/-- The least threshold for a nonzero coefficient with every exponent
strictly below it. -/
noncomputable def alonTarsiNumber (H : SimpleGraph W) : ℕ := by
  classical
  exact Nat.find (exists_coefficient_threshold H)

theorem isLeast_alonTarsiNumber (H : SimpleGraph W) :
    IsLeast {t : ℕ | HasCoefficientBelow H t} (alonTarsiNumber H) := by
  classical
  exact ⟨Nat.find_spec (exists_coefficient_threshold H),
    fun _ ht => Nat.find_min' (exists_coefficient_threshold H) ht⟩

private theorem chromaticNumber_le_alonTarsiNumber (H : SimpleGraph W) :
    H.chromaticNumber ≤ alonTarsiNumber H := by
  have hBelow := (isLeast_alonTarsiNumber H).1
  by_cases ht : 0 < alonTarsiNumber H
  · have hCoeff := (hasCoefficientBelow_iff ht).mp hBelow
    have hColorable := colorable_of_hasBoundedCoefficient_int hCoeff
    rw [Nat.sub_add_cancel ht] at hColorable
    exact hColorable.chromaticNumber_le
  · have hZero : alonTarsiNumber H = 0 := Nat.eq_zero_of_not_pos ht
    obtain ⟨a, ha, _⟩ := hBelow
    let : IsEmpty W := ⟨fun v => Nat.not_lt_zero (a v) (hZero ▸ ha v)⟩
    simp [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty]

variable [Fintype V]

/-- The join has a nonzero coefficient at the cap set by the original
chromatic number and the clique size. -/
def joinSuccess (G : SimpleGraph V) (k r : ℕ) [LinearOrder (V ⊕ Fin k)] : Prop :=
  HasBoundedCoefficient (graphPolynomial ℤ (join G k)) (r + k - 1)

variable [LinearOrder (V ⊕ Fin k)]

private theorem joinSuccess_iff_alonTarsiNumber_eq {r : ℕ}
    (hχ : G.chromaticNumber = r) (hPos : 0 < r + k) :
    joinSuccess G k r ↔ alonTarsiNumber (join G k) = r + k := by
  constructor
  · intro h
    apply le_antisymm
    · exact (isLeast_alonTarsiNumber (join G k)).2
        (show r + k ∈ _ from (hasCoefficientBelow_iff hPos).mpr h)
    · exact Nat.cast_le.mp
        ((chromaticNumber_join (k := k) hχ).symm.trans_le
          (chromaticNumber_le_alonTarsiNumber (join G k)))
  · intro h
    have hBelow := (isLeast_alonTarsiNumber (join G k)).1
    exact (hasCoefficientBelow_iff hPos).mp (h ▸ hBelow)

theorem joinSuccess_iff_alonTarsiNumber_eq_of_nonempty [Nonempty V] {r : ℕ}
    (hχ : G.chromaticNumber = r) :
    joinSuccess G k r ↔ alonTarsiNumber (join G k) = r + k := by
  have hr := G.colorable_of_fintype.chromaticNumber_pos
  rw [hχ, Nat.cast_pos] at hr
  exact joinSuccess_iff_alonTarsiNumber_eq hχ (by omega)

end AlonTarsi

end GraphJoinModel

end D5.S3.Combinatorics.Graph.Coloring.SikoraGraphPolynomial
