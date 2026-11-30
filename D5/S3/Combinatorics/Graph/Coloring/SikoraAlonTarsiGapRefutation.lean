/- GID: D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.claim; result=D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.result; claim=D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.claim
   digest: The clipped Alon–Tarsi collapse has unbounded error at chromatic number two. -/

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith

/-!
# Sikora's Question 9.2 at chromatic number two

The counterexamples are balanced complete bipartite graphs with isolated vertices.
Each undirected edge is represented by exactly one ordered pair, so the graph
polynomial uses one difference per edge.
-/

namespace D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiGapRefutation

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

private structure OrientedGraph (V : Type) where
  edges : Finset (V × V)
  asymmetric : ∀ u v, (u, v) ∈ edges → (v, u) ∉ edges

private def OrientedGraph.graph {V : Type} (G : OrientedGraph V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ G.edges

private theorem OrientedGraph.edge_adj {V : Type} (G : OrientedGraph V) {u v : V}
    (he : (u, v) ∈ G.edges) : G.graph.Adj u v :=
  ⟨fun huv => G.asymmetric u v he (huv ▸ he), Or.inl he⟩

private abbrev Poly (V : Type) := MvPolynomial V ℤ

private def diff {V : Type} (u v : V) : Poly V := X u - X v

private def cliquePolynomial {V : Type} {k : ℕ} (j : Fin k → V) : Poly V :=
  ∏ e ∈ (univ : Finset (Fin k × Fin k)).filter (fun e => e.1 < e.2), diff (j e.1) (j e.2)

private def joinPolynomial {V : Type} [Fintype V] (G : OrientedGraph V) (k : ℕ) :
    Poly (V ⊕ Fin k) :=
  (∏ e ∈ G.edges, diff (Sum.inl e.1) (Sum.inl e.2)) *
    (∏ v : V, ∏ j : Fin k, diff (Sum.inl v) (Sum.inr j)) *
    cliquePolynomial Sum.inr

private def hasBound {V : Type} (p : Poly V) (d : ℕ) : Prop :=
  ∃ a : V →₀ ℕ, (∀ v, a v < d) ∧ p.coeff a ≠ 0

private def successful {V : Type} [Fintype V] (G : OrientedGraph V) (k : ℕ) : Prop :=
  IsLeast {d | hasBound (joinPolynomial G k) d} (2 + k)

private def classSize {V : Type} [Fintype V] {G : OrientedGraph V}
    (c : G.graph.Coloring (Fin 2)) (i : Fin 2) : ℕ := by
  classical
  exact (univ.filter fun v => c v = i).card

private def multiplicity {V : Type} [Fintype V] (G : OrientedGraph V)
    (c : G.graph.Coloring (Fin 2)) : ℕ := by
  classical
  let cross := (G.edges.filter fun e => c e.1 ≠ c e.2).card
  exact max 1 (cross + 2 - (classSize c 0 + classSize c 1))

private def collapseGap {V : Type} [Fintype V] (G : OrientedGraph V) : ℕ :=
  sSup {n | ∃ c : G.graph.Coloring (Fin 2), Function.Surjective c ∧
    n = sInf {d | hasBound (diff (0 : Fin 2) 1 ^ multiplicity G c) d} - 2}

/-- The restriction of the proposed absolute gap bound to chromatic number two. -/
def claim : Prop :=
  ∃ B : ℕ, ∀ (V : Type) [Fintype V] (G : OrientedGraph V),
    G.graph.chromaticNumber = 2 →
    ∃ f : ℕ, IsLeast {k | successful G k} f ∧
      |(f : ℤ) - (collapseGap G : ℤ)| ≤ B

private theorem homogeneous_diff {V : Type} (u v : V) :
    (diff u v).IsHomogeneous 1 :=
  (isHomogeneous_X ℤ u).sub (isHomogeneous_X ℤ v)

private theorem homogeneous_prod_diff {V I : Type} (s : Finset I) (u v : I → V) :
    (∏ i ∈ s, diff (u i) (v i)).IsHomogeneous s.card := by
  simpa using IsHomogeneous.prod s (fun i => diff (u i) (v i)) (fun _ => 1)
    (fun i _ => homogeneous_diff (u i) (v i))

private theorem noBound_of_degree {V : Type} [Fintype V] {p : Poly V} {n cap : ℕ}
    (hp : p.IsHomogeneous n) (h : Fintype.card V * cap < n) :
    ¬ hasBound p (cap + 1) := by
  classical
  rintro ⟨a, ha, hcoeff⟩
  have hdegree := hp.degree_eq_sum_deg_support (mem_support_iff.mpr hcoeff)
  have hsum : ∑ v ∈ a.support, a v ≤ Fintype.card V * cap := by
    calc
      ∑ v ∈ a.support, a v ≤ ∑ _v ∈ a.support, cap :=
        Finset.sum_le_sum fun v _ => Nat.le_of_lt_succ (ha v)
      _ = a.support.card * cap := by simp
      _ ≤ Fintype.card V * cap := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  omega

private theorem noBound_mul {V : Type} {p q : Poly V} {d : ℕ}
    (hp : ¬ hasBound p d) : ¬ hasBound (p * q) d := by
  classical
  rintro ⟨a, ha, hcoeff⟩
  apply hcoeff
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have heq := Finset.mem_antidiagonal.mp hab
  have hle (v : V) : ab.1 v ≤ a v := by
    have hv := congrArg (fun b : V →₀ ℕ => b v) heq
    simp only [Finsupp.add_apply] at hv
    omega
  have hz : p.coeff ab.1 = 0 := by
    by_contra hne
    exact hp ⟨ab.1, fun v => lt_of_le_of_lt (hle v) (ha v), hne⟩
  simp [hz]

private abbrev Core (m : ℕ) := Fin m ⊕ Fin m
private abbrev Vertices (m : ℕ) := Core m ⊕ Fin (m * m)

private def bipartiteEdges {V : Type} (m : ℕ) (left right : Fin m → V)
    (h : Function.Injective left) (h' : Function.Injective right) : Finset (V × V) :=
  univ.map ⟨fun e : Fin m × Fin m => (left e.1, right e.2),
    fun _ _ eq => Prod.ext (h (congrArg Prod.fst eq)) (h' (congrArg Prod.snd eq))⟩

private def witness (m : ℕ) : OrientedGraph (Vertices m) where
  edges := bipartiteEdges m (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)
    (Sum.inl_injective.comp Sum.inl_injective) (Sum.inl_injective.comp Sum.inr_injective)
  asymmetric := by
    intro u v huv hvu
    simp [bipartiteEdges] at huv hvu
    obtain ⟨i, j, rfl, rfl⟩ := huv
    simp at hvu

private def corePolynomial (m k : ℕ) : Poly (Core m ⊕ Fin k) :=
  (∏ e : Fin m × Fin m, diff (Sum.inl (Sum.inl e.1)) (Sum.inl (Sum.inr e.2))) *
    (∏ v : Core m, ∏ j : Fin k, diff (Sum.inl v) (Sum.inr j)) *
    cliquePolynomial Sum.inr

private def coreEmbedding (m k : ℕ) : (Core m ⊕ Fin k) ↪ (Vertices m ⊕ Fin k) :=
  Function.Embedding.sumMap ⟨Sum.inl, Sum.inl_injective⟩ (Function.Embedding.refl _)

private theorem core_noBound {B m k : ℕ} (hm : m = 2 * B + 4) (hk : k ≤ B) :
    ¬ hasBound (corePolynomial m k) (2 + k) := by
  let pairs := (univ : Finset (Fin k × Fin k)).filter (fun e => e.1 < e.2)
  have hb : (∏ e : Fin m × Fin m,
      diff (Sum.inl (Sum.inl e.1) : Core m ⊕ Fin k) (Sum.inl (Sum.inr e.2))).IsHomogeneous
      (m * m) := by
    simpa using homogeneous_prod_diff (univ : Finset (Fin m × Fin m))
      (fun e => (Sum.inl (Sum.inl e.1) : Core m ⊕ Fin k)) (fun e => Sum.inl (Sum.inr e.2))
  have hlocal (v : Core m) : (∏ j : Fin k,
      diff (Sum.inl v : Core m ⊕ Fin k) (Sum.inr j)).IsHomogeneous k := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (homogeneous_prod_diff (univ : Finset (Fin k))
        (fun _ => (Sum.inl v : Core m ⊕ Fin k)) Sum.inr)
  have hj : (∏ v : Core m, ∏ j : Fin k,
      diff (Sum.inl v : Core m ⊕ Fin k) (Sum.inr j)).IsHomogeneous ((m + m) * k) := by
    simpa using
      IsHomogeneous.prod (univ : Finset (Core m)) _ (fun _ => k) (fun v _ => hlocal v)
  have hc : (cliquePolynomial (Sum.inr : Fin k → Core m ⊕ Fin k)).IsHomogeneous pairs.card :=
    homogeneous_prod_diff pairs (fun e => Sum.inr e.1) (fun e => Sum.inr e.2)
  have hpairs : pairs.card = k.choose 2 := by
    simpa only [pairs, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_product_filter_lt (s := (univ : Finset (Fin k))))
  rw [hpairs] at hc
  rw [show 2 + k = (k + 1) + 1 by omega]
  apply noBound_of_degree ((hb.mul hj).mul hc)
  simp only [Fintype.card_sum, Fintype.card_fin]
  have hkk : k * k ≤ B * B := Nat.mul_le_mul hk hk
  nlinarith [Nat.zero_le (k.choose 2)]

private theorem noBound_rename {V W : Type} (e : V ↪ W) {p : Poly V} {d : ℕ}
    (hp : ¬ hasBound p d) : ¬ hasBound (rename e p) d := by
  rintro ⟨a, ha, hcoeff⟩
  obtain ⟨b, hb, hbc⟩ := coeff_rename_ne_zero e p a hcoeff
  apply hp
  refine ⟨b, fun v => ?_, hbc⟩
  simpa only [← hb, Finsupp.mapDomain_apply_of_injective e.injective] using ha (e v)

private theorem join_factorization (m k : ℕ) :
    joinPolynomial (witness m) k =
      rename (coreEmbedding m k) (corePolynomial m k) *
        (∏ i : Fin (m * m), ∏ j : Fin k, diff (Sum.inl (Sum.inr i)) (Sum.inr j)) := by
  simp only [joinPolynomial, witness, bipartiteEdges, Finset.prod_map, Function.Embedding.coeFn_mk,
    Function.comp_apply, corePolynomial, cliquePolynomial, map_mul, map_prod, diff, map_sub,
    rename_X, coreEmbedding, Fintype.prod_sum_type]
  ac_rfl

private def witnessColoring (m : ℕ) : (witness m).graph.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun v => v.elim (Sum.elim (fun _ => 0) (fun _ => 1)) (fun _ => 0))
    (by
      intro u v huv
      rcases huv.2 with he | he
      · obtain ⟨⟨i, j⟩, _, he⟩ := Finset.mem_map.mp he
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp he
        change (0 : Fin 2) ≠ 1
        decide
      · obtain ⟨⟨i, j⟩, _, he⟩ := Finset.mem_map.mp he
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp he
        change (1 : Fin 2) ≠ 0
        decide)

private theorem witness_chromatic {m : ℕ} (hm : 0 < m) :
    (witness m).graph.chromaticNumber = 2 := by
  let i : Fin m := ⟨0, hm⟩
  apply le_antisymm
  · exact (witnessColoring m).colorable.chromaticNumber_le
  · apply SimpleGraph.two_le_chromaticNumber_of_adj
    apply (witness m).edge_adj (u := Sum.inl (Sum.inl i)) (v := Sum.inl (Sum.inr i))
    exact Finset.mem_map.mpr ⟨(i, i), Finset.mem_univ _, rfl⟩

private theorem witness_multiplicity {m : ℕ} (hm : 0 < m)
    (c : (witness m).graph.Coloring (Fin 2)) :
    multiplicity (witness m) c = 1 := by
  classical
  have hcross : ((witness m).edges.filter fun e => c e.1 ≠ c e.2) = (witness m).edges :=
    Finset.filter_eq_self.mpr fun e he => c.map_rel' ((witness m).edge_adj he)
  have hsize : classSize c 0 + classSize c 1 = Fintype.card (Vertices m) := by
    have hcolors (v : Vertices m) : (¬ c v = 0) ↔ c v = 1 := by
      have h : ∀ i : Fin 2, (¬ i = 0) ↔ i = 1 := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
      exact h (c v)
    unfold classSize
    have hfilter : (Finset.univ.filter fun v => ¬ c v = 0) =
        (Finset.univ.filter fun v => c v = 1) := by
      ext v
      simp only [Finset.mem_filter, hcolors]
    rw [← hfilter, Finset.card_filter_add_card_filter_not]
    rfl
  have hedges : (witness m).edges.card = m * m := by
    simp [witness, bipartiteEdges]
  have hcard : Fintype.card (Vertices m) = (m + m) + m * m := by simp
  unfold multiplicity
  rw [hcross, hedges, hsize, hcard]
  apply max_eq_left
  omega

private theorem single_edge_AT : sInf {d | hasBound (diff (0 : Fin 2) 1) d} = 2 := by
  apply IsLeast.csInf_eq
  constructor
  · let a : Fin 2 →₀ ℕ := Finsupp.single 0 1
    have hne : Finsupp.single (1 : Fin 2) (1 : ℕ) ≠ a := by
      intro he
      have h := congrArg (fun b : Fin 2 →₀ ℕ => b 0) he
      simp [a] at h
    refine ⟨a, Fin.forall_fin_two.mpr ⟨by simp [a], by simp [a]⟩, ?_⟩
    rw [diff, coeff_sub, coeff_X_same, coeff_X]
    simp [hne, a]
  · intro d hd
    change hasBound _ d at hd
    by_contra! h
    obtain ⟨a, ha, hcoeff⟩ := hd
    apply noBound_of_degree (homogeneous_diff (0 : Fin 2) 1) (cap := 0) (by simp)
    exact ⟨a, fun v => by specialize ha v; omega, hcoeff⟩

private theorem witness_collapseGap {m : ℕ} (hm : 0 < m) : collapseGap (witness m) = 0 := by
  have hs : Function.Surjective (witnessColoring m) := by
    let i : Fin m := ⟨0, hm⟩
    exact Fin.forall_fin_two.mpr ⟨⟨Sum.inl (Sum.inl i), rfl⟩, ⟨Sum.inl (Sum.inr i), rfl⟩⟩
  have hvalues : {n | ∃ c : (witness m).graph.Coloring (Fin 2), Function.Surjective c ∧
      n = sInf {d | hasBound (diff (0 : Fin 2) 1 ^ multiplicity (witness m) c) d} - 2} = {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, witness_multiplicity hm, pow_one,
      single_edge_AT, Nat.sub_self]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨witnessColoring m, hs, h⟩⟩
  unfold collapseGap
  rw [hvalues, csSup_singleton]

/-- For every proposed bound the padded complete bipartite graph exceeds it. -/
theorem result : ¬ claim := by
  rintro ⟨B, hB⟩
  let m := 2 * B + 4
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨f, hf, hgap⟩ := hB (Vertices m) (witness m) (witness_chromatic hm)
  rw [witness_collapseGap hm, Nat.cast_zero, sub_zero, abs_of_nonneg (Int.natCast_nonneg f)] at hgap
  have hsmall : f ≤ B := by omega
  have hbound : hasBound (joinPolynomial (witness m) f) (2 + f) := hf.1.1
  rw [join_factorization] at hbound
  exact noBound_mul (noBound_rename (coreEmbedding m f) (core_noBound rfl hsmall)) hbound

end
end D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiGapRefutation
