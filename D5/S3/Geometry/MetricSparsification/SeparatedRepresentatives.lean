/- GID: D5/S3/Geometry/MetricSparsification/SeparatedRepresentatives
   generality: G
   mirror-B: D5/B/S3/Geometry/MetricSparsification/SeparatedRepresentatives
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Pi]
   utility: none
   digest: Closed-ball bounds give separated representatives of disjoint finite lists. -/
/- Admission judgment, with dependency expansion stopping at pinned upstream declarations.
   Direct frozen dependencies: none. The module imports only Mathlib.
   exists_separated_representatives: proof_shape: content;
     admission_basis: escape-witness. The live extension_growth inequality
     2*N*card(choices s) <= card(choices (insert l s)) is a finite-count
     consequence not assumed by the endpoint; its positive counts construct y.
   choices: finite data definition consumed by every counting lemma and the endpoint.
   mem_choices: proof_shape: bind-only; admission_basis: consumed-helper;
     consumers: fiber_bound, conflict counting in bad_bound, extension_card,
     exists_separated_representatives.
   fiber_bound: proof_shape: content; admission_basis: escape-witness;
     coordinate deletion is injective on a fixed-value fiber; consumer: bad_bound.
   conflict_bound: proof_shape: content; admission_basis: escape-witness;
     disjointness makes conflict-pair projection injective; consumer: bad_bound.
   bad_bound: proof_shape: content; admission_basis: escape-witness;
     union counting and smaller-set growth give twice-bad <= all;
     consumer: extension_growth.
   extension_card: proof_shape: content; admission_basis: escape-witness;
     Pi.cons is a bijection between good extension pairs and extended choices;
     consumer: extension_growth.
   extension_growth: proof_shape: content; admission_basis: escape-witness;
     strong induction combines deletion, conflict and extension counts;
     consumer: exists_separated_representatives.
   The endpoint formalizes a known source argument, with every real R admitted.
   Reg audit unfinished: https://github.com/the-omega-institute/trureturing/issues/41881.
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! The finite counting argument of Guo–Li–Zhang–Zhu,
arXiv:2611.18311v1, Lemma 2.8. The metric and the points are the actual
ambient ones; no countability or global finiteness of the space is required. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace D5.S3.Geometry.MetricSparsification
variable {X I : Type*} [MetricSpace X] [DecidableEq I]

private def choices (L : I → Finset X) (R : ℝ) (s : Finset I) :
    Finset (∀ i ∈ s, X) := by
  classical
  exact (s.pi L).filter fun f => ∀ i hi j hj, i ≠ j → R < dist (f i hi) (f j hj)

private theorem mem_choices {L : I → Finset X} {R : ℝ} {s : Finset I}
    {f : ∀ i ∈ s, X} : f ∈ choices L R s ↔
      (∀ i hi, f i hi ∈ L i) ∧
      (∀ i hi j hj, i ≠ j → R < dist (f i hi) (f j hj)) := by
  classical
  simp [choices, mem_pi]

private theorem fiber_bound (L : I → Finset X) (R : ℝ) (s : Finset I)
    (i : I) (z : X) :
    ((choices L R s).filter fun f => ∃ hi : i ∈ s, f i hi = z).card ≤
      (choices L R (s.erase i)).card := by
  classical
  apply card_le_card_of_injOn (fun f j hj => f j (mem_of_mem_erase hj))
  · intro f hf
    have h := (mem_choices.mp (mem_filter.mp hf).1)
    exact mem_choices.mpr ⟨fun j hj => h.1 j _, fun j hj k hk => h.2 j _ k _⟩
  · intro f hf g hg he
    obtain ⟨hi, hfi⟩ := (mem_filter.mp hf).2
    obtain ⟨_, hgi⟩ := (mem_filter.mp hg).2
    funext j hj
    by_cases hji : j = i
    · subst j
      exact hfi.trans hgi.symm
    · exact congrFun (congrFun he j) (mem_erase.mpr ⟨hji, hj⟩)

omit [DecidableEq I] in
private theorem conflict_bound (L : I → Finset X) (R : ℝ) (s : Finset I)
    (hd : Pairwise fun i j => Disjoint (L i) (L j)) (y : X) (N : ℕ)
    (hb : (Metric.closedBall y R).Finite) (hc : (Metric.closedBall y R).ncard ≤ N) :
    (s.sigma fun i => (L i).filter fun z => dist z y ≤ R).card ≤ N := by
  classical
  apply le_trans (card_le_card_of_injOn (fun p : Sigma (fun _ : I => X) => p.2) ?_ ?_)
    (show hb.toFinset.card ≤ N by simpa [← Set.ncard_eq_toFinset_card] using hc)
  · intro p hp
    exact hb.mem_toFinset.mpr (mem_filter.mp (mem_sigma.mp hp).2).2
  · intro p hp q hq he
    change p.2 = q.2 at he
    have hpL := (mem_filter.mp (mem_sigma.mp hp).2).1
    have hqL := (mem_filter.mp (mem_sigma.mp hq).2).1
    have hi : p.1 = q.1 := by
      by_contra hn
      apply (disjoint_left.mp (hd hn)) hpL
      change p.2 ∈ L q.1
      rw [he]
      exact hqL
    cases p
    cases q
    simp_all

private theorem bad_bound (L : I → Finset X) (R : ℝ) (s : Finset I)
    (hd : Pairwise fun i j => Disjoint (L i) (L j)) (N : ℕ) (hN : 0 < N)
    (ih : ∀ i ∈ s, 2 * N * (choices L R (s.erase i)).card ≤ (choices L R s).card)
    (y : X) (hb : (Metric.closedBall y R).Finite)
    (hc : (Metric.closedBall y R).ncard ≤ N) :
    2 * ((choices L R s).filter fun f => ∃ i hi, dist (f i hi) y ≤ R).card ≤
      (choices L R s).card := by
  classical
  let C := s.sigma fun i => (L i).filter fun z => dist z y ≤ R
  let F (p : Sigma (fun _ : I => X)) :=
    (choices L R s).filter fun f => ∃ hi : p.1 ∈ s, f p.1 hi = p.2
  have hsub : ((choices L R s).filter fun f => ∃ i hi, dist (f i hi) y ≤ R) ⊆
      C.biUnion F := by
    intro f hf
    obtain ⟨hgood, i, hi, hdist⟩ := mem_filter.mp hf
    apply mem_biUnion.mpr
    refine ⟨⟨i, f i hi⟩, ?_, ?_⟩
    · exact mem_sigma.mpr ⟨hi, mem_filter.mpr ⟨(mem_choices.mp hgood).1 i hi, hdist⟩⟩
    · exact mem_filter.mpr ⟨hgood, hi, rfl⟩
  have hsum : 2 * N * (∑ p ∈ C, (F p).card) ≤ C.card * (choices L R s).card := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _p ∈ C, (choices L R s).card := by
        apply sum_le_sum
        intro p hp
        exact (Nat.mul_le_mul_left _ (fiber_bound L R s p.1 p.2)).trans
          (ih p.1 (mem_sigma.mp hp).1)
      _ = _ := by simp
  have hconf : C.card ≤ N := conflict_bound L R s hd y N hb hc
  have hbad := (card_le_card hsub).trans card_biUnion_le
  have hmul := Nat.mul_le_mul_left (2 * N) hbad
  have hcap := Nat.mul_le_mul_right (choices L R s).card hconf
  nlinarith

private theorem extension_card (L : I → Finset X) (R : ℝ) (s : Finset I)
    (l : I) (hl : l ∉ s) :
    (((choices L R s).product (L l)).filter
      fun p => ∀ i hi, R < dist (p.1 i hi) p.2).card =
      (choices L R (insert l s)).card := by
  classical
  apply card_bij (fun p _ => Pi.cons s l p.2 p.1)
  · intro p hp
    obtain ⟨hp, hsep⟩ := mem_filter.mp hp
    obtain ⟨hf, hy⟩ := mem_product.mp hp
    obtain ⟨hmem, hdist⟩ := mem_choices.mp hf
    apply mem_choices.mpr
    constructor
    · intro i hi
      by_cases he : l = i
      · subst i
        simpa using hy
      · rw [Pi.cons_ne he]
        exact hmem i _
    · intro i hi j hj hij
      by_cases hei : l = i
      · subst i
        have hej : l ≠ j := hij
        rw [Pi.cons_same, Pi.cons_ne hej, dist_comm]
        exact hsep j _
      · by_cases hej : l = j
        · subst j
          rw [Pi.cons_ne hei, Pi.cons_same]
          exact hsep i _
        · rw [Pi.cons_ne hei, Pi.cons_ne hej]
          exact hdist i _ j _ hij
  · intro p hp q hq he
    have hy : p.2 = q.2 := by
      simpa using congrFun (congrFun he l) (mem_insert_self l s)
    apply Prod.ext ?_ hy
    funext i hi
    have hli : l ≠ i := fun h => hl (h ▸ hi)
    simpa only [Pi.cons_ne hli] using
      congrFun (congrFun he i) (mem_insert_of_mem hi)
  · intro f hf
    let g : ∀ i ∈ s, X := fun i hi => f i (mem_insert_of_mem hi)
    let y := f l (mem_insert_self l s)
    have h := mem_choices.mp hf
    refine ⟨(g, y), mem_filter.mpr ⟨mem_product.mpr ⟨?_, h.1 l _⟩, ?_⟩, ?_⟩
    · exact mem_choices.mpr ⟨fun i hi => h.1 i _, fun i hi j hj => h.2 i _ j _⟩
    · intro i hi
      exact h.2 i _ l _ (fun he => hl (he ▸ hi))
    · funext i hi
      by_cases he : l = i
      · subst i
        simp [y]
      · simp only [Pi.cons_ne he]
        rfl

private theorem extension_growth (L : I → Finset X) (R : ℝ) (N : ℕ) (hN : 0 < N)
    (hd : Pairwise fun i j => Disjoint (L i) (L j))
    (hsize : ∀ i, 4 * N ≤ (L i).card)
    (hball : ∀ y : X, (Metric.closedBall y R).Finite ∧
      (Metric.closedBall y R).ncard ≤ N) :
    ∀ s : Finset I, ∀ l ∉ s,
      2 * N * (choices L R s).card ≤ (choices L R (insert l s)).card := by
  classical
  intro s
  refine Finset.strongInductionOn s ?_
  intro s ih l hl
  have hdel (i : I) (hi : i ∈ s) :
      2 * N * (choices L R (s.erase i)).card ≤ (choices L R s).card := by
    exact (ih (s.erase i) (erase_ssubset hi) i (notMem_erase i s)).trans_eq
      (congrArg (fun t => (choices L R t).card) (Finset.insert_erase hi))
  let A := choices L R s
  let P := A.product (L l)
  let good := fun p : (∀ i ∈ s, X) × X => ∀ i hi, R < dist (p.1 i hi) p.2
  have heq : (P.filter good).card + (P.filter fun p => ¬ good p).card =
      A.card * (L l).card := by
    rw [card_filter_add_card_filter_not]
    exact card_product A (L l)
  have hgood : (P.filter good).card = (choices L R (insert l s)).card :=
    extension_card L R s l hl
  have hbad : 2 * (P.filter fun p => ¬ good p).card ≤ (L l).card * A.card := by
    have hfiber : (P.filter fun p => ¬ good p).card =
        ∑ y ∈ L l, (A.filter fun f => ∃ i hi, dist (f i hi) y ≤ R).card := by
      rw [card_eq_sum_card_fiberwise (f := Prod.snd)
        (s := P.filter fun p => ¬ good p) (t := L l)
        (fun p hp => (mem_product.mp (show p ∈ A.product (L l) from
          (mem_filter.mp hp).1)).2)]
      apply sum_congr rfl
      intro y hy
      apply card_bij (fun p _ => p.1)
      · intro p hp
        simp only [mem_filter] at hp
        obtain ⟨⟨hp, hnot⟩, hpy⟩ := hp
        refine mem_filter.mpr ⟨(mem_product.mp hp).1, ?_⟩
        change ¬ (∀ i hi, R < dist (p.1 i hi) p.2) at hnot
        push Not at hnot
        simpa only [hpy] using hnot
      · intro p hp q hq he
        exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      · intro f hf
        obtain ⟨hf, hb⟩ := mem_filter.mp hf
        refine ⟨(f, y), mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨hf, hy⟩, ?_⟩, rfl⟩, rfl⟩
        intro hg
        obtain ⟨i, hi, hd⟩ := hb
        exact (not_lt_of_ge hd) (hg i hi)
    rw [hfiber, Finset.mul_sum]
    calc
      _ ≤ ∑ _y ∈ L l, A.card := by
        apply sum_le_sum
        intro y hy
        exact bad_bound L R s hd N hN hdel y (hball y).1 (hball y).2
      _ = _ := by simp
  have hsz := Nat.mul_le_mul_right A.card (hsize l)
  rw [hgood] at heq
  nlinarith

omit [DecidableEq I] in
/-- Disjoint finite lists of size at least `4N` have representatives at
pairwise distance strictly greater than `R`. -/
theorem exists_separated_representatives [Finite I] (R : ℝ)
    (N : ℕ) (hN : 1 ≤ N)
    (hball : ∀ y : X, (Metric.closedBall y R).Finite ∧
      (Metric.closedBall y R).ncard ≤ N)
    (L : I → Finset X) (hd : Pairwise fun i j => Disjoint (L i) (L j))
    (hsize : ∀ i, 4 * N ≤ (L i).card) :
    ∃ y : I → X, (∀ i, y i ∈ L i) ∧
      ∀ i j, i ≠ j → R < dist (y i) (y j) := by
  classical
  let := Fintype.ofFinite I
  have hg := extension_growth L R N (by omega) hd hsize hball
  have hpos : ∀ s : Finset I, 0 < (choices L R s).card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [choices]
    | @insert l s hl ih =>
      have hh := hg s l hl
      have hn : 0 < 2 * N * (choices L R s).card :=
        Nat.mul_pos (by omega) ih
      exact hn.trans_le hh
  obtain ⟨f, hf⟩ := card_pos.mp (hpos univ)
  have hm := mem_choices.mp hf
  exact ⟨fun i => f i (mem_univ i), fun i => hm.1 i _,
    fun i j hij => hm.2 i _ j _ hij⟩

#print axioms exists_separated_representatives

end D5.S3.Geometry.MetricSparsification
