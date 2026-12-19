/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds
   generality: E
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tricyclic simple graph bounds and exact equality in labeled suppression data. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.GraphCore
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Hub
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.SmallOrders

/-! The row optima give upper bounds for the original graph's dart Kemeny
constant. Equality is expressed by a labeling of the actual suppressed core. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open ExpandedChain

/-- The large-order bound with the edge count and the dart first-hit convention. -/
def largeKemenyMaximum (n : ℕ) : ℚ :=
  hubMaximum (n + 2) / (2 * (n + 2 : ℕ)) - 1 / 2

private def smallIndex (n : ℕ) (hn : n < 10) : Fin 6 := ⟨n - 4, by omega⟩

/-- The order-dependent upper bound for connected simple tricyclic graphs of
minimum degree at least two. Every such graph has order at least four. -/
def kemenyMaximum (n : ℕ) : ℚ :=
  if hn : n < 10 then smallMaximum (smallIndex n hn) else largeKemenyMaximum n

/-- The equality data in normalized row order. The large-order hub has unit
bridges and three balanced cycle lengths. -/
def OptimalLengths (n : ℕ) (c : Core) (x : Edge c → ℕ) : Prop :=
  if hn : n < 10 then
    c = smallCore (smallIndex n hn) ∧ List.ofFn x = smallLengths (smallIndex n hn)
  else
    c = hub ∧ ∃ a b d : ℕ, List.ofFn x = [a, 1, 1, 1, b, d] ∧ Balanced a b d

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
variable (hm : G.edgeFinset.card = Fintype.card V + 2)

include hm

omit [DecidableEq V] in
/-- A simple graph with two more edges than vertices has at least four vertices. -/
theorem order_ge_four : 4 ≤ Fintype.card V := by
  have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
  rw [hm] at h
  generalize Fintype.card V = n at h ⊢
  by_contra! hn
  interval_cases n <;> norm_num at h

private theorem graph_optimum_of_rows (upper : ℚ)
    (P : (c : Core) → (Edge c → ℕ) → Prop)
    (hopt : ∀ c (x : Edge c → ℕ), (∀ e, base c e ≤ x e) → total c x = G.edgeFinset.card →
      lengthValue c x ≤ upper ∧ (lengthValue c x = upper ↔ P c x)) :
    dartKemeny G ≤ (upper : ℝ) / (2 * (G.edgeFinset.card : ℝ)) - 1 / 2 ∧
      (dartKemeny G = (upper : ℝ) / (2 * (G.edgeFinset.card : ℝ)) - 1 / 2 ↔
        ∃ (hb : Nonempty (Suppression.Branch G)) (c : Core) (L : CoreLabel G hc hd hb c),
          (∀ e, base c e ≤ L.lengths e) ∧ P c L.lengths) := by
  have hb : Nonempty (Suppression.Branch G) :=
    Fintype.card_pos_iff.mp (Suppression.branch_card_bounds G hd (by omega)).1
  obtain ⟨c, L, hL⟩ := exists_normalized_coreLabel G hc hd hb hm
  let scale (q : ℚ) : ℝ := (q : ℝ) / (2 * (G.edgeFinset.card : ℝ)) - 1 / 2
  change dartKemeny G ≤ scale upper ∧
    (dartKemeny G = scale upper ↔ ∃ (hb : Nonempty (Suppression.Branch G)) (c : Core) (L : CoreLabel G hc hd hb c),
      (∀ e, base c e ≤ L.lengths e) ∧ P c L.lengths)
  have hmpos : 0 < (G.edgeFinset.card : ℝ) := by
    exact_mod_cast (show 0 < G.edgeFinset.card by omega)
  have hmono : StrictMono scale := by
    intro u v huv
    apply sub_lt_sub_right
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast huv)
  have hvalue {hb : Nonempty (Suppression.Branch G)} {c : Core} (L : CoreLabel G hc hd hb c) :
      dartKemeny G = scale (lengthValue c L.lengths) := by
    dsimp only [scale]
    linarith [L.dartKemeny_eq]
  have hrow := hopt c L.lengths hL L.total_lengths
  refine ⟨(hvalue L).le.trans (hmono.monotone hrow.1), ?_⟩
  constructor
  · intro h
    exact ⟨hb, c, L, hL, hrow.2.mp (hmono.injective ((hvalue L).symm.trans h))⟩
  · rintro ⟨hb', c', L', hL', hP⟩
    rw [hvalue L', (hopt c' L'.lengths hL' L'.total_lengths).2.mpr hP]

/-- At order at least ten, equality holds exactly when the actual suppressed
core can be labeled by the hub with unit bridges and balanced cycle lengths. -/
theorem dartKemeny_large_optimum (hn : 10 ≤ Fintype.card V) :
    dartKemeny G ≤ (largeKemenyMaximum (Fintype.card V) : ℝ) ∧
      (dartKemeny G = (largeKemenyMaximum (Fintype.card V) : ℝ) ↔
        ∃ (hb : Nonempty (Suppression.Branch G)) (c : Core) (L : CoreLabel G hc hd hb c),
          (∀ e, base c e ≤ L.lengths e) ∧
          c = hub ∧ ∃ a b d : ℕ, List.ofFn L.lengths = [a, 1, 1, 1, b, d] ∧ Balanced a b d) := by
  have h := graph_optimum_of_rows G hc hd hm (hubMaximum (Fintype.card V + 2))
    (fun c x => c = hub ∧ ∃ a b d : ℕ, List.ofFn x = [a, 1, 1, 1, b, d] ∧ Balanced a b d)
    (by
      intro c x hx ht
      have ht' : total c x = Fintype.card V + 2 := ht.trans hm
      have hlarge := large_optimum c x hx (by omega)
      rwa [ht'] at hlarge)
  unfold largeKemenyMaximum
  push_cast
  simpa only [hm, Nat.cast_add, Nat.cast_ofNat] using h

/-- At orders four through nine the original graph attains the table bound
exactly when its actual core has the indicated row and normalized length tuple. -/
theorem dartKemeny_small_optimum (k : Fin 6) (hn : Fintype.card V = k.val + 4) :
    dartKemeny G ≤ (smallMaximum k : ℝ) ∧
      (dartKemeny G = (smallMaximum k : ℝ) ↔
        ∃ (hb : Nonempty (Suppression.Branch G)) (c : Core) (L : CoreLabel G hc hd hb c),
          (∀ e, base c e ≤ L.lengths e) ∧
          c = smallCore k ∧ List.ofFn L.lengths = smallLengths k) := by
  have hs : G.edgeFinset.card = k.val + 6 := by omega
  have h := graph_optimum_of_rows G hc hd hm (smallNumerator k)
    (fun c x => c = smallCore k ∧ List.ofFn x = smallLengths k)
    (fun c x hx ht => small_optimum k c x hx (ht.trans hs))
  unfold smallMaximum
  push_cast
  simpa only [hs, Nat.cast_add, Nat.cast_ofNat] using h

/-- The bound and labeled equality criterion apply at every order allowed
by the graph hypotheses. -/
theorem dartKemeny_optimum :
    dartKemeny G ≤ (kemenyMaximum (Fintype.card V) : ℝ) ∧
      (dartKemeny G = (kemenyMaximum (Fintype.card V) : ℝ) ↔
        ∃ (hb : Nonempty (Suppression.Branch G)) (c : Core) (L : CoreLabel G hc hd hb c),
          (∀ e, base c e ≤ L.lengths e) ∧ OptimalLengths (Fintype.card V) c L.lengths) := by
  by_cases hn : Fintype.card V < 10
  · have hmin := order_ge_four G hm
    have hcard : Fintype.card V = (smallIndex (Fintype.card V) hn).val + 4 := by
      change Fintype.card V = Fintype.card V - 4 + 4
      omega
    simpa only [kemenyMaximum, OptimalLengths, dite_eq_left hn] using
      dartKemeny_small_optimum G hc hd hm _ hcard
  · simpa only [kemenyMaximum, OptimalLengths, dite_eq_right hn] using
      dartKemeny_large_optimum G hc hd hm (Nat.le_of_not_gt hn)

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
