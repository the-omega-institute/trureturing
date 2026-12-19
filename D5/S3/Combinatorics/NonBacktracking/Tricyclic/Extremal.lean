/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal
   generality: E
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp tricyclic directed-edge Kemeny classification up to graph isomorphism. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.GraphBounds
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.GraphReconstruction
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.RealizationWinners

/-! # The tricyclic case of Li, Sun and Yang's extremal question

The metric is the edge-space nonbacktracking Kemeny constant from equations
(2.3)–(2.4) of arXiv:2612.12817v1. The fixed cyclomatic number in the
classification below is three. Section 6 also asks about larger cyclomatic
numbers.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open ExpandedChain Matrix
open scoped BigOperators

open private transition_nonneg row_sum from D5.S3.Combinatorics.NonBacktracking.TailHittingTime

private theorem dartKemeny_congr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {J : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel J.Adj] (f : G ≃g J)
    (hd : ∀ v, 2 ≤ G.degree v) :
    dartKemeny G = dartKemeny J := by
  let e : G.Dart ≃ J.Dart :=
    { toFun := f.toHom.mapDart
      invFun := f.symm.toHom.mapDart
      left_inv := fun a => by
        apply SimpleGraph.Dart.ext
        exact Prod.ext (f.symm_apply_apply a.fst) (f.symm_apply_apply a.snd)
      right_inv := fun a => by
        apply SimpleGraph.Dart.ext
        exact Prod.ext (f.apply_symm_apply a.fst) (f.apply_symm_apply a.snd) }
  have hdeg (v : V) : J.degree (f v) = G.degree v := by
    rw [← G.card_neighborSet_eq_degree, ← J.card_neighborSet_eq_degree]
    exact (Fintype.card_congr (f.mapNeighborSet v)).symm
  have hrev (a : G.Dart) : (e a).symm = e a.symm := rfl
  have htrans (a b : G.Dart) :
      TailHittingTime.transition J (e a) (e b) = TailHittingTime.transition G a b := by
    unfold TailHittingTime.transition
    simp only [hrev]
    change (if f a.snd = f b.fst ∧ e b ≠ e a.symm then
      1 / ((J.degree (f a.snd) : ℝ) - 1) else 0) = _
    have hlegal : (f a.snd = f b.fst ∧ e b ≠ e a.symm) ↔
        (a.snd = b.fst ∧ b ≠ a.symm) :=
      and_congr f.injective.eq_iff (not_congr e.injective.eq_iff)
    by_cases h : a.snd = b.fst ∧ b ≠ a.symm
    · rw [ite_eq_left h, ite_eq_left (hlegal.mpr h), hdeg]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hlegal.mp h'))]
  have hrow : TailHittingTime.transition G ∈ rowStochastic ℝ G.Dart :=
    mem_rowStochastic_iff_sum.mpr ⟨transition_nonneg G hd, row_sum G hd⟩
  exact (uniform_kemeny_relabel e hrow htrans).symm

private def rotateBranches : Equiv.Perm (Branch hub) :=
  (Equiv.swap ⟨0, by decide⟩ ⟨2, by decide⟩).trans (Equiv.swap ⟨0, by decide⟩ ⟨3, by decide⟩)

private def rotateEdges : Equiv.Perm (Edge hub) :=
  ((Equiv.swap (0 : Fin 6) 4).trans (Equiv.swap 0 5)).trans
    ((Equiv.swap 1 2).trans (Equiv.swap 1 3))

private def rotateFlip (e : Edge hub) : Bool := e.val == 1 || e.val == 3

private def rotateHub (a b d : ℕ)
    (hx : AdmissibleLengths hub (hubLengths a b d 1 1 1))
    (hy : AdmissibleLengths hub (hubLengths d a b 1 1 1)) :
    realization hub _ hx ≃g realization hub _ hy :=
  realizationIso hx hy rotateBranches rotateEdges
    (by intro e; change Fin 6 at e; fin_cases e <;> rfl) rotateFlip
    (by intro e; change Fin 6 at e; fin_cases e <;> decide +kernel)
    (by intro e; change Fin 6 at e; fin_cases e <;> decide +kernel)

private theorem hub_admissible {a b d : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) :
    AdmissibleLengths hub (hubLengths a b d 1 1 1) := by
  apply admissible_of_base_le
  intro e
  change Fin 6 at e
  fin_cases e
  · exact ha
  · exact (show 1 ≤ 1 from le_rfl)
  · exact (show 1 ≤ 1 from le_rfl)
  · exact (show 1 ≤ 1 from le_rfl)
  · exact hb
  · exact hd

private theorem balanced_hub_iso {a b d m : ℕ} (hm : 12 ≤ m)
    (hs : a + b + d + 3 = m) (hb : Balanced a b d)
    (hx : AdmissibleLengths hub (hubLengths a b d 1 1 1)) :
    Nonempty (realization hub _ hx ≃g largeGraph m hm) := by
  let q := (m - 3) / 3
  let r := (m - 3) % 3
  let A := q + if 0 < r then 1 else 0
  let B := q + if 1 < r then 1 else 0
  have hq : 3 ≤ q := by dsimp [q]; omega
  have hA : 3 ≤ A := hq.trans (Nat.le_add_right ..)
  have hB : 3 ≤ B := hq.trans (Nat.le_add_right ..)
  have : a = A ∧ b = B ∧ d = q ∨ a = B ∧ b = q ∧ d = A ∨
      a = q ∧ b = A ∧ d = B := by
    have hsum : a + b + d = 3*q + r := by dsimp [q, r]; omega
    have hrem : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp [r]; omega
    unfold Balanced at hb
    dsimp only [A, B]
    rcases hrem with h | h | h <;> simp [h] <;> omega
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨SimpleGraph.Iso.refl⟩
  · exact ⟨rotateHub B q A hx (hub_admissible hA hB hq)⟩
  · exact ⟨(rotateHub q A B hx (hub_admissible hB hq hA)).trans
      (rotateHub B q A (hub_admissible hB hq hA) (hub_admissible hA hB hq))⟩

private def realizationCongrLengths {c : Core} {x y : Edge c → ℕ} (h : x = y)
    (hx : AdmissibleLengths c x) (hy : AdmissibleLengths c y) :
    realization c x hx ≃g realization c y hy := by
  subst y
  exact SimpleGraph.Iso.refl

/-- Starting at order ten, (m=n+2) and the remainder contributes zero
when (m-3) is a multiple of three and ten otherwise. -/
theorem largeKemenyMaximum_formula (n : ℕ) (hn : 10 ≤ n) :
    let m := n + 2
    let ε : ℚ := if (m - 3) % 3 = 0 then 0 else 1
    largeKemenyMaximum n = (55 * (m : ℚ)^2 - 99*m - 27 - 10*ε) / (18*m) := by
  have hm : (n : ℚ) + 2 ≠ 0 := by
    have h : (10 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  dsimp [largeKemenyMaximum, hubMaximum]
  push_cast
  split <;> field_simp <;> ring

/-- For orders at least ten the attainable optimum has one isomorphism class.
The three cycles of the realizing graph meet the hub via single bridges. -/
theorem large_extremal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
    (hm : G.edgeFinset.card = Fintype.card V + 2) (hn : 12 ≤ Fintype.card V + 2) :
    let m := Fintype.card V + 2
    let ε : ℚ := if (m - 3) % 3 = 0 then 0 else 1
    let maximum : ℚ := (55 * (m : ℚ)^2 - 99*m - 27 - 10*ε) / (18*m)
    dartKemeny G ≤ (maximum : ℝ) ∧
      (dartKemeny G = (maximum : ℝ) ↔
        Nonempty (G ≃g largeGraph (Fintype.card V + 2) hn)) := by
  dsimp only
  rw [← largeKemenyMaximum_formula (Fintype.card V) (by omega)]
  have hopt := dartKemeny_large_optimum G hc hd hm (by omega)
  refine ⟨hopt.1, ?_⟩
  constructor
  · intro h
    obtain ⟨hb, c, L, _, rfl, a, b, d, hl, hbal⟩ := hopt.2.mp h
    have hlen : L.lengths = hubLengths a b d 1 1 1 :=
      List.ofFn_injective (by exact hl)
    have htotal := L.total_lengths.trans hm
    rw [hlen, hub_total] at htotal
    obtain ⟨f⟩ := balanced_hub_iso hn
      (by omega : a + b + d + 3 = Fintype.card V + 2) hbal (hlen ▸ L.admissible_lengths)
    exact ⟨L.realizationIso.trans ((realizationCongrLengths hlen _ _).trans f)⟩
  · rintro ⟨f⟩
    exact (dartKemeny_congr f hd).trans (large_graph_spec _ hn).2.2.2.2

/-- At orders four through nine equality holds exactly for the corresponding
listed simple graph up to isomorphism. -/
theorem small_extremal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
    (hm : G.edgeFinset.card = Fintype.card V + 2) (k : Fin 6)
    (hn : Fintype.card V = k.val + 4) :
    let maximum := (![133 / 12, 2741 / 210, 769 / 48, 302 / 15, 1151 / 50, 611 / 22] :
      Fin 6 → ℚ) k
    dartKemeny G ≤ (maximum : ℝ) ∧
      (dartKemeny G = (maximum : ℝ) ↔ Nonempty (G ≃g smallGraph k)) := by
  dsimp only
  rw [← smallMaximum_table]
  have hopt := dartKemeny_small_optimum G hc hd hm k hn
  refine ⟨hopt.1, ?_⟩
  constructor
  · intro h
    obtain ⟨hb, c, L, _, rfl, hl⟩ := hopt.2.mp h
    have hlen : L.lengths = smallWitness k :=
      List.ofFn_injective (hl.trans (smallWitness_spec k).2.2.2.symm)
    exact ⟨L.realizationIso.trans (realizationCongrLengths hlen _ _)⟩
  · rintro ⟨f⟩
    rw [smallMaximum_table]
    exact (dartKemeny_congr f hd).trans (small_graph_values k)

/-- At every admissible order the upper bound is sharp, with a unique listed
simple graph up to isomorphism. Orders below four give an empty class. -/
theorem tricyclic_extremal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
    (hm : G.edgeFinset.card = Fintype.card V + 2) :
    let n := Fintype.card V
    4 ≤ n ∧ dartKemeny G ≤ (kemenyMaximum n : ℝ) ∧
      (dartKemeny G = (kemenyMaximum n : ℝ) ↔
        (∃ k : Fin 6, n = k.val + 4 ∧ Nonempty (G ≃g smallGraph k)) ∨
          ∃ h : 12 ≤ n + 2, Nonempty (G ≃g largeGraph (n + 2) h)) := by
  dsimp only
  have hfour := order_ge_four G hm
  refine ⟨hfour, ?_⟩
  by_cases hn : Fintype.card V < 10
  · rw [kemenyMaximum, dite_eq_left hn]
    let k : Fin 6 := ⟨Fintype.card V - 4, by omega⟩
    have hk : Fintype.card V = k.val + 4 := by dsimp [k]; omega
    have hs := small_extremal G hc hd hm k hk
    dsimp only at hs
    rw [← smallMaximum_table] at hs
    refine ⟨hs.1, hs.2.trans ?_⟩
    constructor
    · exact fun h => Or.inl ⟨k, hk, h⟩
    · rintro (⟨j, hj, h⟩ | ⟨hj, _⟩)
      · have he : j = k := Fin.ext (by omega)
        subst j
        exact h
      · omega
  · rw [kemenyMaximum, dite_eq_right hn]
    have hbig : 12 ≤ Fintype.card V + 2 := by omega
    have hl := large_extremal G hc hd hm hbig
    dsimp only at hl
    rw [← largeKemenyMaximum_formula (Fintype.card V) (by omega)] at hl
    refine ⟨hl.1, hl.2.trans ?_⟩
    constructor
    · exact fun h => Or.inr ⟨hbig, h⟩
    · rintro (⟨k, hk, _⟩ | ⟨_, h⟩)
      · have := k.isLt
        omega
      · exact h

/-- A connected simple tricyclic graph attains the bound at every order at
least four. The actual realizing graph is constructed in each order range. -/
theorem tricyclic_attainment (n : ℕ) (hn : 4 ≤ n) :
    ∃ (V : Type) (finite : Fintype V) (decEq : DecidableEq V)
      (G : SimpleGraph V) (decAdj : DecidableRel G.Adj),
      letI := finite
      letI := decEq
      letI := decAdj
      G.Connected ∧ (∀ v, 2 ≤ G.degree v) ∧
        Fintype.card V = n ∧ G.edgeFinset.card = n + 2 ∧
        dartKemeny G = (kemenyMaximum n : ℝ) := by
  by_cases hsmall : n < 10
  · let k : Fin 6 := ⟨n - 4, by omega⟩
    have hk : k.val + 4 = n := by dsimp [k]; omega
    obtain ⟨hc, hd, hv, he, hK⟩ := small_graph_spec k
    refine ⟨_, inferInstance, inferInstance, smallGraph k, inferInstance, hc, hd, hv.trans hk,
      he.trans (by omega), ?_⟩
    rw [kemenyMaximum, dite_eq_left hsmall]
    exact hK
  · have hm : 12 ≤ n + 2 := by omega
    obtain ⟨hc, hd, hv, he, hK⟩ := large_graph_spec (n + 2) hm
    refine ⟨_, inferInstance, inferInstance, largeGraph (n + 2) hm, inferInstance,
      hc, hd, by omega, he, ?_⟩
    rw [kemenyMaximum, dite_eq_right hsmall]
    exact hK

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
