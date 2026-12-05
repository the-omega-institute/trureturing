/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/LowArcs
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   digest: Seven arcs force seven active vertices of degree two in a two-site ornament. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.DegreeThree

/-! On an oriented ornament, high labels force both an incoming and an outgoing
arc at every nonisolated vertex. The arc budget then isolates all zero-weight vertices.
At six active vertices the two site balances give triples, and the degree constraints
give either an Eulerian orientation or a representative of the degree-three certificate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.LowArcs

open AceskaLortRippergerSparsest14 Finset
open DDMOGSparsest24 (underlying_adj_iff three_le_degree edgeCount_eq_card_edgeFinset)

noncomputable section

variable {V : Type} [Fintype V]

open Classical in
private def incoming (D : Digraph V) (v : V) : Finset V := univ.filter (D.Adj · v)

open Classical in
private def outgoing (D : Digraph V) (v : V) : Finset V := univ.filter (D.Adj v)

private theorem weight_eq (D : Digraph V) (f : V → ℤ) (v : V) :
    weight D f v = (∑ u ∈ incoming D v, f u) - ∑ u ∈ outgoing D v, f u := by
  classical
  simp [weight, incoming, outgoing, sum_filter]

open Classical in
private theorem degree_eq (D : Digraph V) (hor : Std.Asymm D.Adj) (v : V) :
    D.toSimpleGraphInclusive.degree v = (incoming D v).card + (outgoing D v).card := by
  classical
  have hd : Disjoint (incoming D v) (outgoing D v) := by
    exact disjoint_left.mpr fun u hi ho =>
      hor.asymm u v (mem_filter.mp hi).2 (mem_filter.mp ho).2
  rw [SimpleGraph.degree, ← card_union_of_disjoint hd]
  congr 1
  ext u
  simp [incoming, outgoing, underlying_adj_iff hor, or_comm]

open Classical in
private theorem sum_degree (D : Digraph V) (hor : Std.Asymm D.Adj) :
    (∑ v, D.toSimpleGraphInclusive.degree v) = 2 * edgeCount D := by
  classical
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, edgeCount_eq_card_edgeFinset D hor]

private theorem sides_nonempty {D : Digraph V} {f : V → ℤ} {n : ℤ}
    (hn : 0 ≤ n) (hhigh : ∀ v, n < f v) {v : V}
    (hw : -n ≤ weight D f v ∧ weight D f v ≤ n)
    (hne : (incoming D v).Nonempty ∨ (outgoing D v).Nonempty) :
    (incoming D v).Nonempty ∧ (outgoing D v).Nonempty := by
  classical
  have large (s : Finset V) (hs : s.Nonempty) : n < ∑ u ∈ s, f u := by
    obtain ⟨u, hu⟩ := hs
    exact (hhigh u).trans_le (single_le_sum (fun x _ => (hn.trans (hhigh x).le)) hu)
  rcases hne with hi | ho
  · refine ⟨hi, ?_⟩
    by_contra hempty
    have h := large _ hi
    rw [weight_eq, not_nonempty_iff_eq_empty.mp hempty, sum_empty, sub_zero] at hw
    omega
  · refine ⟨?_, ho⟩
    by_contra hempty
    have h := large _ ho
    rw [weight_eq, not_nonempty_iff_eq_empty.mp hempty, sum_empty, zero_sub] at hw
    omega

private def side (w : V → ℤ) (c : ℤ) : Finset V := univ.filter (fun v => w v = c)

open Classical in
private def group (w : V → ℤ) (c : ℤ) : Finset V := side w c ∪ side w (-c)

private def support (w : V → ℤ) : Finset V := univ.filter (fun v => w v ≠ 0)

private theorem side_disjoint (w : V → ℤ) {c d : ℤ} (h : c ≠ d) :
    Disjoint (side w c) (side w d) := by
  classical
  simp only [disjoint_left, side, mem_filter, mem_univ, true_and]
  intro v hc hd
  exact h (hc.symm.trans hd)

private theorem balanced_group_min {f w : V → ℤ} {c : ℤ}
    (hc : 0 < c) (hf : ∀ v, 0 < f v) (hinj : Function.Injective f)
    (hocc : (group w c).Nonempty)
    (hbal : (∑ v ∈ side w c, f v) = ∑ v ∈ side w (-c), f v) :
    (side w c).Nonempty ∧ (side w (-c)).Nonempty ∧ 3 ≤ (group w c).card := by
  classical
  have sum_pos_iff (s : Finset V) : (0 < ∑ v ∈ s, f v) ↔ s.Nonempty := by
    refine ⟨?_, fun hs => sum_pos (fun v _ => hf v) hs⟩
    intro h
    by_contra hs
    simp [not_nonempty_iff_eq_empty.mp hs] at h
  have hiff : (side w c).Nonempty ↔ (side w (-c)).Nonempty := by
    rw [← sum_pos_iff, ← sum_pos_iff, hbal]
  have hs : (side w c).Nonempty ∧ (side w (-c)).Nonempty := by
    rcases union_nonempty.mp hocc with hp | hm
    · exact ⟨hp, hiff.mp hp⟩
    · exact ⟨hiff.mpr hm, hm⟩
  refine ⟨hs.1, hs.2, ?_⟩
  have hd := side_disjoint w (show c ≠ -c by omega)
  rw [group, card_union_of_disjoint hd]
  have hp := card_pos.mpr hs.1
  have hm := card_pos.mpr hs.2
  by_contra h
  obtain ⟨u, hu⟩ := card_eq_one.mp (show (side w c).card = 1 by omega)
  obtain ⟨v, hv⟩ := card_eq_one.mp (show (side w (-c)).card = 1 by omega)
  have huv : f u = f v := by simpa [hu, hv] using hbal
  have heq := hinj huv
  subst v
  have hmem : u ∈ side w c := by simp [hu]
  exact disjoint_left.mp hd hmem (by simp [hv])

@[simp] private theorem mem_side (w : V → ℤ) (c : ℤ) (v : V) :
    v ∈ side w c ↔ w v = c := by simp [side]

@[simp] private theorem mem_group (w : V → ℤ) (c : ℤ) (v : V) :
    v ∈ group w c ↔ w v = c ∨ w v = -c := by simp [group]

@[simp] private theorem mem_support (w : V → ℤ) (v : V) :
    v ∈ support w ↔ w v ≠ 0 := by simp [support]

private theorem groups_disjoint (w : V → ℤ) {a b : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Disjoint (group w a) (group w b) := by
  classical
  simp only [disjoint_left, mem_group]
  intro v hv hu
  rcases hv with hv | hv <;> rcases hu with hu | hu <;> omega

open Classical in
private theorem support_eq_union (w : V → ℤ) {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ v, w v = 0 ∨ v ∈ group w a ∨ v ∈ group w b) :
    support w = group w a ∪ group w b := by
  classical
  ext v
  simp only [mem_support, mem_union, mem_group]
  specialize hw v
  simp only [mem_group] at hw
  omega

open Classical in
private theorem triple_of_group_card {w f : V → ℤ} {c : ℤ} (hc : 0 < c)
    (hp : (side w c).Nonempty) (hm : (side w (-c)).Nonempty)
    (hbal : (∑ v ∈ side w c, f v) = ∑ v ∈ side w (-c), f v)
    (hcard : (group w c).card = 3) :
    ∃ (x y z : V) (s : Bool), x ≠ y ∧ group w c = {x, y, z} ∧
      f z = f x + f y ∧
      w x = (if s then -c else c) ∧ w y = (if s then -c else c) ∧
      w z = -(if s then -c else c) := by
  classical
  rw [group, card_union_of_disjoint (side_disjoint w (show c ≠ -c by omega))] at hcard
  have hpc := card_pos.mpr hp
  have hmc := card_pos.mpr hm
  have get_triple (s : Bool)
      (hpair : (side w (if s then -c else c)).card = 2)
      (hsingle : (side w (-(if s then -c else c))).card = 1)
      (hgroup : group w c = side w (if s then -c else c) ∪ side w (-(if s then -c else c)))
      (hsum : (∑ v ∈ side w (if s then -c else c), f v) =
        ∑ v ∈ side w (-(if s then -c else c)), f v) :
      ∃ (x y z : V) (s : Bool), x ≠ y ∧ group w c = {x, y, z} ∧
        f z = f x + f y ∧
        w x = (if s then -c else c) ∧ w y = (if s then -c else c) ∧
        w z = -(if s then -c else c) := by
    obtain ⟨x, y, hxy, hpair⟩ := card_eq_two.mp hpair
    obtain ⟨z, hsingle⟩ := card_eq_one.mp hsingle
    refine ⟨x, y, z, s, hxy, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hgroup, hpair, hsingle]
      ext v
      simp
    · simpa [hpair, hsingle, hxy] using hsum.symm
    · exact (mem_side w _ x).mp (by simp [hpair])
    · exact (mem_side w _ y).mp (by simp [hpair])
    · exact (mem_side w _ z).mp (by simp [hsingle])
  by_cases h : (side w c).card = 2
  · exact get_triple false h (show (side w (-c)).card = 1 by omega) rfl hbal
  · refine get_triple true (show (side w (-c)).card = 2 by omega) ?_ ?_ ?_
    · simpa using (show (side w c).card = 1 by omega)
    · simp [group, union_comm]
    · simpa using hbal.symm

private theorem sum_incoming_eq_sum_outgoing (D : Digraph V) :
    (∑ v, (incoming D v).card) = ∑ v, (outgoing D v).card := by
  classical
  simp only [incoming, outgoing, card_filter]
  exact sum_comm

private theorem sum_weight_eq_of_balanced_degrees (D : Digraph V) (f : V → ℤ)
    (h : ∀ v, (incoming D v).card = (outgoing D v).card) :
    (∑ v, weight D f v) = 0 := by
  classical
  simp only [weight_eq, sum_sub_distrib, sub_eq_zero]
  simp only [incoming, outgoing, sum_filter]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp only [← sum_filter, sum_const]
  change (outgoing D v).card • f v = (incoming D v).card • f v
  rw [h]

private theorem sum_on_support (w : V → ℤ) :
    (∑ v, w v) = ∑ v ∈ support w, w v := by
  classical
  exact (sum_subset (subset_univ _) (by simp [support])).symm

private theorem restrict_sum {M : Type} [AddCommMonoid M] (s : Finset V) (g : V → M)
    (hg : ∀ v ∉ s, g v = 0) : (∑ v, g v) = ∑ v ∈ s, g v :=
  (sum_subset (subset_univ _) fun v _ hv => hg v hv).symm

open Classical in
private theorem isolated_of_not_mem_support {D : Digraph V} {f : V → ℤ}
    (hor : Std.Asymm D.Adj) (hf : ∀ v, 0 < f v) (hinj : Function.Injective f)
    (hactive : ∀ v ∈ support (weight D f), 2 ≤ D.toSimpleGraphInclusive.degree v)
    (hcard : 6 ≤ (support (weight D f)).card) (hbudget : edgeCount D ≤ 7)
    (v : V) (hv : v ∉ support (weight D f)) :
    (incoming D v).card = 0 ∧ (outgoing D v).card = 0 := by
  classical
  have hd : D.toSimpleGraphInclusive.degree v = 0 := by
    by_contra h
    have hzero : weight D f v = 0 := by simpa using hv
    have hinactive := three_le_degree hor hf hinj v (Nat.pos_of_ne_zero h) hzero
    have hlower : 2 * (support (weight D f)).card ≤
        ∑ u ∈ support (weight D f), D.toSimpleGraphInclusive.degree u := by
      simpa [Nat.mul_comm] using
        (sum_le_sum fun u hu => hactive u hu :
          ∑ _u ∈ support (weight D f), 2 ≤
            ∑ u ∈ support (weight D f), D.toSimpleGraphInclusive.degree u)
    have hle := sum_le_sum_of_subset (f := fun u => D.toSimpleGraphInclusive.degree u)
      (subset_univ (insert v (support (weight D f))))
    rw [sum_insert hv, sum_degree D hor] at hle
    omega
  rw [degree_eq D hor] at hd
  omega

open Classical in
omit [Fintype V] in
private theorem small_sum_pattern (s : Finset V) (d : V → ℕ)
    (hmin : ∀ v ∈ s, 1 ≤ d v) (hsum : (∑ v ∈ s, d v) = s.card + 1) :
    ∃ x ∈ s, ∀ v ∈ s, d v = if v = x then 2 else 1 := by
  classical
  have hex : ∃ x ∈ s, 2 ≤ d x := by
    by_contra! h
    have hall : ∀ v ∈ s, d v = 1 := fun v hv => by have := hmin v hv; have := h v hv; omega
    rw [sum_congr rfl hall] at hsum
    simp at hsum
  obtain ⟨x, hx, hx2⟩ := hex
  let g : V → ℕ := fun v => 1 + if v = x then 1 else 0
  have hle : ∀ v ∈ s, g v ≤ d v := by
    intro v hv
    by_cases he : v = x
    · subst v
      simpa [g] using hx2
    · simpa [g, he] using hmin v hv
  have hg : (∑ v ∈ s, g v) = s.card + 1 := by simp [g, sum_add_distrib, hx]
  have heq := (sum_eq_sum_iff_of_le hle).mp (hg.trans hsum.symm)
  refine ⟨x, hx, fun v hv => (heq v hv).symm.trans ?_⟩
  by_cases h : v = x <;> simp [g, h]

omit [Fintype V] in
private theorem map_univ_eq {k : ℕ} (e : Fin k ↪ V) (s : Finset V)
    (hs : ∀ v, v ∈ s ↔ v ∈ Set.range e) :
    (univ : Finset (Fin k)).map e = s := by
  classical
  ext v
  simp [hs, Set.mem_range]

private theorem weight_on_support {D : Digraph V} {f : V → ℤ} {k : ℕ}
    (e : Fin k ↪ V) (houtside : ∀ y ∉ Set.range e, ∀ u, ¬ D.Adj y u ∧ ¬ D.Adj u y)
    (i : Fin k) :
    weight (⟨fun u v => D.Adj (e u) (e v)⟩ : Digraph (Fin k)) (f ∘ e) i =
      weight D f (e i) := by
  classical
  have hmem (v : V) : v ∈ (univ : Finset (Fin k)).map e ↔ v ∈ Set.range e := by
    simp [Set.mem_range]
  simp only [weight, Set.mem_ofPred_eq, Function.comp_apply]
  rw [restrict_sum (univ.map e) _ (fun y hy => ite_eq_right
        (houtside y (fun h => hy ((hmem y).mpr h)) (e i)).1),
      restrict_sum (univ.map e) _ (fun y hy => ite_eq_right
        (houtside y (fun h => hy ((hmem y).mpr h)) (e i)).2)]
  simp only [sum_map]

open Classical in
private theorem card_on_support {k : ℕ} (e : Fin k ↪ V) (P : V → Prop)
    (hP : ∀ v, P v → v ∈ Set.range e) :
    (univ.filter (fun u => P (e u))).card = (univ.filter P).card := by
  classical
  rw [← card_map (f := e)]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hv
    obtain ⟨u, rfl⟩ := hP v hv
    exact ⟨u, hv, rfl⟩

private theorem six_support_excluded {D : Digraph V} {f : V → ℤ} {a b : ℤ}
    (hor : Std.Asymm D.Adj) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hhigh : ∀ v, a < f v ∧ b < f v) (hinj : Function.Injective f)
    (e : Fin 6 ↪ V) (hlabels : DegreeThree.BalancedTriples (f ∘ e))
    (s t : Bool) (hw : ∀ j, weight D f (e j) =
      DegreeThree.tripleWeights (if s then -a else a) (if t then -b else b) j)
    (hmem : ∀ v, v ∈ support (weight D f) ↔ v ∈ Set.range e)
    (houtside : ∀ v ∉ support (weight D f), ∀ u, ¬ D.Adj v u ∧ ¬ D.Adj u v)
    (hside : ∀ v ∈ support (weight D f), 1 ≤ (incoming D v).card ∧ 1 ≤ (outgoing D v).card)
    (hsums : (∑ v ∈ support (weight D f), (incoming D v).card) =
      ∑ v ∈ support (weight D f), (outgoing D v).card)
    (hsum : (∑ v ∈ support (weight D f), (incoming D v).card) ≤ 7) :
    False := by
  classical
  let S := support (weight D f)
  have hc : S.card = 6 := by rw [← map_univ_eq e S hmem]; simp
  have notEulerian : ¬ ∀ v, (incoming D v).card = (outgoing D v).card := by
    intro h
    have hzero := sum_weight_eq_of_balanced_degrees D f h
    rw [sum_on_support, ← map_univ_eq e _ hmem, sum_map] at hzero
    simp only [Fin.sum_univ_six, hw] at hzero
    cases s <;> cases t <;> simp [DegreeThree.tripleWeights] at hzero <;> omega
  have hlarge : (∑ v ∈ S, (incoming D v).card) = S.card + 1 := by
    have hi : (∑ _v ∈ S, (1 : ℕ)) ≤ ∑ v ∈ S, (incoming D v).card :=
      sum_le_sum fun v hv => (hside v hv).1
    simp only [sum_const, nsmul_eq_mul, mul_one] at hi
    by_contra h
    change (∑ v ∈ S, (incoming D v).card) ≤ 7 at hsum
    have heq : (∑ v ∈ S, (incoming D v).card) = S.card := by
      rw [hc] at hi h ⊢
      omega
    have hall (d : V → ℕ) (hm : ∀ v ∈ S, 1 ≤ d v)
        (hd : (∑ v ∈ S, d v) = S.card) : ∀ v ∈ S, d v = 1 := by
      have hconst : (∑ v ∈ S, (1 : ℕ)) = ∑ v ∈ S, d v := by simpa using hd.symm
      exact fun v hv => ((sum_eq_sum_iff_of_le hm).mp hconst v hv).symm
    have hin := hall _ (fun v hv => (hside v hv).1) heq
    have hout := hall _ (fun v hv => (hside v hv).2) (hsums.symm.trans heq)
    apply notEulerian
    intro v
    by_cases hv : v ∈ S
    · rw [hin v hv, hout v hv]
    · have hin0 : incoming D v = ∅ := by
        ext u
        simp [incoming, (houtside v hv u).2]
      have hout0 : outgoing D v = ∅ := by
        ext u
        simp [outgoing, (houtside v hv u).1]
      rw [hin0, hout0]
  obtain ⟨sink, hsink, hin⟩ := small_sum_pattern S _ (fun v hv => (hside v hv).1) hlarge
  obtain ⟨source, hsource, hout⟩ := small_sum_pattern S _ (fun v hv => (hside v hv).2)
    (hsums.symm.trans hlarge)
  have hne : source ≠ sink := by
    intro he
    subst source
    apply notEulerian
    intro v
    by_cases hv : v ∈ S
    · rw [hin v hv, hout v hv]
    · have hin0 : incoming D v = ∅ := by
        ext u
        simp [incoming, (houtside v hv u).2]
      have hout0 : outgoing D v = ∅ := by
        ext u
        simp [outgoing, (houtside v hv u).1]
      rw [hin0, hout0]
  obtain ⟨i, hi⟩ := (hmem source).mp hsource
  obtain ⟨j, hj⟩ := (hmem sink).mp hsink
  let H : Digraph (Fin 6) := ⟨fun u v => D.Adj (e u) (e v)⟩
  have hS (u : Fin 6) : e u ∈ S := (hmem _).mpr ⟨u, rfl⟩
  have horH : Std.Asymm H.Adj := ⟨fun u v => hor.asymm (e u) (e v)⟩
  have hinH (v : Fin 6) : (incoming H v).card = if v = j then 2 else 1 := by
    change (univ.filter (fun u => D.Adj (e u) (e v))).card = _
    rw [card_on_support e (fun u => D.Adj u (e v)) (fun u hu => (hmem u).mp (by
      by_contra h
      exact (houtside u h (e v)).1 hu))]
    change (incoming D (e v)).card = _
    rw [hin _ (hS v), ← hj, e.injective.eq_iff]
    split <;> rfl
  have houtH (u : Fin 6) : (outgoing H u).card = if u = i then 2 else 1 := by
    change (univ.filter (fun v => D.Adj (e u) (e v))).card = _
    rw [card_on_support e (D.Adj (e u)) (fun v hv => (hmem v).mp (by
      by_contra h
      exact (houtside v h (e u)).2 hv))]
    change (outgoing D (e u)).card = _
    rw [hout _ (hS u), ← hi, e.injective.eq_iff]
    split <;> rfl
  obtain ⟨g, p, hrep⟩ := DegreeThree.exists_represents_of_degree_three H
    (Function.Embedding.refl _) i j (fun he => hne (hi.symm.trans (he ▸ hj))) horH
    houtH hinH (by simp)
  apply DegreeThree.result
  refine ⟨6, H, p.toEmbedding.trans (Function.Embedding.refl _), g, f ∘ e, p.symm,
    a, b, hrep, ?_, ⟨s, t, ?_⟩, hinj.comp e.injective, ?_, ?_, ha.ne', hb.ne', hab⟩
  · simpa only [DegreeThree.BalancedTriples, Function.comp_apply, Function.Embedding.trans_apply,
      Function.Embedding.refl_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hlabels
  · intro u
    simp only [Function.Embedding.trans_apply, Function.Embedding.refl_apply,
      Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
    rw [weight_on_support e (fun y hy => houtside y (fun h => hy ((hmem y).mp h)))]
    exact hw u
  · exact fun u => (ha.trans (hhigh (e u)).1).ne'
  · exact fun u => ⟨(hhigh (e (p u))).1.ne', (hhigh (e (p u))).2.ne'⟩

open Classical in
/-- If the only internal weights are zero and the two occupied, balanced signed
site values, a budget of seven arcs forces exactly seven active vertices.
Every active vertex has one incoming and one outgoing arc, and every other
vertex is isolated. The label assumptions are the consequences of consecutive
ornament labels needed for this reduction. -/
theorem seven_support_of_edgeCount_le_seven (D : Digraph V) (f : V → ℤ) (n a b : ℤ)
    (hor : Std.Asymm D.Adj) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (han : a ≤ n) (hbn : b ≤ n) (hf : ∀ v, n < f v) (hinj : Function.Injective f)
    (hw : ∀ v, weight D f v = 0 ∨
      (weight D f v = a ∨ weight D f v = -a) ∨ (weight D f v = b ∨ weight D f v = -b))
    (hoccA : ∃ v, weight D f v = a ∨ weight D f v = -a)
    (hoccB : ∃ v, weight D f v = b ∨ weight D f v = -b)
    (hbalA : (∑ v with weight D f v = a, f v) = ∑ v with weight D f v = -a, f v)
    (hbalB : (∑ v with weight D f v = b, f v) = ∑ v with weight D f v = -b, f v)
    (hbudget : edgeCount D ≤ 7) :
    edgeCount D = 7 ∧ (univ.filter (fun v => weight D f v ≠ 0)).card = 7 ∧
      (∀ v, weight D f v = 0 → ∀ u, ¬ D.Adj v u ∧ ¬ D.Adj u v) ∧
      (∀ v, weight D f v ≠ 0 → (∃! u, D.Adj u v) ∧ (∃! u, D.Adj v u)) := by
  classical
  let w := weight D f
  let S := support w
  have hn : 0 ≤ n := ha.le.trans han
  have hfpos (v : V) : 0 < f v := hn.trans_lt (hf v)
  have hA : (group w a).Nonempty := by simpa [Finset.Nonempty] using hoccA
  have hB : (group w b).Nonempty := by simpa [Finset.Nonempty] using hoccB
  have hga := balanced_group_min ha hfpos hinj hA hbalA
  have hgb := balanced_group_min hb hfpos hinj hB hbalB
  have hdis := groups_disjoint w ha hb hab
  have hS : S = group w a ∪ group w b := support_eq_union w ha hb
    (fun v => by simpa only [mem_group] using hw v)
  have hcard : S.card = (group w a).card + (group w b).card := by
    rw [hS, card_union_of_disjoint hdis]
  have hminA := hga.2.2
  have hminB := hgb.2.2
  have hminS : 6 ≤ S.card := by omega
  have hsides (v : V) (hv : v ∈ S) : 1 ≤ (incoming D v).card ∧ 1 ≤ (outgoing D v).card := by
    have hwne : w v ≠ 0 := (mem_support w v).mp hv
    have hne : (incoming D v).Nonempty ∨ (outgoing D v).Nonempty := by
      by_contra! h
      apply hwne
      change weight D f v = 0
      simp [weight_eq, h.1, h.2]
    have hbounds : -n ≤ w v ∧ w v ≤ n := by
      have hvw := hw v
      change w v = 0 ∨ (w v = a ∨ w v = -a) ∨ (w v = b ∨ w v = -b) at hvw
      omega
    obtain ⟨hi, ho⟩ := sides_nonempty hn hf hbounds hne
    exact ⟨card_pos.mpr hi, card_pos.mpr ho⟩
  have hminDegree (v : V) (hv : v ∈ S) : 2 ≤ D.toSimpleGraphInclusive.degree v := by
    rw [degree_eq D hor]
    have := hsides v hv
    omega
  have hzero := isolated_of_not_mem_support hor hfpos hinj hminDegree hminS hbudget
  have hIso (v : V) (hv : v ∉ S) (u : V) : ¬ D.Adj v u ∧ ¬ D.Adj u v := by
    obtain ⟨hi, ho⟩ := hzero v hv
    have h1 : u ∉ incoming D v := by rw [card_eq_zero.mp hi]; exact notMem_empty u
    have h2 : u ∉ outgoing D v := by rw [card_eq_zero.mp ho]; exact notMem_empty u
    simpa [incoming, outgoing] using And.intro h2 h1
  have hiRestrict := restrict_sum S (fun v => (incoming D v).card) (fun v hv => (hzero v hv).1)
  have hoRestrict := restrict_sum S (fun v => (outgoing D v).card) (fun v hv => (hzero v hv).2)
  have hsums : (∑ v ∈ S, (incoming D v).card) = ∑ v ∈ S, (outgoing D v).card := by
    rw [← hiRestrict, ← hoRestrict, sum_incoming_eq_sum_outgoing]
  have hsum : (∑ v ∈ S, (incoming D v).card) = edgeCount D := by
    have hdeg := sum_degree D hor
    simp_rw [degree_eq D hor] at hdeg
    rw [sum_add_distrib, hiRestrict, hoRestrict, ← hsums] at hdeg
    omega
  have hle : S.card ≤ edgeCount D := by
    rw [← hsum]
    simpa using (sum_le_sum fun v hv => (hsides v hv).1 :
      (∑ _v ∈ S, (1 : ℕ)) ≤ ∑ v ∈ S, (incoming D v).card)
  have hn6 : S.card ≠ 6 := by
    intro h6
    obtain ⟨x, y, z, s, hxy, hgroupA, hlabelsA, hx, hy, hz⟩ :=
      triple_of_group_card ha hga.1 hga.2.1 hbalA (by omega)
    obtain ⟨p, q, r, t, hpq, hgroupB, hlabelsB, hp, hq, hr⟩ :=
      triple_of_group_card hb hgb.1 hgb.2.1 hbalB (by omega)
    have hA3 : ({x, y, z} : Finset V).card = 3 := by rw [← hgroupA]; omega
    have hB3 : ({p, q, r} : Finset V).card = 3 := by rw [← hgroupB]; omega
    obtain ⟨_, hxz, hyz⟩ := card_triple_eq_three_iff.mp hA3
    obtain ⟨_, hpr, hqr⟩ := card_triple_eq_three_iff.mp hB3
    have hcross : Disjoint ({x, y, z} : Finset V) {p, q, r} := by
      rwa [← hgroupA, ← hgroupB]
    have hneq (u v : V) (hu : u ∈ ({x, y, z} : Finset V)) (hv : v ∈ ({p, q, r} : Finset V)) :
        u ≠ v := fun he => disjoint_left.mp hcross (he ▸ hu) hv
    let e : Fin 6 ↪ V := ⟨![x, y, z, p, q, r], by
      intro i j he
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact False.elim (hxy he)
        | exact False.elim (hxz he)
        | exact False.elim (hyz he)
        | exact False.elim (hpq he)
        | exact False.elim (hpr he)
        | exact False.elim (hqr he)
        | exact False.elim (hxy he.symm)
        | exact False.elim (hxz he.symm)
        | exact False.elim (hyz he.symm)
        | exact False.elim (hpq he.symm)
        | exact False.elim (hpr he.symm)
        | exact False.elim (hqr he.symm)
        | refine False.elim (hneq _ _ ?_ ?_ he) <;> solve | simp
        | exfalso; apply hneq _ _ _ _ he.symm <;> simp⟩
    have hmem (v : V) : v ∈ S ↔ v ∈ Set.range e := by
      rw [hS, hgroupA, hgroupB]
      change _ ↔ ∃ i : Fin 6, ![x, y, z, p, q, r] i = v
      simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        eq_comm, or_assoc, or_false]
    have hval : DegreeThree.BalancedTriples (f ∘ e) := ⟨hlabelsA, hlabelsB⟩
    have hwt (j : Fin 6) : w (e j) =
        DegreeThree.tripleWeights (if s then -a else a) (if t then -b else b) j := by
      fin_cases j <;> first | exact hx | exact hy | exact hz | exact hp | exact hq | exact hr
    exact six_support_excluded hor ha hb hab (fun v => ⟨han.trans_lt (hf v), hbn.trans_lt (hf v)⟩)
      hinj e hval s t hwt hmem hIso hsides hsums (hsum.le.trans hbudget)
  have h7 : S.card = 7 := by omega
  have hcount : edgeCount D = 7 := by omega
  have hone (d : V → ℕ) (hm : ∀ v ∈ S, 1 ≤ d v)
      (hd : (∑ v ∈ S, d v) = edgeCount D) : ∀ v ∈ S, d v = 1 := by
    have hconst : (∑ v ∈ S, (1 : ℕ)) = ∑ v ∈ S, d v := by simp [hd, h7, hcount]
    exact fun v hv => ((sum_eq_sum_iff_of_le hm).mp hconst v hv).symm
  have hin := hone _ (fun v hv => (hsides v hv).1) hsum
  have hout := hone _ (fun v hv => (hsides v hv).2) (hsums.symm.trans hsum)
  refine ⟨hcount, h7, fun v hv => hIso v (by simpa [S, w] using hv), ?_⟩
  intro v hv
  have hvS : v ∈ S := (mem_support w v).mpr hv
  exact ⟨by simpa [incoming] using card_eq_one_iff_existsUnique.mp (hin v hvS),
    by simpa [outgoing] using card_eq_one_iff_existsUnique.mp (hout v hvS)⟩

#print axioms seven_support_of_edgeCount_le_seven

end

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.LowArcs
