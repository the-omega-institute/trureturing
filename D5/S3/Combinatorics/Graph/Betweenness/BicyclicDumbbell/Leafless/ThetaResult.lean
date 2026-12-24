/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/ThetaResult
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove strict gamma inequality for theta graphs. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.ThetaComparison
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.TriangleEar

open SimpleGraph Finset MostafaTwoBranches MostafaPerfectReversal
open scoped Sym2

namespace MostafaTheta

variable {V : Type*} {G : SimpleGraph V} {u v : V}

private theorem walk_eq_toWalk_of_length_one {a b : V} (p : G.Walk a b)
    (h : p.length = 1) : ∃ adj : G.Adj a b, p = adj.toWalk := by
  cases p with
  | nil => simp at h
  | cons adj q =>
    have hq : q.Nil := Walk.length_eq_zero_iff.mp (by simpa using h)
    cases q with
    | nil => exact ⟨adj, rfl⟩
    | cons adj' r => exact (Walk.not_nil_cons hq).elim

private theorem walk_eq_two_steps {a b : V} (p : G.Walk a b)
    (h : p.length = 2) :
    ∃ (adj : G.Adj a p.snd) (adj' : G.Adj p.snd b),
      p = Walk.cons adj adj'.toWalk := by
  cases p with
  | nil => simp at h
  | cons adj q =>
    have hq : q.length = 1 := by simpa using h
    obtain ⟨adj', rfl⟩ := walk_eq_toWalk_of_length_one q hq
    exact ⟨adj, adj', rfl⟩

private theorem getVert_of_length_two (p : G.Walk u v) (h : p.length = 2) {i : ℕ}
    (hi : i ≤ p.length) : p.getVert i = u ∨ p.getVert i = p.snd ∨ p.getVert i = v := by
  have hn : i = 0 ∨ i = 1 ∨ i = p.length := by omega
  rcases hn with h0 | h1 | he
  · exact Or.inl (by simp [h0])
  · exact Or.inr (Or.inl (by simp [h1, Walk.snd]))
  · exact Or.inr (Or.inr (by simp [he]))

variable [Fintype V] [DecidableRel G.Adj]

local notation "B" => MostafaSpearmanGraph.betweenness G

/-- In the triangle case, the cycle left after deleting the length-two interior
provides the strict comparison on the long path, which propagates to all
vertices on that path by reflection and monotonicity. -/
theorem theta_triangle_concordant_ge_ten [LinearOrder V]
    (hG : G.Connected) (huv : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2) (hn : 10 ≤ Fintype.card V)
    (P : Fin 3 → G.Path u v)
    (hmeet : ∀ k l, k ≠ l → ∀ x, x ∈ (P k).val.support → x ∈ (P l).val.support →
      x = u ∨ x = v)
    (hdisj : ∀ k l, k ≠ l → Disjoint (P k).val.edgeSet (P l).val.edgeSet)
    (hcover : ∀ e ∈ G.edgeSet, ∃ k, e ∈ (P k).val.edgeSet)
    {a b : Fin 3} (hab : a ≠ b) (ha : (P a).val.length = 1)
    (hb : (P b).val.length = 2) :
    10 ≤ concordant (fun x => G.degree x) B := by
  classical
  have hex : ∃ k : Fin 3, k ≠ a ∧ k ≠ b ∧ ∀ l : Fin 3, l = a ∨ l = b ∨ l = k := by
    fin_cases a <;> fin_cases b <;> first
    | contradiction
    | exact ⟨0, by decide, by decide, by decide⟩
    | exact ⟨1, by decide, by decide, by decide⟩
    | exact ⟨2, by decide, by decide, by decide⟩
  obtain ⟨k, hka, hkb, hall⟩ := hex
  let p := (P k).val
  let q := (P b).val
  let z := q.snd
  let w := p.snd
  have hp := (P k).property
  change q.length = 2 at hb
  obtain ⟨huvAdj, hsingle⟩ := walk_eq_toWalk_of_length_one (P a).val ha
  obtain ⟨huz, hzv, hdouble⟩ := walk_eq_two_steps q hb
  have hzu : G.Adj z u := huz.symm
  have hzv' : z ≠ v := hzv.ne
  have hzq : z ∈ q.support := q.getVert_mem_support 1
  have hzp : z ∉ p.support := fun hm =>
    (hmeet b k hkb.symm z hzq hm).elim hzu.ne hzv.ne
  have hnb (x : V) (h : G.Adj z x) : x = u ∨ x = v := by
    have hc := edge_mem_path_of_interior P hmeet hcover (k := b) hzq hzu.ne hzv.ne h
    change s(z, x) ∈ q.edges at hc
    rw [hdouble] at hc
    simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false, Sym2.eq_iff] at hc
    grind only [hzu.ne, hzv.ne]
  have hlen : 3 ≤ p.length := by
    by_contra! hl
    have hs (x : V) : x ∈ ({u, v, z, w} : Finset V) := by
      obtain ⟨l, i, hi, rfl⟩ := vertex_on_path_family P hcover hG huv x
      rcases hall l with h | h | h
      · subst l
        have hix : i = 0 ∨ i = (P a).val.length := by omega
        rcases hix with h0 | hL
        · simp [h0]
        · simp [hL]
      · subst l
        have hloc := getVert_of_length_two q hb hi
        change q.getVert i ∈ _
        rcases hloc with hU | hZ | hV
        · simp [hU]
        · simp [hZ, z]
        · simp [hV]
      · subst l
        have hp2 : p.length = 2 := by
          have hpos := path_length_pos huv p
          by_contra hne
          have hone : p.length = 1 := by omega
          have h1 : s(u, v) ∈ p.edgeSet := by
            simpa only [p.getVert_of_length_le hone.le] using first_edge_mem huv p
          exact Set.disjoint_left.mp (hdisj k a hka) h1 (by simp [hsingle, Adj.toWalk])
        have hloc := getVert_of_length_two p hp2 hi
        change p.getVert i ∈ _
        rcases hloc with hU | hW | hV
        · simp [hU]
        · simp [hW, w]
        · simp [hV]
    have hle : Fintype.card V ≤ ({u, v, z, w} : Finset V).card := by
      rw [← card_univ]
      exact card_le_card (fun x _ => hs x)
    have h4 : ({u, v, z, w} : Finset V).card ≤ 4 := by
      have h1 := card_insert_le u ({v, z, w} : Finset V)
      have h2 := card_insert_le v ({z, w} : Finset V)
      have h3 := card_insert_le z ({w} : Finset V)
      simp only [card_singleton] at h3
      omega
    omega
  have hwv : w ≠ v := getVert_ne_end_of_index hp (show 1 < p.length by omega)
  have huw : G.Adj u w := p.adj_snd (Walk.not_nil_of_ne huv)
  have hvw : ¬ G.Adj v w := by
    intro h
    have hedge := edge_mem_path_of_interior P hmeet hcover (k := k)
      (p.getVert_mem_support 1) huw.ne.symm hwv h.symm
    have h2 := length_eq_two_of_snd_end_edge huv (P k) hedge
    change p.length = 2 at h2
    omega
  let c := Walk.cons huvAdj p.reverse
  have hc : c.IsCycle := by
    apply (Walk.cons_isCycle_iff _ _).mpr
    refine ⟨hp.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    apply Set.disjoint_left.mp (hdisj a k hka.symm)
    simp [hsingle, Adj.toWalk]
  have hcsp (x : V) : x ∈ c.support ↔ x ∈ p.support := by
    simp only [c, Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse]
    exact or_iff_right_of_imp (fun h => h ▸ p.start_mem_support)
  have hlp (x : V) (hx : x ≠ u) (hy : x ≠ v) (hz : x ≠ z) :
      ∃ i, 0 < i ∧ i < p.length ∧ p.getVert i = x := by
    obtain ⟨l, i, hi, he⟩ := vertex_on_path_family P hcover hG huv x
    rcases hall l with h | h | h
    · subst l
      have hh : i = 0 ∨ i = (P a).val.length := by omega
      rcases hh with h0 | hL
      · exact (hx (by simpa [h0] using he.symm)).elim
      · exact (hy (by simpa [hL] using he.symm)).elim
    · subst l
      have hloc := getVert_of_length_two q hb hi
      rcases hloc with hU | hZ | hV
      · exact (hx (he.symm.trans hU)).elim
      · exact (hz (he.symm.trans hZ)).elim
      · exact (hy (he.symm.trans hV)).elim
    · subst l
      change p.getVert i = x at he
      refine ⟨i, ?_, ?_, he⟩
      · by_contra! hh
        exact hx (by simpa [show i = 0 by omega] using he.symm)
      · exact lt_of_le_of_ne hi fun h => hy (by simpa [h] using he.symm)
  have hverts (x : V) : x ∈ c.support ↔ x ≠ z := by
    rw [hcsp]
    constructor
    · exact fun h he => hzp (he ▸ h)
    · intro hx
      by_cases hU : x = u
      · exact hU ▸ p.start_mem_support
      by_cases hV : x = v
      · exact hV ▸ p.end_mem_support
      obtain ⟨i, _, _, rfl⟩ := hlp x hU hV hx
      exact p.getVert_mem_support i
  have hedges (x y : V) (hx : x ≠ z) (hy : y ≠ z) (h : G.Adj x y) :
      s(x, y) ∈ c.edges := by
    obtain ⟨l, hl⟩ := hcover s(x, y) h
    change s(x, y) ∈ (P l).val.edges at hl
    rcases hall l with hl' | hl' | hl'
    · subst l
      simp only [hsingle, Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hl
      simp [c, hl]
    · subst l
      change s(x, y) ∈ q.edges at hl
      simp only [hdouble, Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Sym2.eq_iff] at hl
      change x ≠ q.snd at hx
      change y ≠ q.snd at hy
      grind
    · subst l
      change s(x, y) ∈ s(u, v) :: p.reverse.edges
      rw [Walk.edges_reverse]
      exact List.mem_cons_of_mem _ (List.mem_reverse.mpr hl)
  have hwscore := betweenness_lt_of_cycle_triangle_ear c hc
    ((hcsp w).mpr (p.getVert_mem_support 1)) hverts hedges hzu huvAdj huw hvw hwv hnb
  obtain ⟨e, he⟩ := exists_path_family_reflection P hmeet hcover hG huv
  let L := (univ : Finset V) \ {u, v, z}
  have hL : 5 ≤ L.card := by
    have hc : ({u, v, z} : Finset V).card = 3 := by simp [huv, hzu.ne.symm, hzv'.symm]
    rw [show L = _ from rfl, card_sdiff_of_subset (subset_univ _), card_univ, hc]
    omega
  refine ten_le_concordant_of_five_lower G huv hu hv htwo L hL ?_
  intro x hx
  obtain ⟨hxu, hxv, hxz⟩ : x ≠ u ∧ x ≠ v ∧ x ≠ z := by simpa [L] using hx
  obtain ⟨i, hi, hil, rfl⟩ := hlp x hxu hxv hxz
  have hd (j : ℕ) (hj : 0 < j) (hj' : j < p.length) : G.degree (p.getVert j) = 2 :=
    htwo _ (getVert_ne_start_of_index hp hj hj'.le) (getVert_ne_end_of_index hp hj')
  obtain ⟨hu', hv'⟩ := betweenness_interior_lt_of_first_of_reflection hG hp
    (by omega : 2 ≤ p.length) hd q (interior_avoids_other (hmeet k b hkb)) e (he k)
    hwscore hi hil
  exact ⟨hxu, hxv, hu', hv'⟩

/-- A theta graph supplies at least ten native concordant pairs. -/
theorem theta_concordant_ge_ten [LinearOrder V]
    (hG : G.Connected) (huv : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2) (hn : 10 ≤ Fintype.card V)
    (hθ : ThetaPaths G u v) :
    10 ≤ concordant (fun x => G.degree x) B := by
  obtain ⟨P, hmeet, hdisj, hcover⟩ := exists_theta_path_family hθ
  by_cases h12 : ∃ a b : Fin 3, a ≠ b ∧ (P a).val.length = 1 ∧ (P b).val.length = 2
  · obtain ⟨a, b, hab, ha, hb⟩ := h12
    exact theta_triangle_concordant_ge_ten hG huv hu hv htwo hn P hmeet hdisj hcover hab ha hb
  · exact theta_concordant_ge_ten_of_no_one_two hG huv hu hv htwo hn P hmeet hdisj hcover
      (fun a b hab h => h12 ⟨a, b, hab, h⟩)


/-- Strict comparison with the triangle-dumbbell bound for the theta branch
of the checked native two-branch classification. -/
theorem theta_gamma_gt [LinearOrder V]
    (hG : G.Connected) (huv : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2) (hn : 10 ≤ Fintype.card V)
    (hθ : ThetaPaths G u v) :
    (10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2) <
      gamma (fun x => G.degree x) B :=
  gamma_gt_of_concordant_ge_ten G huv hu hv htwo
    (theta_concordant_ge_ten hG huv hu hv htwo hn hθ)

end MostafaTheta
