/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Degree-sum bounds in finite graphs without short paths. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open SimpleGraph Finset
open scoped BigOperators Classical

variable {V : Type*}

private def PathOn (G : SimpleGraph V) (S : Finset V) {n : ℕ} (p : Fin n ↪ V) : Prop :=
  (∀ i, p i ∈ S) ∧ ∀ ⦃i j⦄, i.val + 1 = j.val → G.Adj (p i) (p j)

private theorem pathOn_iff_copy {G : SimpleGraph V} {S : Finset V} {n : ℕ} :
    (∃ p : Fin n ↪ V, PathOn G S p) ↔ pathGraph n ⊑ G.induce (↑S : Set V) := by
  constructor
  · rintro ⟨p, hm, he⟩
    refine ⟨⟨⟨fun i => ⟨p i, hm i⟩, ?_⟩, fun _ _ h => p.injective (congrArg Subtype.val h)⟩⟩
    intro i j hij
    rcases pathGraph_adj.mp hij with h | h
    · exact he h
    · exact (he h).symm
  · rintro ⟨p⟩
    refine ⟨⟨fun i => (p i).val, fun _ _ h => p.injective (Subtype.ext h)⟩, ?_, ?_⟩
    · exact fun i => (p i).property
    · intro i j h
      exact p.toHom.map_adj (pathGraph_adj.mpr (Or.inl h))

private theorem pathOn_mono {G : SimpleGraph V} {S T : Finset V} {n : ℕ}
    {p : Fin n ↪ V} (hp : PathOn G S p) (hST : S ⊆ T) : PathOn G T p :=
  ⟨fun i => hST (hp.1 i), hp.2⟩

private theorem pathOn_prefix {G : SimpleGraph V} {S : Finset V} {m n : ℕ}
    {p : Fin n ↪ V} (hp : PathOn G S p) (hmn : m ≤ n) :
    PathOn G S ((Fin.castLEEmb hmn).trans p) :=
  ⟨fun i => hp.1 (Fin.castLE hmn i), fun {_ _} h => hp.2 h⟩

private theorem pathOn_reverse {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {p : Fin n ↪ V} (hp : PathOn G S p) : PathOn G S (Fin.revPerm.toEmbedding.trans p) := by
  refine ⟨fun i => hp.1 i.rev, ?_⟩
  intro i j h
  exact (hp.2 (i := j.rev) (j := i.rev) (by simp only [Fin.val_rev]; omega)).symm

private theorem pathOn_cons {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {p : Fin (n + 1) ↪ V} (hp : PathOn G S p) {x : V} (hx : x ∈ S)
    (hx' : x ∉ Set.range p) (he : G.Adj x (p 0)) :
    ∃ q : Fin (n + 1 + 1) ↪ V, PathOn G S q := by
  refine ⟨⟨Fin.cons x p, Fin.cons_injective_of_injective hx' p.injective⟩, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using hp.1 j
  · intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · intro h
      have hj : j = (0 : Fin (n + 1)).succ := Fin.ext (by simpa using h.symm)
      subst j
      simpa using he
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        simp at h
      · intro h
        have hij' : i.val + 1 = j.val := by simpa using h
        simpa using hp.2 hij'

private theorem longest_pathOn {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    (hS : S.Nonempty) (hm : 2 ≤ m) (h : ¬ pathGraph m ⊑ G.induce (↑S : Set V)) :
    ∃ (n : ℕ) (p : Fin (n + 1) ↪ V), n + 1 < m ∧ PathOn G S p ∧
      ¬ ∃ q : Fin (n + 1 + 1) ↪ V, PathOn G S q := by
  let P (k : ℕ) := ∃ p : Fin (k + 1) ↪ V, PathOn G S p
  let n := Nat.findGreatest P (m - 2)
  have hn : n ≤ m - 2 := Nat.findGreatest_le _
  have h0 : P 0 := by
    obtain ⟨x, hx⟩ := hS
    refine ⟨⟨fun _ => x, fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩, fun _ => hx, ?_⟩
    intro i j hij
    have := i.isLt
    have := j.isLt
    omega
  obtain ⟨p, hp⟩ : P n := Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨n, p, by omega, hp, ?_⟩
  rintro ⟨q, hq⟩
  by_cases hlt : n + 1 ≤ m - 2
  · have : n + 1 ≤ n := Nat.le_findGreatest hlt ⟨q, hq⟩
    omega
  · exact h (pathOn_iff_copy.mp ⟨_, pathOn_prefix hq (by omega)⟩)

private theorem pathOn_endpoint_neighbors {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {p : Fin (n + 1) ↪ V} (hp : PathOn G S p)
    (hmax : ¬ ∃ q : Fin (n + 1 + 1) ↪ V, PathOn G S q) :
    (∀ x ∈ neighborsIn G (p 0) S, x ∈ Set.range p) ∧
      (∀ x ∈ neighborsIn G (p (Fin.last n)) S, x ∈ Set.range p) := by
  constructor
  · intro x hx
    obtain ⟨hxS, he⟩ := mem_neighborsIn.mp hx
    by_contra hn
    exact hmax (pathOn_cons hp hxS hn he.symm)
  · intro x hx
    obtain ⟨hxS, he⟩ := mem_neighborsIn.mp hx
    by_contra hn
    refine hmax (pathOn_cons (pathOn_reverse hp) hxS (fun ⟨i, hi⟩ => hn ⟨i.rev, hi⟩) ?_)
    change G.Adj x (p (Fin.rev 0))
    simpa using he.symm

private theorem count_endpoint_indices {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {p : Fin (n + 1) ↪ V} (hp : PathOn G S p) {v : V} (e : Fin n ↪ Fin (n + 1))
    (h : ∀ x ∈ neighborsIn G v S, ∃ i, p (e i) = x) :
    count G v S = (univ.filter fun i => G.Adj v (p (e i))).card := by
  unfold count
  rw [← card_map (e.trans p)]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := h x hx
    exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ (mem_neighborsIn.mp hx).2⟩, hi⟩
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact mem_neighborsIn.mpr ⟨hp.1 _, (mem_filter.mp hi).2⟩

private theorem pathOn_close_of_degree_sum {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {p : Fin (n + 1) ↪ V} (hp : PathOn G S p)
    (hmax : ¬ ∃ q : Fin (n + 1 + 1) ↪ V, PathOn G S q)
    (hdeg : n < count G (p 0) S + count G (p (Fin.last n)) S) :
    ∃ c : Fin (n + 1) ↪ V, (∀ i, c i ∈ S) ∧ ∀ i, G.Adj (c i) (c (i + 1)) := by
  classical
  obtain ⟨hfirst, hlast⟩ := pathOn_endpoint_neighbors hp hmax
  let L : Finset (Fin n) := univ.filter fun i => G.Adj (p 0) (p i.succ)
  let R : Finset (Fin n) := univ.filter fun i => G.Adj (p (Fin.last n)) (p i.castSucc)
  have hL : count G (p 0) S = L.card := by
    apply count_endpoint_indices hp (Fin.succEmb n)
    intro x hx
    obtain ⟨i, rfl⟩ := hfirst x hx
    refine Fin.cases ?_ (fun j _ => ⟨j, rfl⟩) i hx
    exact fun hx => ((mem_neighborsIn.mp hx).2.ne rfl).elim
  have hR : count G (p (Fin.last n)) S = R.card := by
    apply count_endpoint_indices hp Fin.castSuccEmb
    intro x hx
    obtain ⟨i, rfl⟩ := hlast x hx
    rcases i.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
    · exact ⟨j, rfl⟩
    · exact ((mem_neighborsIn.mp hx).2.ne rfl).elim
  have hcard := card_union_add_card_inter L R
  have hunion : (L ∪ R).card ≤ n := by simpa using card_le_univ (L ∪ R)
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (L ∩ R).card by omega)
  obtain ⟨hiL, hiR⟩ := mem_inter.mp hi
  have hleft : G.Adj (p 0) (p i.succ) := (mem_filter.mp hiL).2
  have hright : G.Adj (p i.castSucc) (p (Fin.last n)) := ((mem_filter.mp hiR).2).symm
  let f (j : Fin (n + 1)) : Fin (n + 1) :=
    if hj : j.val ≤ i.val then j else ⟨n + i.val + 1 - j.val, by have := j.isLt; omega⟩
  have hf₁ (j : Fin (n + 1)) (hj : j.val ≤ i.val) : f j = j := dite_eq_left hj
  have hf₂ (j : Fin (n + 1)) (hj : i.val < j.val) :
      (f j).val = n + i.val + 1 - j.val := by simp [f, Nat.not_le.mpr hj]
  have hf_inj : Function.Injective f := by
    intro j k h
    apply Fin.ext
    have hval := congrArg Fin.val h
    have := j.isLt
    have := k.isLt
    by_cases hj : j.val ≤ i.val <;> by_cases hk : k.val ≤ i.val
    · rwa [hf₁ j hj, hf₁ k hk] at hval
    · rw [hf₁ j hj, hf₂ k (by omega)] at hval
      omega
    · rw [hf₂ j (by omega), hf₁ k hk] at hval
      omega
    · rw [hf₂ j (by omega), hf₂ k (by omega)] at hval
      omega
  refine ⟨(⟨f, hf_inj⟩ : Fin (n + 1) ↪ Fin (n + 1)).trans p, fun j => hp.1 (f j), ?_⟩
  intro j
  change G.Adj (p (f j)) (p (f (j + 1)))
  have hb := i.isLt
  have hj := j.isLt
  have hone : (1 : Fin (n + 1)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  by_cases hlast' : j.val = n
  · have hzero : j + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, hone, hlast', Nat.mod_self, Fin.val_zero]
    have hfi : f j = i.succ := Fin.ext (by rw [hf₂ j (by omega), Fin.val_succ]; omega)
    rw [hzero, hfi, hf₁ 0 (by simp)]
    exact hleft.symm
  · have hj₁ : (j + 1).val = j.val + 1 := by
      rw [Fin.val_add_eq_of_add_lt (by rw [hone]; omega), hone]
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · rw [hf₁ j (by omega), hf₁ (j + 1) (by omega)]
      exact hp.2 hj₁.symm
    · have hfirst' : f j = i.castSucc := (hf₁ j (by omega)).trans (Fin.ext heq)
      have hlast'' : f (j + 1) = Fin.last n := by
        apply Fin.ext
        rw [hf₂ (j + 1) (by omega), Fin.val_last]
        omega
      rw [hfirst', hlast'']
      exact hright
    · exact (hp.2 (i := f (j + 1)) (j := f j)
        (by rw [hf₂ j hgt, hf₂ (j + 1) (by omega)]; omega)).symm

private theorem cycleOn_no_outside_edge {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {c : Fin (n + 1) ↪ V} (hm : ∀ i, c i ∈ S) (he : ∀ i, G.Adj (c i) (c (i + 1)))
    (hmax : ¬ ∃ q : Fin (n + 1 + 1) ↪ V, PathOn G S q)
    (j : Fin (n + 1)) {x : V} (hx : x ∈ S) (hx' : x ∉ Set.range c) : ¬ G.Adj x (c j) := by
  intro h
  let p : Fin (n + 1) ↪ V := ⟨fun i => c (j + i), fun _ _ h => add_left_cancel (c.injective h)⟩
  have hp : PathOn G S p := by
    refine ⟨fun i => hm (j + i), ?_⟩
    intro a b hab
    have hn : 1 < n + 1 := by have := b.isLt; omega
    have hab' : a + 1 = b := by
      apply Fin.ext
      have hone : (1 : Fin (n + 1)).val = 1 := by simp [Nat.mod_eq_of_lt hn]
      rw [Fin.val_add, hone, hab, Nat.mod_eq_of_lt b.isLt]
    change G.Adj (c (j + a)) (c (j + b))
    rw [← hab', ← add_assoc]
    exact he (j + a)
  exact hmax (pathOn_cons hp hx (fun ⟨i, hi⟩ => hx' ⟨j + i, hi⟩) (by change G.Adj x (c (j + 0)); rwa [add_zero]))

private theorem sum_count_split {G : SimpleGraph V} {S T : Finset V} (hT : T ⊆ S) :
    (∑ x ∈ S, count G x S) =
      (∑ x ∈ T, count G x T) + (∑ x ∈ S \ T, count G x (S \ T)) +
        2 * (∑ x ∈ T, count G x (S \ T)) := by
  have hdis : Disjoint T (S \ T) := disjoint_sdiff
  conv_lhs => rw [← union_sdiff_of_subset hT]
  rw [sum_union hdis]
  simp_rw [count_union G _ hdis, sum_add_distrib]
  rw [← count_comm G T (S \ T)]
  omega

private theorem count_singleton_self (G : SimpleGraph V) (x : V) : count G x {x} = 0 := by
  simp [count, neighborsIn]

private theorem degree_sum_erase_arithmetic {m r d e : ℕ} (hm₁ : 5 ≤ m) (hm₂ : m ≤ 7)
    (hd : d ≤ (m - 2) / 2)
    (hr : e + (if m = 7 then r % 6 else 0) ≤ (m - 2) * r) :
    e + 2 * d + (if m = 7 then (r + 1) % 6 else 0) ≤ (m - 2) * (r + 1) := by
  interval_cases m <;> norm_num at hr ⊢ <;> omega

private theorem degree_sum_cycle_arithmetic {m r l e d : ℕ} (hm₁ : 5 ≤ m) (hm₂ : m ≤ 7)
    (hl₁ : 1 ≤ l) (hl₂ : l < m) (hd : d ≤ l * (l - 1))
    (hr : e + (if m = 7 then r % 6 else 0) ≤ (m - 2) * r) :
    d + e + (if m = 7 then (r + l) % 6 else 0) ≤ (m - 2) * (r + l) := by
  interval_cases m <;> interval_cases l <;> norm_num at hr hd ⊢ <;> omega

private theorem degree_sum_with_remainder {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    (hm₁ : 5 ≤ m) (hm₂ : m ≤ 7) (h : ¬ pathGraph m ⊑ G.induce (↑S : Set V)) :
    (∑ x ∈ S, count G x S) + (if m = 7 then S.card % 6 else 0) ≤ (m - 2) * S.card := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨n, p, hn, hp, hmax⟩ := longest_pathOn hS (by omega) h
    have hsub (T : Finset V) (hT : T ⊆ S) : ¬ pathGraph m ⊑ G.induce (↑T : Set V) := by
      intro hcopy
      obtain ⟨q, hq⟩ := pathOn_iff_copy.mpr hcopy
      exact h (pathOn_iff_copy.mp ⟨q, pathOn_mono hq hT⟩)
    by_cases hlow : ∃ x ∈ S, count G x S ≤ (m - 2) / 2
    · obtain ⟨x, hx, hdeg⟩ := hlow
      have hT : ({x} : Finset V) ⊆ S := singleton_subset_iff.mpr hx
      have hcard := card_sdiff_add_card_eq_card hT
      simp only [card_singleton] at hcard
      have hlt : (S \ {x}).card < S.card := by omega
      have hrec := degree_sum_with_remainder hm₁ hm₂ (hsub (S \ {x}) sdiff_subset)
      have hs := sum_count_split (G := G) hT
      rw [sum_singleton, sum_singleton, count_singleton_self, zero_add] at hs
      have hdeg' : count G x (S \ {x}) ≤ (m - 2) / 2 :=
        (card_le_card (filter_subset_filter _ sdiff_subset)).trans hdeg
      rw [hs, hcard.symm]
      exact degree_sum_erase_arithmetic hm₁ hm₂ hdeg' hrec
    · have hd (x : V) (hx : x ∈ S) : (m - 2) / 2 < count G x S :=
        Nat.lt_of_not_ge (fun hx' => hlow ⟨x, hx, hx'⟩)
      have hends : n < count G (p 0) S + count G (p (Fin.last n)) S := by
        have h₁ := hd _ (hp.1 0)
        have h₂ := hd _ (hp.1 (Fin.last n))
        omega
      obtain ⟨c, hcm, hce⟩ := pathOn_close_of_degree_sum hp hmax hends
      let T := univ.map c
      have hT : T ⊆ S := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        exact hcm i
      have hcardT : T.card = n + 1 := by simp [T]
      have hcard := card_sdiff_add_card_eq_card hT
      have hlt : (S \ T).card < S.card := by omega
      have hrec := degree_sum_with_remainder hm₁ hm₂ (hsub (S \ T) sdiff_subset)
      have hzero : (∑ x ∈ T, count G x (S \ T)) = 0 := by
        apply sum_eq_zero
        intro x hx
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hyT, he⟩ := mem_neighborsIn.mp hy
        obtain ⟨hyS, hyn⟩ := mem_sdiff.mp hyT
        exact cycleOn_no_outside_edge hcm hce hmax i hyS
          (fun ⟨j, hj⟩ => hyn (mem_map.mpr ⟨j, mem_univ j, hj⟩)) he.symm
      have hs := sum_count_split (G := G) hT
      rw [hzero, mul_zero, add_zero] at hs
      have hint : (∑ x ∈ T, count G x T) ≤ (n + 1) * n := by
        rw [← hcardT]
        apply sum_count_le
        intro x hx
        have := count_add_one_le (G := G) hx
        omega
      have hsize : (S \ T).card + (n + 1) = S.card := by omega
      have hint' : (∑ x ∈ T, count G x T) ≤ (n + 1) * (n + 1 - 1) := by simpa using hint
      rw [hs, hsize.symm]
      exact degree_sum_cycle_arithmetic hm₁ hm₂ (by omega) hn hint' hrec
  · simp [not_nonempty_iff_eq_empty.mp hS]
termination_by S.card
decreasing_by all_goals exact hlt

/-- Forbidding a path of order five, six or seven bounds the degree sum
by the order of the host times two less than the order of the forbidden path. -/
theorem sum_count_le_of_no_short_path {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    (hm₁ : 5 ≤ m) (hm₂ : m ≤ 7) (h : ¬ pathGraph m ⊑ G.induce (↑S : Set V)) :
    (∑ x ∈ S, count G x S) ≤ (m - 2) * S.card :=
  (Nat.le_add_right _ _).trans (degree_sum_with_remainder hm₁ hm₂ h)

/-- A seven-vertex path exclusion saves at least the remainder of the order
modulo six from the general degree-sum bound. -/
theorem sum_count_add_mod_six_le_of_no_pathSeven {G : SimpleGraph V} {S : Finset V}
    (h : ¬ pathGraph 7 ⊑ G.induce (↑S : Set V)) :
    (∑ x ∈ S, count G x S) + S.card % 6 ≤ 5 * S.card := by
  simpa using degree_sum_with_remainder (m := 7) (by decide) (by decide) h

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
