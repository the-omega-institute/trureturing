/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Degree-sum bounds in finite graphs without short paths. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingFive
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


private theorem pathOn_of_steps {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {p : Fin (n + 1) ↪ V} (hp : ∀ i, p i ∈ S)
    (he : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) : PathOn G S p := by
  refine ⟨hp, ?_⟩
  intro i j hij
  let k : Fin n := ⟨i.val, by have := j.isLt; omega⟩
  have hi : k.castSucc = i := rfl
  have hj : k.succ = j := Fin.ext hij
  simpa only [hi, hj] using he k

private theorem pathOn_of_crossingPath {G : SimpleGraph V} {S A B : Finset V}
    (hA : A ⊆ S) (hB : B ⊆ S) (hdis : Disjoint A B) (h : CrossingPath G A B) :
    ∃ p : Fin 7 ↪ V, PathOn G S p ∧ p 0 ∈ B ∧ p 6 ∈ B := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  have hne (i : Fin 3) (j : Fin 4) : a i ≠ b j := by
    intro heq
    exact disjoint_left.mp hdis (ha i) (heq ▸ hb j : a i ∈ B)
  let xs := [b 0, a 0, b 1, a 1, b 2, a 2, b 3]
  have hxs : xs.Nodup := by
    simp only [xs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | exact not_false | exact hne _ _ | exact (hne _ _).symm | apply a.injective.ne; decide |
      apply b.injective.ne; decide
  let p : Fin 7 ↪ V := ⟨xs.get, List.nodup_iff_injective_get.mp hxs⟩
  refine ⟨p, pathOn_of_steps (fun i => ?_) (fun i => ?_), hb 0, hb 3⟩
  · fin_cases i
    exacts [hB (hb 0), hA (ha 0), hB (hb 1), hA (ha 1), hB (hb 2), hA (ha 2), hB (hb 3)]
  · fin_cases i
    exacts [(he 0).1, (he 0).2, (he 1).1, (he 1).2, (he 2).1, (he 2).2]

private theorem rotate_six_of_chord {G : SimpleGraph V} {S : Finset V} {p : Fin 6 ↪ V}
    (hp : PathOn G S p) (j : Fin 6) (hj : 2 ≤ j.val) (hchord : G.Adj (p 0) (p j)) :
    ∃ q : Fin 6 ↪ V, PathOn G S q ∧ Set.range q = Set.range p ∧
      q 0 = p ⟨j.val - 1, by have := j.isLt; omega⟩ := by
  let f (i : Fin 6) : Fin 6 :=
    if i.val < j.val then ⟨j.val - 1 - i.val, by have := j.isLt; omega⟩ else i
  have hlt (i : Fin 6) (hi : i.val < j.val) :
      (f i).val = j.val - 1 - i.val := by unfold f; rw [ite_eq_left hi]
  have hge (i : Fin 6) (hi : j.val ≤ i.val) : f i = i := by unfold f; rw [ite_eq_right (Nat.not_lt.mpr hi)]
  have hinv : Function.Involutive f := by
    intro i
    by_cases hi : i.val < j.val
    · apply Fin.ext
      rw [hlt (f i) (by rw [hlt i hi]; omega), hlt i hi]
      omega
    · rw [hge i (by omega), hge i (by omega)]
  let q : Fin 6 ↪ V := (⟨f, hinv.injective⟩ : Fin 6 ↪ Fin 6).trans p
  refine ⟨q, ⟨fun i => hp.1 (f i), ?_⟩, ?_, ?_⟩
  · intro a b hab
    change G.Adj (p (f a)) (p (f b))
    by_cases hb : b.val < j.val
    · exact (hp.2 (i := f b) (j := f a)
        (by rw [hlt b hb, hlt a (by omega)]; omega)).symm
    · by_cases ha : a.val < j.val
      · have hfa : f a = 0 := Fin.ext (by rw [hlt a ha]; change j.val - 1 - a.val = 0; omega)
        have hfb : f b = j := (hge b (by omega)).trans (Fin.ext (by omega))
        rwa [hfa, hfb]
      · rw [hge a (by omega), hge b (by omega)]
        exact hp.2 hab
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨f i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨f i, congrArg p (hinv i)⟩
  · apply congrArg p
    apply Fin.ext
    change (f 0).val = j.val - 1
    have h0 : (0 : Fin 6).val < j.val := by simpa using (show 0 < j.val by omega)
    rw [hlt 0 h0]
    rfl

private theorem internal_degree_compl (G : SimpleGraph V) (S : Finset V)
    {x : V} (hx : x ∈ S) : count G x S + count Gᶜ x S + 1 = S.card := by
  have hcount (H : SimpleGraph V) : count H x (S.erase x) = count H x S := by
    unfold count
    congr 1
    ext y
    simp only [mem_neighborsIn, mem_erase]
    constructor
    · exact fun ⟨hy, he⟩ => ⟨hy.2, he⟩
    · exact fun ⟨hy, he⟩ => ⟨⟨he.ne.symm, hy⟩, he⟩
  have h := count_compl G (notMem_erase x S)
  rw [hcount G, hcount Gᶜ] at h
  rw [h, card_erase_add_one hx]

private theorem internal_degree_sum_compl (G : SimpleGraph V) (S : Finset V) :
    (∑ x ∈ S, count G x S) + (∑ x ∈ S, count Gᶜ x S) + S.card =
      S.card * S.card := by
  rw [← sum_add_distrib]
  have h := sum_congr rfl (fun _ hx => internal_degree_compl G S hx)
  rw [sum_add_distrib] at h
  simpa using h

private theorem pathSeven_of_list {G : SimpleGraph V} {S : Finset V}
    {a b c d e f g : V} (hxs : [a, b, c, d, e, f, g].Nodup)
    (hm : ∀ x ∈ [a, b, c, d, e, f, g], x ∈ S) (hab : G.Adj a b)
    (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f)
    (hfg : G.Adj f g) : pathGraph 7 ⊑ G.induce (↑S : Set V) := by
  let p : Fin 7 ↪ V := ⟨[a, b, c, d, e, f, g].get, List.nodup_iff_injective_get.mp hxs⟩
  refine pathOn_iff_copy.mp ⟨p, pathOn_of_steps (fun i => hm _ (List.get_mem _ _)) ?_⟩
  intro i
  fin_cases i
  exacts [hab, hbc, hcd, hde, hef, hfg]

private theorem crossingEdges_of_all_adj {G : SimpleGraph V} {A B : Finset V}
    (h : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) : crossingEdges G A B = A.card * B.card := by
  change (∑ x ∈ A, count G x B) = _
  have hdeg (x : V) (hx : x ∈ A) : count G x B = B.card := by
    unfold count neighborsIn
    rw [filter_true_of_mem (h x hx)]
  rw [sum_congr rfl hdeg]
  simp

private theorem no_pathSix_chord_of_no_blue_pathSeven {G : SimpleGraph V} {S : Finset V}
    (hred : ¬ pathGraph 7 ⊑ G.induce (↑S : Set V))
    (hblue : ¬ pathGraph 7 ⊑ Gᶜ.induce (↑S : Set V)) (hS : 10 ≤ S.card)
    {p : Fin 6 ↪ V} (hp : PathOn G S p) (j : Fin 6) (hj : 2 ≤ j.val) :
    ¬ G.Adj (p 0) (p j) := by
  intro hedge
  classical
  obtain ⟨q, hq, hqrange, hqzero⟩ := rotate_six_of_chord hp j hj hedge
  let T := univ.map p
  let U := S \ T
  have hT (x : V) : x ∈ T ↔ x ∈ Set.range p := by simp [T, mem_map, Set.mem_range]
  have hTS : T ⊆ S := fun x hx => by obtain ⟨i, rfl⟩ := (hT x).mp hx; exact hp.1 i
  have hTcard : T.card = 6 := by simp [T]
  have hUcard : 4 ≤ U.card := by
    have hcard := card_sdiff_add_card_eq_card hTS
    change U.card + T.card = S.card at hcard
    omega
  let i : Fin 6 := ⟨j.val - 1, by have := j.isLt; omega⟩
  have hi₀ : i ≠ 0 := by intro h; have := congrArg Fin.val h; change j.val - 1 = 0 at this; omega
  have hi₅ : i ≠ 5 := by
    intro h
    have := congrArg Fin.val h
    change j.val - 1 = 5 at this
    have := j.isLt
    omega
  let E : Finset V := {p 0, p 5, p i}
  have hEcard : E.card = 3 := by
    have h₀₅ : p 0 ≠ p 5 := p.injective.ne (by decide)
    simp [E, h₀₅, p.injective.ne hi₀.symm, p.injective.ne hi₅.symm]
  have hET : E ⊆ T := by
    intro x hx
    simp only [E, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact (hT _).mpr ⟨_, rfl⟩
  have hmax : ¬ ∃ q : Fin 7 ↪ V, PathOn G S q := fun h => hred (pathOn_iff_copy.mp h)
  have hUmem (x : V) (hx : x ∈ U) : x ∈ S ∧ x ∉ Set.range p :=
    ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 ((hT x).mpr h)⟩
  have hEadj (e : V) (he : e ∈ E) (u : V) (hu : u ∈ U) : Gᶜ.Adj e u := by
    obtain ⟨huS, huP⟩ := hUmem u hu
    have hn : e ≠ u := fun h => huP ((hT u).mp (h ▸ hET he))
    refine ⟨hn, fun heRed => ?_⟩
    simp only [E, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hmax (pathOn_cons hp huS huP heRed.symm)
    · have heRev : G.Adj u ((Fin.revPerm.toEmbedding.trans p) 0) := heRed.symm
      exact hmax (pathOn_cons (pathOn_reverse hp) huS (fun ⟨i, hi⟩ => huP ⟨i.rev, hi⟩) heRev)
    · exact hmax (pathOn_cons hq huS (by rwa [hqrange]) (by rw [hqzero]; exact heRed.symm))
  by_cases hcross : CrossingPath Gᶜ E U
  · have hdis : Disjoint E U := disjoint_of_subset_left hET disjoint_sdiff
    obtain ⟨f, hf, _⟩ := pathOn_of_crossingPath (hET.trans hTS) sdiff_subset hdis hcross
    exact hblue (pathOn_iff_copy.mp ⟨f, hf⟩)
  · have hcap := crossingEdges_add_six_le_of_no_path (G := Gᶜ) (A := E) (B := U)
      (by omega) (by omega) hcross
    rw [crossingEdges_of_all_adj hEadj, hEcard] at hcap
    omega

private theorem blue_adj_first_of_no_paths {G : SimpleGraph V} {S : Finset V}
    (hred : ¬ pathGraph 7 ⊑ G.induce (↑S : Set V))
    (hblue : ¬ pathGraph 7 ⊑ Gᶜ.induce (↑S : Set V)) (hS : 10 ≤ S.card)
    {p : Fin 6 ↪ V} (hp : PathOn G S p) {u : V}
    (hu : u ∈ S) (hn : u ≠ p 0) (hn' : u ≠ p 1) : Gᶜ.Adj (p 0) u := by
  refine ⟨hn.symm, ?_⟩
  intro he
  by_cases hP : u ∈ Set.range p
  · obtain ⟨i, rfl⟩ := hP
    have hi : 2 ≤ i.val := by
      by_contra! h
      have hi0 : i.val ≠ 0 := fun h => hn (congrArg p (Fin.ext h))
      have hi1 : i.val ≠ 1 := fun h => hn' (congrArg p (Fin.ext h))
      omega
    exact no_pathSix_chord_of_no_blue_pathSeven hred hblue hS hp i hi he
  · exact hred (pathOn_iff_copy.mp (pathOn_cons hp hu hP he.symm))

private theorem blue_pathSeven_of_ten {G : SimpleGraph V} {S : Finset V} (hS : S.card = 10)
    (hred : ¬ pathGraph 7 ⊑ G.induce (↑S : Set V)) : pathGraph 7 ⊑ Gᶜ.induce (↑S : Set V) := by
  classical
  by_contra hblue
  have h6 : pathGraph 6 ⊑ G.induce (↑S : Set V) := by
    by_contra h6
    have hsum := internal_degree_sum_compl G S
    have hr := sum_count_le_of_no_short_path (m := 6) (by decide) (by decide) h6
    have hb := sum_count_add_mod_six_le_of_no_pathSeven hblue
    rw [hS] at hsum hr hb
    omega
  obtain ⟨p, hp⟩ := pathOn_iff_copy.mpr h6
  have h₀ (u : V) (hu : u ∈ S) (hu₀ : u ≠ p 0) (hu₁ : u ≠ p 1) : Gᶜ.Adj (p 0) u :=
    blue_adj_first_of_no_paths hred hblue (by omega) hp hu hu₀ hu₁
  have h₅ (u : V) (hu : u ∈ S) (hu₅ : u ≠ p 5) (hu₄ : u ≠ p 4) : Gᶜ.Adj (p 5) u :=
    blue_adj_first_of_no_paths hred hblue (by omega) (pathOn_reverse hp) hu hu₅ hu₄
  let E : Finset V := {p 0, p 5}
  let T := S \ E
  have hES : E ⊆ S := by
    intro x hx
    simp only [E, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact hp.1 _
  have hEcard : E.card = 2 := by simp [E, p.injective.ne (by decide : (0 : Fin 6) ≠ 5)]
  have hTcard : T.card = 8 := by
    have hcard := card_sdiff_add_card_eq_card hES
    change T.card + E.card = S.card at hcard
    omega
  have hTred : ¬ pathGraph 7 ⊑ G.induce (↑T : Set V) := by
    intro h
    obtain ⟨q, hq⟩ := pathOn_iff_copy.mpr h
    exact hred (pathOn_iff_copy.mp ⟨q, pathOn_mono hq sdiff_subset⟩)
  have htwo : ∃ c ∈ T, 1 < count Gᶜ c T := by
    by_contra! h
    have hr := sum_count_le_of_no_short_path (m := 7) (by decide) (by decide) hTred
    have hb := sum_count_le Gᶜ h
    have hs := internal_degree_sum_compl G T
    rw [hTcard] at hr hb hs
    omega
  obtain ⟨c, hc, hd⟩ := htwo
  obtain ⟨z', w', hz', hw', hn⟩ :=
    one_lt_card_iff.mp (show 1 < (neighborsIn Gᶜ c T).card from hd)
  have hne (u : V) (hu : u ∈ T) : u ∈ S ∧ u ≠ p 0 ∧ u ≠ p 5 := by
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hu
    exact ⟨hs, fun h => hn (h ▸ mem_insert_self _ _),
      fun h => hn (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
  have hchoose : ∃ z ∈ T, ∃ w ∈ T, z ≠ w ∧ Gᶜ.Adj c z ∧ Gᶜ.Adj c w ∧ z ≠ p 4 := by
    obtain ⟨hz, hez⟩ := mem_neighborsIn.mp hz'
    obtain ⟨hw, hew⟩ := mem_neighborsIn.mp hw'
    by_cases h : z' = p 4
    · exact ⟨w', hw, z', hz, hn.symm, hew, hez, fun hh => hn (h.trans hh.symm)⟩
    · exact ⟨z', hz, w', hw, hn, hez, hew, h⟩
  obtain ⟨z, hz, w, hw, hzw, hcz, hcw, hz₄⟩ := hchoose
  obtain ⟨hcS, hc₀, hc₅⟩ := hne c hc
  obtain ⟨hzS, hz₀, hz₅⟩ := hne z hz
  obtain ⟨hwS, hw₀, hw₅⟩ := hne w hw
  obtain ⟨y, hyS, hyn⟩ := pick_outside_list (s := S) [p 0, p 1, p 4, p 5, z, c, w]
    (by simp [hS])
  obtain ⟨x, hxS, hxn⟩ := pick_outside_list (s := S) [p 0, p 1, p 5, z, c, w, y]
    (by simp [hS])
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hyn hxn
  refine hblue (pathSeven_of_list (a := x) (b := p 0) (c := y) (d := p 5) (e := z) (f := c)
    (g := w) ?_ ?_ (h₀ x hxS hxn.1 hxn.2.1).symm (h₀ y hyS hyn.1 hyn.2.1)
    (h₅ y hyS hyn.2.2.2.1 hyn.2.2.1).symm (h₅ z hzS hz₅ hz₄) hcz.symm hcw)
  · have h₀₅ : p 0 ≠ p 5 := p.injective.ne (by decide)
    have hzc := hcz.ne.symm
    have hcw' := hcw.ne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    grind
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hxS, hp.1 0, hyS, hp.1 5, hzS, hcS, hwS]

/-- On at least ten vertices, excluding an ordinary seven-vertex path forces
an ordinary seven-vertex path in the complement. -/
theorem blue_pathSeven_of_no_red_pathSeven {G : SimpleGraph V} {S : Finset V}
    (hS : 10 ≤ S.card) (h : ¬ pathGraph 7 ⊑ G.induce (↑S : Set V)) :
    pathGraph 7 ⊑ Gᶜ.induce (↑S : Set V) := by
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq hS
  have hred : ¬ pathGraph 7 ⊑ G.induce (↑T : Set V) := by
    intro hc
    obtain ⟨p, hp⟩ := pathOn_iff_copy.mpr hc
    exact h (pathOn_iff_copy.mp ⟨p, pathOn_mono hp hTS⟩)
  obtain ⟨p, hp⟩ := pathOn_iff_copy.mpr (blue_pathSeven_of_ten hT hred)
  exact pathOn_iff_copy.mp ⟨p, pathOn_mono hp hTS⟩

private theorem no_crossingFive_in_neighbors {G : SimpleGraph V} {S : Finset V} {x : V}
    (hx : x ∈ S) (hz : 6 ≤ count G x S)
    (hred : ¬ pathGraph 7 ⊑ G.induce (↑S : Set V)) :
    ¬ CrossingFive G (neighborsIn Gᶜ x S) (neighborsIn G x S) := by
  rintro ⟨a, b, ha, hb, he⟩
  have hdis := neighbors_disjoint G x S
  obtain ⟨u, hu, hun⟩ := pick_outside_list (s := neighborsIn G x S) [b 0, b 1, b 2]
    ((by decide : 3 < 6).trans_le hz)
  have hbne (i : Fin 3) : x ≠ b i := (mem_neighborsIn.mp (hb i)).2.ne
  have hane (i : Fin 2) : x ≠ a i := (mem_neighborsIn.mp (ha i)).2.ne
  have hab (i : Fin 2) (j : Fin 3) : a i ≠ b j := by
    intro h
    exact disjoint_left.mp hdis (hb j) (h ▸ ha i : b j ∈ neighborsIn Gᶜ x S)
  have hau (i : Fin 2) : u ≠ a i := by
    intro h
    exact disjoint_left.mp hdis hu (h ▸ ha i : u ∈ neighborsIn Gᶜ x S)
  have hux : u ≠ x := (mem_neighborsIn.mp hu).2.ne.symm
  refine hred (pathSeven_of_list (a := u) (b := x) (c := b 0) (d := a 0)
    (e := b 1) (f := a 1) (g := b 2) ?_ ?_ (mem_neighborsIn.mp hu).2.symm (mem_neighborsIn.mp (hb 0)).2
    (he 0).1 (he 0).2 (he 1).1 (he 1).2)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hun
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | exact not_false | exact hux | exact hun.1 | exact hun.2.1 |
      exact hun.2.2 | exact hau _ | exact hbne _ | exact hane _ | exact hab _ _ |
      exact (hab _ _).symm | apply a.injective.ne; decide | apply b.injective.ne; decide
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(mem_neighborsIn.mp hu).1, hx, (mem_neighborsIn.mp (hb 0)).1,
      (mem_neighborsIn.mp (ha 0)).1, (mem_neighborsIn.mp (hb 1)).1,
      (mem_neighborsIn.mp (ha 1)).1, (mem_neighborsIn.mp (hb 2)).1]

private theorem crossingEdges_add_compl_eq {G : SimpleGraph V} {A B : Finset V}
    (hdis : Disjoint A B) : crossingEdges G A B + crossingEdges Gᶜ B A = A.card * B.card := by
  change (∑ x ∈ A, count G x B) + (∑ x ∈ B, count Gᶜ x A) = _
  rw [count_comm Gᶜ B A, ← sum_add_distrib]
  have h (x : V) (hx : x ∈ A) : count G x B + count Gᶜ x B = B.card :=
    count_compl G (disjoint_left.mp hdis hx)
  rw [sum_congr rfl h]
  simp

private theorem crossing_product_gap {z w : ℕ} (hz : 6 ≤ z) (hw : 8 ≤ w)
    (hsum : 15 ≤ z + w) : 4 * z + 4 * w < z * w + 8 := by
  by_cases he : z = 6
  · subst z
    omega
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ z by omega)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hw
    nlinarith only [Nat.zero_le (u * t), Nat.zero_le u, Nat.zero_le t]

/-- A vertex with at least eight complement neighbors lies on a complement
octagon if the original graph has at least sixteen vertices and no seven-vertex path. -/
theorem blue_octagon_through_of_no_red_pathSeven {G : SimpleGraph V} {S : Finset V} {x : V}
    (hS : 16 ≤ S.card) (hx : x ∈ S) (hdeg : 8 ≤ count Gᶜ x S)
    (hred : ¬ pathGraph 7 ⊑ G.induce (↑S : Set V)) :
    ∃ c : Fin 8 ↪ V, c 0 = x ∧ (∀ i, c i ∈ S) ∧ ∀ i : Fin 8, Gᶜ.Adj (c i) (c (i + 1)) := by
  classical
  let Z := neighborsIn G x S
  let W := neighborsIn Gᶜ x S
  have hd := internal_degree_compl G S hx
  change Z.card + W.card + 1 = S.card at hd
  change 8 ≤ W.card at hdeg
  have hZW := neighbors_disjoint G x S
  have hZ (y : V) (hy : y ∈ Z) : y ∈ S.erase x := by
    obtain ⟨hyS, he⟩ := mem_neighborsIn.mp hy
    exact mem_erase.mpr ⟨he.ne.symm, hyS⟩
  have hW (y : V) (hy : y ∈ W) : y ∈ S.erase x := by
    obtain ⟨hyS, he⟩ := mem_neighborsIn.mp hy
    exact mem_erase.mpr ⟨he.ne.symm, hyS⟩
  have hp : ∃ p : Fin 7 ↪ V, PathOn Gᶜ (S.erase x) p ∧ p 0 ∈ W ∧ p 6 ∈ W := by
    by_cases hz : Z.card ≤ 5
    · have hredW : ¬ pathGraph 7 ⊑ G.induce (↑W : Set V) := by
        intro h
        obtain ⟨q, hq⟩ := pathOn_iff_copy.mpr h
        exact hred (pathOn_iff_copy.mp ⟨q, pathOn_mono hq (fun y hy => mem_of_mem_erase (hW y hy))⟩)
      obtain ⟨p, hp⟩ := pathOn_iff_copy.mpr (blue_pathSeven_of_no_red_pathSeven (by omega) hredW)
      exact ⟨p, pathOn_mono hp hW, hp.1 0, hp.1 6⟩
    · have hcapR := crossingEdges_add_two_le_of_no_crossingFive (G := G) (A := W) (B := Z)
        (by omega) (by omega) (no_crossingFive_in_neighbors hx (by change 6 ≤ Z.card; omega) hred)
      have hcross : CrossingPath Gᶜ Z W := by
        by_contra hn
        have hcapB := crossingEdges_add_six_le_of_no_path (G := Gᶜ) (A := Z) (B := W)
          (by omega) (by omega) hn
        have htotal := crossingEdges_add_compl_eq (G := G) hZW.symm
        have hgap := crossing_product_gap (by omega : 6 ≤ Z.card) hdeg (by omega)
        change crossingEdges G W Z + crossingEdges Gᶜ Z W = W.card * Z.card at htotal
        rw [Nat.mul_comm W.card Z.card] at htotal
        omega
      exact pathOn_of_crossingPath hZ hW hZW hcross
  obtain ⟨p, hp, h0, h6⟩ := hp
  have hnot : x ∉ Set.range p := by
    rintro ⟨i, hi⟩
    exact (notMem_erase x S) (hi ▸ hp.1 i)
  let c : Fin 8 ↪ V := ⟨Fin.cons x p, Fin.cons_injective_of_injective hnot p.injective⟩
  refine ⟨c, rfl, ?_, ?_⟩
  · intro i
    refine Fin.cases hx (fun j => ?_) i
    exact mem_of_mem_erase (hp.1 j)
  · intro i
    fin_cases i
    exacts [(mem_neighborsIn.mp h0).2, hp.2 (by decide : (0 : Fin 7).val + 1 = (1 : Fin 7).val),
      hp.2 (by decide : (1 : Fin 7).val + 1 = (2 : Fin 7).val),
      hp.2 (by decide : (2 : Fin 7).val + 1 = (3 : Fin 7).val),
      hp.2 (by decide : (3 : Fin 7).val + 1 = (4 : Fin 7).val),
      hp.2 (by decide : (4 : Fin 7).val + 1 = (5 : Fin 7).val),
      hp.2 (by decide : (5 : Fin 7).val + 1 = (6 : Fin 7).val),
      (mem_neighborsIn.mp h6).2.symm]


end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
