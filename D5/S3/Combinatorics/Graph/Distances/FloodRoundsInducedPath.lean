/- GID: D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Flood-fill rounds count distance, and their maximum is a longest induced path. -/
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath

open SimpleGraph

variable {V : Type*}

/-- One round of the flood inside the open set `O`: keep the wave, add its neighbours, and
delete everything outside `O`. -/
def floodStep (G : SimpleGraph V) (O w : Set V) : Set V :=
  (w ∪ {v | ∃ u ∈ w, G.Adj u v}) ∩ O

/-- The wave after `t` rounds, started from the open part of the seed `S`. -/
def flood (G : SimpleGraph V) (O S : Set V) (t : ℕ) : Set V :=
  (floodStep G O)^[t] (S ∩ O)

/-- The number of rounds that change the wave. Index `t` stands for round `t + 1`. -/
noncomputable def floodRounds (G : SimpleGraph V) (O S : Set V) : ℕ∞ :=
  {t : ℕ | flood G O S (t + 1) ≠ flood G O S t}.encard

/-- The distance from the open part of `S` to `v` in the subgraph induced on `O`. -/
noncomputable def seedDist (G : SimpleGraph V) (O S : Set V) (v : O) : ℕ∞ :=
  ⨅ s : {s : O // (s : V) ∈ S}, (G.induce O).edist s.1 v

section Waves

variable {G : SimpleGraph V} {O S : Set V}

private theorem mem_flood_succ {t : ℕ} {v : V} :
    v ∈ flood G O S (t + 1) ↔
      (v ∈ flood G O S t ∨ ∃ u ∈ flood G O S t, G.Adj u v) ∧ v ∈ O := by
  rw [flood, Function.iterate_succ_apply']
  rfl

private theorem flood_subset (t : ℕ) : flood G O S t ⊆ O := by
  cases t with
  | zero => exact Set.inter_subset_right
  | succ t => exact fun v hv => (mem_flood_succ.1 hv).2

private theorem flood_mono : Monotone (flood G O S) :=
  monotone_nat_of_le_succ fun t _ hv => mem_flood_succ.2 ⟨Or.inl hv, flood_subset t hv⟩

/-- The wave after `t` rounds is the closed ball of radius `t` about the open seed. -/
private theorem mem_flood_iff (t : ℕ) (v : O) :
    (v : V) ∈ flood G O S t ↔ seedDist G O S v ≤ t := by
  constructor
  · intro hv
    suffices h : ∃ s : {s : O // (s : V) ∈ S}, (G.induce O).edist s.1 v ≤ t from
      h.elim fun s hs => (iInf_le _ s).trans hs
    induction t generalizing v with
    | zero => exact ⟨⟨v, hv.1⟩, by simp⟩
    | succ t ih =>
      obtain ⟨hv | ⟨u, hu, huv⟩, _⟩ := mem_flood_succ.1 hv
      · obtain ⟨s, hs⟩ := ih v hv
        exact ⟨s, hs.trans (by exact_mod_cast t.le_succ)⟩
      · obtain ⟨s, hs⟩ := ih ⟨u, flood_subset t hu⟩ hu
        refine ⟨s, (SimpleGraph.edist_triangle (v := ⟨u, flood_subset t hu⟩)).trans ?_⟩
        have h1 : (G.induce O).edist ⟨u, flood_subset t hu⟩ v = 1 := edist_eq_one_iff_adj.2 huv
        rw [h1, Nat.cast_succ]
        gcongr
  · intro hv
    have hwalk : ∀ {s v : O} (p : (G.induce O).Walk s v), ∀ n : ℕ,
        (s : V) ∈ flood G O S n → (v : V) ∈ flood G O S (n + p.length) := by
      intro s v p
      induction p with
      | nil => exact fun n h => h
      | cons h p ih =>
        intro n hs
        have := ih (n + 1) (mem_flood_succ.2 ⟨Or.inr ⟨_, hs, h⟩, Subtype.property _⟩)
        rwa [Walk.length_cons, add_comm p.length, ← add_assoc]
    have hne : Nonempty {s : O // (s : V) ∈ S} := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [seedDist, iInf_of_empty] at hv
      exact absurd hv (by simp)
    obtain ⟨s, hs⟩ := ciInf_mem fun s : {s : O // (s : V) ∈ S} => (G.induce O).edist s.1 v
    replace hs : (G.induce O).edist s.1 v = seedDist G O S v := hs
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top t) (hs.trans_le hv))
    have := hwalk p 0 ⟨s.2, s.1.2⟩
    refine flood_mono ?_ this
    rw [zero_add]
    exact_mod_cast hp.trans_le (hs.trans_le hv)

private theorem changes_iff (t : ℕ) :
    flood G O S (t + 1) ≠ flood G O S t ↔ ∃ v : O, seedDist G O S v = (t + 1 : ℕ) := by
  constructor
  · intro h
    obtain ⟨v, hv, hvt⟩ := Set.exists_of_ssubset
      ((flood_mono t.le_succ).ssubset_of_ne h.symm)
    refine ⟨⟨v, flood_subset _ hv⟩, le_antisymm ((mem_flood_iff _ _).1 hv) ?_⟩
    rw [Nat.cast_succ]
    exact Order.add_one_le_of_lt (not_le.1 fun h => hvt ((mem_flood_iff _ _).2 h))
  · rintro ⟨v, hv⟩ h
    have := (mem_flood_iff t v).1 (h ▸ (mem_flood_iff (t + 1) v).2 hv.le)
    rw [hv] at this
    exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self t)

/-- A vertex at positive finite distance has a neighbour one step closer to the seed. -/
private theorem exists_closer {n : ℕ} {v : O} (hv : seedDist G O S v = (n + 1 : ℕ)) :
    ∃ u : O, G.Adj u v ∧ seedDist G O S u = n := by
  have hnot : ∀ m ≤ n, (v : V) ∉ flood G O S m := fun m hm h => by
    have := (mem_flood_iff m v).1 h
    rw [hv] at this
    have : n + 1 ≤ m := by exact_mod_cast this
    omega
  obtain ⟨h | ⟨u, hu, huv⟩, _⟩ := mem_flood_succ.1 ((mem_flood_iff (n + 1) v).2 hv.le)
  · exact absurd h (hnot n le_rfl)
  refine ⟨⟨u, flood_subset _ hu⟩, huv, le_antisymm ((mem_flood_iff n ⟨u, _⟩).1 hu) ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.cast_succ]
    refine Order.add_one_le_of_lt (not_le.1 fun h => hnot (n + 1) le_rfl ?_)
    exact mem_flood_succ.2 ⟨Or.inr ⟨u, (mem_flood_iff n ⟨u, _⟩).2 h, huv⟩, v.2⟩

private theorem change_of_change_succ {t : ℕ}
    (h : flood G O S (t + 1 + 1) ≠ flood G O S (t + 1)) :
    flood G O S (t + 1) ≠ flood G O S t := by
  obtain ⟨v, hv⟩ := (changes_iff _).1 h
  obtain ⟨u, -, hu⟩ := exists_closer hv
  exact (changes_iff _).2 ⟨u, hu⟩

/-- A downward closed set of natural numbers is the initial segment given by its size. -/
private theorem mem_iff_lt_encard {C : Set ℕ} (hC : ∀ t, t + 1 ∈ C → t ∈ C) (t : ℕ) :
    t ∈ C ↔ (t : ℕ∞) < C.encard := by
  have hdown : ∀ {m n : ℕ}, m ≤ n → n ∈ C → m ∈ C := fun h =>
    Nat.le_induction id (fun _ _ ih h => ih (hC _ h)) _ h
  constructor
  · intro ht
    have hsub : (Finset.range (t + 1) : Set ℕ) ⊆ C := fun m hm =>
      hdown (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) ht
    have := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at this
    exact lt_of_lt_of_le (by exact_mod_cast t.lt_succ_self) this
  · intro ht
    by_contra hn
    have hsub : C ⊆ (Finset.range t : Set ℕ) := fun m hm =>
      Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hn (hdown h hm)))
    have := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at this
    exact absurd ht (not_lt.2 this)

private theorem change_iff_lt (t : ℕ) :
    flood G O S (t + 1) ≠ flood G O S t ↔ (t : ℕ∞) < floodRounds G O S :=
  mem_iff_lt_encard (C := {t : ℕ | flood G O S (t + 1) ≠ flood G O S t})
    (fun _ h => change_of_change_succ h) t

private theorem rounds_ne_top (hO : O.Finite) : floodRounds G O S ≠ ⊤ := by
  intro h
  have hall : ∀ t : ℕ, ∃ v : O, seedDist G O S v = (t + 1 : ℕ) := fun t =>
    (changes_iff t).1 ((change_iff_lt t).2 (h ▸ ENat.natCast_lt_top t))
  choose v hv using hall
  have hinj : Function.Injective v := fun a b hab => by
    have := (hv a).symm.trans ((congrArg _ hab).trans (hv b))
    have : a + 1 = b + 1 := by exact_mod_cast this
    omega
  have := hO.to_subtype
  exact not_injective_infinite_finite v hinj

/-- Positive round counts are attained as distances. -/
private theorem exists_dist_eq_rounds {n : ℕ} (h : floodRounds G O S = (n + 1 : ℕ)) :
    ∃ v : O, seedDist G O S v = (n + 1 : ℕ) :=
  (changes_iff n).1 ((change_iff_lt n).2 (by rw [h]; exact_mod_cast n.lt_succ_self))

private theorem dist_zero_iff {v : O} : seedDist G O S v = 0 ↔ (v : V) ∈ S := by
  have := mem_flood_iff (G := G) (S := S) 0 v
  rw [Nat.cast_zero, nonpos_iff_eq_zero] at this
  rw [← this]
  exact and_iff_left v.2

end Waves

/-- The number of rounds is a finite distance exactly when there is an open seed vertex and only
finitely many rounds change the wave. -/
private theorem attained_iff (G : SimpleGraph V) (O S : Set V) :
    (∃ v : O, seedDist G O S v ≠ ⊤ ∧ seedDist G O S v = floodRounds G O S) ↔
      (S ∩ O).Nonempty ∧ floodRounds G O S ≠ ⊤ := by
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨?_, h ▸ hv⟩
    by_contra hS
    refine hv ?_
    have : IsEmpty {s : O // (s : V) ∈ S} := ⟨fun s => hS ⟨s.1, s.2, s.1.2⟩⟩
    exact iInf_of_empty _
  · rintro ⟨⟨s, hs, hsO⟩, hR⟩
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hR
    cases n with
    | zero =>
      have h0 : seedDist G O S ⟨s, hsO⟩ = 0 := dist_zero_iff.2 hs
      exact ⟨⟨s, hsO⟩, by simp [h0], by rw [h0, ← hn, Nat.cast_zero]⟩
    | succ n =>
      obtain ⟨v, hv⟩ := exists_dist_eq_rounds hn.symm
      exact ⟨v, hv ▸ ENat.natCast_ne_top _, hv.trans hn⟩

/-- **Rounds measure distance.** Round `t + 1` changes the wave exactly when `t` is below the
number `floodRounds G O S`. That number is the supremum of the finite distances from the open
seed inside the induced subgraph on `O`. The supremum is attained at a vertex of finite distance
exactly when the open seed is nonempty and the number of rounds is finite, and it is finite
whenever `O` is finite. -/
theorem flood_rounds_eq_largest_distance (G : SimpleGraph V) (O S : Set V) :
    (∀ t : ℕ, flood G O S (t + 1) ≠ flood G O S t ↔ (t : ℕ∞) < floodRounds G O S) ∧
    floodRounds G O S = (⨆ (v : O) (_ : seedDist G O S v ≠ ⊤), seedDist G O S v) ∧
    ((∃ v : O, seedDist G O S v ≠ ⊤ ∧ seedDist G O S v = floodRounds G O S) ↔
      (S ∩ O).Nonempty ∧ floodRounds G O S ≠ ⊤) ∧
    (O.Finite → floodRounds G O S ≠ ⊤) := by
  refine ⟨change_iff_lt, le_antisymm ?_ ?_, attained_iff G O S, rounds_ne_top⟩
  · refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨v, hv⟩ := (changes_iff n).1 ((change_iff_lt n).2
        (lt_of_lt_of_le (by exact_mod_cast n.lt_succ_self) hn))
      rw [← hv]
      exact le_iSup₂ (f := fun (v : O) (_ : seedDist G O S v ≠ ⊤) => seedDist G O S v) v
        (hv ▸ ENat.natCast_ne_top _)
  · refine iSup₂_le fun v hv => ?_
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hv
    rw [← hn]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_succ]
      exact Order.add_one_le_of_lt ((change_iff_lt n).1 ((changes_iff n).2 ⟨v, hn.symm⟩))

/-- A shortest route from the open seed to a vertex at distance `k` is an induced path of `G`
which meets `S` only at its start. -/
private theorem exists_induced_path {G : SimpleGraph V} {O S : Set V} {k : ℕ} {v : O}
    (hv : seedDist G O S v = k) :
    ∃ f : pathGraph (k + 1) ↪g G, f 0 ∈ S ∧ ∀ i, i ≠ 0 → f i ∉ S := by
  have hroute : ∀ k : ℕ, ∀ v : O, seedDist G O S v = k → ∃ g : ℕ → O, g k = v ∧
      (∀ i ≤ k, seedDist G O S (g i) = i) ∧ ∀ i < k, G.Adj (g i) (g (i + 1)) := by
    intro k
    induction k with
    | zero => exact fun v hv => ⟨fun _ => v, rfl, fun i hi => by simpa [Nat.le_zero.1 hi] using hv,
        fun i hi => absurd hi i.not_lt_zero⟩
    | succ k ih =>
      intro v hv
      obtain ⟨u, huv, hu⟩ := exists_closer hv
      obtain ⟨g, hgk, hg, hadj⟩ := ih u hu
      refine ⟨fun i => if i ≤ k then g i else v, by simp, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases h : i ≤ k
        · simpa [h] using hg i h
        · obtain rfl : i = k + 1 := by omega
          simpa using hv
      · by_cases h : i + 1 ≤ k
        · simpa [h, (Nat.le_succ i).trans h] using hadj i h
        · obtain rfl : i = k := by omega
          simpa [hgk] using huv
  obtain ⟨g, -, hg, hadj⟩ := hroute k v hv
  have hd (i : Fin (k + 1)) : seedDist G O S (g i) = (i : ℕ) := hg i (Nat.lt_succ_iff.1 i.2)
  have hchord : ∀ i j : Fin (k + 1), G.Adj (g i) (g j) → (j : ℕ) ≤ i + 1 := by
    intro i j hij
    have := (mem_flood_iff ((i : ℕ) + 1) (g j)).1
      (mem_flood_succ.2 ⟨Or.inr ⟨g i, (mem_flood_iff i (g i)).2 (hd i).le, hij⟩, (g j).2⟩)
    rw [hd j] at this
    exact_mod_cast this
  refine ⟨⟨⟨fun i => g i, fun i j hij => ?_⟩, fun {i j} => ?_⟩, ?_, fun i hi hS => hi ?_⟩
  · have := (hd i).symm.trans ((congrArg _ (Subtype.ext hij)).trans (hd j))
    exact Fin.ext (by exact_mod_cast this)
  · change G.Adj (g i) (g j) ↔ _
    rw [pathGraph_adj]
    constructor
    · intro h
      have h1 := hchord i j h
      have h2 := hchord j i h.symm
      have h3 : (i : ℕ) ≠ j := fun e => h.ne (by rw [e])
      omega
    · rintro (h | h)
      · exact h ▸ hadj i (by omega)
      · exact (h ▸ hadj j (by omega)).symm
  · exact dist_zero_iff.1 (hd 0)
  · have := (hd i).symm.trans (dist_zero_iff.2 hS)
    exact Fin.val_eq_zero_iff.1 (by exact_mod_cast this)

/-- When exactly an induced path is open and only its start is seeded, the wave after `t`
rounds is the set of its first `t + 1` vertices. -/
private theorem flood_range {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (f : pathGraph (k + 1) ↪g G) (h0 : f 0 ∈ S) (hS : ∀ i, i ≠ 0 → f i ∉ S) (t : ℕ)
    (j : Fin (k + 1)) : f j ∈ flood G (Set.range f) S t ↔ (j : ℕ) ≤ t := by
  induction t generalizing j with
  | zero =>
    rw [Nat.le_zero, Fin.val_eq_zero_iff]
    refine ⟨fun h => by_contra fun hj => hS j hj h.1, fun h => ?_⟩
    exact ⟨h ▸ h0, Set.mem_range_self _⟩
  | succ t ih =>
    rw [mem_flood_succ, ih, and_iff_left (Set.mem_range_self _)]
    constructor
    · rintro (h | ⟨u, hu, huv⟩)
      · omega
      · obtain ⟨i, rfl⟩ := flood_subset t hu
        have h1 := (ih i).1 hu
        have h2 := pathGraph_adj.1 (f.map_adj_iff.1 huv)
        omega
    · intro h
      by_cases hj : (j : ℕ) ≤ t
      · exact Or.inl hj
      · refine Or.inr ⟨f ⟨t, by omega⟩, (ih _).2 le_rfl, f.map_adj_iff.2 (pathGraph_adj.2 ?_)⟩
        left
        change t + 1 = (j : ℕ)
        omega

/-- An induced path which starts at its only seed vertex forces one round per edge. -/
private theorem rounds_range {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (f : pathGraph (k + 1) ↪g G) (h0 : f 0 ∈ S) (hS : ∀ i, i ≠ 0 → f i ∉ S) :
    floodRounds G (Set.range f) S = k := by
  have hset : {t : ℕ | flood G (Set.range f) S (t + 1) ≠ flood G (Set.range f) S t} =
      (Finset.range k : Set ℕ) := by
    ext t
    rw [Finset.mem_coe, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hk
      refine h (Set.Subset.antisymm (fun v hv => ?_) (flood_mono t.le_succ))
      obtain ⟨j, rfl⟩ := flood_subset _ hv
      exact (flood_range f h0 hS t j).2 (by omega)
    · intro hk h
      have h1 := (flood_range f h0 hS (t + 1) ⟨t + 1, by omega⟩).2 le_rfl
      rw [h, flood_range f h0 hS] at h1
      exact Nat.not_succ_le_self t h1
  rw [floodRounds, hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- The one-vertex induced path. -/
private def singleVertex (G : SimpleGraph V) (s : V) : pathGraph (0 + 1) ↪g G where
  toFun _ := s
  inj' i j _ := Subsingleton.elim (α := Fin 1) i j
  map_rel_iff' {i j} := by
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    simp

/-- A nonempty set of lengths of induced paths in a finite graph has a largest element. -/
private theorem exists_greatest [Finite V] {G : SimpleGraph V} {P : Set ℕ} (hne : P.Nonempty)
    (hP : ∀ k ∈ P, Nonempty (pathGraph (k + 1) ↪g G)) : ∃ m, IsGreatest P m := by
  have hb : BddAbove P := ⟨Nat.card V, fun k hk => by
    obtain ⟨f⟩ := hP k hk
    have := Nat.card_le_card_of_injective f f.injective
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega⟩
  exact ⟨sSup P, Nat.sSup_mem hne hb, fun _ h => le_csSup hb h⟩

/-- An infinite flood contains induced paths of every positive length. -/
private theorem paths_of_top {G : SimpleGraph V} {O S : Set V} (h : floodRounds G O S = ⊤) (n : ℕ) :
    ∃ f : pathGraph (n + 1 + 1) ↪g G, f 0 ∈ S ∧ ∀ i, i ≠ 0 → f i ∉ S := by
  obtain ⟨v, hv⟩ := (changes_iff n).1 ((change_iff_lt n).2 (h ▸ ENat.natCast_lt_top n))
  exact exists_induced_path hv

/-- The finite round numbers of the floods from `S` are the lengths of the induced paths which
start in `S` and avoid `S` afterwards. -/
private theorem rounds_iff_path (G : SimpleGraph V) (S : Set V) (hS : S.Nonempty) (k : ℕ) :
    (∃ O : Set V, floodRounds G O S = k) ↔
      ∃ f : pathGraph (k + 1) ↪g G, f 0 ∈ S ∧ ∀ i, i ≠ 0 → f i ∉ S := by
  obtain ⟨s, hs⟩ := hS
  constructor
  · rintro ⟨O, hO⟩
    cases k with
    | zero =>
      exact ⟨singleVertex G s, hs,
        fun i hi => absurd (Subsingleton.elim (α := Fin 1) i 0) hi⟩
    | succ k =>
      obtain ⟨v, hv⟩ := exists_dist_eq_rounds hO
      exact exists_induced_path hv
  · rintro ⟨f, h0, hf⟩
    exact ⟨Set.range f, rounds_range f h0 hf⟩

/-- For a fixed seed set the two maxima agree. -/
private theorem fixed_seed (G : SimpleGraph V) (S : Set V) (hS : S.Nonempty) (m : ℕ) :
    IsGreatest {r | ∃ O : Set V, floodRounds G O S = r} (m : ℕ∞) ↔
    IsGreatest {k : ℕ | ∃ f : pathGraph (k + 1) ↪g G, f 0 ∈ S ∧ ∀ i, i ≠ 0 → f i ∉ S} m := by
  have hr := rounds_iff_path G S hS
  refine and_congr (hr m) ⟨fun h k hk => ?_, ?_⟩
  · exact_mod_cast h ((hr k).2 hk)
  · rintro h _ ⟨O, rfl⟩
    by_cases ht : floodRounds G O S = ⊤
    · exact absurd (h (paths_of_top ht m)) (Nat.not_succ_le_self m)
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
      rw [← hn]
      exact_mod_cast h ((hr n).1 ⟨O, hn.symm⟩)

/-- When the seed varies the maxima agree as well. -/
private theorem all_seeds [Nonempty V] (G : SimpleGraph V) (m : ℕ) :
    (IsGreatest {r | ∃ O S : Set V, floodRounds G O S = r} (m : ℕ∞) ↔
      IsGreatest {k : ℕ | Nonempty (pathGraph (k + 1) ↪g G)} m) ∧
    (IsGreatest {r | ∃ (O : Set V) (s : V), floodRounds G O {s} = r} (m : ℕ∞) ↔
      IsGreatest {k : ℕ | Nonempty (pathGraph (k + 1) ↪g G)} m) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsingle : ∀ k : ℕ, (∃ (O : Set V) (s : V), floodRounds G O {s} = k) ↔
      Nonempty (pathGraph (k + 1) ↪g G) := fun k => by
    constructor
    · rintro ⟨O, s, h⟩
      obtain ⟨f, -⟩ := (rounds_iff_path G {s} ⟨s, rfl⟩ k).1 ⟨O, h⟩
      exact ⟨f⟩
    · rintro ⟨f⟩
      exact ⟨_, f 0, rounds_range f rfl fun i hi h => hi (f.injective h)⟩
  have hall : ∀ k : ℕ, (∃ O S : Set V, floodRounds G O S = k) ↔
      Nonempty (pathGraph (k + 1) ↪g G) := fun k => by
    refine ⟨?_, fun h => let ⟨O, s, h⟩ := (hsingle k).2 h; ⟨O, {s}, h⟩⟩
    rintro ⟨O, S, h⟩
    cases k with
    | zero => exact ⟨singleVertex G v₀⟩
    | succ k =>
      obtain ⟨v, hv⟩ := exists_dist_eq_rounds h
      obtain ⟨f, -⟩ := exists_induced_path hv
      exact ⟨f⟩
  have hub : ∀ O S : Set V, m ∈ upperBounds {k : ℕ | Nonempty (pathGraph (k + 1) ↪g G)} →
      floodRounds G O S ≤ m := fun O S h => by
    by_cases ht : floodRounds G O S = ⊤
    · obtain ⟨f, -⟩ := paths_of_top ht m
      exact absurd (h ⟨f⟩) (Nat.not_succ_le_self m)
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
      rw [← hn]
      exact_mod_cast h ((hall n).1 ⟨O, S, hn.symm⟩)
  refine ⟨and_congr (hall m) ⟨fun h k hk => ?_, ?_⟩, and_congr (hsingle m) ⟨fun h k hk => ?_, ?_⟩⟩
  · exact_mod_cast h ((hall k).2 hk)
  · rintro h _ ⟨O, S, rfl⟩
    exact hub O S h
  · exact_mod_cast h ((hsingle k).2 hk)
  · rintro h _ ⟨O, s, rfl⟩
    exact hub O {s} h

/-- **The slowest floods are the longest induced paths.** For a nonempty seed set `S`, the
finite numbers of rounds that occur as the open set `O` varies are exactly the numbers `k` of
edges of the induced paths of `G` that start in `S` and avoid `S` afterwards. A natural number is
the maximum of the round numbers over `O` exactly when it is the largest such `k`. In the same
sense the maximum over all `O` and all `S`, or all one-vertex `S`, is the length of a longest
induced path of `G`. These maxima exist when the graph is finite. -/
theorem max_flood_rounds_eq_longest_induced_path (G : SimpleGraph V) :
    (∀ S : Set V, S.Nonempty → ∀ k : ℕ, (∃ O : Set V, floodRounds G O S = k) ↔
      ∃ f : pathGraph (k + 1) ↪g G, f 0 ∈ S ∧ ∀ i, i ≠ 0 → f i ∉ S) ∧
    (∀ S : Set V, S.Nonempty → ∀ m : ℕ,
      IsGreatest {r | ∃ O : Set V, floodRounds G O S = r} (m : ℕ∞) ↔
      IsGreatest {k : ℕ | ∃ f : pathGraph (k + 1) ↪g G, f 0 ∈ S ∧ ∀ i, i ≠ 0 → f i ∉ S} m) ∧
    (Nonempty V → ∀ m : ℕ,
      (IsGreatest {r | ∃ O S : Set V, floodRounds G O S = r} (m : ℕ∞) ↔
        IsGreatest {k : ℕ | Nonempty (pathGraph (k + 1) ↪g G)} m) ∧
      (IsGreatest {r | ∃ (O : Set V) (s : V), floodRounds G O {s} = r} (m : ℕ∞) ↔
        IsGreatest {k : ℕ | Nonempty (pathGraph (k + 1) ↪g G)} m)) ∧
    (Finite V →
      (∀ S : Set V, S.Nonempty → ∃ m : ℕ, IsGreatest
        {k : ℕ | ∃ f : pathGraph (k + 1) ↪g G, f 0 ∈ S ∧ ∀ i, i ≠ 0 → f i ∉ S} m) ∧
      (Nonempty V → ∃ m : ℕ, IsGreatest {k : ℕ | Nonempty (pathGraph (k + 1) ↪g G)} m)) := by
  refine ⟨rounds_iff_path G, fixed_seed G, fun _ => all_seeds G, fun _ => ⟨?_, fun ⟨v⟩ => ?_⟩⟩
  · rintro S ⟨s, hs⟩
    exact exists_greatest (G := G) ⟨0, singleVertex G s, hs,
      fun i hi => absurd (Subsingleton.elim (α := Fin 1) i 0) hi⟩ fun _ ⟨f, _⟩ => ⟨f⟩
  · exact exists_greatest (G := G) ⟨0, ⟨singleVertex G v⟩⟩ fun _ h => h

end D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath
