/- GID: D5/S3/StatisticalMechanics/KisrhombilleTypedCoordination
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/KisrhombilleTypedCoordination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted pair-reversal symmetry for typed shells and balls in the triangular-lattice inclusion graph. -/

import D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination

/-! Type-resolved coordination for the triangular-lattice simplex-inclusion graph. -/

namespace D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination

open KisrhombilleFaceCoordination (Simplex support graph)
open scoped BigOperators

/-- The three simplex classes, in vertex, edge and face order. -/
def simplexClass (t : Fin 6) : Fin 3 :=
  if t = 0 then 0 else if t.val < 4 then 1 else 2

/-- Number of tags in each class at an anchor. -/
def multiplicity : Fin 3 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 2

/-- The origin vertex, horizontal edge and upward face. -/
def root : Fin 3 → Simplex
  | 0 => KisrhombilleVertexCoordination.root
  | 1 => (1, 0, 0)
  | 2 => KisrhombilleFaceCoordination.root

/-- Number of simplices of class `Y` at distance `n` from `s`. -/
noncomputable def shell (s : Simplex) (n : ℕ) (Y : Fin 3) : ℕ :=
  Set.ncard {t | simplexClass t.1 = Y ∧ graph.dist s t = n}

/-- Number of simplices of class `Y` at distance at most `n` from `s`. -/
noncomputable def ball (s : Simplex) (n : ℕ) (Y : Fin 3) : ℕ :=
  Set.ncard {t | simplexClass t.1 = Y ∧ graph.dist s t ≤ n}

private def translate (z : ℤ × ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1 + z.1, p.2 + z.2)
  invFun p := (p.1 - z.1, p.2 - z.2)
  left_inv p := by simp
  right_inv p := by simp

private def supportIso (e : Simplex ≃ Simplex) (f : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (h : ∀ s, support (e s) = (support s).map f.toEmbedding) : graph ≃g graph where
  toEquiv := e
  map_rel_iff' := by
    intro s t
    change (e s ≠ e t ∧ _) ↔ (s ≠ t ∧ _)
    simp only [h, Finset.map_subset_map, ne_eq, e.apply_eq_iff_eq]

private def translationIso (z : ℤ × ℤ) : graph ≃g graph :=
  supportIso ((Equiv.refl _).prodCongr (translate z)) (translate z) (by
    rintro ⟨t, i, j⟩
    fin_cases t <;>
      simp [support, translate, Finset.map_insert, Finset.map_singleton, add_right_comm])

private def turn : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (-p.2, p.1 + p.2)
  invFun p := (p.1 + p.2, -p.1)
  left_inv p := by simp
  right_inv p := by simp

private def turnTag : Fin 6 ≃ Fin 6 where
  toFun := ![0, 2, 3, 1, 5, 4]
  invFun := ![0, 3, 1, 2, 5, 4]
  left_inv := by decide
  right_inv := by decide

private def turnShift : Fin 6 → ℤ × ℤ :=
  ![(0, 0), (0, 0), (-1, 0), (-1, 1), (-1, 0), (-1, 1)]

private def turning : Simplex ≃ Simplex where
  toFun s := (turnTag s.1, translate (turnShift s.1) (turn s.2))
  invFun s := (turnTag.symm s.1, turn.symm ((translate (turnShift (turnTag.symm s.1))).symm s.2))
  left_inv s := by simp
  right_inv s := by simp

private def turningIso : graph ≃g graph :=
  supportIso turning turn (by
    rintro ⟨t, i, j⟩
    ext ⟨p, q⟩
    fin_cases t
    all_goals
      simp only [turning, turnTag, turnShift, turn, translate, Equiv.coe_fn_mk]
      dsimp [support, Equiv.toEmbedding]
      simp only [Finset.map_insert, Finset.map_singleton, Finset.mem_insert,
        Finset.mem_singleton, Function.Embedding.coeFn_mk, Prod.mk.injEq]
      omega)

private lemma turning_class (s : Simplex) :
    simplexClass (turningIso s).1 = simplexClass s.1 :=
  (by decide : ∀ t, simplexClass (turnTag t) = simplexClass t) s.1

private lemma equivalent_roots (s : Simplex) :
    ∃ e : graph ≃g graph, (∀ t, simplexClass (e t).1 = simplexClass t.1) ∧
      e (root (simplexClass s.1)) = s := by
  rcases s with ⟨t, i, j⟩
  have h (e : graph ≃g graph) (p q : ℤ)
      (hc : ∀ u, simplexClass (e u).1 = simplexClass u.1)
      (hr : e (root (simplexClass t)) = (t, p, q)) :
      ∃ f : graph ≃g graph, (∀ u, simplexClass (f u).1 = simplexClass u.1) ∧
        f (root (simplexClass t)) = (t, i, j) := by
    refine ⟨e.trans (translationIso (i - p, j - q)), hc, ?_⟩
    change translationIso (i - p, j - q) (e (root (simplexClass t))) = _
    rw [hr]
    change (t, p + (i - p), q + (j - q)) = _
    simp
  fin_cases t
  · exact h (.refl (G := graph)) 0 0 (fun _ => rfl) rfl
  · exact h (.refl (G := graph)) 0 0 (fun _ => rfl) rfl
  · exact h turningIso 0 0 turning_class rfl
  · exact h (turningIso.trans turningIso) (-1) 0
      (fun u => (turning_class (turningIso u)).trans (turning_class u)) rfl
  · exact h (.refl (G := graph)) 0 0 (fun _ => rfl) rfl
  · exact h turningIso (-1) 0 turning_class rfl

private lemma connected : graph.Connected := by
  have hr (s : Simplex) : graph.Reachable KisrhombilleVertexCoordination.root s := by
    by_contra h
    have hd := SimpleGraph.dist_eq_zero_of_not_reachable h
    change KisrhombilleVertexCoordination.distance s = 0 at hd
    rw [KisrhombilleVertexCoordination.distance_formula] at hd
    have hb : KisrhombilleVertexCoordination.score s ≤ 0 := by omega
    have hs : s = KisrhombilleVertexCoordination.root := by
      rcases s with ⟨t, i, j⟩
      fin_cases t
      · change max |2 * i + 0| (max |2 * j + 0| |2 * (i + j) + 0|) ≤ 0 at hb
        rw [max_le_iff, max_le_iff, abs_le, abs_le, abs_le] at hb
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst i
        subst j
        rfl
      · change max |2 * i + 1| _ ≤ 0 at hb
        have hi := (max_le_iff.mp hb).1
        rw [abs_le] at hi
        omega
      · change max _ (max |2 * j + 1| _) ≤ 0 at hb
        have hj := (max_le_iff.mp (max_le_iff.mp hb).2).1
        rw [abs_le] at hj
        omega
      all_goals
        change max |2 * i + 1| _ ≤ 0 at hb
        have hi := (max_le_iff.mp hb).1
        rw [abs_le] at hi
        omega
    exact h (hs ▸ SimpleGraph.Reachable.rfl)
  exact ⟨fun s t => (hr s).symm.trans (hr t)⟩

private lemma iso_dist (e : graph ≃g graph) (s t : Simplex) :
    graph.dist (e s) (e t) = graph.dist s t := by
  have le_map (f : graph ≃g graph) (u v : Simplex) :
      graph.dist (f u) (f v) ≤ graph.dist u v := by
    obtain ⟨w, hw⟩ := connected.exists_walk_length_eq_dist u v
    have h := graph.dist_le (w.map f.toHom)
    rw [SimpleGraph.Walk.length_map, hw] at h
    exact h
  exact le_antisymm (le_map e s t) (by simpa using le_map e.symm (e s) (e t))

private abbrev anchored (t : Fin 6) : Simplex := (t, 0, 0)

private lemma anchored_reverse (t u : Fin 6) (i j : ℤ) :
    graph.dist (anchored u) (t, -i, -j) = graph.dist (anchored t) (u, i, j) := by
  rw [SimpleGraph.dist_comm]
  simpa [translationIso, supportIso, anchored, translate] using
    (iso_dist (translationIso (-i, -j)) (anchored t) (u, i, j))

private lemma finite_ball (s : Simplex) (n : ℕ) :
    {u : Simplex | graph.dist s u ≤ n}.Finite := by
  let r := KisrhombilleFaceCoordination.root
  let N := graph.dist r s + n
  have h : (⋃ k : Fin (N + 1), {u : Simplex | graph.dist r u = k.val}).Finite :=
    Set.finite_iUnion fun k => KisrhombilleFaceCoordination.shell_finite k.val
  apply h.subset
  intro u hu
  have hb : graph.dist r u ≤ N :=
    (connected.dist_triangle (u := r) (v := s) (w := u)).trans
      (Nat.add_le_add_left hu _)
  exact Set.mem_iUnion.mpr ⟨⟨graph.dist r u, Nat.lt_succ_of_le hb⟩, rfl⟩

private noncomputable def count (P : ℕ → Prop) (s : Simplex) (Y : Fin 3) : ℕ :=
  Set.ncard {t | simplexClass t.1 = Y ∧ P (graph.dist s t)}

private lemma count_at_root (P : ℕ → Prop) (s : Simplex) (Y : Fin 3) :
    count P s Y = count P (root (simplexClass s.1)) Y := by
  obtain ⟨e, hc, hr⟩ := equivalent_roots s
  unfold count
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (e.toEquiv.subtypeEquiv (fun t => by
    change (_ ∧ _) ↔ (simplexClass (e t).1 = Y ∧ P (graph.dist s (e t)))
    rw [hc, ← iso_dist e (root (simplexClass s.1)) t, hr]))).symm

private abbrev Tags (X : Fin 3) := {t : Fin 6 // simplexClass t = X}

private lemma tag_card (X : Fin 3) : Fintype.card (Tags X) = multiplicity X := by
  fin_cases X <;> decide

private abbrev Pairs (P : ℕ → Prop) (X Y : Fin 3) :=
  Σ t : Tags X, {u : Simplex // simplexClass u.1 = Y ∧ P (graph.dist (anchored t) u)}

private def reversePair (P : ℕ → Prop) (X Y : Fin 3) (s : Pairs P X Y) :
    Pairs P Y X :=
  ⟨⟨s.2.val.1, s.2.property.1⟩,
    ⟨(s.1, -s.2.val.2.1, -s.2.val.2.2), s.1.property,
      (anchored_reverse _ _ _ _).symm ▸ s.2.property.2⟩⟩

private def reversePairs (P : ℕ → Prop) (X Y : Fin 3) : Pairs P X Y ≃ Pairs P Y X where
  toFun := reversePair P X Y
  invFun := reversePair P Y X
  left_inv := by rintro ⟨⟨t, ht⟩, ⟨⟨u, i, j⟩, hu⟩⟩; simp [reversePair]
  right_inv := by rintro ⟨⟨t, ht⟩, ⟨⟨u, i, j⟩, hu⟩⟩; simp [reversePair]

private lemma pairs_card (P : ℕ → Prop) (n : ℕ) (hn : ∀ d, P d → d ≤ n) (X Y : Fin 3) :
    Nat.card (Pairs P X Y) = multiplicity X * count P (root X) Y := by
  have (t : Tags X) :
      Finite {u : Simplex // simplexClass u.1 = Y ∧ P (graph.dist (anchored t) u)} :=
    ((finite_ball (anchored t) n).subset
      (show {u | simplexClass u.1 = Y ∧ P (graph.dist (anchored t) u)} ⊆
        {u | graph.dist (anchored t) u ≤ n} from fun _ hu => hn _ hu.2)).to_subtype
  rw [Nat.card_sigma]
  have hc (t : Tags X) :
      Nat.card {u : Simplex // simplexClass u.1 = Y ∧ P (graph.dist (anchored t) u)} =
        count P (root X) Y := by
    change count P (anchored t) Y = _
    rw [count_at_root, show simplexClass (anchored t).1 = X from t.property]
  simp [hc, tag_card]

private lemma weighted_count (P : ℕ → Prop) (n : ℕ) (hn : ∀ d, P d → d ≤ n)
    (s t : Simplex) :
    multiplicity (simplexClass s.1) * count P s (simplexClass t.1) =
      multiplicity (simplexClass t.1) * count P t (simplexClass s.1) := by
  rw [count_at_root P s, count_at_root P t, ← pairs_card P n hn, ← pairs_card P n hn]
  exact Nat.card_congr (reversePairs P _ _)

/-- Weighted symmetry holds for shells of any radius, with arbitrary choices of roots. -/
theorem weighted_shell (n : ℕ) (s t : Simplex) :
    multiplicity (simplexClass s.1) * shell s n (simplexClass t.1) =
      multiplicity (simplexClass t.1) * shell t n (simplexClass s.1) :=
  weighted_count (· = n) n (fun _ h => h.le) s t

/-- Weighted symmetry holds for closed balls of any radius, with arbitrary choices of roots. -/
theorem weighted_ball (n : ℕ) (s t : Simplex) :
    multiplicity (simplexClass s.1) * ball s n (simplexClass t.1) =
      multiplicity (simplexClass t.1) * ball t n (simplexClass s.1) :=
  weighted_count (· ≤ n) n (fun _ h => h) s t

private lemma shell_zero (s : Simplex) (Y : Fin 3) :
    shell s 0 Y = if simplexClass s.1 = Y then 1 else 0 := by
  by_cases h : simplexClass s.1 = Y
  · have he : {t | simplexClass t.1 = Y ∧ graph.dist s t = 0} = {s} := by
      ext t
      simp [connected.dist_eq_zero_iff, eq_comm (a := s)]
      exact fun ht => ht ▸ h
    rw [shell, he, Set.ncard_singleton, ite_eq_left h]
  · have he : {t | simplexClass t.1 = Y ∧ graph.dist s t = 0} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        connected.dist_eq_zero_iff]
      rintro ⟨ht, rfl⟩
      exact h ht
    rw [shell, he, Set.ncard_empty, ite_eq_right h]

private lemma root_class (X : Fin 3) : simplexClass (root X).1 = X :=
  (by decide : ∀ X, simplexClass (root X).1 = X) X

private abbrev window : Finset Simplex :=
  (Finset.univ : Finset (Fin 6)) ×ˢ (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1)

private lemma adj_in_window {X : Fin 3} {t : Simplex} (h : graph.Adj (root X) t) :
    t ∈ window := by
  rcases t with ⟨u, i, j⟩
  fin_cases X <;> fin_cases u
  all_goals
    change _ ∧ (support _ ⊆ support _ ∨ support _ ⊆ support _) at h
    simp only [root, KisrhombilleVertexCoordination.root, KisrhombilleFaceCoordination.root,
      support, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    simp only [window, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
    omega

private def neighbors (X Y : Fin 3) : Finset Simplex :=
  window.filter fun t => simplexClass t.1 = Y ∧ root X ≠ t ∧
    (support (root X) ⊆ support t ∨ support t ⊆ support (root X))

private lemma shell_one_eq_card (X Y : Fin 3) :
    shell (root X) 1 Y = (neighbors X Y).card := by
  have h : {t | simplexClass t.1 = Y ∧ graph.dist (root X) t = 1} =
      (neighbors X Y : Set Simplex) := by
    ext t
    simp only [neighbors, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      SimpleGraph.dist_eq_one_iff_adj]
    exact ⟨fun ht => ⟨adj_in_window ht.2, ht⟩, And.right⟩
  rw [shell, h, Set.ncard_coe_finset]

/-- Rows and columns of the radius-one shell matrix are ordered vertex, edge, face. -/
def shellOneMatrix : Fin 3 → Fin 3 → ℕ :=
  ![![0, 6, 6], ![2, 0, 2], ![3, 3, 0]]

/-- Radius zero includes precisely the root, and radius one counts the incident simplices. -/
theorem initial_shells (X Y : Fin 3) :
    shell (root X) 0 Y = (if X = Y then 1 else 0) ∧
      shell (root X) 1 Y = shellOneMatrix X Y := by
  constructor
  · rw [shell_zero, root_class]
  · rw [shell_one_eq_card]
    fin_cases X <;> fin_cases Y <;> decide

private lemma ball_zero (s : Simplex) (Y : Fin 3) :
    ball s 0 Y = shell s 0 Y := by
  simp only [ball, shell, Nat.le_zero]

private lemma ball_one (s : Simplex) (Y : Fin 3) :
    ball s 1 Y = shell s 0 Y + shell s 1 Y := by
  let A : Set Simplex := {t | simplexClass t.1 = Y ∧ graph.dist s t = 0}
  let B : Set Simplex := {t | simplexClass t.1 = Y ∧ graph.dist s t = 1}
  have h : {t | simplexClass t.1 = Y ∧ graph.dist s t ≤ 1} = A ∪ B := by
    ext t
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_union]
    omega
  have hd : Disjoint A B := by
    refine Set.disjoint_left.mpr fun t ha hb => ?_
    exact Nat.zero_ne_one (ha.2.symm.trans hb.2)
  have hA : A.Finite := (finite_ball s 1).subset fun _ ht => ht.2.le.trans (Nat.zero_le 1)
  have hB : B.Finite := (finite_ball s 1).subset fun _ ht => ht.2.le
  exact (congrArg Set.ncard h).trans (Set.ncard_union_eq hd hA hB)

example (X Y : Fin 3) :
    ball (root X) 0 Y = (if X = Y then 1 else 0) ∧
      ball (root X) 1 Y = (if X = Y then 1 else 0) + shellOneMatrix X Y := by
  rw [ball_zero, ball_one, (initial_shells X Y).1, (initial_shells X Y).2]
  simp

end D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination
