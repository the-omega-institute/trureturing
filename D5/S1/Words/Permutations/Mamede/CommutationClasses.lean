/- GID: D5/S1/Words/Permutations/Mamede/CommutationClasses
   generality: G
   mirror-B: D5/B/S1/Words/Permutations/Mamede/CommutationClasses
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Singleton commutation classes are represented by consecutive reduced words. -/

import D5.S1.Words.Permutations.MamedeAdjacentWords

/-! The quotient by commuting adjacent factors and its singleton classes. -/

namespace D5.S1.Words.Permutations.Mamede.CommutationClasses

open MamedeAdjacentWords

/-- All shortest valid adjacent-swap words for the given permutation. -/
abbrev ReducedWords (n : Nat) (σ : Equiv.Perm (Fin (n + 1))) :=
  {w : List Nat // reducedWord n w ∧ wordProduct n w = σ}

/-- One move interchanges neighboring generators at distance greater than one. -/
def commutationStep {n : Nat} {σ : Equiv.Perm (Fin (n + 1))}
    (u v : ReducedWords n σ) : Prop :=
  ∃ p q i j, u.val = p ++ i :: j :: q ∧ v.val = p ++ j :: i :: q ∧
    (i + 1 < j ∨ j + 1 < i)

/-- Commutation classes are the equivalence closure of the elementary moves. -/
abbrev ClassQuotient (n : Nat) (σ : Equiv.Perm (Fin (n + 1))) :=
  Quot (@commutationStep n σ)

/-- Each selected class has exactly one reduced representative. -/
abbrev SingletonClasses (n : Nat) (σ : Equiv.Perm (Fin (n + 1))) :=
  {c : ClassQuotient n σ //
    Nat.card {w : ReducedWords n σ // Quot.mk (@commutationStep n σ) w = c} = 1}

private theorem adjacent_position (n k : Nat) :
    adjacent n k = Equiv.swap (position n k) (position n (k + 1)) := by
  simp [adjacent, position]

private theorem position_injective {n a b : Nat}
    (ha : 1 ≤ a ∧ a ≤ n + 1) (hb : 1 ≤ b ∧ b ≤ n + 1)
    (he : position n a = position n b) : a = b := by
  have eq := congrArg Fin.val he
  have ha' : a - 1 < n + 1 := by omega
  have hb' : b - 1 < n + 1 := by omega
  simp [position, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at eq
  omega

private theorem distant_commute (n i j : Nat)
    (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n) (h : i + 1 < j ∨ j + 1 < i) :
    Commute (adjacent n i) (adjacent n j) := by
  simp only [adjacent_position]
  apply Equiv.Perm.Disjoint.commute
  apply Equiv.Perm.disjoint_swap_swap
  have hne {a b : Nat} (ha : 1 ≤ a ∧ a ≤ n + 1) (hb : 1 ≤ b ∧ b ≤ n + 1)
      (hn : a ≠ b) : position n a ≠ position n b := fun he =>
    hn (position_injective ha hb he)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  repeat' first | constructor | apply hne <;> omega
  trivial

private theorem consecutive_iff_chain (w : List Nat) :
    consecutive w ↔ w.IsChain (fun i j => i + 1 = j ∨ j + 1 = i) := by
  induction w using List.twoStepInduction with
  | nil => simp [consecutive]
  | singleton k => simp [consecutive]
  | cons_cons i j q _ ih => simp only [consecutive, List.isChain_cons_cons, ← ih j]

private theorem no_equal_neighbors {n : Nat} (p q : List Nat) (i j : Nat)
    (hr : reducedWord n (p ++ i :: j :: q)) : i ≠ j := by
  rintro rfl
  have hv : validWord n (p ++ q) := by
    intro k hk
    exact hr.1 k (by simpa using (show k ∈ p ∨ k = i ∨ k ∈ q by
      rcases List.mem_append.mp hk with hp | hq
      · exact Or.inl hp
      · exact Or.inr (Or.inr hq)))
  have he : wordProduct n (p ++ q) = wordProduct n (p ++ i :: i :: q) := by
    simp only [wordProduct, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    congr 1
    rw [← mul_assoc, show adjacent n i * adjacent n i = 1 by simp [adjacent], one_mul]
  have h := hr.2 (p ++ q) hv he
  simp at h

private theorem no_step {n : Nat} {σ : Equiv.Perm (Fin (n + 1))}
    {u v : ReducedWords n σ} (hc : consecutive u.val)
    (h : commutationStep u v) : False := by
  obtain ⟨p, q, i, j, he, _, hd⟩ := h
  have hchain := (consecutive_iff_chain _).mp hc
  have hs := List.isChain_iff_forall_rel_of_append_cons_cons.mp hchain he
  omega

private theorem step_symm {n : Nat} {σ : Equiv.Perm (Fin (n + 1))}
    {u v : ReducedWords n σ} (h : commutationStep u v) : commutationStep v u := by
  obtain ⟨p, q, i, j, hu, hv, hd⟩ := h
  exact ⟨p, q, j, i, hv, hu, hd.symm⟩

private theorem isolated_class {n : Nat} {σ : Equiv.Perm (Fin (n + 1))}
    {u v : ReducedWords n σ} (h : Relation.EqvGen (@commutationStep n σ) u v) :
    (consecutive u.val → u = v) ∧ (consecutive v.val → v = u) := by
  induction h with
  | rel u v h => exact ⟨fun hu => (no_step hu h).elim, fun hv => (no_step hv (step_symm h)).elim⟩
  | refl => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    exact ⟨fun hu => (ih1.1 hu).trans (ih2.1 (ih1.1 hu ▸ hu)),
      fun hw => (ih2.2 hw).trans (ih1.2 (ih2.2 hw ▸ hw))⟩

private theorem nonconsecutive_has_step {n : Nat} {σ : Equiv.Perm (Fin (n + 1))}
    (u : ReducedWords n σ) (hc : ¬ consecutive u.val) :
    ∃ v : ReducedWords n σ, v ≠ u ∧ commutationStep u v := by
  rw [consecutive_iff_chain, List.isChain_iff_forall_rel_of_append_cons_cons] at hc
  push Not at hc
  obtain ⟨i, j, p, q, hu, h₁, h₂⟩ := hc
  have hr := u.property.1
  rw [hu] at hr
  have hij := no_equal_neighbors p q i j hr
  have hd : i + 1 < j ∨ j + 1 < i := by omega
  let w := p ++ j :: i :: q
  have hv : validWord n w := by
    intro k hk
    exact hr.1 k (by dsimp [w] at hk; simp only [List.mem_append, List.mem_cons] at hk ⊢; tauto)
  have hi := hr.1 i (by simp)
  have hj := hr.1 j (by simp)
  have hprod : wordProduct n w = wordProduct n u.val := by
    rw [hu]
    simp only [w, wordProduct, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    congr 1
    simp only [← mul_assoc, (distant_commute n i j hi hj hd).eq]
  have hred : reducedWord n w := by
    refine ⟨hv, ?_⟩
    intro t ht he
    have hl := u.property.1.2 t ht (he.trans hprod)
    simpa [w, hu, Nat.add_assoc] using hl
  let v : ReducedWords n σ := ⟨w, hred, hprod.trans u.property.2⟩
  refine ⟨v, ?_, ⟨p, q, i, j, hu, rfl, hd⟩⟩
  intro he
  have he' := congrArg Subtype.val he
  change p ++ j :: i :: q = u.val at he'
  rw [hu] at he'
  exact hij (List.cons.inj (List.append_cancel_left he')).1.symm

private theorem singleton_class_iff {n : Nat} {σ : Equiv.Perm (Fin (n + 1))}
    (u : ReducedWords n σ) :
    Nat.card {v : ReducedWords n σ // Quot.mk (@commutationStep n σ) v =
      Quot.mk (@commutationStep n σ) u} = 1 ↔ consecutive u.val := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs, _⟩
    by_contra hn
    obtain ⟨v, hv, he⟩ := nonconsecutive_has_step u hn
    exact hv (congrArg Subtype.val (hs.elim
      ⟨v, (Quot.sound he).symm⟩ ⟨u, rfl⟩))
  · intro hc
    refine ⟨⟨?_⟩, ⟨⟨u, rfl⟩⟩⟩
    have unique (v : ReducedWords n σ)
        (h : Quot.mk (@commutationStep n σ) v = Quot.mk (@commutationStep n σ) u) : v = u :=
      ((isolated_class (Quot.eqvGen_exact h)).2 hc).symm
    intro a b
    exact Subtype.ext ((unique a.val a.property).trans (unique b.val b.property).symm)

/-- Map a consecutive reduced word to its class. Each singleton class has
exactly one preimage. -/
noncomputable def singletonClassEquiv (n : Nat) (σ : Equiv.Perm (Fin (n + 1))) :
    {w : List Nat // singletonWord n σ w} ≃ SingletonClasses n σ := by
  let r (w : {w : List Nat // singletonWord n σ w}) : ReducedWords n σ :=
    ⟨w.val, w.property.1, w.property.2.2⟩
  let f (w : {w : List Nat // singletonWord n σ w}) : SingletonClasses n σ :=
    ⟨Quot.mk _ (r w), (singleton_class_iff (r w)).mpr w.property.2.1⟩
  apply Equiv.ofBijective f
  constructor
  · intro w v he
    have hq : Quot.mk (@commutationStep n σ) (r w) = Quot.mk _ (r v) :=
      congrArg Subtype.val he
    exact Subtype.ext (congrArg (fun a : ReducedWords n σ => a.val)
      ((isolated_class (Quot.eqvGen_exact hq)).1 w.property.2.1))
  · rintro ⟨c, hc⟩
    obtain ⟨u, rfl⟩ := Quot.exists_rep c
    exact ⟨⟨u.val, u.property.1, (singleton_class_iff u).mp hc, u.property.2⟩, rfl⟩

private def encodeReduced {n : Nat} {σ : Equiv.Perm (Fin (n + 1))}
    (w : ReducedWords n σ) : List (Fin (n + 1)) :=
  w.val.pmap (fun k hk => ⟨k, hk⟩) (fun k hk => Nat.lt_succ_of_le (w.property.1.1 k hk).2)

private theorem decode_encode {n : Nat} {σ : Equiv.Perm (Fin (n + 1))}
    (w : ReducedWords n σ) : (encodeReduced w).map Fin.val = w.val := by
  simp [encodeReduced, List.map_pmap, List.pmap_eq_map]

instance finiteReducedWords (n : Nat) (σ : Equiv.Perm (Fin (n + 1))) :
    Finite (ReducedWords n σ) := by
  classical
  by_cases h : Nonempty (ReducedWords n σ)
  · let u := h.some
    have sameLength (w : ReducedWords n σ) : w.val.length = u.val.length := by
      have hv := w.property.2.trans u.property.2.symm
      exact Nat.le_antisymm (w.property.1.2 _ u.property.1.1 hv.symm)
        (u.property.1.2 _ w.property.1.1 hv)
    let f (w : ReducedWords n σ) : List.Vector (Fin (n + 1)) u.val.length :=
      ⟨encodeReduced w, by rw [encodeReduced, List.length_pmap, sameLength]⟩
    apply Finite.of_injective f
    intro a b he
    have hs := congrArg (fun v : List.Vector (Fin (n + 1)) u.val.length =>
      v.val.map Fin.val) he
    exact Subtype.ext (by simpa only [f, decode_encode] using hs)
  · letI : IsEmpty (ReducedWords n σ) := not_nonempty_iff.mp h
    infer_instance

instance finiteSingletonClasses (n : Nat) (σ : Equiv.Perm (Fin (n + 1))) :
    Finite (SingletonClasses n σ) := by
  haveI : Finite (ClassQuotient n σ) := Finite.of_surjective (Quot.mk _)
    (fun c => Quot.exists_rep c)
  infer_instance

end D5.S1.Words.Permutations.Mamede.CommutationClasses
