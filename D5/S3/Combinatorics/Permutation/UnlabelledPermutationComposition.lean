/- GID: D5/S3/Combinatorics/Permutation/UnlabelledPermutationComposition
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/UnlabelledPermutationComposition
   mirror-E: none(waiver:noncomputable-permutation-decoder)
   anchors: [D5/S3/ConceptDynamics/Restoration/TargetRecoveryCriterion.target_recovery_criterion]
   utility: none
   digest: Overlap determines recovery from two encoded permutation graphs. -/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic
import D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutation.UnlabelledPermutationComposition

open Function

variable {I K V : Type*} [Fintype I]

private def table (a : I → K) (c : I → V) (A : Equiv.Perm I) : Multiset (K × V) :=
  Finset.univ.val.map fun i => (a i, c (A i))

/-- Encoded entries of both graphs with multiplicities and without origin labels. -/
def observe (a b : I → K) (c d : I → V) (p : Equiv.Perm I × Equiv.Perm I) :
    Multiset (K × V) :=
  table a c p.1 + table b d p.2

private theorem mem_table {a : I → K} {c : I → V} {A : Equiv.Perm I} {e : K × V} :
    e ∈ table a c A ↔ ∃ i, (a i, c (A i)) = e := by
  simp [table, Multiset.mem_map]

private theorem table_injective {a : I → K} {c : I → V}
    (ha : Injective a) (hc : Injective c) : Injective (table a c) := by
  intro A A' h
  apply Equiv.ext
  intro i
  have hmem : (a i, c (A i)) ∈ table a c A := mem_table.mpr ⟨i, rfl⟩
  rw [h] at hmem
  obtain ⟨j, hcell⟩ := mem_table.mp hmem
  have hj : j = i := ha (congrArg Prod.fst hcell)
  subst j
  exact (hc (congrArg Prod.snd hcell)).symm

private theorem table_preswap [DecidableEq I] {a : I → K} {c : I → V}
    (A : Equiv.Perm I) {x y : I} (h : a x = a y) :
    table a c ((Equiv.swap x y).trans A) = table a c A := by
  classical
  unfold table
  calc
    _ = (Finset.univ.val.map (Equiv.swap x y)).map (fun i => (a i, c (A i))) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro i _
      simp only [Equiv.trans_apply, comp_apply]
      congr 1
      exact (Equiv.apply_swap_eq_self h i).symm
    _ = _ := by rw [Multiset.map_univ_val_equiv]

private theorem table_postswap [DecidableEq I] {a : I → K} {c : I → V}
    (A : Equiv.Perm I) {x y : I} (h : c x = c y) :
    table a c (A.trans (Equiv.swap x y)) = table a c A := by
  classical
  unfold table
  apply Multiset.map_congr rfl
  intro i _
  simp only [Equiv.trans_apply]
  congr 1
  exact Equiv.apply_swap_eq_self h (A i)

private theorem changed_row {a b : I → K} {c d : I → V}
    {A B A' B' : Equiv.Perm I} (ha : Injective a) (hc : Injective c)
    (hobs : observe a b c d (A, B) = observe a b c d (A', B')) {i : I}
    (h : A i ≠ A' i) : ∃ j, b j = a i ∧ d (B' j) = c (A i) := by
  have hmem : (a i, c (A i)) ∈ observe a b c d (A, B) :=
    Multiset.mem_add.mpr (Or.inl (mem_table.mpr ⟨i, rfl⟩))
  rw [hobs] at hmem
  rcases Multiset.mem_add.mp hmem with hleft | hright
  · obtain ⟨j, hcell⟩ := mem_table.mp hleft
    have hj : j = i := ha (congrArg Prod.fst hcell)
    subst j
    exact (h (hc (congrArg Prod.snd hcell)).symm).elim
  · obtain ⟨j, hcell⟩ := mem_table.mp hright
    exact ⟨j, congrArg Prod.fst hcell, congrArg Prod.snd hcell⟩

private theorem observe_swap_sides (a b : I → K) (c d : I → V)
    (p : Equiv.Perm I × Equiv.Perm I) : observe b a d c p.swap = observe a b c d p := by
  exact add_comm _ _

private theorem changes_in_overlap {a b : I → K} {c d : I → V}
    {A B A' B' : Equiv.Perm I} (ha : Injective a) (hb : Injective b)
    (hc : Injective c) (hd : Injective d)
    (hobs : observe a b c d (A, B) = observe a b c d (A', B')) :
    (∀ k, c k ∉ Set.range d → (A.symm.trans A') k = k) ∧
      (∀ j, b j ∉ Set.range a → (B'.trans B.symm) j = j) := by
  constructor
  · intro k hk
    by_contra h
    obtain ⟨j, _, hj⟩ := changed_row ha hc hobs (i := A.symm k) (by simpa using Ne.symm h)
    exact hk ⟨B' j, by simpa using hj⟩
  · intro j hj
    by_contra h
    have h' : B j ≠ B' j := by
      intro hEq
      exact h (by simp [Equiv.trans_apply, ← hEq])
    have hs : observe b a d c (B, A) = observe b a d c (B', A') := by
      exact (observe_swap_sides a b c d (A, B)).trans
        (hobs.trans (observe_swap_sides a b c d (A', B')).symm)
    obtain ⟨i, hi, _⟩ := changed_row hb hd hs h'
    exact hj ⟨i, hi⟩

private theorem table_two_rows [DecidableEq I] (a : I → K) (c : I → V)
    (A : Equiv.Perm I) {x y : I} (hne : x ≠ y) :
    table a c A = (a x, c (A x)) ::ₘ (a y, c (A y)) ::ₘ
      (((Finset.univ.erase x).erase y).val.map fun i => (a i, c (A i))) := by
  have hy : y ∈ (Finset.univ : Finset I).erase x :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  conv_lhs =>
    unfold table
    rw [← Multiset.cons_erase (show x ∈ (Finset.univ : Finset I).val from Finset.mem_univ x)]
  simp only [Multiset.map_cons]
  congr 1
  simpa only [Multiset.map_cons, Finset.erase_val] using
    congrArg (Multiset.map fun i => (a i, c (A i))) (Multiset.cons_erase hy).symm

private theorem two_row_exchange [DecidableEq I]
    (a b : I → K) (c d : I → V) (A B : Equiv.Perm I)
    {i i' j j' k k' : I} (hi : i ≠ i') (hj : j ≠ j')
    (hrow : a i = b j) (hrow' : a i' = b j')
    (hA : A i = k) (hA' : A i' = k')
    (hB : d (B j) = c k') (hB' : d (B j') = c k) :
    observe a b c d (A.trans (Equiv.swap k k'), (Equiv.swap j j').trans B) =
      observe a b c d (A, B) := by
  unfold observe
  dsimp only
  rw [table_two_rows a c _ hi, table_two_rows b d _ hj,
      table_two_rows a c A hi, table_two_rows b d B hj]
  have hleft :
      (((Finset.univ.erase i).erase i').val.map
        fun l => (a l, c ((A.trans (Equiv.swap k k')) l))) =
      (((Finset.univ.erase i).erase i').val.map fun l => (a l, c (A l))) := by
    apply Multiset.map_congr rfl
    intro l hl
    have hl' : l ∈ (Finset.univ.erase i).erase i' := hl
    have hn₁ : A l ≠ k := by
      rw [← hA]
      exact A.injective.ne (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl')).1
    have hn₂ : A l ≠ k' := by
      rw [← hA']
      exact A.injective.ne (Finset.mem_erase.mp hl').1
    simp [Equiv.swap_apply_of_ne_of_ne hn₁ hn₂]
  have hright :
      (((Finset.univ.erase j).erase j').val.map
        fun l => (b l, d (((Equiv.swap j j').trans B) l))) =
      (((Finset.univ.erase j).erase j').val.map fun l => (b l, d (B l))) := by
    apply Multiset.map_congr rfl
    intro l hl
    have hl' : l ∈ (Finset.univ.erase j).erase j' := hl
    simp [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl')).1
      (Finset.mem_erase.mp hl').1]
  rw [hleft, hright]
  simp only [Equiv.trans_apply, hA, hA', Equiv.swap_apply_left, Equiv.swap_apply_right,
    hB, hB', hrow, hrow', ← Multiset.singleton_add]
  ac_rfl

omit [Fintype I] in
private theorem extends_two [Finite I] {x y u v : I} (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ A : Equiv.Perm I, A x = u ∧ A y = v := by
  let xy : Bool → I := fun c => if c then y else x
  let uv : Bool → I := fun c => if c then v else u
  have hf : Injective xy := by
    intro a b h
    cases a <;> cases b <;> simp_all [xy, hxy.symm]
  have hg : Injective uv := by
    intro a b h
    cases a <;> cases b <;> simp_all [uv, huv.symm]
  obtain ⟨A, h⟩ := Equiv.Perm.exists_extending_pair xy uv hf hg
  exact ⟨A, h false, h true⟩

private theorem overlap_collision [DecidableEq I]
    (a b : I → K) (c d : I → V) (hb : Injective b) (hc : Injective c)
    {j j' k k' : I} (hj : j ≠ j') (hk : k ≠ k')
    (hj₁ : b j ∈ Set.range a) (hj₂ : b j' ∈ Set.range a)
    (hk₁ : c k ∈ Set.range d) (hk₂ : c k' ∈ Set.range d) :
    ∃ A B : Equiv.Perm I,
      observe a b c d (A.trans (Equiv.swap k k'), (Equiv.swap j j').trans B) =
        observe a b c d (A, B) := by
  obtain ⟨i, hi⟩ := hj₁
  obtain ⟨i', hi'⟩ := hj₂
  obtain ⟨l, hl⟩ := hk₁
  obtain ⟨l', hl'⟩ := hk₂
  have hne : i ≠ i' := by
    intro h
    exact hj (hb (hi.symm.trans (h ▸ hi')))
  have hre : l' ≠ l := by
    intro h
    exact hk (hc (hl.symm.trans (h ▸ hl')))
  obtain ⟨A, hA, hA'⟩ := extends_two hne hk
  obtain ⟨B, hB, hB'⟩ := extends_two hj hre
  exact ⟨A, B, two_row_exchange a b c d A B hne hj hi hi' hA hA'
    ((congrArg d hB).trans hl') ((congrArg d hB').trans hl)⟩


private theorem codes_injective_of_table {a : I → K} {c : I → V}
    (h : Injective (table a c)) : Injective a ∧ Injective c := by
  classical
  constructor
  · intro x y hxy
    have he : Equiv.swap x y = Equiv.refl I := h (by
      simpa only [Equiv.trans_refl] using table_preswap (Equiv.refl I) hxy)
    exact Equiv.swap_eq_refl_iff.mp he
  · intro x y hxy
    have he : Equiv.swap x y = Equiv.refl I := h (by
      simpa only [Equiv.refl_trans] using table_postswap (Equiv.refl I) hxy)
    exact Equiv.swap_eq_refl_iff.mp he

private theorem codes_injective_of_composite {a b : I → K} {c d : I → V}
    (h : ∀ p q : Equiv.Perm I × Equiv.Perm I,
      observe a b c d p = observe a b c d q → p.1.trans p.2 = q.1.trans q.2) :
    Injective a ∧ Injective b ∧ Injective c ∧ Injective d := by
  have hA : Injective (table a c) := by
    intro A A' he
    have hobs : observe a b c d (A, Equiv.refl I) = observe a b c d (A', Equiv.refl I) :=
      congrArg (· + table b d (Equiv.refl I)) he
    simpa using h _ _ hobs
  have hB : Injective (table b d) := by
    intro B B' he
    have hobs : observe a b c d (Equiv.refl I, B) = observe a b c d (Equiv.refl I, B') :=
      congrArg (table a c (Equiv.refl I) + ·) he
    simpa using h _ _ hobs
  exact ⟨(codes_injective_of_table hA).1, (codes_injective_of_table hB).1,
    (codes_injective_of_table hA).2, (codes_injective_of_table hB).2⟩


private theorem support_subset {A : Equiv.Perm I} [DecidableEq I] {S : Set I}
    (h : ∀ x ∉ S, A x = x) : (A.support : Set I) ⊆ S := by
  intro x hx
  by_contra hn
  exact (Equiv.Perm.mem_support.mp hx) (h x hn)

private theorem fixes_of_subsingleton {S : Set I} {A : Equiv.Perm I}
    (h : ∀ x ∉ S, A x = x) (hS : S.Subsingleton) : A = Equiv.refl I := by
  classical
  have hs : (A.support : Set I).Subsingleton := by
    intro x hx y hy
    exact hS (support_subset h hx) (support_subset h hy)
  exact Equiv.Perm.card_support_le_one.mp (Finset.card_le_one.mpr hs)

private theorem fixes_of_pair [DecidableEq I] {A : Equiv.Perm I} {x y : I}
    (h : ∀ z ∉ ({x, y} : Set I), A z = z) :
    A = Equiv.refl I ∨ A = Equiv.swap x y := by
  by_cases he : A = 1
  · exact Or.inl he
  right
  have hs : A.support ⊆ ({x, y} : Finset I) := by
    intro z hz
    simpa using support_subset h hz
  have hlo := Equiv.Perm.two_le_card_support_of_ne_one he
  have hhi := Finset.card_le_card hs
  have hc : ({x, y} : Finset I).card = 2 := by
    by_cases hxy : x = y
    · subst y
      have hhi' : A.support.card ≤ 1 := by
        simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self x), Finset.card_singleton] using hhi
      omega
    · simp [hxy]
  rw [hc] at hhi
  have heq : A.support = ({x, y} : Finset I) :=
    Finset.eq_of_subset_of_card_le hs (hc ▸ hlo)
  obtain ⟨a, b, hab, hA⟩ := Equiv.Perm.card_support_eq_two.mp (Nat.le_antisymm hhi hlo)
  rw [hA, Equiv.Perm.support_swap hab] at heq
  rw [hA]
  have ha : a = x ∨ a = y := by
    have : a ∈ ({x, y} : Finset I) := heq ▸ (by simp : a ∈ ({a, b} : Finset I))
    simpa using this
  have hb : b = x ∨ b = y := by
    have : b ∈ ({x, y} : Finset I) := heq ▸ (by simp : b ∈ ({a, b} : Finset I))
    simpa using this
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · rw [ha, hb]
  · rw [ha, hb, Equiv.swap_comm]
  · exact (hab (ha.trans hb.symm)).elim

private theorem equal_factors_of_one_side {a b : I → K} {c d : I → V}
    (ha : Injective a) (hb : Injective b) (hc : Injective c) (hd : Injective d)
    {A B A' B' : Equiv.Perm I} (hobs : observe a b c d (A, B) = observe a b c d (A', B'))
    (h : ({j | b j ∈ Set.range a} : Set I).Subsingleton ∨
      ({k | c k ∈ Set.range d} : Set I).Subsingleton) : A = A' ∧ B = B' := by
  obtain ⟨hA, hB⟩ := changes_in_overlap ha hb hc hd hobs
  rcases h with h | h
  · have hrel := fixes_of_subsingleton hB h
    have hB' : B = B' := by
      apply Equiv.ext
      intro j
      exact (B.symm.injective (by simpa using congrArg (fun P : Equiv.Perm I => P j) hrel)).symm
    subst B'
    exact ⟨table_injective ha hc (add_right_cancel hobs), rfl⟩
  · have hrel := fixes_of_subsingleton hA h
    have hA' : A = A' := by
      apply Equiv.ext
      intro j
      simpa using (congrArg (fun P : Equiv.Perm I => P (A j)) hrel).symm
    subst A'
    exact ⟨rfl, table_injective hb hd (add_left_cancel hobs)⟩


private theorem equal_composite_of_pair {a b : I → K} {c d : I → V}
    (ha : Injective a) (hb : Injective b) (hc : Injective c) (hd : Injective d)
    {A B A' B' : Equiv.Perm I} (hobs : observe a b c d (A, B) = observe a b c d (A', B'))
    {x y : I} (hU : ({j | b j ∈ Set.range a} : Set I) = {x, y})
    (hV : ({k | c k ∈ Set.range d} : Set I) = {x, y}) :
    A.trans B = A'.trans B' := by
  classical
  obtain ⟨hA, hB⟩ := changes_in_overlap ha hb hc hd hobs
  have hP : ∀ z ∉ ({x, y} : Set I), (A.symm.trans A') z = z := by
    intro z hz
    rw [← hV] at hz
    exact hA z hz
  have hQ : ∀ z ∉ ({x, y} : Set I), (B'.trans B.symm) z = z := by
    intro z hz
    rw [← hU] at hz
    exact hB z hz
  rcases fixes_of_pair hP with hp | hp
  · have hA' : A = A' := by
      apply Equiv.ext
      intro j
      simpa using (congrArg (fun P : Equiv.Perm I => P (A j)) hp).symm
    subst A'
    have hLast : B = B' := table_injective hb hd (add_left_cancel hobs)
    rw [hLast]
  rcases fixes_of_pair hQ with hq | hq
  · have hB' : B = B' := by
      apply Equiv.ext
      intro j
      exact (B.symm.injective (by simpa using congrArg (fun P : Equiv.Perm I => P j) hq)).symm
    subst B'
    have hFirst : A = A' := table_injective ha hc (add_right_cancel hobs)
    rw [hFirst]
  · have h : (A.symm.trans A').trans (B'.trans B.symm) = Equiv.refl I := by
      rw [hp, hq]
      exact (Equiv.symm_swap x y) ▸ (Equiv.symm_trans_self (Equiv.swap x y))
    apply Equiv.ext
    intro i
    have hz := congrArg (fun P : Equiv.Perm I => P (A i)) h
    exact (B.symm.injective (by simpa using hz)).symm

omit [Fintype I] in
private theorem swap_for_pair_eq [DecidableEq I] {j j' k k' : I}
    (hj : j ≠ j') (hk : k ≠ k') (he : Equiv.swap j j' = Equiv.swap k k') :
    ({j, j'} : Set I) = {k, k'} := by
  ext z
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff, Equiv.swap_apply_ne_self_iff, hj, hk] using
    Iff.of_eq (congrArg (fun p : Equiv.Perm I => p z ≠ z) he)

omit [Fintype I] in
private theorem common_pair_of_swaps [DecidableEq I] {U W : Set I}
    {j j' k k' : I} (hj : j ≠ j') (hk : k ≠ k')
    (hu : j ∈ U) (hu' : j' ∈ U) (hw : k ∈ W) (hw' : k' ∈ W)
    (h : ∀ ⦃s t u v⦄, s ∈ U → t ∈ U → u ∈ W → v ∈ W →
      s ≠ t → u ≠ v → Equiv.swap s t = Equiv.swap u v) :
    U = {j, j'} ∧ W = {j, j'} := by
  have he := swap_for_pair_eq hj hk (h hu hu' hw hw' hj hk)
  have huv (z : I) (hz : z ∈ U) : z ∈ ({j, j'} : Set I) := by
    by_cases hzj : z = j
    · simp [hzj]
    rw [he, ← swap_for_pair_eq hzj hk (h hz hu hw hw' hzj hk)]
    simp
  have hwu (z : I) (hz : z ∈ W) : z ∈ ({j, j'} : Set I) := by
    by_cases hzk : z = k
    · rw [he]
      simp [hzk]
    rw [swap_for_pair_eq hj hzk (h hu hu' hz hw hj hzk)]
    simp
  refine ⟨Set.Subset.antisymm huv ?_, Set.Subset.antisymm hwu ?_⟩
  · intro z hz
    rcases (show z = j ∨ z = j' by simpa using hz) with rfl | rfl
    · exact hu
    · exact hu'
  · rw [he]
    intro z hz
    rcases (show z = k ∨ z = k' by simpa using hz) with rfl | rfl
    · exact hw
    · exact hw'

private theorem swaps_equal_of_composite [DecidableEq I] {a b : I → K} {c d : I → V}
    (hb : Injective b) (hc : Injective c)
    (h : ∀ p q : Equiv.Perm I × Equiv.Perm I,
      observe a b c d p = observe a b c d q → p.1.trans p.2 = q.1.trans q.2)
    {j j' k k' : I} (hj : j ≠ j') (hk : k ≠ k')
    (hu : b j ∈ Set.range a) (hu' : b j' ∈ Set.range a)
    (hw : c k ∈ Set.range d) (hw' : c k' ∈ Set.range d) :
    Equiv.swap j j' = Equiv.swap k k' := by
  obtain ⟨A, B, he⟩ := overlap_collision a b c d hb hc hj hk hu hu' hw hw'
  have hEq := h _ _ he
  ext z
  have hz := congrArg (fun P : Equiv.Perm I => P (A.symm (Equiv.swap k k' z))) hEq
  apply B.injective
  simpa using hz

private theorem pair_if_overlaps_not_small {a b : I → K} {c d : I → V}
    (hb : Injective b) (hc : Injective c)
    (h : ∀ p q : Equiv.Perm I × Equiv.Perm I,
      observe a b c d p = observe a b c d q → p.1.trans p.2 = q.1.trans q.2)
    (hu : ¬ ({j | b j ∈ Set.range a} : Set I).Subsingleton)
    (hw : ¬ ({k | c k ∈ Set.range d} : Set I).Subsingleton) :
    ∃ j j' : I, j ≠ j' ∧
      ({s | b s ∈ Set.range a} : Set I) = {j, j'} ∧
      ({t | c t ∈ Set.range d} : Set I) = {j, j'} := by
  classical
  simp only [Set.Subsingleton] at hu hw
  push Not at hu hw
  obtain ⟨j, hj, j', hj', hne⟩ := hu
  obtain ⟨k, hk, k', hk', hkn⟩ := hw
  exact ⟨j, j', hne, common_pair_of_swaps hne hkn hj hj' hk hk'
    (by
      intro s t u v hs ht hu hv hst huv
      exact swaps_equal_of_composite hb hc h hst huv hs ht hu hv)⟩

private theorem overlap_not_small_collision {a b : I → K} {c d : I → V}
    (hb : Injective b) (hc : Injective c)
    (hu : ¬ ({j | b j ∈ Set.range a} : Set I).Subsingleton)
    (hw : ¬ ({k | c k ∈ Set.range d} : Set I).Subsingleton) :
    ¬ Injective (observe a b c d) := by
  classical
  simp only [Set.Subsingleton] at hu hw
  push Not at hu hw
  obtain ⟨j, hj, j', hj', hne⟩ := hu
  obtain ⟨k, hk, k', hk', hkn⟩ := hw
  obtain ⟨A, B, he⟩ := overlap_collision a b c d hb hc hne hkn hj hj' hk hk'
  intro hinj
  have hA := congrArg (fun p : Equiv.Perm I × Equiv.Perm I => p.1 (A.symm k)) (hinj he)
  exact hkn (by simpa using hA.symm)


private theorem decode_iff_fibers {Input Observation Output : Type*} [Nonempty Input]
    (observation : Input → Observation) (target : Input → Output) :
    (∃ decode : Observation → Output, ∀ p : Input, decode (observation p) = target p) ↔
      ∀ p q : Input, observation p = observation q → target p = target q := by
  have ht := (D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion.target_recovery_criterion
    observation target).1
  constructor
  · rintro ⟨decode, hd⟩
    exact ht.mp ⟨decode, funext fun p => (hd p).symm⟩
  · intro h
    obtain ⟨decode, hd⟩ := ht.mpr h
    exact ⟨decode, fun p => (congrFun hd p).symm⟩

/-- A permutation observation has a decoder for its composite exactly in the overlap cases below. -/
theorem composite_recovery_iff (a b : I → K) (c d : I → V) :
    (∃ decode : Multiset (K × V) → Equiv.Perm I,
      ∀ p : Equiv.Perm I × Equiv.Perm I, decode (observe a b c d p) = p.1.trans p.2) ↔
    Injective a ∧ Injective b ∧ Injective c ∧ Injective d ∧
      let U := ({j | b j ∈ Set.range a} : Set I)
      let W := ({k | c k ∈ Set.range d} : Set I)
      U.ncard ≤ 1 ∨ W.ncard ≤ 1 ∨ (U = W ∧ U.ncard = 2) := by
  classical
  let U := ({j | b j ∈ Set.range a} : Set I)
  let W := ({k | c k ∈ Set.range d} : Set I)
  rw [decode_iff_fibers]
  change _ ↔ Injective a ∧ Injective b ∧ Injective c ∧ Injective d ∧
    (U.ncard ≤ 1 ∨ W.ncard ≤ 1 ∨ (U = W ∧ U.ncard = 2))
  rw [Set.ncard_le_one_iff_subsingleton, Set.ncard_le_one_iff_subsingleton]
  constructor
  · intro h
    obtain ⟨ha, hb, hc, hd⟩ := codes_injective_of_composite h
    refine ⟨ha, hb, hc, hd, ?_⟩
    by_cases hu : U.Subsingleton
    · exact Or.inl hu
    by_cases hw : W.Subsingleton
    · exact Or.inr (Or.inl hw)
    obtain ⟨j, j', hne, heU, heW⟩ := pair_if_overlaps_not_small hb hc h hu hw
    exact Or.inr (Or.inr ⟨heU.trans heW.symm, Set.ncard_eq_two.mpr ⟨j, j', hne, heU⟩⟩)
  · rintro ⟨ha, hb, hc, hd, hc'⟩ ⟨A, B⟩ ⟨A', B'⟩ he
    rcases hc' with (hu | hw | ⟨hs, hc'⟩)
    · obtain ⟨rfl, rfl⟩ := equal_factors_of_one_side ha hb hc hd he (Or.inl hu)
      rfl
    · obtain ⟨rfl, rfl⟩ := equal_factors_of_one_side ha hb hc hd he (Or.inr hw)
      rfl
    · obtain ⟨x, y, _, hU⟩ := Set.ncard_eq_two.mp hc'
      exact equal_composite_of_pair ha hb hc hd he hU (hs.symm.trans hU)

/-- The full factor pair is recoverable exactly when the codes are injective and one overlap is small. -/
theorem factor_recovery_iff (a b : I → K) (c d : I → V) :
    (∃ decode : Multiset (K × V) → Equiv.Perm I × Equiv.Perm I,
      ∀ p, decode (observe a b c d p) = p) ↔
    Injective a ∧ Injective b ∧ Injective c ∧ Injective d ∧
      (({j | b j ∈ Set.range a} : Set I).ncard ≤ 1 ∨
       ({k | c k ∈ Set.range d} : Set I).ncard ≤ 1) := by
  classical
  have hdecode :
      (∃ decode : Multiset (K × V) → Equiv.Perm I × Equiv.Perm I,
        ∀ p, decode (observe a b c d p) = p) ↔ Injective (observe a b c d) :=
    decode_iff_fibers (observe a b c d) id
  rw [hdecode]
  rw [Set.ncard_le_one_iff_subsingleton, Set.ncard_le_one_iff_subsingleton]
  constructor
  · intro h
    obtain ⟨ha, hb, hc, hd⟩ := codes_injective_of_composite
      (fun p q he => congrArg (fun r : Equiv.Perm I × Equiv.Perm I => r.1.trans r.2) (h he))
    refine ⟨ha, hb, hc, hd, ?_⟩
    by_cases hu : ({j | b j ∈ Set.range a} : Set I).Subsingleton
    · exact Or.inl hu
    by_cases hw : ({k | c k ∈ Set.range d} : Set I).Subsingleton
    · exact Or.inr hw
    exact (overlap_not_small_collision hb hc hu hw h).elim
  · rintro ⟨ha, hb, hc, hd, hs⟩ ⟨A, B⟩ ⟨A', B'⟩ he
    obtain ⟨hA, hB⟩ := equal_factors_of_one_side ha hb hc hd he hs
    exact Prod.ext hA hB



end D5.S3.Combinatorics.Permutation.UnlabelledPermutationComposition
