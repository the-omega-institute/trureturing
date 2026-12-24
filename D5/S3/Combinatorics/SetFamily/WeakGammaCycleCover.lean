/- GID: D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/WeakGammaCycleCover
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Weak gamma cycles are exactly the finite connected intersection-cover obstructions. -/

/- escape_witness: maximal projected intersection plus a shortest graph path constructs the cycle.
   source: Atserias--Kolaitis, ICDT 2026, Theorem 15 and Section 6.
   license: CC BY 4.0 (paper); repository source under repository license. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Preorder.Finite

/-! Cyclic incidence obstructions and covers of finite connected subfamilies.
The family and its scopes are arbitrary sets, without finiteness assumptions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover

open Set

variable {V : Type*}

/-- The actual intersection graph of a finite family of scopes. -/
def intersectionGraph (S : Finset (Set V)) : SimpleGraph S where
  Adj A B := A.1 ≠ B.1 ∧ (A.1 ∩ B.1).Nonempty
  symm := ⟨fun A B h => ⟨h.1.symm, by simpa [inter_comm] using h.2⟩⟩
  loopless := ⟨fun A h => h.1 rfl⟩

/-- A weak gamma-cycle, with the two off-pair exclusions required by the event. -/
def WeakGammaCycle (H : Set (Set V)) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ ∃ Y : ℕ → Set V, ∃ a : ℕ → V,
    (∀ i < k, Y i ∈ H) ∧
    Set.InjOn Y {i | i < k} ∧ Set.InjOn a {i | i < k} ∧
    (∀ i < k, a i ∈ Y i ∩ Y ((i + 1) % k)) ∧
    (∀ j < k, j ≠ 0 → j ≠ 1 → a 0 ∉ Y j) ∧
    (∀ j < k, j ≠ 1 → j ≠ 2 → a 1 ∉ Y j)

/-- The finite connected single-member cover property. -/
def FiniteConnectedCoverProperty (H : Set (Set V)) : Prop :=
  ∀ S : Finset (Set V), (∀ A ∈ S, A ∈ H) →
    S.Nonempty → (intersectionGraph S).Connected →
    ∀ C ∈ H, ∃ B ∈ S, C ∩ ⋃₀ (↑S : Set (Set V)) ⊆ B

private theorem cover_excludes_cycle (H : Set (Set V))
    (hcover : FiniteConnectedCoverProperty H) : ¬ WeakGammaCycle H := by
  classical
  rintro ⟨k, hk, Y, a, hY, hYi, hai, hinc, hex0, hex1⟩
  let S : Finset (Set V) := ((Finset.range k).erase 1).image Y
  have memS (i : ℕ) (hi : i < k) (hne : i ≠ 1) : Y i ∈ S := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr hi⟩, rfl⟩
  let v (i : ℕ) (hi : i < k) (hne : i ≠ 1) : S := ⟨Y i, memS i hi hne⟩
  have edge (i j : ℕ) (hi : i < k) (hj : j < k) (hi1 : i ≠ 1) (hj1 : j ≠ 1)
      (hne : i ≠ j) (hnext : (i + 1) % k = j) :
      (intersectionGraph S).Adj (v i hi hi1) (v j hj hj1) := by
    refine ⟨?_, ?_⟩
    · exact fun h => hne (hYi hi hj h)
    · exact ⟨a i, (hinc i hi).1, hnext ▸ (hinc i hi).2⟩
  have reach (j : ℕ) (hj : j < k) (h2 : 2 ≤ j) :
      (intersectionGraph S).Reachable (v 2 (by omega) (by omega))
        (v j hj (by omega)) := by
    induction j, h2 using Nat.le_induction with
    | base => exact .rfl
    | succ j h2 ih =>
      exact (ih (by omega)).trans (edge j (j + 1) (by omega) hj (by omega)
        (by omega) (by omega) (Nat.mod_eq_of_lt hj)).reachable
  have conn : (intersectionGraph S).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨v 2 (by omega) (by omega), ?_⟩
    intro B
    obtain ⟨j, hj, hB⟩ := Finset.mem_image.mp B.property
    obtain ⟨hj1, hj⟩ := Finset.mem_erase.mp hj
    have hjk := Finset.mem_range.mp hj
    have hBeq : v j hjk hj1 = B := Subtype.ext hB
    rw [← hBeq]
    by_cases hj0 : j = 0
    · subst j
      exact (reach (k - 1) (by omega) (by omega)).trans
        (edge (k - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self])).reachable
    · exact reach j hjk (by omega)
  have Ssub : ∀ A ∈ S, A ∈ H := by
    intro A hA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    exact hY i (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
  obtain ⟨B, hB, hCB⟩ := hcover S Ssub ⟨Y 0, memS 0 (by omega) (by omega)⟩ conn
    (Y 1) (hY 1 (by omega))
  have ha0 : a 0 ∈ Y 1 ∩ ⋃₀ (↑S : Set (Set V)) := by
    refine ⟨?_, Set.mem_sUnion.mpr ⟨Y 0, memS 0 (by omega) (by omega), (hinc 0 (by omega)).1⟩⟩
    simpa [Nat.mod_eq_of_lt (show 1 < k by omega)] using (hinc 0 (by omega)).2
  have ha1 : a 1 ∈ Y 1 ∩ ⋃₀ (↑S : Set (Set V)) := by
    refine ⟨(hinc 1 (by omega)).1, Set.mem_sUnion.mpr
      ⟨Y 2, memS 2 (by omega) (by omega), ?_⟩⟩
    simpa [Nat.mod_eq_of_lt (show 2 < k by omega)] using (hinc 1 (by omega)).2
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨hj1, hj⟩ := Finset.mem_erase.mp hj
  have hjk := Finset.mem_range.mp hj
  by_cases hj0 : j = 0
  · subst j
    exact hex1 0 hjk (by omega) (by omega) (hCB ha1)
  · exact hex0 j hjk hj0 hj1 (hCB ha0)

private theorem cycle_of_chain (H : Set (Set V)) (C : Set V) (hC : C ∈ H)
    (m : ℕ) (hm : 0 < m) (P : ℕ → Set V) (b : ℕ → V) (α β : V)
    (hP : ∀ i ≤ m, P i ∈ H) (hPi : Set.InjOn P {i | i ≤ m})
    (hCP : ∀ i ≤ m, C ≠ P i)
    (hα : α ∈ P m ∩ C) (hβ : β ∈ C ∩ P 0)
    (hαout : ∀ i < m, α ∉ P i)
    (hβout : ∀ i, 0 < i → i ≤ m → β ∉ P i)
    (hb : ∀ i < m, b i ∈ P i ∩ P (i + 1))
    (hbi : Set.InjOn b {i | i < m}) : WeakGammaCycle H := by
  let Y : ℕ → Set V := fun i => if i = 0 then P m else if i = 1 then C else P (i - 2)
  let a : ℕ → V := fun i => if i = 0 then α else if i = 1 then β else b (i - 2)
  have hab : α ≠ β := fun h => hαout 0 hm (h ▸ hβ.2)
  have haα (i : ℕ) (hi : i < m) : α ≠ b i := fun h => hαout i hi (h ▸ (hb i hi).1)
  have haβ (i : ℕ) (hi : i < m) : β ≠ b i :=
    fun h => hβout (i + 1) (by omega) (by omega) (h ▸ (hb i hi).2)
  refine ⟨m + 2, by omega, Y, a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    dsimp [Y]
    split_ifs with hi0 hi1
    · exact hP m le_rfl
    · exact hC
    · exact hP (i - 2) (by omega)
  · intro i hi j hj heq
    change i < m + 2 at hi
    change j < m + 2 at hj
    have yi0 : Y 0 = P m := by simp [Y]
    have yi1 : Y 1 = C := by simp [Y]
    have yir (t : ℕ) (ht : 2 ≤ t) : Y t = P (t - 2) := by
      simp [Y, show t ≠ 0 by omega, show t ≠ 1 by omega]
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi2
    · rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
      · rfl
      · exact (hCP m le_rfl (by simpa only [yi0, yi1] using heq.symm)).elim
      · rw [yi0, yir j hj2] at heq
        have := hPi (show m ≤ m from le_rfl) (by omega : j - 2 ≤ m) heq
        omega
    · rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
      · exact (hCP m le_rfl (by simpa only [yi0, yi1] using heq)).elim
      · rfl
      · exact (hCP (j - 2) (by omega) (by simpa only [yi1, yir j hj2] using heq)).elim
    · rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
      · rw [yir i hi2, yi0] at heq
        have := hPi (by omega : i - 2 ≤ m) (show m ≤ m from le_rfl) heq
        omega
      · exact (hCP (i - 2) (by omega) (by simpa only [yi1, yir i hi2] using heq.symm)).elim
      · rw [yir i hi2, yir j hj2] at heq
        have := hPi (by omega : i - 2 ≤ m) (by omega : j - 2 ≤ m) heq
        omega
  · intro i hi j hj heq
    change i < m + 2 at hi
    change j < m + 2 at hj
    have ai0 : a 0 = α := by simp [a]
    have ai1 : a 1 = β := by simp [a]
    have air (t : ℕ) (ht : 2 ≤ t) : a t = b (t - 2) := by
      simp [a, show t ≠ 0 by omega, show t ≠ 1 by omega]
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi2
    · rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
      · rfl
      · exact (hab (by simpa only [ai0, ai1] using heq)).elim
      · exact (haα (j - 2) (by omega) (by simpa only [ai0, air j hj2] using heq)).elim
    · rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
      · exact (hab (by simpa only [ai0, ai1] using heq.symm)).elim
      · rfl
      · exact (haβ (j - 2) (by omega) (by simpa only [ai1, air j hj2] using heq)).elim
    · rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
      · exact (haα (i - 2) (by omega) (by simpa only [ai0, air i hi2] using heq.symm)).elim
      · exact (haβ (i - 2) (by omega) (by simpa only [ai1, air i hi2] using heq.symm)).elim
      · rw [air i hi2, air j hj2] at heq
        have := hbi (by omega : i - 2 < m) (by omega : j - 2 < m) heq
        omega
  · intro i hi
    by_cases hi0 : i = 0
    · subst i
      simpa [a, Y, Nat.mod_eq_of_lt (show 1 < m + 2 by omega)] using hα
    by_cases hi1 : i = 1
    · subst i
      simpa [a, Y, Nat.mod_eq_of_lt (show 2 < m + 2 by omega)] using hβ
    by_cases hilast : i + 1 = m + 2
    · have he : i - 2 + 1 = m := by omega
      simpa [a, Y, hi0, hi1, hilast, he] using hb (i - 2) (by omega)
    · have hmod : (i + 1) % (m + 2) = i + 1 := Nat.mod_eq_of_lt (by omega)
      have he : i + 1 - 2 = i - 2 + 1 := by omega
      simpa [a, Y, hi0, hi1, hmod, show i + 1 ≠ 0 by omega,
        show i + 1 ≠ 1 by omega, he] using hb (i - 2) (by omega)
  · intro j hj hj0 hj1
    simpa [a, Y, hj0, hj1] using hαout (j - 2) (by omega)
  · intro j hj hj1 hj2
    by_cases hj0 : j = 0
    · subst j
      simpa [a, Y] using hβout m hm le_rfl
    · simpa [a, Y, hj0, hj1] using hβout (j - 2) (by omega) (by omega)

private theorem cycle_of_cover_failure (H : Set (Set V))
    (S : Finset (Set V)) (hSH : ∀ A ∈ S, A ∈ H) (hne : S.Nonempty)
    (hconn : (intersectionGraph S).Connected) (C : Set V) (hC : C ∈ H)
    (hfail : ¬ ∃ B ∈ S, C ∩ ⋃₀ (↑S : Set (Set V)) ⊆ B) : WeakGammaCycle H := by
  classical
  let U : Set V := C ∩ ⋃₀ (↑S : Set (Set V))
  have hnot (B : Set V) (hB : B ∈ S) : ¬ U ⊆ B := fun h => hfail ⟨B, hB, h⟩
  have hCS : C ∉ S := fun h => hfail ⟨C, h, inter_subset_left⟩
  obtain ⟨X, hXS, hmax⟩ := S.exists_maximalFor (fun B => B ∩ U) hne
  obtain ⟨α, hαU, hαX⟩ := Set.not_subset.mp (hnot X hXS)
  obtain ⟨A, hAS, hαA⟩ := Set.mem_sUnion.mp hαU.2
  let G := intersectionGraph S
  let x : S := ⟨X, hXS⟩
  obtain ⟨r, hr⟩ := exists_minimalFor_of_wellFoundedLT
    (fun B : S => α ∈ B.1) (fun B => G.dist x B) ⟨⟨A, hAS⟩, hαA⟩
  obtain ⟨p, hp, hplen⟩ := (hconn x r).exists_path_of_dist
  change p.length = G.dist x r at hplen
  let Q : ℕ → Set V := fun i => (p.getVert i).1
  have hQ0 : Q 0 = X := by simp [Q, x]
  have hQL : Q p.length = r.1 := by simp [Q]
  have hQi : Set.InjOn Q {i | i ≤ p.length} := by
    intro i hi j hj hij
    exact hp.getVert_injOn hi hj (Subtype.ext hij)
  have hαend : α ∈ Q p.length := hQL ▸ hr.1
  have hαout (i : ℕ) (hi : i < p.length) : α ∉ Q i := by
    intro hα
    have hmin := hr.le hα
    change G.dist x r ≤ G.dist x (p.getVert i) at hmin
    have hdist := SimpleGraph.dist_le (p.take i)
    change G.dist x (p.getVert i) ≤ _ at hdist
    rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hi.le] at hdist
    omega
  have hXnot : ¬ X ∩ U ⊆ r.1 ∩ U := by
    intro hsub
    have hh := hmax r.property hsub
    exact hαX (hh ⟨hr.1, hαU⟩).1
  obtain ⟨β, hβXU, hβnot⟩ := Set.not_subset.mp hXnot
  have hβend : β ∉ Q p.length := by
    intro hβ
    exact hβnot ⟨hQL ▸ hβ, hβXU.2⟩
  let I : Set ℕ := {i | i ≤ p.length ∧ β ∈ Q i}
  have hIfin : I.Finite := (Set.finite_le_nat p.length).subset fun _ hi => hi.1
  have hIne : I.Nonempty := ⟨0, Nat.zero_le _, hQ0 ▸ hβXU.1⟩
  obtain ⟨n, hn, hnmax⟩ := hIfin.exists_maximal hIne
  have hnL : n < p.length := lt_of_le_of_ne hn.1 (fun h => hβend (h ▸ hn.2))
  have hβout (i : ℕ) (hni : n < i) (hi : i ≤ p.length) : β ∉ Q i := by
    intro hβ
    have := hnmax ⟨hi, hβ⟩ hni.le
    omega
  have hbex (i : ℕ) (hi : i < p.length) : (Q i ∩ Q (i + 1)).Nonempty :=
    (p.adj_getVert_succ hi).2
  let b : ℕ → V := fun i => if hi : i < p.length then (hbex i hi).choose else α
  have hb (i : ℕ) (hi : i < p.length) : b i ∈ Q i ∩ Q (i + 1) := by
    simpa [b, hi] using (hbex i hi).choose_spec
  have hbi : Set.InjOn b {i | i < p.length} := by
    suffices hlt : ∀ i < p.length, ∀ j < p.length, i < j → b i ≠ b j by
      intro i hi j hj hij
      rcases lt_trichotomy i j with h | h | h
      · exact (hlt i hi j hj h hij).elim
      · exact h
      · exact (hlt j hj i hi h hij.symm).elim
    intro i hi j hj hij hbij
    have hvne : (p.getVert i).1 ≠ (p.getVert (j + 1)).1 := by
      intro heq
      have := hQi (by omega : i ≤ p.length) (by omega : j + 1 ≤ p.length) heq
      omega
    have hadj : G.Adj (p.getVert i) (p.getVert (j + 1)) :=
      ⟨hvne, b i, (hb i hi).1, hbij ▸ (hb j hj).2⟩
    have hshort := SimpleGraph.dist_le ((p.take i).append (.cons hadj (p.drop (j + 1))))
    change G.dist x r ≤ _ at hshort
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.drop_length,
      Nat.min_eq_left hi.le] at hshort
    omega
  have hnadd : n + (p.length - n) = p.length := Nat.add_sub_of_le hn.1
  apply cycle_of_chain H C hC (p.length - n) (by omega)
    (fun i => Q (n + i)) (fun i => b (n + i)) α β
  · intro i hi
    exact hSH _ (p.getVert (n + i)).property
  · intro i hi j hj heq
    change i ≤ p.length - n at hi
    change j ≤ p.length - n at hj
    have := hQi (by omega : n + i ≤ p.length)
      (by omega : n + j ≤ p.length) heq
    omega
  · intro i hi heq
    exact hCS (heq ▸ (p.getVert (n + i)).property)
  · simpa only [hnadd] using (show α ∈ Q p.length ∩ C from ⟨hαend, hαU.1⟩)
  · exact ⟨hβXU.2.1, by simpa using hn.2⟩
  · intro i hi
    exact hαout _ (by omega)
  · intro i hi him
    exact hβout _ (by omega) (by omega)
  · intro i hi
    simpa only [Nat.add_assoc] using hb (n + i) (by omega)
  · intro i hi j hj heq
    change i < p.length - n at hi
    change j < p.length - n at hj
    have := hbi (by omega : n + i < p.length)
      (by omega : n + j < p.length) heq
    omega

/-- Absence of finite weak gamma-cycles is equivalent to the cover property for
every nonempty finite subfamily with its actual connected intersection graph. -/
theorem no_weakGammaCycle_iff_finiteConnectedCover (H : Set (Set V)) :
    (¬ WeakGammaCycle H) ↔ FiniteConnectedCoverProperty H := by
  constructor
  · intro h S hSH hne hconn C hC
    by_contra hfail
    exact h (cycle_of_cover_failure H S hSH hne hconn C hC hfail)
  · exact cover_excludes_cycle H

end D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover
