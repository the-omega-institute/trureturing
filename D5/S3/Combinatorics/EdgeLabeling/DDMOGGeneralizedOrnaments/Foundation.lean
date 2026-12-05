/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments/Foundation
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:internal-proof-component)
   anchors: []
   utility: none
   digest: Graph, balance and consecutive-label lemmas for generalized DDMOG ornaments. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases

/-! Foundational definitions and balance lemmas for generalized DDMOG ornaments.

admission_basis: escape-witness
escape_witness: balanced_base_row cancels the original base weight to obtain
the signed high-label balance at each site. weight_high_eq_cross restricts
the cross contribution to the active sites, giving the internal weight used
in the matching obstruction. At full attachment, the four-column row pattern
and an edgeless ornament force an even total of the consecutive base labels.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments

open AceskaLortRippergerSparsest14 DDMOGSparsest24 Finset

variable {V W : Type} [Fintype V] [Fintype W]

/-- Keep both internal relations and prescribe the two directions of cross arcs. -/
def join (G : Digraph V) (H : Digraph W) (toHigh : V → W → Prop)
    (toBase : W → V → Prop) : Digraph (V ⊕ W) where
  Adj
    | .inl v, .inl u => G.Adj v u
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr x => toHigh v x
    | .inr x, .inl v => toBase x v

open Classical in
/-- Base vertices incident to at least one cross arc, counted once each. -/
noncomputable def sites (toHigh : V → W → Prop) (toBase : W → V → Prop) : Finset V :=
  univ.filter fun v => ∃ x, toHigh v x ∨ toBase x v

/-- An oriented join with a given DDM base labeling and exactly `s` attachment sites.
The joined consecutive labeling forces the ornament labels to be the upper block. -/
structure Attachment (s : ℕ) (G : Digraph V) (g : V → ℤ) (H : Digraph W)
    (h : W → ℤ) (toHigh : V → W → Prop) (toBase : W → V → Prop) : Prop where
  baseDDM : IsDDMLabeling G g
  oriented : Std.Asymm (join G H toHigh toBase).Adj
  jointDDM : IsDDMLabeling (join G H toHigh toBase) (Sum.elim g h)
  card_sites : (sites toHigh toBase).card = s

open Classical in
private noncomputable def contribution {A : Type} [Fintype A]
    (f : A → ℤ) (incoming outgoing : A → Prop) : ℤ :=
  (∑ x, if incoming x then f x else 0) - (∑ x, if outgoing x then f x else 0)

private theorem join_weight_base (G : Digraph V) (g : V → ℤ) (H : Digraph W)
    (h : W → ℤ) (toHigh : V → W → Prop) (toBase : W → V → Prop) (v : V) :
    weight (join G H toHigh toBase) (Sum.elim g h) (.inl v) =
      weight G g v + contribution h (fun x => toBase x v) (toHigh v) := by
  classical
  simp only [weight, contribution, Set.mem_ofPred_eq, Fintype.sum_sum_type, join,
    Sum.elim_inl, Sum.elim_inr]
  exact add_sub_add_comm ..

private theorem join_weight_high (G : Digraph V) (g : V → ℤ) (H : Digraph W)
    (h : W → ℤ) (toHigh : V → W → Prop) (toBase : W → V → Prop) (x : W) :
    weight (join G H toHigh toBase) (Sum.elim g h) (.inr x) =
      weight H h x + contribution g (fun v => toHigh v x) (toBase x) := by
  classical
  simp only [weight, contribution, Set.mem_ofPred_eq, Fintype.sum_sum_type, join,
    Sum.elim_inl, Sum.elim_inr]
  rw [add_sub_add_comm, add_comm]
  rfl

private def label {n : ℕ} (i : Fin n) : ℤ := (i.val : ℤ) + 1

private theorem shifted_label_bijOn (n k : ℕ) :
    Set.BijOn (fun i : Fin k => (n : ℤ) + label i) Set.univ
      (Set.Icc ((n : ℤ) + 1) ((n : ℤ) + k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    have hi := i.isLt
    change (n : ℤ) + 1 ≤ (n : ℤ) + ((i.val : ℤ) + 1) ∧
      (n : ℤ) + ((i.val : ℤ) + 1) ≤ (n : ℤ) + k
    omega
  · intro i _ j _ he
    apply Fin.ext
    dsimp [label] at he
    omega
  · intro a ha
    change (n : ℤ) + 1 ≤ a ∧ a ≤ (n : ℤ) + k at ha
    refine ⟨⟨(a - n - 1).toNat, by omega⟩, Set.mem_univ _, ?_⟩
    dsimp [label]
    omega

private theorem label_consecutive (n : ℕ) : IsConsecutiveLabeling (@label n) := by
  simpa [IsConsecutiveLabeling] using shifted_label_bijOn 0 n

private theorem consecutive_pos_and_injective {A : Type} [Fintype A] {f : A → ℤ}
    (hf : IsConsecutiveLabeling f) : (∀ v, 0 < f v) ∧ Function.Injective f := by
  refine ⟨fun v => ?_, fun v u he => hf.injOn (Set.mem_univ v) (Set.mem_univ u) he⟩
  have hv := (hf.mapsTo (Set.mem_univ v)).1
  omega

private theorem consecutive_join {g : V → ℤ} {h : W → ℤ}
    (hg : IsConsecutiveLabeling g)
    (hh : Set.BijOn h Set.univ
      (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W))) :
    IsConsecutiveLabeling (Sum.elim g h) := by
  rw [IsConsecutiveLabeling, Fintype.card_sum, Nat.cast_add]
  refine ⟨?_, ?_, ?_⟩
  · rintro (v | x) _
    · obtain ⟨hl, hu⟩ := hg.mapsTo (Set.mem_univ v)
      change 1 ≤ g v ∧ g v ≤ (Fintype.card V : ℤ) + Fintype.card W
      omega
    · obtain ⟨hl, hu⟩ := hh.mapsTo (Set.mem_univ x)
      change 1 ≤ h x ∧ h x ≤ (Fintype.card V : ℤ) + Fintype.card W
      omega
  · rintro (v | x) _ (u | y) _ he
    · exact congrArg Sum.inl (hg.injOn (Set.mem_univ _) (Set.mem_univ _) he)
    · have hv := (hg.mapsTo (Set.mem_univ v)).2
      have hy := (hh.mapsTo (Set.mem_univ y)).1
      change g v = h y at he
      omega
    · have hx := (hh.mapsTo (Set.mem_univ x)).1
      have hu := (hg.mapsTo (Set.mem_univ u)).2
      change h x = g u at he
      omega
    · exact congrArg Sum.inr (hh.injOn (Set.mem_univ _) (Set.mem_univ _) he)
  · intro a ha
    change 1 ≤ a ∧ a ≤ (Fintype.card V : ℤ) + Fintype.card W at ha
    by_cases hle : a ≤ (Fintype.card V : ℤ)
    · obtain ⟨v, -, hv⟩ := hg.surjOn (show a ∈ Set.Icc 1 _ from ⟨ha.1, hle⟩)
      exact ⟨.inl v, Set.mem_univ _, hv⟩
    · obtain ⟨x, -, hx⟩ := hh.surjOn (show a ∈ Set.Icc _ _ from ⟨by omega, ha.2⟩)
      exact ⟨.inr x, Set.mem_univ _, hx⟩

private theorem empty_weight {A : Type} [Fintype A] (f : A → ℤ) (v : A) :
    weight (⊥ : Digraph A) f v = 0 := by
  classical
  simp [weight]

private theorem empty_edgeCount {A : Type} [Fintype A] : edgeCount (⊥ : Digraph A) = 0 := by
  classical
  rw [edgeCount, Fintype.card_subtype]
  simp

private theorem high_labels {s : ℕ} {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} {P : V → W → Prop} {Q : W → V → Prop}
    (A : Attachment s G g H h P Q) :
    Set.BijOn h Set.univ
      (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) := by
  have hg := A.baseDDM.1
  have hj := A.jointDDM.1
  rw [IsConsecutiveLabeling, Fintype.card_sum, Nat.cast_add] at hj
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    obtain ⟨hl, hu⟩ := hj.mapsTo (Set.mem_univ (Sum.inr x))
    change 1 ≤ h x at hl
    change h x ≤ (Fintype.card V : ℤ) + Fintype.card W at hu
    refine ⟨?_, hu⟩
    by_contra! hc
    obtain ⟨v, -, hv⟩ := hg.surjOn (show h x ∈ Set.Icc 1 _ from ⟨hl, by omega⟩)
    have he : Sum.inl v = Sum.inr x := hj.injOn (Set.mem_univ _) (Set.mem_univ _) hv
    cases he
  · intro x _ y _ he
    exact Sum.inr.inj (hj.injOn (Set.mem_univ (Sum.inr x)) (Set.mem_univ (Sum.inr y)) he)
  · intro a ha
    change (Fintype.card V : ℤ) + 1 ≤ a ∧
      a ≤ (Fintype.card V : ℤ) + Fintype.card W at ha
    obtain ⟨v | x, -, he⟩ := hj.surjOn (show a ∈ Set.Icc 1 _ from ⟨by omega, ha.2⟩)
    · have hv := (hg.mapsTo (Set.mem_univ v)).2
      change g v = a at he
      omega
    · exact ⟨x, Set.mem_univ _, he⟩

omit [Fintype W] in
private theorem exists_high_indices {h : W → ℤ} (n k : ℕ)
    (hh : Set.BijOn h Set.univ (Set.Icc ((n : ℤ) + 1) ((n : ℤ) + k))) :
    ∃ e : Fin k ≃ W, ∀ i, h (e i) = (n : ℤ) + label i := by
  classical
  have witness (i : Fin k) : ∃ x, h x = (n : ℤ) + label i := by
    obtain ⟨x, -, hx⟩ := hh.surjOn ((shifted_label_bijOn n k).mapsTo (Set.mem_univ i))
    exact ⟨x, hx⟩
  choose f hf using witness
  have hinj : Function.Injective f := by
    intro i j he
    apply (shifted_label_bijOn n k).injOn (Set.mem_univ i) (Set.mem_univ j)
    change (n : ℤ) + label i = (n : ℤ) + label j
    rw [← hf i, ← hf j, he]
  have hsur : Function.Surjective f := by
    intro x
    obtain ⟨i, -, hi⟩ := (shifted_label_bijOn n k).surjOn (hh.mapsTo (Set.mem_univ x))
    exact ⟨i, hh.injOn (Set.mem_univ _) (Set.mem_univ _) ((hf i).trans hi)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsur⟩, hf⟩

open Classical in
private noncomputable def sign (incoming outgoing : Prop) : ℤ :=
  (if incoming then 1 else 0) - (if outgoing then 1 else 0)

private theorem sign_bounds (a b : Prop) : -1 ≤ sign a b ∧ sign a b ≤ 1 := by
  classical
  by_cases ha : a <;> by_cases hb : b <;> simp [sign, ha, hb]

private theorem sign_ne_zero {a b : Prop} (hab : ¬ (a ∧ b)) :
    sign a b ≠ 0 ↔ a ∨ b := by
  classical
  by_cases ha : a <;> by_cases hb : b <;> simp_all [sign]

private theorem contribution_eq_sum {T : Type} [Fintype T] (f : T → ℤ)
    (p q : T → Prop) :
    contribution f p q = ∑ i, sign (p i) (q i) * f i := by
  classical
  rw [contribution, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hp : p i <;> by_cases hq : q i <;> simp [sign, hp, hq]

private theorem balanced_base_row {s : ℕ} {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} {P : V → W → Prop} {Q : W → V → Prop}
    (A : Attachment s G g H h P Q) (v : V) :
    (∑ x, sign (Q x v) (P v x) * h x) = 0 := by
  have he := join_weight_base G g H h P Q v
  rw [weight_eq_zero A.jointDDM, weight_eq_zero A.baseDDM, zero_add, contribution_eq_sum] at he
  exact he.symm

private theorem reverse_sign (a b : Prop) : sign a b = -sign b a := by
  classical
  unfold sign
  omega

open Classical in
private theorem weight_high_eq_cross {s : ℕ} {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} {P : V → W → Prop} {Q : W → V → Prop}
    (A : Attachment s G g H h P Q) (x : W) :
    weight H h x = ∑ v ∈ sites P Q, sign (Q x v) (P v x) * g v := by
  have he := join_weight_high G g H h P Q x
  rw [weight_eq_zero A.jointDDM, contribution_eq_sum] at he
  simp_rw [reverse_sign (P _ x), neg_mul, sum_neg_distrib] at he
  have hs : (∑ v ∈ sites P Q, sign (Q x v) (P v x) * g v) =
      ∑ v, sign (Q x v) (P v x) * g v := by
    apply sum_subset (subset_univ _)
    intro v _ hv
    have hn : ¬(P v x ∨ Q x v) := fun hx =>
      hv (mem_filter.mpr ⟨mem_univ _, x, hx⟩)
    simp [sign, not_or.mp hn]
  rw [hs]
  omega

private theorem small_rows (n k : ℕ) (hn : 0 < n) (hk : k ≤ 3)
    (c : Fin k → ℤ) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1)
    (hz : (∑ i, c i * ((n : ℤ) + label i)) = 0) :
    ∀ i, c i = 0 := by
  interval_cases k
  · intro i
    exact i.elim0
  · have h0 := hc 0
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hz
    norm_num [label] at hz
    have e0 : c 0 = 0 := by rcases hz with h | h <;> omega
    intro i
    fin_cases i
    exact e0
  · have h0 := hc 0
    obtain ⟨hl1, hu1⟩ := hc 1
    have he : c 0 * ((n : ℤ) + 1) + c 1 * ((n : ℤ) + 2) = 0 := by
      simpa [Fin.sum_univ_succ, label] using hz
    have h : c 0 = 0 ∧ c 1 = 0 := by
      have h0 : c 0 = -1 ∨ c 0 = 0 ∨ c 0 = 1 := by omega
      have h1 : c 1 = -1 ∨ c 1 = 0 ∨ c 1 = 1 := by omega
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
        rw [h0, h1] at he ⊢ <;> omega
    intro i
    fin_cases i
    · exact h.1
    · exact h.2
  · have h0 := hc 0
    obtain ⟨hl1, hu1⟩ := hc 1
    obtain ⟨hl2, hu2⟩ := hc 2
    have he : c 0 * ((n : ℤ) + 1) + c 1 * ((n : ℤ) + 2) +
        c 2 * ((n : ℤ) + 3) = 0 := by
      simpa [Fin.sum_univ_succ, label, add_assoc] using hz
    have h : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
      have h0 : c 0 = -1 ∨ c 0 = 0 ∨ c 0 = 1 := by omega
      have h1 : c 1 = -1 ∨ c 1 = 0 ∨ c 1 = 1 := by omega
      have h2 : c 2 = -1 ∨ c 2 = 0 ∨ c 2 = 1 := by omega
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
        rcases h2 with h2 | h2 | h2 <;> rw [h0, h1, h2] at he ⊢ <;> omega
    intro i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2

private def pairIn (x : Fin 4) : Prop := x = 0 ∨ x = 3
private def pairOut (x : Fin 4) : Prop := x = 1 ∨ x = 2

open Classical in
private noncomputable def pattern (i : Fin 4) : ℤ := if pairIn i then 1 else -1

private theorem four_row (n : ℕ) (hn : 2 ≤ n)
    (c : Fin 4 → ℤ) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1)
    (hz : (∑ i, c i * ((n : ℤ) + label i)) = 0) (hne : ∃ i, c i ≠ 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i, c i = ε * pattern i := by
  have he : c 0 * ((n : ℤ) + 1) + c 1 * ((n : ℤ) + 2) + c 2 * ((n : ℤ) + 3) +
      c 3 * ((n : ℤ) + 4) = 0 := by
    simpa [Fin.sum_univ_succ, label, add_assoc] using hz
  obtain ⟨i, hi⟩ := hne
  have any_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 := by
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  have three (j : Fin 4) : c j = -1 ∨ c j = 0 ∨ c j = 1 := by
    obtain ⟨hl, hu⟩ := hc j
    omega
  have h : (c 0 = 1 ∧ c 1 = -1 ∧ c 2 = -1 ∧ c 3 = 1) ∨
      (c 0 = -1 ∧ c 1 = 1 ∧ c 2 = 1 ∧ c 3 = -1) := by
    rcases three 0 with h0 | h0 | h0 <;> rcases three 1 with h1 | h1 | h1 <;>
      rcases three 2 with h2 | h2 | h2 <;> rcases three 3 with h3 | h3 | h3 <;>
      rw [h0, h1, h2, h3] at he any_ne ⊢ <;> omega
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · refine ⟨1, Or.inl rfl, fun i => ?_⟩
    fin_cases i <;> simp [pattern, pairIn, h0, h1, h2, h3]
  · refine ⟨-1, Or.inr rfl, fun i => ?_⟩
    fin_cases i <;> simp [pattern, pairIn, h0, h1, h2, h3]

open Classical in
private theorem active_four_row {s : ℕ} {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} {P : V → W → Prop} {Q : W → V → Prop}
    (A : Attachment s G g H h P Q) (hn : 2 ≤ Fintype.card V)
    (e : Fin 4 ≃ W) (he : ∀ i, h (e i) = (Fintype.card V : ℤ) + label i)
    (v : V) (hv : v ∈ sites P Q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ i, sign (Q (e i) v) (P v (e i)) = ε * pattern i := by
  obtain ⟨x, hx⟩ : ∃ x, P v x ∨ Q x v := (mem_filter.mp hv).2
  have hz : (∑ i, sign (Q (e i) v) (P v (e i)) * ((Fintype.card V : ℤ) + label i)) = 0 := by
    simp only [← he]
    exact (e.sum_comp (fun x => sign (Q x v) (P v x) * h x)).trans (balanced_base_row A v)
  refine four_row _ hn _ (fun _ => sign_bounds _ _) hz ⟨e.symm x, ?_⟩
  simp only [Equiv.apply_symm_apply]
  apply (sign_ne_zero ?_).mpr hx.symm
  rintro ⟨hq, hp⟩
  exact (asymm_def.mp A.oriented
    (show (join G H P Q).Adj (.inr x) (.inl v) from hq)) hp

private theorem triangular_odd {n : ℕ} (hn : n % 4 = 1 ∨ n % 4 = 2) :
    n * (n + 1) / 2 % 2 = 1 := by
  have hmod : n * (n + 1) % 4 = 2 := by
    rw [Nat.mul_mod, Nat.add_mod n 1 4]
    rcases hn with hn | hn <;> norm_num [hn]
  omega

private theorem sum_consecutive_labels {g : V → ℤ} (hg : IsConsecutiveLabeling g) :
    (∑ v, g v) = (Fintype.card V * (Fintype.card V + 1) / 2 : ℕ) := by
  let n := Fintype.card V
  obtain ⟨e, he⟩ := exists_high_indices 0 n (by simpa [IsConsecutiveLabeling, n] using hg)
  have hsum : (∑ i : Fin n, (i.val + 1)) = n * (n + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i + 1)]
    simpa [sum_range_succ', Nat.mul_comm] using (sum_range_id (n + 1))
  calc
    (∑ v, g v) = ∑ i : Fin n, label i := by
      simpa only [he, Nat.cast_zero, zero_add] using (e.sum_comp g).symm
    _ = (n * (n + 1) / 2 : ℕ) := by
      simpa [label] using congrArg (fun a : ℕ => (a : ℤ)) hsum

private theorem four_zero_base_order_lower {s : ℕ} {G : Digraph V} {g : V → ℤ}
    {H : Digraph W} {h : W → ℤ} {P : V → W → Prop} {Q : W → V → Prop}
    (A : Attachment s G g H h P Q) (hs : 3 ≤ s) (hk : Fintype.card W = 4)
    (hz : edgeCount H = 0) :
    s ≤ Fintype.card V ∧ (s % 4 = 1 ∨ s % 4 = 2 → s + 1 ≤ Fintype.card V) := by
  classical
  have hle : s ≤ Fintype.card V := A.card_sites ▸ card_le_univ (sites P Q)
  refine ⟨hle, fun hres => ?_⟩
  by_contra! hlt
  have hn : Fintype.card V = s := by omega
  have hall : sites P Q = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, A.card_sites, hn]
  obtain ⟨e, he⟩ := exists_high_indices (Fintype.card V) 4 (hk ▸ high_labels A)
  let b (v : V) : ℤ := sign (Q (e 0) v) (P v (e 0))
  have hb (v : V) : b v = 1 ∨ b v = -1 := by
    obtain ⟨ε, hε, hrow⟩ := active_four_row A (by omega) e he v (hall ▸ mem_univ v)
    have hfirst : b v = ε := by simpa [b, pattern, pairIn] using hrow 0
    rwa [hfirst]
  have hH : H = ⊥ := by
    ext x y
    refine ⟨fun hxy => ?_, False.elim⟩
    have hpos : 0 < edgeCount H := Fintype.card_pos_iff.mpr ⟨⟨(x, y), hxy⟩⟩
    omega
  have hbal : (∑ v, b v * g v) = 0 := by
    simpa [hall, b, hH, empty_weight] using (weight_high_eq_cross A (e 0)).symm
  -- Every column sign is congruent to one modulo two.
  have hparity (v : V) : g v = b v * g v + 2 * (if b v = -1 then g v else 0) := by
    rcases hb v with hv | hv
    · simp [hv]
    · simp [hv]
      omega
  have heven : (∑ v, g v) = 2 * ∑ v, if b v = -1 then g v else 0 := by
    calc
      (∑ v, g v) = ∑ v, (b v * g v + 2 * (if b v = -1 then g v else 0)) :=
        sum_congr rfl (fun v _ => hparity v)
      _ = _ := by rw [sum_add_distrib, hbal, zero_add, mul_sum]
  rw [sum_consecutive_labels A.baseDDM.1, hn] at heven
  have hodd := triangular_odd hres
  omega

end D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
