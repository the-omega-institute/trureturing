/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Internal arc bounds for generalized DDMOG ornaments. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
import Mathlib.Tactic.IntervalCases

/-!
# Generalized DDMOG ornaments

The attachment model is Definition 4.1 and equation (7) of Aceska, Lort,
Ripperger and Wilcher (arXiv:2611.10196v1). The internal arc count asks the
analogue of Question 1.11 for arbitrary cross arcs. The weighted sum of
Definitions 1.4–1.5 has its own attachment rule.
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

/-- Feasible internal arc counts, over finite DDM bases of unrestricted order. -/
def Counts (s k : ℕ) : Set ℕ :=
  {m | ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W)
      (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ)
      (toHigh : V → W → Prop) (toBase : W → V → Prop),
      Fintype.card W = k ∧ Attachment s G g H h toHigh toBase ∧ edgeCount H = m}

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

/-- With a positive attachment count, at least four consecutive high labels are required. -/
theorem counts_eq_empty_of_le_three {s k : ℕ} (hs : 0 < s) (hk : k ≤ 3) :
    Counts s k = ∅ := by
  classical
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro m ⟨V, W, _, _, G, g, H, h, P, Q, hcard, A, _⟩
  have hsites : (sites P Q).Nonempty := card_pos.mp (A.card_sites.symm ▸ hs)
  obtain ⟨v, hv⟩ := hsites
  obtain ⟨x, hx⟩ : ∃ x, P v x ∨ Q x v := (mem_filter.mp hv).2
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨e, he⟩ := exists_high_indices n k (hcard ▸ high_labels A)
  let c (i : Fin k) := sign (Q (e i) v) (P v (e i))
  have hzero : (∑ i, c i * ((n : ℤ) + label i)) = 0 := by
    simp only [← he, c]
    exact (e.sum_comp (fun x => sign (Q x v) (P v x) * h x)).trans
      (balanced_base_row A v)
  have hz := small_rows n k hn hk c (fun i => sign_bounds _ _) hzero (e.symm x)
  have hcontra : ¬ (Q x v ∧ P v x) := by
    rintro ⟨hq, hp⟩
    exact (asymm_def.mp A.oriented
      (show (join G H P Q).Adj (.inr x) (.inl v) from hq)) hp
  exact (sign_ne_zero hcontra).mpr hx.symm (by simpa [c] using hz)

end D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
