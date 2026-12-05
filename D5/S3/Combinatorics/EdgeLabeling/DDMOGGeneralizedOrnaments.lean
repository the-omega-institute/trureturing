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
private theorem counts_eq_empty_of_le_three {s k : ℕ} (hs : 0 < s) (hk : k ≤ 3) :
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

private def padHigh {A : Type} {p t : ℕ} (P : A → Fin p → Prop) :
    A → (Fin p ⊕ Fin t) → Prop
  | a, .inl x => P a x
  | _, .inr _ => False

private theorem padded_edgeCount {p t : ℕ} (H : Digraph (Fin p)) :
    edgeCount (join H (⊥ : Digraph (Fin t)) (fun _ _ => False) (fun _ _ => False)) =
      edgeCount H := by
  classical
  unfold edgeCount
  apply Fintype.card_congr
  symm
  exact Equiv.ofBijective (fun a => ⟨(Sum.inl a.val.1, Sum.inl a.val.2), a.property⟩) (by
    constructor
    · rintro ⟨⟨x, y⟩, hxy⟩ ⟨⟨u, v⟩, huv⟩ h
      cases h
      rfl
    · rintro ⟨⟨x | x, y | y⟩, hxy⟩
      · exact ⟨⟨(x, y), hxy⟩, rfl⟩
      · exact False.elim hxy
      · exact False.elim hxy
      · exact False.elim hxy)

private theorem padded_witness {n p t s : ℕ} (H : Digraph (Fin p))
    (P : Fin n → Fin p → Prop) (Q : Fin p → Fin n → Prop)
    (ho : Std.Asymm H.Adj)
    (hdisj : ∀ v x, ¬ (P v x ∧ Q x v))
    (hs : (sites P Q).card = s)
    (base_balance : ∀ v, contribution (fun i => (n : ℤ) + label i)
      (fun x => Q x v) (P v) = 0)
    (high_balance : ∀ x, weight H (fun i => (n : ℤ) + label i) x +
      contribution label (fun v => P v x) (Q x) = 0) :
    edgeCount H ∈ Counts s (p + t) := by
  classical
  let K := join H (⊥ : Digraph (Fin t)) (fun _ _ => False) (fun _ _ => False)
  let h (x : Fin p ⊕ Fin t) := (n : ℤ) + label (finSumFinEquiv x)
  let P' : Fin n → Fin p ⊕ Fin t → Prop := padHigh P
  let Q' (x : Fin p ⊕ Fin t) (v : Fin n) := padHigh (fun v x => Q x v) v x
  have hi (x : Fin p) : h (.inl x) = (n : ℤ) + label x := by
    simp [h, label]
  have hs' : sites P' Q' = sites P Q := by
    ext v
    simp only [sites, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x | x, hx⟩
      · exact ⟨x, hx⟩
      · exact (hx.elim id id).elim
    · rintro ⟨x, hx⟩
      exact ⟨.inl x, hx⟩
  have hh : Set.BijOn h Set.univ
      (Set.Icc ((Fintype.card (Fin n) : ℤ) + 1)
        ((Fintype.card (Fin n) : ℤ) + Fintype.card (Fin p ⊕ Fin t))) := by
    simp only [Fintype.card_sum, Fintype.card_fin, ← Nat.cast_add]
    exact (shifted_label_bijOn n (p + t)).comp finSumFinEquiv.bijective.bijOn_univ
  refine ⟨Fin n, Fin p ⊕ Fin t, inferInstance, inferInstance, ⊥, label, K, h, P', Q',
    by simp, ⟨⟨label_consecutive n, 0, empty_weight label⟩, ?_,
      ⟨consecutive_join (label_consecutive n) hh, 0, ?_⟩, hs' ▸ hs⟩, padded_edgeCount H⟩
  · apply asymm_def.mpr
    rintro (v | (x | x)) (u | (y | y)) hab hba
    all_goals first | exact hab.elim | exact (asymm_def.mp ho hab) hba |
      exact hdisj _ _ ⟨hab, hba⟩ | exact hdisj _ _ ⟨hba, hab⟩
  · rintro (v | (x | x))
    · rw [join_weight_base, empty_weight, zero_add]
      simpa [contribution, P', Q', padHigh, Fintype.sum_sum_type, hi] using base_balance v
    · have hh' : h = Sum.elim (fun i : Fin p => (n : ℤ) + label i) (fun y => h (.inr y)) := by
        funext y
        rcases y with y | y
        · exact hi y
        · rfl
      rw [join_weight_high]
      have hw : weight K h (.inl x) = weight H (fun i => (n : ℤ) + label i) x := by
        dsimp only [K]
        rw [hh', join_weight_base]
        simp [contribution]
      rw [hw]
      exact high_balance x
    · rw [join_weight_high]
      simp [weight, contribution, P', Q', padHigh, K, join, Fintype.sum_sum_type]

private def digraphOfArcs {p : ℕ} (arcs : Finset (Fin p × Fin p)) : Digraph (Fin p) :=
  ⟨fun x y => (x, y) ∈ arcs⟩

private theorem edgeCount_ofArcs {p : ℕ} (arcs : Finset (Fin p × Fin p)) :
    edgeCount (digraphOfArcs arcs) = arcs.card := by
  classical
  rw [edgeCount, Fintype.card_subtype]
  congr 1
  ext e
  simp [digraphOfArcs]

private def singleArcs : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (2, 3), (3, 0)}

private def fourArcs : Finset (Fin 4 × Fin 4) := {(1, 0), (2, 0), (0, 3)}

private def fiveArcs : Finset (Fin 5 × Fin 5) := {(1, 0), (0, 4)}

private def pairIn (x : Fin 4) : Prop := x = 0 ∨ x = 3
private def pairOut (x : Fin 4) : Prop := x = 1 ∨ x = 2

open Classical in
private noncomputable def pattern (i : Fin 4) : ℤ := if pairIn i then 1 else -1

private theorem one_witness (t : ℕ) : 4 ∈ Counts 1 (4 + t) := by
  have hcard : edgeCount (digraphOfArcs singleArcs) = 4 := by
    rw [edgeCount_ofArcs]
    decide +kernel
  suffices hh : edgeCount (digraphOfArcs singleArcs) ∈ Counts 1 (4 + t) by
    rwa [hcard] at hh
  apply padded_witness (digraphOfArcs singleArcs)
    (fun (v : Fin 2) x => v = 1 ∧ pairOut x) (fun x v => v = 1 ∧ pairIn x)
  · apply asymm_def.mpr
    intro x y
    fin_cases x <;> fin_cases y <;> simp [digraphOfArcs, singleArcs]
  · intro v x
    fin_cases x <;> simp [pairIn, pairOut]
  · have he : sites (fun (v : Fin 2) x => v = 1 ∧ pairOut x)
        (fun x v => v = 1 ∧ pairIn x) = {1} := by
      ext v
      simp only [sites, mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨?_, fun hv => ⟨0, Or.inr ⟨hv, Or.inl rfl⟩⟩⟩
      rintro ⟨x, hx | hx⟩ <;> exact hx.1
    simp [he]
  · intro v
    fin_cases v <;> norm_num [contribution, pairIn, pairOut, label, Fin.sum_univ_succ]
  · intro x
    fin_cases x <;>
      norm_num [weight, digraphOfArcs, singleArcs, contribution, pairIn, pairOut, label,
        Fin.sum_univ_succ]

private theorem two_four_witness : 3 ∈ Counts 2 4 := by
  have hcard : edgeCount (digraphOfArcs fourArcs) = 3 := by
    rw [edgeCount_ofArcs]
    decide +kernel
  suffices hh : edgeCount (digraphOfArcs fourArcs) ∈ Counts 2 (4 + 0) by
    rwa [hcard] at hh
  apply padded_witness (digraphOfArcs fourArcs)
    (fun _ : Fin 2 => pairOut) (fun x (_ : Fin 2) => pairIn x)
  · apply asymm_def.mpr
    intro x y
    fin_cases x <;> fin_cases y <;> simp [digraphOfArcs, fourArcs]
  · intro v x
    fin_cases x <;> simp [pairIn, pairOut]
  · have he : sites (fun _ : Fin 2 => pairOut) (fun x (_ : Fin 2) => pairIn x) = univ := by
      ext v
      simp only [sites, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨0, Or.inr (Or.inl rfl)⟩
    simp [he]
  · intro v
    norm_num [contribution, pairIn, pairOut, label, Fin.sum_univ_succ]
  · intro x
    fin_cases x <;>
      norm_num [weight, digraphOfArcs, fourArcs, contribution, pairIn, pairOut, label,
        Fin.sum_univ_succ]

private theorem two_five_witness (t : ℕ) : 2 ∈ Counts 2 (5 + t) := by
  have hcard : edgeCount (digraphOfArcs fiveArcs) = 2 := by
    rw [edgeCount_ofArcs]
    decide +kernel
  suffices hh : edgeCount (digraphOfArcs fiveArcs) ∈ Counts 2 (5 + t) by
    rwa [hcard] at hh
  apply padded_witness (digraphOfArcs fiveArcs)
    (fun (_ : Fin 2) x => x = 0 ∨ x = 1) (fun x (_ : Fin 2) => x = 4)
  · apply asymm_def.mpr
    intro x y
    fin_cases x <;> fin_cases y <;> simp [digraphOfArcs, fiveArcs]
  · intro v x
    fin_cases x <;> simp
  · have he : sites (fun (_ : Fin 2) (x : Fin 5) => x = 0 ∨ x = 1)
        (fun x (_ : Fin 2) => x = 4) = univ := by
      ext v
      simp only [sites, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨4, Or.inr rfl⟩
    simp [he]
  · intro v
    norm_num [contribution, label, Fin.sum_univ_succ]
  · intro x
    fin_cases x <;> norm_num [weight, digraphOfArcs, fiveArcs, contribution, label, Fin.sum_univ_succ]

private theorem sign_of_values {z : ℤ} (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    sign (z = 1) (z = -1) = z ∧ sign (z = -1) (z = 1) = -z := by
  rcases hz with rfl | rfl | rfl <;> norm_num [sign]

private theorem product_witness (r t : ℕ) (hr : 2 ≤ r) : 0 ∈ Counts (r + 1) (4 + t) := by
  classical
  let total : ℕ := ∑ i : Fin r, (i.val + 1)
  have htotal : r < total := by
    let j : Fin r := ⟨r - 1, by omega⟩
    have hne : (⟨0, by omega⟩ : Fin r) ≠ j := by
      intro he
      have := congrArg Fin.val he
      change 0 = r - 1 at this
      omega
    have hsub : ({⟨0, by omega⟩, j} : Finset (Fin r)) ⊆ univ := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun i : Fin r => i.val + 1)
      hsub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hne), sum_singleton] at hle
    change 1 + (r - 1 + 1) ≤ total at hle
    omega
  let extra := total - (r + 1)
  let n := r + extra + 1
  have hn : n = total := by dsimp [n, extra]; omega
  let b (v : Fin n) : ℤ := if v.val < r then 1 else if v.val = r + extra then -1 else 0
  let a := pattern
  have hb (v : Fin n) : b v = -1 ∨ b v = 0 ∨ b v = 1 := by
    dsimp [b]
    split
    · simp
    · split <;> simp
  have ha (x : Fin 4) : a x = 1 ∨ a x = -1 := by
    by_cases hx : pairIn x <;> simp [a, pattern, hx]
  have hproduct (v : Fin n) (x : Fin 4) :
      b v * a x = -1 ∨ b v * a x = 0 ∨ b v * a x = 1 := by
    rcases hb v with h | h | h <;> rcases ha x with hx | hx <;> simp [h, hx]
  have base_sum : (∑ v, b v * label v) = 0 := by
    change (∑ v : Fin (r + extra + 1), b v * label v) = 0
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
    have first (i : Fin r) :
        b (i.castAdd extra).castSucc * label (i.castAdd extra).castSucc = label i := by
      simp [b, i.isLt, label]
    have middle (i : Fin extra) :
        b (i.natAdd r).castSucc * label (i.natAdd r).castSucc = 0 := by
      have hi := i.isLt
      have hlt : ¬r + i.val < r := by omega
      have hne : i.val ≠ extra := Nat.ne_of_lt hi
      simp [b, hlt, hne]
    have last : b (Fin.last (r + extra)) * label (Fin.last (r + extra)) = -(n : ℤ) := by
      have hlt : ¬ r + extra < r := by omega
      simp [b, hlt, label, n]
    rw [show (∑ i : Fin r, b (i.castAdd extra).castSucc * label (i.castAdd extra).castSucc) =
      ∑ i : Fin r, label i from sum_congr rfl (fun i _ => first i),
      show (∑ i : Fin extra, b (i.natAdd r).castSucc * label (i.natAdd r).castSucc) = 0 from
        sum_eq_zero (fun i _ => middle i), add_zero, last]
    have hcast : (∑ i : Fin r, label i) = (total : ℤ) := by
      simp [label, total]
    rw [hcast, hn, add_neg_cancel]
  have high_sum : (∑ x, a x * ((n : ℤ) + label x)) = 0 := by
    simp [a, pattern, pairIn, label, Fin.sum_univ_succ]
    omega
  let P (v : Fin n) (x : Fin 4) := b v * a x = -1
  let Q (x : Fin 4) (v : Fin n) := b v * a x = 1
  have hs : (sites P Q).card = r + 1 := by
    let e : Fin r ↪ Fin n := ⟨fun i => (i.castAdd extra).castSucc, by
      intro i j he; exact Fin.ext (congrArg (fun x : Fin n => x.val) he)⟩
    let active : Finset (Fin n) := univ.map e
    have hm (v : Fin n) : v ∈ active ↔ v.val < r := by
      rw [mem_map]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, -, rfl⟩
        exact i.isLt
      · intro hv
        exact ⟨⟨v.val, hv⟩, mem_univ _, Fin.ext rfl⟩
    have he : sites P Q = insert (Fin.last (r + extra)) active := by
      ext v
      simp only [sites, mem_filter, mem_univ, true_and, mem_insert, hm]
      have nonzero : b v ≠ 0 ↔ v = Fin.last (r + extra) ∨ v.val < r := by
        simp only [b]
        by_cases hv : v.val < r
        · simp [hv]
        · simp [hv, Fin.ext_iff]
      rw [← nonzero]
      constructor
      · rintro ⟨x, hx⟩ he
        simp [P, Q, he] at hx
      · intro hv
        refine ⟨0, ?_⟩
        have ha0 : a 0 = 1 := by norm_num [a, pattern, pairIn]
        rcases hb v with hb' | hb' | hb'
        · exact Or.inl (by simp [P, ha0, hb'])
        · exact (hv hb').elim
        · exact Or.inr (by simp [Q, ha0, hb'])
    have hnot : Fin.last (r + extra) ∉ active := by
      rw [hm]
      exact Nat.not_lt.mpr (Nat.le_add_right r extra)
    rw [he, card_insert_of_notMem hnot]
    simp [active]
  have hw : edgeCount (⊥ : Digraph (Fin 4)) ∈ Counts (r + 1) (4 + t) := by
    apply padded_witness (⊥ : Digraph (Fin 4)) P Q
    · exact asymm_def.mpr (fun _ _ h => h.elim)
    · rintro v x ⟨hp, hq⟩
      change b v * a x = -1 at hp
      change b v * a x = 1 at hq
      omega
    · exact hs
    · intro v
      rw [contribution_eq_sum]
      simp only [P, Q, fun x => (sign_of_values (hproduct v x)).1, mul_assoc, ← mul_sum, high_sum,
        mul_zero]
    · intro x
      rw [empty_weight, zero_add, contribution_eq_sum]
      simp only [P, Q, fun v => (sign_of_values (hproduct v x)).2, neg_mul, sum_neg_distrib]
      have he (v : Fin n) : b v * a x * label v = b v * label v * a x := by
        rw [mul_right_comm]
      simp only [he, ← sum_mul, base_sum, zero_mul, neg_zero]
  rwa [empty_edgeCount] at hw

/-- Three or more attachment sites and four or more high vertices admit an edgeless ornament. -/
private theorem counts_isLeast_zero {s k : ℕ} (hs : 3 ≤ s) (hk : 4 ≤ k) : IsLeast (Counts s k) 0 := by
  have he := product_witness (s - 1) (k - 4) (by omega)
  rw [show s - 1 + 1 = s by omega, show 4 + (k - 4) = k by omega] at he
  exact ⟨he, fun _ _ => Nat.zero_le _⟩

open Classical in
private noncomputable def rowNeighbors (P : V → W → Prop) (Q : W → V → Prop) (v : V) :
    Finset W := univ.filter fun x => P v x ∨ Q x v

open Classical in
private noncomputable def columnNeighbors (P : V → W → Prop) (Q : W → V → Prop) (x : W) :
    Finset V := univ.filter fun v => P v x ∨ Q x v

omit [Fintype V] [Fintype W] in
private theorem join_oriented_high {G : Digraph V} {H : Digraph W}
    {P : V → W → Prop} {Q : W → V → Prop}
    (ho : Std.Asymm (join G H P Q).Adj) : Std.Asymm H.Adj :=
  asymm_def.mpr fun x y hxy hyx => asymm_def.mp ho
    (show (join G H P Q).Adj (.inr x) (.inr y) from hxy) hyx

open Classical in
private theorem join_degree_high {G : Digraph V} {H : Digraph W}
    {P : V → W → Prop} {Q : W → V → Prop} (ho : Std.Asymm (join G H P Q).Adj) (x : W) :
    (join G H P Q).toSimpleGraphInclusive.degree (.inr x) =
      (columnNeighbors P Q x).card + H.toSimpleGraphInclusive.degree x := by
  have hn : (join G H P Q).toSimpleGraphInclusive.neighborFinset (.inr x) =
      (columnNeighbors P Q x).disjSum (H.toSimpleGraphInclusive.neighborFinset x) := by
    ext z
    rcases z with v | y
    · simp only [SimpleGraph.mem_neighborFinset, underlying_adj_iff ho]
      simp [join, columnNeighbors, or_comm]
    · simp only [SimpleGraph.mem_neighborFinset, underlying_adj_iff ho,
        Finset.inr_mem_disjSum]
      exact (underlying_adj_iff (join_oriented_high ho) x y).symm
  rw [SimpleGraph.degree, hn, card_disjSum, SimpleGraph.degree]

open Classical in
private theorem row_degree {P : V → W → Prop} {Q : W → V → Prop}
    (ho : Std.Asymm (join (⊥ : Digraph V) (⊥ : Digraph W) P Q).Adj) (v : V) :
    (join (⊥ : Digraph V) (⊥ : Digraph W) P Q).toSimpleGraphInclusive.degree (.inl v) =
      (rowNeighbors P Q v).card := by
  have hn : (join (⊥ : Digraph V) (⊥ : Digraph W) P Q).toSimpleGraphInclusive.neighborFinset
      (.inl v) = (∅ : Finset V).disjSum (rowNeighbors P Q v) := by
    ext z
    rcases z with u | x
    · simp only [SimpleGraph.mem_neighborFinset, underlying_adj_iff ho]
      simp [join]
    · simp only [SimpleGraph.mem_neighborFinset, underlying_adj_iff ho]
      simp [join, rowNeighbors]
  rw [SimpleGraph.degree, hn, card_disjSum, card_empty, zero_add]

private theorem consecutive_pos_and_injective {A : Type} [Fintype A] {f : A → ℤ}
    (hf : IsConsecutiveLabeling f) : (∀ v, 0 < f v) ∧ Function.Injective f := by
  refine ⟨fun v => ?_, fun v u he => hf.injOn (Set.mem_univ v) (Set.mem_univ u) he⟩
  have hv := (hf.mapsTo (Set.mem_univ v)).1
  omega

open Classical in
private theorem cross_degree_lower {s : ℕ} {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} {P : V → W → Prop} {Q : W → V → Prop}
    (A : Attachment s G g H h P Q) {v : V} (hv : v ∈ sites P Q) :
    3 ≤ (rowNeighbors P Q v).card := by
  have ho : Std.Asymm (join (⊥ : Digraph V) (⊥ : Digraph W) P Q).Adj := by
    apply asymm_def.mpr
    rintro (v | x) (u | y) hab hba
    · exact hab.elim
    · exact asymm_def.mp A.oriented
        (show (join G H P Q).Adj (.inl v) (.inr y) from hab) hba
    · exact asymm_def.mp A.oriented
        (show (join G H P Q).Adj (.inr x) (.inl u) from hab) hba
    · exact hab.elim
  have hw : weight (join (⊥ : Digraph V) (⊥ : Digraph W) P Q) (Sum.elim g h) (.inl v) = 0 := by
    rw [join_weight_base, empty_weight, zero_add, contribution_eq_sum]
    exact balanced_base_row A v
  have hpos : 0 < (join (⊥ : Digraph V) (⊥ : Digraph W) P Q).toSimpleGraphInclusive.degree
      (.inl v) := by
    rw [row_degree ho]
    obtain ⟨x, hx⟩ := (mem_filter.mp hv).2
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  rw [← row_degree ho v]
  obtain ⟨hp, hi⟩ := consecutive_pos_and_injective A.jointDDM.1
  exact three_le_degree ho hp hi (.inl v) hpos hw

open Classical in
private theorem column_degree_le_sites {P : V → W → Prop} {Q : W → V → Prop}
    (x : W) : (columnNeighbors P Q x).card ≤ (sites P Q).card := by
  exact card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, x, (mem_filter.mp hv).2⟩

open Classical in
private theorem joined_degree_lower {s : ℕ} {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} {P : V → W → Prop} {Q : W → V → Prop}
    (A : Attachment s G g H h P Q) (x : W)
    (hx : 0 < (columnNeighbors P Q x).card + H.toSimpleGraphInclusive.degree x) :
    3 ≤ (columnNeighbors P Q x).card + H.toSimpleGraphInclusive.degree x := by
  rw [← join_degree_high A.oriented] at hx ⊢
  obtain ⟨hp, hi⟩ := consecutive_pos_and_injective A.jointDDM.1
  exact three_le_degree A.oriented hp hi (.inr x) hx (weight_eq_zero A.jointDDM (.inr x))

open Classical in
private theorem incident_internal_degree {s : ℕ} {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} {P : V → W → Prop} {Q : W → V → Prop}
    (A : Attachment s G g H h P Q) (hs : s ≤ 2) {v : V} {x : W}
    (hx : x ∈ rowNeighbors P Q v) : 0 < H.toSimpleGraphInclusive.degree x := by
  have hcol : 0 < (columnNeighbors P Q x).card :=
    card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩⟩
  have hu := column_degree_le_sites (P := P) (Q := Q) x
  rw [A.card_sites] at hu
  have hl := joined_degree_lower A x (by omega)
  omega

open Classical in
private theorem degree_sum {H : Digraph W} (ho : Std.Asymm H.Adj) :
    (∑ x, H.toSimpleGraphInclusive.degree x) = 2 * edgeCount H := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, edgeCount_eq_card_edgeFinset H ho]

open Classical in
private theorem two_lower {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} {P : V → W → Prop} {Q : W → V → Prop}
    (A : Attachment 2 G g H h P Q) : 2 ≤ edgeCount H := by
  obtain ⟨v, hv⟩ := card_pos.mp (A.card_sites.symm ▸ (by decide : 0 < 2))
  have hr := cross_degree_lower A hv
  have hd := degree_sum (join_oriented_high A.oriented)
  have hh : (rowNeighbors P Q v).card ≤ ∑ x, H.toSimpleGraphInclusive.degree x := by
    rw [card_eq_sum_ones]
    exact (sum_le_sum fun x hx => incident_internal_degree A (by decide) hx).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
  omega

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

open Classical in
private theorem weight_eq_sum_neighbors {H : Digraph W} (ho : Std.Asymm H.Adj)
    (h : W → ℤ) (x : W) :
    weight H h x = ∑ y ∈ H.toSimpleGraphInclusive.neighborFinset x,
      sign (H.Adj y x) (H.Adj x y) * h y := by
  change contribution h (fun y => H.Adj y x) (H.Adj x) = _
  rw [contribution_eq_sum]
  refine (sum_subset (subset_univ _) ?_).symm
  intro y _ hy
  have hn : ¬(H.Adj x y ∨ H.Adj y x) := by
    simpa [SimpleGraph.mem_neighborFinset, underlying_adj_iff ho] using hy
  simp [sign, not_or.mp hn]

omit [Fintype W] in
private theorem sign_value_of_adj {H : Digraph W} (ho : Std.Asymm H.Adj) {x y : W}
    (hxy : H.toSimpleGraphInclusive.Adj x y) :
    sign (H.Adj y x) (H.Adj x y) = 1 ∨ sign (H.Adj y x) (H.Adj x y) = -1 := by
  have he := (underlying_adj_iff ho x y).mp hxy
  rcases he with he | he
  · exact Or.inr (by classical simp [sign, he, asymm_def.mp ho he])
  · exact Or.inl (by classical simp [sign, he, asymm_def.mp ho he])

set_option maxHeartbeats 1200000 in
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
private theorem two_four_lower {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} {P : V → W → Prop} {Q : W → V → Prop}
    (A : Attachment 2 G g H h P Q) (hcard : Fintype.card W = 4) :
    3 ≤ edgeCount H := by
  let n := Fintype.card V
  have hn : 2 ≤ n := A.card_sites ▸ (card_le_univ (sites P Q))
  obtain ⟨e, he⟩ := exists_high_indices n 4 (hcard ▸ high_labels A)
  have row (v : V) (hv : v ∈ sites P Q) :
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ i, sign (Q (e i) v) (P v (e i)) = ε * pattern i := by
    obtain ⟨x, hx⟩ : ∃ x, P v x ∨ Q x v := (mem_filter.mp hv).2
    have hz : (∑ i, sign (Q (e i) v) (P v (e i)) * ((n : ℤ) + label i)) = 0 := by
      simp only [← he]
      exact (e.sum_comp (fun x => sign (Q x v) (P v x) * h x)).trans (balanced_base_row A v)
    refine four_row n hn _ (fun _ => sign_bounds _ _) hz ⟨e.symm x, ?_⟩
    simp only [Equiv.apply_symm_apply]
    apply (sign_ne_zero ?_).mpr hx.symm
    rintro ⟨hq, hp⟩
    exact (asymm_def.mp A.oriented
      (show (join G H P Q).Adj (.inr x) (.inl v) from hq)) hp
  choose ε hε hεrow using row
  obtain ⟨v, hv⟩ := card_pos.mp (A.card_sites.symm ▸ (by decide : 0 < 2))
  have hdeg (x : W) : 0 < H.toSimpleGraphInclusive.degree x := by
    obtain ⟨i, rfl⟩ := e.surjective x
    apply incident_internal_degree A (by decide) (v := v)
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra! hc
    have hh := hεrow v hv i
    have hs := hε v hv
    rcases hs with hs | hs <;> simp [sign, hc.1, hc.2, pattern, hs] at hh <;> split at hh <;> omega
  let C : ℤ := ∑ v : sites P Q, ε v v.property * g v
  have hweight (i : Fin 4) : weight H h (e i) = pattern i * C := by
    rw [weight_high_eq_cross A, ← sum_attach]
    simp only [C, mul_sum]
    apply sum_congr rfl
    intro v _
    rw [hεrow v v.property i, mul_assoc, mul_left_comm]
  have habs (x : W) : |weight H h x| = |C| := by
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [hweight]
    by_cases hp : pairIn i <;> simp [pattern, hp]
  by_contra! hsmall
  let U := H.toSimpleGraphInclusive
  have hsum : ∑ x, U.degree x = 2 * edgeCount H := degree_sum (join_oriented_high A.oriented)
  have hone (x : W) : U.degree x = 1 := by
    have hh : (∑ y ∈ univ.erase x, (1 : ℕ)) ≤ ∑ y ∈ univ.erase x, U.degree y :=
      sum_le_sum (fun y _ => hdeg y)
    rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ x),
      card_univ, hcard] at hh
    have he := (sum_erase_add (s := univ) (fun y => U.degree y) (mem_univ x)).trans hsum
    have hf : 0 < U.degree x := hdeg x
    omega
  have unique (x : W) : ∃ y, U.neighborFinset x = {y} :=
    card_eq_one.mp (hone x)
  obtain ⟨x⟩ := (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W))
  obtain ⟨y, hy⟩ := unique x
  have hxy : U.Adj x y := (SimpleGraph.mem_neighborFinset U x y).mp (hy ▸ mem_singleton_self y)
  have hx : U.neighborFinset y = {x} := by
    obtain ⟨z, hz⟩ := unique y
    have hm : x ∈ U.neighborFinset y := (SimpleGraph.mem_neighborFinset U y x).mpr hxy.symm
    rw [hz, mem_singleton] at hm
    rwa [← hm] at hz
  have pos (z : W) : 0 ≤ h z := by
    have hh := ((high_labels A).mapsTo (Set.mem_univ z)).1
    omega
  have abs_neighbor (a b : W) (hh : U.neighborFinset a = {b}) :
      |weight H h a| = h b := by
    rw [weight_eq_sum_neighbors (join_oriented_high A.oriented)]
    change |∑ y ∈ U.neighborFinset a, sign (H.Adj y a) (H.Adj a y) * h y| = h b
    rw [hh, sum_singleton]
    have hh' : U.Adj a b := (SimpleGraph.mem_neighborFinset U a b).mp (hh ▸ mem_singleton_self b)
    rcases sign_value_of_adj (join_oriented_high A.oriented) hh' with hs | hs <;>
      simp [hs, abs_of_nonneg (pos b)]
  have heq : h x = h y := (abs_neighbor y x hx).symm.trans
    ((habs y).trans ((habs x).symm.trans (abs_neighbor x y hy)))
  have hsame : x = y := (high_labels A).injOn (Set.mem_univ _) (Set.mem_univ _) heq
  exact U.ne_of_adj hxy hsame

open Classical in
private theorem one_lower {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} {P : V → W → Prop} {Q : W → V → Prop}
    (A : Attachment 1 G g H h P Q) : 4 ≤ edgeCount H := by
  by_contra! hsmall
  obtain ⟨v, hv⟩ := card_eq_one.mp A.card_sites
  have hv' : v ∈ sites P Q := by simp [hv]
  let U := H.toSimpleGraphInclusive
  let S := rowNeighbors P Q v
  let T := univ.filter fun x => 0 < U.degree x
  have hS : 3 ≤ S.card := cross_degree_lower A hv'
  have hST : S ⊆ T := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, incident_internal_degree A (by decide) hx⟩
  have hdegree (x : W) (hx : x ∈ T) : 2 ≤ U.degree x := by
    have hcol := column_degree_le_sites (P := P) (Q := Q) x
    rw [A.card_sites] at hcol
    have hpos := (mem_filter.mp hx).2
    have hlarge := joined_degree_lower A x (by
      change 0 < (columnNeighbors P Q x).card + U.degree x
      omega)
    change 3 ≤ (columnNeighbors P Q x).card + U.degree x at hlarge
    omega
  have hsum : (∑ x, U.degree x) = 2 * edgeCount H := degree_sum (join_oriented_high A.oriented)
  have hT : 2 * T.card ≤ ∑ x, U.degree x := by
    have hle : (∑ x ∈ T, (2 : ℕ)) ≤ ∑ x ∈ T, U.degree x := sum_le_sum hdegree
    rw [sum_const, nsmul_eq_mul, mul_comm] at hle
    exact hle.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
  have hSTcard : S.card ≤ T.card := card_le_card hST
  have hScard : S.card = 3 := by omega
  have hequal : S = T := by
    apply eq_of_subset_of_card_le hST
    omega
  have hnbr (x : W) (hx : x ∈ S) : U.neighborFinset x = S.erase x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      have hxy := (SimpleGraph.mem_neighborFinset U x y).mp hy
      have hpos : 0 < U.degree y := (U.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩
      apply mem_erase.mpr
      exact ⟨(U.ne_of_adj hxy).symm, hequal ▸ mem_filter.mpr ⟨mem_univ _, hpos⟩⟩
    · rw [card_erase_of_mem hx]
      have hd := hdegree x (hST hx)
      change S.card - 1 ≤ U.degree x
      omega
  have hbase := (A.baseDDM.1.mapsTo (Set.mem_univ v)).1
  have hbase_upper := (A.baseDDM.1.mapsTo (Set.mem_univ v)).2
  have hhigh (x : W) := ((high_labels A).mapsTo (Set.mem_univ x)).1
  have hweight (x : W) (hx : x ∈ S) : weight H h x = g v ∨ weight H h x = -g v := by
    have hx' : P v x ∨ Q x v := (mem_filter.mp hx).2
    rw [weight_high_eq_cross A, hv, sum_singleton]
    rcases hx' with hp | hq
    · have hq : ¬ Q x v := asymm_def.mp A.oriented
        (show (join G H P Q).Adj (.inl v) (.inr x) from hp)
      exact Or.inr (by simp [sign, hp, hq])
    · have hp : ¬ P v x := asymm_def.mp A.oriented
        (show (join G H P Q).Adj (.inr x) (.inl v) from hq)
      exact Or.inl (by simp [sign, hp, hq])
  have gap (x y z : W) (hx : x ∈ S) (hyz : y ≠ z)
      (hn : U.neighborFinset x = {y, z}) :
      h y - h z = g v ∨ h y - h z = -g v := by
    have hw := hweight x hx
    rw [weight_eq_sum_neighbors (join_oriented_high A.oriented)] at hw
    change (∑ w ∈ U.neighborFinset x, sign (H.Adj w x) (H.Adj x w) * h w) = g v ∨
      (∑ w ∈ U.neighborFinset x, sign (H.Adj w x) (H.Adj x w) * h w) = -g v at hw
    rw [hn, sum_insert (by simpa using hyz), sum_singleton] at hw
    have hy : U.Adj x y := (SimpleGraph.mem_neighborFinset U x y).mp (hn ▸ by simp)
    have hz : U.Adj x z := (SimpleGraph.mem_neighborFinset U x z).mp (hn ▸ by simp)
    have hyhigh := hhigh y
    have hzhigh := hhigh z
    rcases sign_value_of_adj (join_oriented_high A.oriented) hy with sy | sy <;>
      rcases sign_value_of_adj (join_oriented_high A.oriented) hz with sz | sz <;>
      rw [sy, sz] at hw <;> omega
  obtain ⟨a, b, c, hab, hac, hbc, hSet⟩ := card_eq_three.mp hScard
  have hn_a : U.neighborFinset a = {b, c} := by
    rw [hnbr a (by simp [hSet]), hSet]
    ext y
    simp only [mem_erase, mem_insert, mem_singleton]
    grind
  have hn_b : U.neighborFinset b = {a, c} := by
    rw [hnbr b (by simp [hSet]), hSet]
    ext y
    simp only [mem_erase, mem_insert, mem_singleton]
    grind
  have hn_c : U.neighborFinset c = {a, b} := by
    rw [hnbr c (by simp [hSet]), hSet]
    ext y
    simp only [mem_erase, mem_insert, mem_singleton]
    grind
  have ga := gap a b c (by simp [hSet]) hbc hn_a
  have gb := gap b a c (by simp [hSet]) hac hn_b
  have gc := gap c a b (by simp [hSet]) hab hn_c
  omega

/-- For exactly one attachment site, four internal arcs are necessary and sufficient. -/
private theorem counts_one_isLeast {k : ℕ} (hk : 4 ≤ k) : IsLeast (Counts 1 k) 4 := by
  refine ⟨?_, ?_⟩
  · simpa [Nat.add_sub_of_le hk] using one_witness (k - 4)
  · rintro _ ⟨V, W, _, _, G, g, H, h, P, Q, _, A, rfl⟩
    exact one_lower A

/-- With two sites and four high vertices, three internal arcs are necessary and sufficient. -/
private theorem counts_two_four_isLeast : IsLeast (Counts 2 4) 3 := by
  refine ⟨two_four_witness, ?_⟩
  rintro _ ⟨V, W, _, _, G, g, H, h, P, Q, hcard, A, rfl⟩
  exact two_four_lower A hcard

/-- With two sites and at least five high vertices, two internal arcs are necessary and sufficient. -/
private theorem counts_two_isLeast {k : ℕ} (hk : 5 ≤ k) : IsLeast (Counts 2 k) 2 := by
  refine ⟨?_, ?_⟩
  · simpa [Nat.add_sub_of_le hk] using two_five_witness (k - 5)
  · rintro _ ⟨V, W, _, _, G, g, H, h, P, Q, _, A, rfl⟩
    exact two_lower A

/-- The exact internal arc classification for positive attachment counts.
Every minimum is attained on an oriented join with the prescribed label blocks. -/
theorem counts_classification :
    let counts := fun p : ℕ × ℕ => Counts p.1 p.2
    ∀ s k : ℕ, 0 < s →
      if k < 4 then counts (s, k) = ∅
      else IsLeast (counts (s, k))
        (if s = 1 then 4 else if s = 2 then (if k = 4 then 3 else 2) else 0) := by
  dsimp only
  intro s k hs
  by_cases hk : k < 4
  · simpa only [ite_eq_left hk] using counts_eq_empty_of_le_three hs (show k ≤ 3 by omega)
  · simp only [ite_eq_right hk]
    by_cases h1 : s = 1
    · subst s
      simpa using counts_one_isLeast (show 4 ≤ k by omega)
    · by_cases h2 : s = 2
      · subst s
        by_cases hk4 : k = 4
        · subst k
          simpa using counts_two_four_isLeast
        · simpa [hk4] using counts_two_isLeast (show 5 ≤ k by omega)
      · simpa [h1, h2] using counts_isLeast_zero (show 3 ≤ s by omega) (show 4 ≤ k by omega)

end D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
