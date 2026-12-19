/- GID: D5/S3/Combinatorics/Graph/Cactus/CycleIntervals
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Cactus/CycleIntervals
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.CycleGraph]
   utility: none
   digest: Complementation counts marked connected induced sets by the intervals in their gaps. -/

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Finite.Lattice

/-! # Connected intervals in a cycle

Complementation counts marked connected induced sets by the intervals in their gaps.
This contributes to the maximum direction of §5.3(3) in
https://arxiv.org/pdf/2612.02504v1#page=17.
Lemma 8 gives the cycle counts.
See `Library/Combinatorics/alghafridossouolory2026connectedsets.md`.

admission_basis: escape-witness.
-/

set_option autoImplicit false

noncomputable section

namespace CactusCyclePrerequisites

open SimpleGraph

variable {m : ℕ}

/-- The arc of the vertices `a, a + 1, …, a + (i - 1)` of the cycle on `Fin (m + 3)`. -/
def arc (a : Fin (m + 3)) (i : ℕ) : Finset (Fin (m + 3)) :=
  Finset.univ.filter fun x => (x - a).val < i

theorem mem_arc {a x : Fin (m + 3)} {i : ℕ} : x ∈ arc a i ↔ (x - a).val < i := by
  simp [arc]

private theorem adj_iff {u v : Fin (m + 3)} :
    (cycleGraph (m + 3)).Adj u v ↔ u = v + 1 ∨ v = u + 1 := by
  rw [show (cycleGraph (m + 3)).Adj u v ↔ u - v = 1 ∨ v - u = 1 from cycleGraph_adj]
  constructor <;> rintro (h | h)
  · left; rw [← h]; abel
  · right; rw [← h]; abel
  · left; rw [h]; abel
  · right; rw [h]; abel

private theorem val_one' : (1 : Fin (m + 3)).val = 1 := Fin.val_one (m + 1)

/-- `a + j`, written with the natural number `j < m + 3`. -/
private def pt (a : Fin (m + 3)) (j : ℕ) (hj : j < m + 3) : Fin (m + 3) := a + ⟨j, hj⟩

private theorem pt_sub (a : Fin (m + 3)) (j : ℕ) (hj : j < m + 3) : (pt a j hj - a).val = j := by
  simp [pt]

private theorem pt_succ (a : Fin (m + 3)) (j : ℕ) (hj : j + 1 < m + 3) :
    pt a (j + 1) hj = pt a j (by omega) + 1 := by
  rw [pt, pt, add_assoc]
  congr 1
  ext
  rw [Fin.val_add, val_one', Nat.mod_eq_of_lt hj]

private theorem eq_pt (a x : Fin (m + 3)) : x = pt a (x - a).val (x - a).isLt := by
  simp [pt]

/-- An arc with at least one vertex induces a connected subgraph. -/
theorem arc_connected (a : Fin (m + 3)) (i : ℕ) (hi : 1 ≤ i) :
    ((cycleGraph (m + 3)).induce (arc a i : Set (Fin (m + 3)))).Connected := by
  have ha : a ∈ (arc a i : Set (Fin (m + 3))) := by
    simp only [Finset.mem_coe, mem_arc, sub_self, Fin.val_zero]; omega
  have reach : ∀ j (hj : j < m + 3) (hji : j < i),
      ((cycleGraph (m + 3)).induce (arc a i : Set (Fin (m + 3)))).Reachable ⟨a, ha⟩
        ⟨pt a j hj, by simp only [Finset.mem_coe, mem_arc, pt_sub]; exact hji⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj hji
      have e : (⟨pt a 0 hj, by simp only [Finset.mem_coe, mem_arc, pt_sub]; exact hji⟩ :
          ↥(arc a i : Set (Fin (m + 3)))) = ⟨a, ha⟩ := Subtype.ext (by simp [pt])
      rw [e]
    | succ j ih =>
      intro hj hji
      exact (ih (by omega) (by omega)).trans (SimpleGraph.Adj.reachable
        (show (cycleGraph (m + 3)).Adj (pt a j (by omega)) (pt a (j + 1) hj) from
          adj_iff.mpr (Or.inr (pt_succ a j hj))))
  have : Nonempty ↥(arc a i : Set (Fin (m + 3))) := ⟨⟨a, ha⟩⟩
  have hx : ∀ x : ↥(arc a i : Set (Fin (m + 3))),
      ((cycleGraph (m + 3)).induce (arc a i : Set (Fin (m + 3)))).Reachable ⟨a, ha⟩ x := by
    intro x
    have hxi : (x.1 - a).val < i := by
      have := x.2; simpa only [Finset.mem_coe, mem_arc] using this
    have := reach (x.1 - a).val (x.1 - a).isLt hxi
    convert this using 1
    exact Subtype.ext (eq_pt a x.1)
  exact ⟨fun x y => (hx x).symm.trans (hx y)⟩

/-- The vertex just before `a` is the only one at offset `m + 2` from `a`. -/
private theorem offset_top (a x : Fin (m + 3)) (h : (x - a).val = m + 2) : x + 1 = a := by
  have hx := eq_pt a x
  rw [hx, pt, add_assoc]
  conv_rhs => rw [← add_zero a]
  congr 1
  ext
  rw [Fin.val_add, val_one', h, Fin.val_zero]
  exact Nat.mod_self (m + 3)

/-- Away from offset `m + 2`, adjacent vertices have offsets differing by one. -/
private theorem offset_step (a u u' : Fin (m + 3)) (hu : (u - a).val ≠ m + 2)
    (hu' : (u' - a).val ≠ m + 2) (h : (cycleGraph (m + 3)).Adj u u') :
    (u' - a).val = (u - a).val + 1 ∨ (u - a).val = (u' - a).val + 1 := by
  have succ_val : ∀ y : Fin (m + 3), (y - a).val ≠ m + 2 →
      (y + 1 - a).val = (y - a).val + 1 := fun y hy => by
    rw [show y + 1 - a = (y - a) + 1 by abel, Fin.val_add, val_one']
    have := (y - a).isLt
    exact Nat.mod_eq_of_lt (by omega)
  rcases adj_iff.mp h with h | h
  · right; rw [h]; exact succ_val u' hu'
  · left; rw [h]; exact succ_val u hu

/-- A walk inside a set avoiding offset `m + 2` passes every intermediate offset. -/
private theorem walk_hits (a : Fin (m + 3)) (S : Set (Fin (m + 3)))
    (hS : ∀ x ∈ S, (x - a).val ≠ m + 2)
    {u w : S} (p : ((cycleGraph (m + 3)).induce S).Walk u w) (k : ℕ)
    (h1 : (u.1 - a).val ≤ k) (h2 : k ≤ (w.1 - a).val) : ∃ z ∈ S, (z - a).val = k := by
  induction p with
  | nil => exact ⟨_, (‹S›).2, by omega⟩
  | @cons u u' w h p ih =>
    by_cases hk : (u'.1 - a).val ≤ k
    · exact ih hk h2
    · rcases offset_step a u.1 u'.1 (hS _ u.2) (hS _ u'.2) h with e | e
      · exact ⟨u.1, u.2, by omega⟩
      · omega

/-- A connected set missing some vertex is an arc. -/
theorem eq_arc_of_connected (S : Finset (Fin (m + 3))) (v : Fin (m + 3)) (hv : v ∉ S)
    (hS : ((cycleGraph (m + 3)).induce (S : Set (Fin (m + 3)))).Connected) :
    ∃ u L, 1 ≤ L ∧ S = arc u L := by
  set a := v + 1
  have htop : ∀ x ∈ S, (x - a).val ≠ m + 2 := fun x hx h =>
    hv (by have := offset_top a x h; rw [← add_right_cancel this]; exact hx)
  obtain ⟨⟨x0, hx0⟩⟩ := hS.nonempty
  set P := S.image fun x => (x - a).val
  have hP : P.Nonempty := ⟨_, Finset.mem_image_of_mem _ hx0⟩
  obtain ⟨u, hu, hup⟩ := Finset.mem_image.mp (P.min'_mem hP)
  obtain ⟨w, hw, hwq⟩ := Finset.mem_image.mp (P.max'_mem hP)
  have hq : P.max' hP ≤ m + 1 := by
    have := htop w hw; have := (w - a).isLt; omega
  have mem : ∀ x, x ∈ S ↔ P.min' hP ≤ (x - a).val ∧ (x - a).val ≤ P.max' hP := by
    intro x
    constructor
    · intro hx
      exact ⟨P.min'_le _ (Finset.mem_image_of_mem _ hx),
        P.le_max' _ (Finset.mem_image_of_mem _ hx)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨p⟩ := hS.preconnected ⟨u, hu⟩ ⟨w, hw⟩
      obtain ⟨z, hz, hzx⟩ := walk_hits a (S : Set (Fin (m + 3))) htop p (x - a).val
        (by rw [hup]; exact h1) (by rw [hwq]; exact h2)
      have : z = x := by
        have : z - a = x - a := Fin.ext hzx
        exact sub_left_inj.mp this
      exact this ▸ hz
  have hpq : P.min' hP ≤ P.max' hP := P.min'_le _ (P.max'_mem hP)
  refine ⟨u, P.max' hP - P.min' hP + 1, by omega, ?_⟩
  ext x
  rw [mem x, mem_arc, show x - u = (x - a) - (u - a) by abel, hup.symm]
  by_cases hle : u - a ≤ x - a
  · rw [Fin.sub_val_of_le hle]
    have := Fin.le_iff_val_le_val.mp hle
    constructor <;> intro h <;> omega
  · push Not at hle
    rw [Fin.coe_sub_iff_lt.mpr hle]
    have := Fin.lt_def.mp hle
    constructor <;> intro h <;> omega

theorem card_arc (a : Fin (m + 3)) (i : ℕ) : (arc a i).card = min (m + 3) i := by
  have : arc a i = (Finset.univ.filter fun y : Fin (m + 3) => (y : ℕ) < i).map
      (addLeftEmbedding a) := by
    ext x
    simp only [mem_arc, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      addLeftEmbedding_apply]
    constructor
    · intro h; exact ⟨x - a, h, by abel⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [this, Finset.card_map, Fin.card_filter_val_lt]

theorem arc_injective (i : ℕ) (hi : 1 ≤ i) (him : i < m + 3) :
    Function.Injective fun a : Fin (m + 3) => arc a i := by
  intro a b hab
  simp only at hab
  have ha : a ∈ arc b i := by rw [← hab, mem_arc, sub_self, Fin.val_zero]; omega
  rw [mem_arc] at ha
  by_contra hne
  have hpos : (1 : Fin (m + 3)) ≤ a - b := by
    rw [Fin.le_iff_val_le_val, val_one']
    have : a - b ≠ 0 := fun h => hne (sub_eq_zero.mp h)
    have : (a - b).val ≠ 0 := fun h => this (Fin.ext h)
    omega
  have hm : a - 1 ∈ arc b i := by
    rw [mem_arc, show a - 1 - b = (a - b) - 1 by abel, Fin.sub_val_of_le hpos, val_one']
    omega
  rw [← hab, mem_arc, show a - 1 - a = 0 - 1 by abel,
    Fin.coe_sub_iff_lt.mpr (by rw [Fin.lt_def, val_one', Fin.val_zero]; omega), val_one',
    Fin.val_zero] at hm
  omega

end CactusCyclePrerequisites

open SimpleGraph CactusCyclePrerequisites

namespace D5.S3.Combinatorics.Graph.Cactus.CycleIntervals

variable {m : ℕ}

private theorem offset_shift (a x : Fin (m + 3)) (i : ℕ) (hi : i < m + 3) :
    (x - (a + ⟨i, hi⟩)).val =
      if i ≤ (x - a).val then (x - a).val - i else m + 3 + (x - a).val - i := by
  rw [show x - (a + ⟨i, hi⟩) = (x - a) - ⟨i, hi⟩ by abel]
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · exact Fin.coe_sub_iff_lt.mpr (show x - a < (⟨i, hi⟩ : Fin (m + 3)) from
      Nat.lt_of_not_ge h)

private theorem arc_compl (a : Fin (m + 3)) (i : ℕ) (hi : i < m + 3) :
    (↑(arc a i) : Set (Fin (m + 3)))ᶜ = arc (a + ⟨i, hi⟩) (m + 3 - i) := by
  ext x
  simp only [Set.mem_compl_iff, Finset.mem_coe, mem_arc, offset_shift]
  have := (x - a).isLt
  split_ifs <;> omega

private theorem connected_univ : ((cycleGraph (m + 3)).induce
    (Set.univ : Set (Fin (m + 3)))).Connected := by
  have h : (↑(arc (0 : Fin (m + 3)) (m + 3)) : Set (Fin (m + 3))) = Set.univ := by
    ext x
    simp [mem_arc]
  rw [← h]
  exact arc_connected _ _ (by omega)

private theorem connected_iff_complement_arc (S : Set (Fin (m + 3))) :
    ((cycleGraph (m + 3)).induce S).Connected ↔
      S = Set.univ ∨ ∃ (a : Fin (m + 3)) (i : ℕ), 0 < i ∧ i < m + 3 ∧ Sᶜ = ↑(arc a i) := by
  classical
  constructor
  · intro h
    by_cases hS : S = Set.univ
    · exact Or.inl hS
    right
    have ⟨v, hv⟩ : ∃ v, v ∉ S := by
      by_contra! hn
      exact hS (Set.eq_univ_of_forall hn)
    let F := S.toFinset
    have hF : (↑F : Set (Fin (m + 3))) = S := Set.coe_toFinset S
    obtain ⟨a, i, hi, he⟩ := eq_arc_of_connected F v
      (fun hvF => hv (hF ▸ Finset.mem_coe.mpr hvF)) (hF.symm ▸ h)
    have hi' : i < m + 3 := by
      by_contra! hle
      apply hv
      rw [← hF, he, Finset.mem_coe, mem_arc]
      exact (v - a).isLt.trans_le hle
    refine ⟨a + ⟨i, hi'⟩, m + 3 - i, by omega, by omega, ?_⟩
    rw [← hF, he, arc_compl a i hi']
  · rintro (rfl | ⟨a, i, hi, hik, h⟩)
    · exact connected_univ
    · have h' := congrArg Set.compl h
      change Sᶜᶜ = (↑(arc a i) : Set (Fin (m+3)))ᶜ at h'
      rw [compl_compl, arc_compl a i hik] at h'
      rw [h']
      exact arc_connected _ _ (by omega)

/-- The open-closed offset interval after cutting the cycle at the anchor. -/
def interval (a : Fin (m + 3)) (l r : ℕ) : Set (Fin (m + 3)) :=
  {x | l < (x - a).val ∧ (x - a).val ≤ r}

private theorem interval_arc (a : Fin (m + 3)) {l r : ℕ} (hlr : l < r)
    (hr : r < m + 3) :
    interval a l r = ↑(arc (a + ⟨l + 1, by omega⟩) (r-l)) := by
  ext x
  simp only [interval, Set.mem_ofPred_eq, Finset.mem_coe, mem_arc, offset_shift]
  have := (x - a).isLt
  split_ifs <;> omega

private theorem pt_offset (a : Fin (m + 3)) (i : ℕ) (hi : i < m + 3) :
    ((a + ⟨i, hi⟩) - a).val = i := by simp

private theorem pt_eq (a x : Fin (m + 3)) :
    a + ⟨(x-a).val, (x-a).isLt⟩ = x := by
  change a + (x-a) = x
  abel

private theorem arc_avoiding_anchor {a b : Fin (m + 3)} {i : ℕ} (hi : 0 < i)
    (ha : a ∉ arc b i) :
    ∃ l r : ℕ, l < r ∧ r < m + 3 ∧ interval a l r = ↑(arc b i) := by
  have hb : 0 < (b-a).val := by
    by_contra! h
    have hb : b = a := sub_eq_zero.mp (Fin.ext (by simpa using h))
    subst b
    exact ha (by simp [mem_arc, hi])
  have hba : (a-b).val = m + 3 - (b-a).val := by
    conv_lhs => rw [← pt_eq a b]
    rw [offset_shift]
    simp [hb.ne', sub_self]
  have hn : i ≤ m + 3 - (b-a).val := by
    rw [mem_arc, hba] at ha
    omega
  have hbnd := (b-a).isLt
  have hlr : (b-a).val - 1 < (b-a).val+i-1 := by omega
  have hr : (b-a).val+i-1 < m+3 := by omega
  have hstart : a + (⟨(b-a).val-1+1, by omega⟩ : Fin (m+3)) = b := by
    conv_rhs => rw [← pt_eq a b]
    congr 1
    apply Fin.ext
    change (b-a).val-1+1 = (b-a).val
    omega
  have hlen : (b-a).val+i-1 - ((b-a).val-1) = i := by omega
  exact ⟨_, _, hlr, hr, by rw [interval_arc a hlr hr, hstart, hlen]⟩

private theorem interval_eq {a : Fin (m + 3)} {l r l' r' : ℕ}
    (hlr : l < r) (hr : r < m + 3) (hlr' : l' < r') (hr' : r' < m + 3)
    (h : interval a l r = interval a l' r') : l = l' ∧ r = r' := by
  have test (i : ℕ) (hi : i < m + 3) :
      (l < i ∧ i ≤ r) ↔ (l' < i ∧ i ≤ r') := by
    have he : a + (⟨i, hi⟩ : Fin (m + 3)) ∈ interval a l r ↔
        a + (⟨i, hi⟩ : Fin (m + 3)) ∈ interval a l' r' := by rw [h]
    simpa only [interval, Set.mem_ofPred_eq, pt_offset] using he
  have h₁ := (test (l+1) (by omega)).mp ⟨by omega, by omega⟩
  have h₂ := (test (l'+1) (by omega)).mpr ⟨by omega, by omega⟩
  have h₃ := (test r hr).mp ⟨hlr, le_rfl⟩
  have h₄ := (test r' hr').mpr ⟨hlr', le_rfl⟩
  omega

/-- Connected sets in the actual Mathlib cycle that contain the specified sites. -/
abbrev MarkedCycleSets (M : Finset (Fin (m+3))) :=
  {S : Set (Fin (m+3)) // (↑M : Set (Fin (m+3))) ⊆ S ∧
    ((cycleGraph (m+3)).induce S).Connected}

/-- Required offsets, with the cut anchor repeated at the right boundary. -/
def boundaries (a : Fin (m+3)) (M : Finset (Fin (m+3))) : Finset ℕ :=
  insert (m+3) (M.image fun x => (x-a).val)

/-- Pairs of endpoints for nonempty deleted intervals avoiding every cut. -/
def deletedIntervals (k : ℕ) (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range k) ×ˢ (Finset.range k)).filter fun p =>
    p.1 < p.2 ∧ ∀ b ∈ B, ¬ (p.1 < b ∧ b ≤ p.2)

private theorem mem_deleted {k : ℕ} {B : Finset ℕ} {l r : ℕ} :
    (l,r) ∈ deletedIntervals k B ↔ l < r ∧ r < k ∧
      ∀ b ∈ B, ¬ (l < b ∧ b ≤ r) := by
  simp only [deletedIntervals, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h => ⟨h.2.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.trans h.2.1, h.2.1⟩, h.1, h.2.2⟩⟩

private theorem offsets_avoid {a : Fin (m+3)} {M : Finset (Fin (m+3))}
    {l r : ℕ} (hr : r < m+3) :
    (↑M : Set (Fin (m+3))) ⊆ (interval a l r)ᶜ ↔
      ∀ b ∈ boundaries a M, ¬ (l < b ∧ b ≤ r) := by
  simp only [boundaries, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro h b (rfl | ⟨x, hx, rfl⟩)
    · omega
    · exact h hx
  · intro h x hx
    exact h _ (Or.inr ⟨x, hx, rfl⟩)

private theorem complement_interval_unique {a : Fin (m+3)} {M : Finset (Fin (m+3))}
    (ha : a ∈ M) (S : MarkedCycleSets M) :
    S.val = Set.univ ∨ ∃ p : deletedIntervals (m+3) (boundaries a M),
      S.val = (interval a p.val.1 p.val.2)ᶜ := by
  rcases (connected_iff_complement_arc S.val).mp S.property.2 with h | ⟨b,i,hi,_,hs⟩
  · exact Or.inl h
  · have hab : a ∉ arc b i := by
      have h := S.property.1 ha
      simpa only [← Finset.mem_coe, ← hs, Set.mem_compl_iff, not_not] using h
    obtain ⟨l,r,hlr,hr,h⟩ := arc_avoiding_anchor hi hab
    have he : S.val = (interval a l r)ᶜ := by rw [h, ← hs, compl_compl]
    exact Or.inr ⟨⟨(l,r), mem_deleted.mpr
      ⟨hlr, hr, (offsets_avoid hr).mp (he ▸ S.property.1)⟩⟩, he⟩

/-- The full vertex set and the complements of the deleted intervals give exactly the marked sets. -/
noncomputable def complementIntervalsEquiv (a : Fin (m+3)) (M : Finset (Fin (m+3)))
    (ha : a ∈ M) :
    Option ↥(deletedIntervals (m+3) (boundaries a M)) ≃ MarkedCycleSets M := by
  classical
  let f : Option ↥(deletedIntervals (m+3) (boundaries a M)) → MarkedCycleSets M
    | none => ⟨Set.univ, Set.subset_univ _, connected_univ⟩
    | some ⟨(l,r), hp⟩ => by
      have h := mem_deleted.mp hp
      refine ⟨(interval a l r)ᶜ, (offsets_avoid h.2.1).mpr h.2.2, ?_⟩
      exact (connected_iff_complement_arc _).mpr
        (Or.inr ⟨_, r-l, by omega, by omega, by
          rw [compl_compl]
          exact interval_arc _ h.1 h.2.1⟩)
  have ne_univ (p : ↥(deletedIntervals (m+3) (boundaries a M))) :
      (f (some p)).val ≠ Set.univ := by
    rcases p with ⟨⟨l,r⟩, hp⟩
    have h := mem_deleted.mp hp
    intro he
    change (interval a l r)ᶜ = Set.univ at he
    have hx : a + (⟨r,h.2.1⟩ : Fin (m+3)) ∈ interval a l r := by
      simp [interval, h.1]
    exact (show a + (⟨r,h.2.1⟩ : Fin (m+3)) ∈ (interval a l r)ᶜ from
      he.symm ▸ Set.mem_univ _) hx
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some p => exact (ne_univ p (congrArg Subtype.val h).symm).elim
    | some p =>
      cases y with
      | none => exact (ne_univ p (congrArg Subtype.val h)).elim
      | some p' =>
        rcases p with ⟨⟨l,r⟩, hp⟩
        rcases p' with ⟨⟨l',r'⟩, hp'⟩
        have h := congrArg (fun S : MarkedCycleSets M => S.valᶜ) h
        change (interval a l r)ᶜᶜ = (interval a l' r')ᶜᶜ at h
        simp only [compl_compl] at h
        have h1 := mem_deleted.mp hp
        have h2 := mem_deleted.mp hp'
        obtain ⟨rfl,rfl⟩ := interval_eq h1.1 h1.2.1 h2.1 h2.2.1 h
        rfl
  · intro S
    rcases complement_interval_unique ha S with h | ⟨⟨⟨l,r⟩, hp⟩, h⟩
    · exact ⟨none, Subtype.ext h.symm⟩
    · exact ⟨some ⟨(l,r),hp⟩, Subtype.ext h.symm⟩

private theorem card_marked_intervals (a : Fin (m+3)) (M : Finset (Fin (m+3)))
    (ha : a ∈ M) :
    Nat.card (MarkedCycleSets M) = 1 + (deletedIntervals (m+3) (boundaries a M)).card := by
  classical
  rw [← Nat.card_congr (complementIntervalsEquiv a M ha), Nat.card_eq_fintype_card]
  simp [Nat.add_comm]

/-- Consecutive boundary offsets, including the final gap back to the anchor. -/
def gaps (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ B).filter fun g => g.1 < g.2 ∧ ∀ b ∈ B, ¬ (g.1 < b ∧ b < g.2)

private theorem mem_gaps {B : Finset ℕ} {l r : ℕ} :
    (l,r) ∈ gaps B ↔ l ∈ B ∧ r ∈ B ∧ l < r ∧ ∀ b ∈ B, ¬ (l < b ∧ b < r) := by
  simp [gaps, and_assoc]

private def within (g : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico g.1 g.2 ×ˢ Finset.Ico g.1 g.2).filter fun p => p.1 < p.2

private theorem mem_within {g : ℕ × ℕ} {l r : ℕ} :
    (l,r) ∈ within g ↔ g.1 ≤ l ∧ l < r ∧ r < g.2 := by
  simp only [within, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  omega

private theorem card_within (g : ℕ × ℕ) :
    (within g).card = (g.2-g.1).choose 2 := by
  rw [within, Finset.card_product_filter_lt, Nat.card_Ico]

private theorem bound_gap {B : Finset ℕ} {k l r : ℕ}
    (h0 : 0 ∈ B) (hk : k ∈ B) (hlr : l ≤ r) (hr : r < k)
    (hav : ∀ b ∈ B, ¬ (l < b ∧ b ≤ r)) :
    ∃ g ∈ gaps B, g.1 ≤ l ∧ r < g.2 := by
  let L := B.filter (· ≤ l)
  let R := B.filter (r < ·)
  have hL : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, Nat.zero_le _⟩⟩
  have hR : R.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hr⟩⟩
  let left := L.max' hL
  let right := R.min' hR
  have hleft := Finset.mem_filter.mp (L.max'_mem hL)
  have hright := Finset.mem_filter.mp (R.min'_mem hR)
  refine ⟨(left,right), mem_gaps.mpr ⟨hleft.1, hright.1, by omega, ?_⟩, hleft.2, hright.2⟩
  intro b hb h
  by_cases hbl : b ≤ l
  · exact (not_lt_of_ge (L.le_max' _ (Finset.mem_filter.mpr ⟨hb,hbl⟩))) h.1
  · have hbr : r < b := by
      by_contra! hle
      exact hav b hb ⟨Nat.lt_of_not_ge hbl, hle⟩
    exact (not_lt_of_ge (R.min'_le _ (Finset.mem_filter.mpr ⟨hb,hbr⟩))) h.2

private theorem gap_unique {B : Finset ℕ} {g g' : ℕ × ℕ}
    (hg : g ∈ gaps B) (hg' : g' ∈ gaps B) {l r : ℕ} (hlr : l ≤ r)
    (h : g.1 ≤ l ∧ r < g.2) (h' : g'.1 ≤ l ∧ r < g'.2) : g = g' := by
  rcases g with ⟨a,b⟩
  rcases g' with ⟨c,d⟩
  obtain ⟨ha,hb,hab,hg⟩ := mem_gaps.mp hg
  obtain ⟨hc,hd,hcd,hg'⟩ := mem_gaps.mp hg'
  simp only at h h'
  have hl : a = c := by
    rcases lt_trichotomy a c with hac | hac | hca
    · exact (hg c hc ⟨hac, by omega⟩).elim
    · exact hac
    · exact (hg' a ha ⟨hca, by omega⟩).elim
  have hr : b = d := by
    rcases lt_trichotomy b d with hbd | hbd | hdb
    · exact (hg' b hb ⟨by omega, hbd⟩).elim
    · exact hbd
    · exact (hg d hd ⟨by omega, hdb⟩).elim
  exact Prod.ext hl hr

private theorem card_deleted (k : ℕ) (B : Finset ℕ) (h0 : 0 ∈ B)
    (hk : k ∈ B) (hB : ∀ b ∈ B, b ≤ k) :
    (deletedIntervals k B).card = ∑ g ∈ gaps B, (g.2-g.1).choose 2 := by
  classical
  have he : deletedIntervals k B = (gaps B).biUnion within := by
    ext ⟨l,r⟩
    rw [mem_deleted, Finset.mem_biUnion]
    constructor
    · rintro ⟨hlr,hr,hav⟩
      obtain ⟨g,hg,hl,hr'⟩ := bound_gap h0 hk hlr.le hr hav
      exact ⟨g,hg,mem_within.mpr ⟨hl,hlr,hr'⟩⟩
    · rintro ⟨⟨a,b⟩,hg,hp⟩
      obtain ⟨ha,hb,_,hgap⟩ := mem_gaps.mp hg
      obtain ⟨hl,hlr,hr⟩ := mem_within.mp hp
      exact ⟨hlr, hr.trans_le (hB b hb), fun c hc h => hgap c hc ⟨by omega, by omega⟩⟩
  rw [he, Finset.card_biUnion]
  · simp only [card_within]
  · intro g hg g' hg' hne
    apply Finset.disjoint_left.mpr
    rintro ⟨l,r⟩ h h'
    obtain ⟨hl,hlr,hr⟩ := mem_within.mp h
    obtain ⟨hl',_,hr'⟩ := mem_within.mp h'
    exact hne (gap_unique hg hg' hlr.le ⟨hl,hr⟩ ⟨hl',hr'⟩)

private theorem boundaries_zero {a : Fin (m+3)} {M : Finset (Fin (m+3))} (ha : a ∈ M) :
    0 ∈ boundaries a M := by
  simp only [boundaries, Finset.mem_insert, Finset.mem_image]
  exact Or.inr ⟨a,ha,by simp⟩

private theorem boundaries_end (a : Fin (m+3)) (M : Finset (Fin (m+3))) :
    m+3 ∈ boundaries a M := Finset.mem_insert_self _ _

private theorem boundaries_le {a : Fin (m+3)} {M : Finset (Fin (m+3))} {b : ℕ}
    (hb : b ∈ boundaries a M) : b ≤ m+3 := by
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact le_rfl
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
    exact (x-a).isLt.le

/-- The full cycle contributes once. Each consecutive gap of length d contributes choose(d,2). -/
theorem card_marked_cycle (a : Fin (m+3)) (M : Finset (Fin (m+3))) (ha : a ∈ M) :
    Nat.card (MarkedCycleSets M) =
      1 + ∑ g ∈ gaps (boundaries a M), (g.2-g.1).choose 2 := by
  rw [card_marked_intervals a M ha,
    card_deleted _ _ (boundaries_zero ha) (boundaries_end a M) (fun _ => boundaries_le)]

private theorem boundaries_singleton (a : Fin (m+3)) :
    boundaries a {a} = {m+3,0} := by simp [boundaries]

private theorem gaps_singleton (a : Fin (m+3)) :
    gaps (boundaries a {a}) = {(0,m+3)} := by
  ext ⟨l,r⟩
  simp only [boundaries_singleton, mem_gaps, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hL,hR,hle,_⟩
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨Or.inr rfl,Or.inl rfl,by omega,fun b hb h => by omega⟩

/-- The one-terminal cycle count, including the entire cycle. -/
theorem card_cycle_singleton (a : Fin (m+3)) :
    Nat.card (MarkedCycleSets {a}) = 1 + (m+3).choose 2 := by
  rw [card_marked_cycle a _ (Finset.mem_singleton_self _), gaps_singleton]
  simp

end D5.S3.Combinatorics.Graph.Cactus.CycleIntervals
