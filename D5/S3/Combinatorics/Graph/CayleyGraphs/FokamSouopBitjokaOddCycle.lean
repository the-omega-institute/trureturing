/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The cyclic interval lemma and least binary Cayley dimension of every odd cycle. -/

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Binary Cayley dimension of odd cycles

Fokam Souop and Bitjoka, arXiv:2607.07939v1, §4, Conjecture 1.
The interval lemma excludes proper nonempty zero-sum sets of edge steps.
A host with coordinate steps and the all-ones step attains the resulting dimension bound.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaOddCycle

open Finset SimpleGraph
open scoped symmDiff BigOperators


/-! ## Cyclic intervals -/

/-- The consecutive residues starting at `i`, with offsets less than `l`. -/
def window {m : ℕ} (i : ZMod m) (l : ℕ) : Finset (ZMod m) :=
  (range l).image fun j : ℕ => i + (j : ZMod m)

private theorem mem_window {m l : ℕ} {i x : ZMod m} :
    x ∈ window i l ↔ ∃ j : ℕ, j < l ∧ i + (j : ZMod m) = x := by
  simp [window]

private theorem card_window {m : ℕ} (i : ZMod m) {l : ℕ} (hl : l ≤ m) :
    (window i l).card = l := by
  unfold window
  rw [card_image_of_injOn, card_range]
  intro a ha b hb hab
  have h := congrArg ZMod.val (add_left_cancel hab)
  rwa [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans_le hl),
    ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le hl)] at h

private theorem window_add {m : ℕ} (i : ZMod m) (a b : ℕ) :
    window i (a + b) = window i a ∪ window (i + (a : ZMod m)) b := by
  ext x
  simp only [mem_window, mem_union]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j < a
    · exact Or.inl ⟨j, h, rfl⟩
    · refine Or.inr ⟨j - a, by omega, ?_⟩
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega : a ≤ j)]
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨a + j, by omega, by simp [Nat.cast_add, add_assoc]⟩

@[simp] private theorem window_one {m : ℕ} (i : ZMod m) : window i 1 = {i} := by
  ext x
  simp [window]

private theorem window_full {m : ℕ} [NeZero m] (i : ZMod m) : window i m = univ := by
  ext x
  have h := (x - i).val_lt
  have hv := ZMod.natCast_zmod_val (x - i)
  simpa using (mem_window.mpr ⟨(x - i).val, h, by rw [hv]; abel⟩ :
    x ∈ window i m)

private theorem disjoint_windows {m : ℕ} (i : ZMod m) {a b : ℕ} (hab : a + b ≤ m) :
    Disjoint (window i a) (window (i + (a : ZMod m)) b) := by
  apply disjoint_iff_inter_eq_empty.mpr
  have h := card_union_add_card_inter (window i a) (window (i + (a : ZMod m)) b)
  rw [← window_add, card_window i hab, card_window i (by omega : a ≤ m),
    card_window _ (by omega : b ≤ m)] at h
  exact card_eq_zero.mp (by omega)

private theorem card_symmDiff_add_twice_inter {α : Type*} [DecidableEq α]
    (s t : Finset α) : (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  rw [symmDiff_def, sup_eq_union, card_union_of_disjoint]
  · have h := card_sdiff_add_card_inter s t
    have h' := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at h'
    omega
  · exact disjoint_left.mpr (by simp only [mem_sdiff]; tauto)

private theorem window_compl {d : ℕ} (i : ZMod (2 * d + 1)) :
    (window i d)ᶜ = window (i + (d : ZMod (2 * d + 1))) (d + 1) := by
  have hm : d + (d + 1) = 2 * d + 1 := by omega
  have hu := window_add i d (d+1)
  rw [hm, window_full] at hu
  have hd := disjoint_windows i (a := d) (b := d+1) hm.le
  ext x
  simp only [mem_compl]
  constructor
  · intro hx
    have h : x ∈ (univ : Finset (ZMod (2 * d + 1))) := mem_univ _
    rw [hu, mem_union] at h
    exact h.resolve_left hx
  · exact fun hx hy => disjoint_left.mp hd hy hx

private theorem slide_count {m d : ℕ} (hd : 0 < d) (hm : d < m)
    (X : Finset (ZMod m)) (i : ZMod m) :
    (window i d ∩ X).card + (if i + (d : ZMod m) ∈ X then 1 else 0) =
      (window (i + 1) d ∩ X).card + (if i ∈ X then 1 else 0) := by
  let M := window (i + 1) (d - 1)
  have h₁ : window i d = {i} ∪ M := by
    conv_lhs => rw [show d = 1 + (d-1) by omega, window_add, window_one]
    simp [M]
  have h₂ : window (i + 1) d = M ∪ {i + (d : ZMod m)} := by
    conv_lhs => rw [show d = d-1+1 by omega, window_add, window_one]
    rw [add_assoc, ← Nat.cast_one (R := ZMod m), ← Nat.cast_add,
      show 1+(d-1) = d by omega]
    simp [M]
  have hpair : Disjoint ({i} : Finset (ZMod m)) M := by
    simpa [M] using disjoint_windows i (a := 1) (b := d-1) (by omega)
  have hpair' : Disjoint M ({i + (d : ZMod m)} : Finset (ZMod m)) := by
    have h := disjoint_windows (i + 1) (a := d-1) (b := 1) (by omega : d-1+1 ≤ m)
    rw [window_one, add_assoc, ← Nat.cast_one (R := ZMod m), ← Nat.cast_add,
      show 1+(d-1) = d by omega] at h
    simpa [M] using h
  rw [h₁, h₂, union_inter_distrib_right, union_inter_distrib_right,
    card_union_of_disjoint (hpair.mono inter_subset_left inter_subset_left),
    card_union_of_disjoint (hpair'.mono inter_subset_left inter_subset_left)]
  by_cases hi : i ∈ X <;> by_cases hj : i + (d : ZMod m) ∈ X <;>
    simp [hi, hj, Nat.add_comm]

/-- For every odd modulus, one of the two middle window lengths gives
the strict symmetric-difference improvement in Lemma 3. -/
private theorem cyclic_interval_lemma (d : ℕ) (X : Finset (ZMod (2 * d + 1)))
    (hne : X.Nonempty) (hproper : X ≠ univ) :
    ∃ i : ZMod (2 * d + 1), ∃ l : ℕ, (l = d ∨ l = d+1) ∧
      (window i l ∆ X).card < min (window i l).card (2 * d + 1 - (window i l).card) := by
  classical
  by_contra! h
  have counts (i : ZMod (2 * d + 1)) : (window i d ∩ X).card = X.card / 2 := by
    have ha := h i d (Or.inl rfl)
    have hb := h (i + (d : ZMod (2 * d + 1))) (d+1) (Or.inr rfl)
    rw [card_window _ (by omega : d ≤ 2 * d + 1), min_eq_left (by omega)] at ha
    rw [card_window _ (by omega : d+1 ≤ 2 * d + 1), min_eq_right (by omega),
      show 2 * d + 1-(d+1) = d by omega, ← window_compl] at hb
    have ca := card_symmDiff_add_twice_inter (window i d) X
    have cb := card_symmDiff_add_twice_inter (window i d)ᶜ X
    rw [window_compl, card_window _ (by omega : d+1 ≤ 2 * d + 1), ← window_compl] at cb
    rw [card_window _ (by omega : d ≤ 2 * d + 1)] at ca
    have hc : ((window i d)ᶜ ∩ X).card + (window i d ∩ X).card = X.card := by
      have hu : (window i d)ᶜ ∪ window i d = univ := by
        ext j
        simpa only [mem_union, mem_compl, mem_univ, iff_true] using (em (j ∈ window i d)).symm
      rw [← card_union_of_disjoint, ← union_inter_distrib_right, hu, univ_inter]
      exact (disjoint_compl_left).mono inter_subset_left inter_subset_left
    omega
  obtain ⟨x, hx⟩ := hne
  have hd : 0 < d := by
    by_contra! hzero
    have he : d = 0 := by omega
    subst d
    apply hproper
    ext y
    have hxy : y = x := @Subsingleton.elim (ZMod 1) inferInstance y x
    exact iff_of_true (hxy ▸ hx) (mem_univ _)
  have inv (i : ZMod (2 * d + 1)) : i ∈ X ↔ i + (d : ZMod (2 * d + 1)) ∈ X := by
    have hs := slide_count hd (by omega : d < 2 * d + 1) X i
    rw [counts, counts] at hs
    by_cases hi : i ∈ X <;> by_cases hj : i + (d : ZMod (2 * d + 1)) ∈ X <;>
      simp_all
  have hperiod : (d : ZMod (2 * d + 1)) + (d : ZMod (2 * d + 1)) + 1 = 0 := by
    rw [← Nat.cast_add, ← Nat.cast_one (R := ZMod (2 * d + 1)), ← Nat.cast_add,
      show d+d+1 = 2 * d + 1 by omega, ZMod.natCast_self]
  have step (i : ZMod (2 * d + 1)) : i ∈ X ↔ i + 1 ∈ X := by
    have hh := (inv (i+1)).trans (inv (i+1+(d : ZMod (2 * d + 1))))
    rw [show i + 1 + (d : ZMod (2 * d + 1)) + (d : ZMod (2 * d + 1)) = i by
      calc
        _ = i + ((d : ZMod (2 * d + 1)) + (d : ZMod (2 * d + 1)) + 1) := by ac_rfl
        _ = i := by rw [hperiod, add_zero]] at hh
    exact hh.symm
  have orbit (n : ℕ) : x + (n : ZMod (2 * d + 1)) ∈ X := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa [Nat.cast_succ, add_assoc] using (step _).mp ih
  apply hproper
  ext y
  have hy := orbit (y - x).val
  rw [ZMod.natCast_zmod_val, show x + (y-x) = y by abel] at hy
  simp [hy]

/-! ## The shortest-walk metric on the residue cycle -/

/-- The cycle on residues with both orientations of the unit step. -/
private def residueCycle (m : ℕ) : SimpleGraph (ZMod m) where
  Adj x y := x ≠ y ∧ (y - x = 1 ∨ x - y = 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def residueCycle_iso {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    cycleGraph m ≃g residueCycle m := by
  refine ⟨(ZMod.finEquiv m).toEquiv, ?_⟩
  intro a b
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m-2, by omega⟩
  rw [cycleGraph_adj]
  change ((ZMod.finEquiv (n+2)) a ≠ (ZMod.finEquiv (n+2)) b ∧
    ((ZMod.finEquiv (n+2)) b - (ZMod.finEquiv (n+2)) a = 1 ∨
     (ZMod.finEquiv (n+2)) a - (ZMod.finEquiv (n+2)) b = 1)) ↔ _
  let e := ZMod.finEquiv (n+2)
  have adj (u v : Fin (n+2)) : e u - e v = 1 ↔ u - v = 1 := by
    constructor
    · intro h
      apply e.injective
      rw [map_sub, map_one, h]
    · intro h
      rw [← map_sub, h, map_one]
  change (e a ≠ e b ∧ (e b - e a = 1 ∨ e a - e b = 1)) ↔ _
  rw [adj b a, adj a b, or_comm]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun hab => ?_, h⟩
    have he := e.injective hab
    subst b
    rcases h with h | h
    all_goals exact (one_ne_zero (α := Fin (n+2))) (h.symm.trans (sub_self _))

private theorem forward_adj {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) :
    (residueCycle m).Adj x (x+1) := by
  have hone : (1 : ZMod m) ≠ 0 := by
    intro h
    have hc : ((1 : ℕ) : ZMod m) = 0 := by simpa using h
    have := Nat.le_of_dvd (by decide : 0 < 1) ((ZMod.natCast_eq_zero_iff 1 m).mp hc)
    omega
  refine ⟨fun h => hone ?_, Or.inl (by abel)⟩
  rw [← add_left_cancel_iff (a := x), add_zero]
  exact h.symm

private theorem forward_walk {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) (l : ℕ) :
    ∃ p : (residueCycle m).Walk x (x + (l : ZMod m)), p.length = l := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    obtain ⟨p, hp⟩ := ih (x+1)
    have h : x + 1 + (l : ZMod m) = x + ((l+1 : ℕ) : ZMod m) := by
      rw [Nat.cast_succ]
      abel
    refine ⟨(Walk.cons (forward_adj hm x) p).copy rfl h, ?_⟩
    simpa using hp

private theorem residueCycle_reachable {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x y : ZMod m) :
    (residueCycle m).Reachable x y := by
  obtain ⟨p, _⟩ := forward_walk hm x (y-x).val
  exact ⟨p.copy rfl (by rw [ZMod.natCast_zmod_val]; abel)⟩

private theorem walk_integer_displacement {m : ℕ} {x y : ZMod m}
    (p : (residueCycle m).Walk x y) :
    ∃ z : ℤ, (z : ZMod m) = y-x ∧ z.natAbs ≤ p.length := by
  induction p with
  | nil => exact ⟨0, by simp, by simp⟩
  | @cons x u y h p ih =>
    obtain ⟨z, hz, hb⟩ := ih
    rcases h.2 with h | h
    · refine ⟨z+1, ?_, ?_⟩
      · push_cast
        rw [hz, ← h]
        abel
      · exact (Int.natAbs_add_le ..).trans (by simpa using Nat.add_le_add_right hb 1)
    · refine ⟨z+(-1), ?_, ?_⟩
      · push_cast
        rw [hz, ← h]
        abel
      · exact (Int.natAbs_add_le ..).trans (by simpa using Nat.add_le_add_right hb 1)

private theorem min_le_abs_of_cast {m : ℕ} [NeZero m] {a : ZMod m} {z : ℤ}
    (hz : (z : ZMod m) = a) : min a.val (m-a.val) ≤ z.natAbs := by
  have hv := a.val_lt
  by_contra! hh
  have h₁ : z.natAbs < a.val := lt_of_lt_of_le hh (min_le_left ..)
  have h₂ : z.natAbs < m-a.val := lt_of_lt_of_le hh (min_le_right ..)
  have he : z % (m : ℤ) = (a.val : ℤ) % m := by
    apply (ZMod.intCast_eq_intCast_iff' z (a.val : ℤ) m).mp
    simpa [ZMod.natCast_zmod_val] using hz
  have ha : (a.val : ℤ) % (m : ℤ) = a.val := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hv)
  rw [ha] at he
  by_cases hn : 0 ≤ z
  · have hz' : 0 ≤ z ∧ z < m := by omega
    rw [Int.emod_eq_of_lt hz'.1 hz'.2] at he
    omega
  · have hadd : 0 ≤ z + (m : ℤ) ∧ z + m < m := by omega
    have hmod : (z + (m : ℤ)) % m = z % m := by simp
    rw [← hmod, Int.emod_eq_of_lt hadd.1 hadd.2] at he
    omega

private theorem residueCycle_dist {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x y : ZMod m) :
    (residueCycle m).dist x y = min (y-x).val (m-(y-x).val) := by
  obtain ⟨p, hp⟩ := (residueCycle_reachable hm x y).exists_walk_length_eq_dist
  apply le_antisymm _ (by
    obtain ⟨z, hz, hb⟩ := walk_integer_displacement p
    exact (min_le_abs_of_cast hz).trans (hp ▸ hb))
  have hv := (y-x).val_lt
  obtain ⟨forward, hf⟩ := forward_walk hm x (y-x).val
  obtain ⟨back, hb⟩ := forward_walk hm y (m-(y-x).val)
  have ef : x + ((y-x).val : ZMod m) = y := by rw [ZMod.natCast_zmod_val]; abel
  have eb : y + ((m-(y-x).val : ℕ) : ZMod m) = x := by
    rw [Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
    abel
  exact le_min (by simpa [hf] using (residueCycle m).dist_le (forward.copy rfl ef))
    (by simpa [hb] using (residueCycle m).dist_le (back.copy rfl eb).reverse)

/-! ## Binary Cayley graphs and parity of steps -/

section BinaryModule
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem twice_zero (x : V) : x + x = 0 := by
  rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (R := ZMod 2), ZMod.natCast_self, zero_smul]

private theorem neg_eq_self₂ (x : V) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, twice_zero]

/-- The simple Cayley graph for an arbitrary connection set in a binary vector space. -/
private def binaryCayley (S : Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ y - x ∈ S
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [← neg_sub, neg_eq_self₂]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A list of permitted steps gives an upper bound on graph distance.
Zero steps can be discarded even when the connection set contains zero. -/
private theorem edist_le_word (S : Set V) (x : V) (w : List V) (hw : ∀ a ∈ w, a ∈ S) :
    (binaryCayley S).edist x (x + w.sum) ≤ w.length := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    have htail := ih (x+a) (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    rw [List.sum_cons, ← add_assoc, List.length_cons]
    by_cases ha : a = 0
    · subst a
      simp only [add_zero] at htail ⊢
      exact htail.trans (by exact_mod_cast Nat.le_succ w.length)
    · have hadj : (binaryCayley S).Adj x (x+a) :=
        ⟨fun h => ha (add_left_cancel (h.symm.trans (add_zero x).symm)),
          by simpa using hw a List.mem_cons_self⟩
      calc
        _ ≤ (binaryCayley S).edist x (x+a) +
            (binaryCayley S).edist (x+a) (x+a+w.sum) := (binaryCayley S).edist_triangle
        _ ≤ (1 : ℕ∞) + w.length :=
          add_le_add (edist_eq_one_iff_adj.mpr hadj).le htail
        _ = ((w.length+1 : ℕ) : ℕ∞) := by simp [add_comm]

private theorem edist_le_subset_sum {ι : Type*} (S : Set V) (x : V) (s : Finset ι)
    (g : ι → V) (hg : ∀ i ∈ s, g i ∈ S) :
    (binaryCayley S).edist x (x + ∑ i ∈ s, g i) ≤ s.card := by
  classical
  induction s using Finset.induction generalizing x with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, ← add_assoc, card_insert_of_notMem ha]
    have htail := ih (x+g a) (fun i hi => hg i (mem_insert_of_mem hi))
    have hhead : (binaryCayley S).edist x (x+g a) ≤ 1 := by
      simpa using edist_le_word S x [g a] (by simpa using hg a (mem_insert_self _ _))
    calc
      _ ≤ (binaryCayley S).edist x (x+g a) +
          (binaryCayley S).edist (x+g a) (x+g a+∑ i ∈ s, g i) :=
        (binaryCayley S).edist_triangle
      _ ≤ (1 : ℕ∞) + s.card := add_le_add hhead htail
      _ = ((s.card+1 : ℕ) : ℕ∞) := by simp [add_comm]

private theorem sum_symmDiff₂ {ι : Type*} [DecidableEq ι] (s t : Finset ι) (g : ι → V) :
    ∑ i ∈ s ∆ t, g i = (∑ i ∈ s, g i) + (∑ i ∈ t, g i) := by
  have hdisj : Disjoint (s \ t) (t \ s) :=
    disjoint_left.mpr (by simp only [mem_sdiff]; tauto)
  have hs := sum_sdiff (s₁ := s ∩ t) (s₂ := s) (f := g) inter_subset_left
  have ht := sum_sdiff (s₁ := s ∩ t) (s₂ := t) (f := g) inter_subset_right
  have h₁ : s \ (s ∩ t) = s \ t := by ext i; simp
  have h₂ : t \ (s ∩ t) = t \ s := by ext i; simp
  rw [h₁] at hs
  rw [h₂] at ht
  rw [symmDiff_def, sup_eq_union, sum_union hdisj, ← hs, ← ht]
  rw [show (∑ i ∈ s \ t, g i) + (∑ i ∈ s ∩ t, g i) +
      ((∑ i ∈ t \ s, g i) + (∑ i ∈ s ∩ t, g i)) =
      ((∑ i ∈ s \ t, g i) + (∑ i ∈ t \ s, g i)) +
      ((∑ i ∈ s ∩ t, g i) + (∑ i ∈ s ∩ t, g i)) by abel,
    twice_zero, add_zero]

omit [Module (ZMod 2) V] in
/-- Sum of edge increments along any consecutive segment. -/
private theorem sum_window_steps {m : ℕ} (f : ZMod m → V) (x : ZMod m) (l : ℕ) (hl : l ≤ m) :
    ∑ i ∈ window x l, (f (i+1) - f i) = f (x+(l : ZMod m)) - f x := by
  induction l with
  | zero => simp [window]
  | succ l ih =>
    rw [window_add, sum_union (disjoint_windows x hl), window_one, sum_singleton, ih (by omega),
      Nat.cast_succ, ← add_assoc]
    abel

/-- An edge-indexed word can be reduced to its parity subset, with no increase in length. -/
private theorem walk_subset_sum {ι : Type*} (g : ι → V) {x y : V}
    (p : (binaryCayley (Set.range g)).Walk x y) :
    ∃ s : Finset ι, (∑ i ∈ s, g i) = y - x ∧ s.card ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨∅, by simp, by simp⟩
  | @cons x u y h p ih =>
    obtain ⟨i, hi⟩ := h.2
    obtain ⟨s, hs, hc⟩ := ih
    by_cases hm : i ∈ s
    · refine ⟨s.erase i, ?_, (card_le_card (erase_subset _ _)).trans ?_⟩
      swap
      · simpa using hc.trans (Nat.le_succ _)
      have he := sum_erase_add _ g hm
      rw [hs, hi] at he
      calc
        ∑ j ∈ s.erase i, g j = (y-u) - (u-x) := eq_sub_of_add_eq he
        _ = (y-u) + (u-x) := by rw [sub_eq_add_neg, neg_eq_self₂]
        _ = y-x := by abel
    · refine ⟨insert i s, ?_, by simpa [card_insert_of_notMem hm] using hc⟩
      rw [sum_insert hm, hs, hi]
      abel

end BinaryModule

/-- The ambient binary vector space in the paper. -/
abbrev BinarySpace (k : ℕ) := Fin k → ZMod 2

/-! ## The dimension lower bound -/

/-- An isometry for shortest-walk distance into a binary Cayley graph of dimension `k`. -/
private def AdmitsBinaryMap {α : Type*} (G : SimpleGraph α) (k : ℕ) : Prop :=
  ∃ (S : Set (BinarySpace k)) (f : α → BinarySpace k),
    ∀ x y, (binaryCayley S).edist (f x) (f y) = G.edist x y

private theorem residueCycle_edist {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x y : ZMod m) :
    (residueCycle m).edist x y = (min (y-x).val (m-(y-x).val) : ℕ) := by
  rw [← residueCycle_dist hm, (residueCycle_reachable hm x y).coe_dist_eq_edist]

private theorem residueCycle_forward_adj {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x : ZMod m) :
    (residueCycle m).Adj x (x + 1) := by
  apply edist_eq_one_iff_adj.mp
  rw [residueCycle_edist hm, add_sub_cancel_left,
    ← Nat.cast_one (R := ZMod m), ZMod.val_natCast_of_lt (by omega : 1 < m),
    min_eq_left (by omega)]
  rfl

private theorem oddCycle_edge_sum_eq_zero_iff {d k : ℕ} (hd : 0 < d)
    (S : Set (BinarySpace k)) (f : ZMod (2 * d + 1) → BinarySpace k)
    (hf : ∀ x y, (binaryCayley S).edist (f x) (f y) = (residueCycle (2 * d + 1)).edist x y)
    (X : Finset (ZMod (2 * d + 1))) :
    (∑ i ∈ X, (f (i+1) - f i)) = 0 ↔ X = ∅ ∨ X = univ := by
  let m := 2 * d + 1
  have hm : 2 ≤ m := by dsimp [m]; omega
  let g (i : ZMod m) := f (i+1) - f i
  have hg (i : ZMod m) : g i ∈ S := by
    have hdist := (edist_eq_one_iff_adj.mpr (residueCycle_forward_adj hm i))
    have ha := edist_eq_one_iff_adj.mp ((hf i (i+1)).trans hdist)
    exact ha.2
  change (∑ i ∈ X, g i) = 0 ↔ _
  constructor
  · intro hzero
    by_contra! h
    obtain ⟨i, l, hl, hshort⟩ :=
      cyclic_interval_lemma d X h.1 h.2
    have hlt : l < m := by dsimp [m]; omega
    have hsteps : (∑ j ∈ window i l ∆ X, g j) = f (i + (l : ZMod m)) - f i := by
      rw [sum_symmDiff₂, hzero, add_zero]
      exact sum_window_steps f i l hlt.le
    have hbound := edist_le_subset_sum S (f i) (window i l ∆ X) g (fun j _ => hg j)
    rw [hsteps, add_sub_cancel, hf, residueCycle_edist hm, add_sub_cancel_left,
      ZMod.val_natCast_of_lt hlt] at hbound
    rw [card_window i hlt.le] at hshort
    exact (not_le_of_gt hshort) (by exact_mod_cast hbound)
  · rintro (rfl | rfl)
    · exact sum_empty
    · conv_lhs => rw [← window_full (0 : ZMod m)]
      rw [show (∑ i ∈ window (0 : ZMod m) m, g i) =
          f (0 + (m : ZMod m)) - f 0 from sum_window_steps f 0 m le_rfl,
        ZMod.natCast_self, add_zero, sub_self]

private theorem oddCycle_binary_lower {d k : ℕ} (hd : 0 < d)
    (h : AdmitsBinaryMap (residueCycle (2 * d + 1)) k) : 2 * d ≤ k := by
  obtain ⟨S, f, hf⟩ := h
  let m := 2 * d + 1
  let g (i : ZMod m) := f (i+1) - f i
  let edges := (univ : Finset (ZMod m)).erase 0
  let sums (X : ↥edges.powerset) : BinarySpace k := ∑ i ∈ X.val, g i
  have hinj : Function.Injective sums := by
    intro X Y hXY
    have hzero : ∑ i ∈ X.val ∆ Y.val, g i = 0 := by
      rw [sum_symmDiff₂]
      change sums X + sums Y = 0
      rw [hXY, twice_zero]
    have hx := mem_powerset.mp X.property
    have hy := mem_powerset.mp Y.property
    have hproper : X.val ∆ Y.val ≠ univ := by
      have hnot : (0 : ZMod m) ∉ X.val ∆ Y.val := by
        have hx0 : (0 : ZMod m) ∉ X.val := fun h => notMem_erase _ _ (hx h)
        have hy0 : (0 : ZMod m) ∉ Y.val := fun h => notMem_erase _ _ (hy h)
        simp [symmDiff_def, sup_eq_union, hx0, hy0]
      exact fun hu => hnot (hu ▸ mem_univ _)
    have he := ((oddCycle_edge_sum_eq_zero_iff hd S f hf _).mp hzero).resolve_right hproper
    exact Subtype.ext (symmDiff_eq_empty.mp he)
  have hcard := Fintype.card_le_of_injective sums hinj
  have hc : edges.card = 2 * d := by
    dsimp [edges]
    rw [card_erase_of_mem (mem_univ (0 : ZMod m)), card_univ, ZMod.card]
    simp [m]
  rw [Fintype.card_coe, card_powerset, hc] at hcard
  have hspace : Fintype.card (BinarySpace k) = 2^k := by
    simp [BinarySpace, ZMod.card]
  rw [hspace] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hcard

/-! ## A Cayley host of dimension one less than the cycle order -/

/-- Coordinate steps, with the last edge represented by the all-ones step. -/
private def basisStep (n : ℕ) (i : ZMod (n + 1)) (j : Fin n) : ZMod 2 :=
  (if i.val = j.val then 1 else 0) + (if i.val = n then 1 else 0)

private theorem sum_basisStep_apply {n : ℕ} (X : Finset (ZMod (n + 1))) (j : Fin n) :
    (∑ i ∈ X, basisStep n i) j =
      (if (j.val : ZMod (n + 1)) ∈ X then 1 else 0) +
      (if (n : ZMod (n + 1)) ∈ X then 1 else 0) := by
  have val_eq_cast (i : ZMod (n + 1)) (a : ℕ) (ha : a < n + 1) :
      i.val = a ↔ i = (a : ZMod (n + 1)) := by
    calc
      i.val = a ↔ i.val = (a : ZMod (n + 1)).val := by
        rw [ZMod.val_natCast_of_lt ha]
      _ ↔ i = (a : ZMod (n + 1)) := (ZMod.val_injective (n + 1)).eq_iff
  simp only [Finset.sum_apply, basisStep,
    fun i => val_eq_cast i j.val (j.isLt.trans (Nat.lt_succ_self n)),
    fun i => val_eq_cast i n (Nat.lt_succ_self n), sum_add_distrib, sum_ite_eq']

private theorem basisStep_sum_eq_zero_iff {n : ℕ} (X : Finset (ZMod (n + 1))) :
    (∑ i ∈ X, basisStep n i) = 0 ↔ X = ∅ ∨ X = univ := by
  constructor
  · intro hzero
    have hsame (i : ZMod (n + 1)) : i ∈ X ↔ (n : ZMod (n + 1)) ∈ X := by
      by_cases hi : i.val < n
      · let j : Fin n := ⟨i.val, hi⟩
        have h := congrFun hzero j
        rw [sum_basisStep_apply] at h
        change (if (i.val : ZMod (n + 1)) ∈ X then (1 : ZMod 2) else 0) +
          (if (n : ZMod (n + 1)) ∈ X then 1 else 0) = 0 at h
        rw [ZMod.natCast_zmod_val] at h
        by_cases hx : i ∈ X <;> by_cases hn : (n : ZMod (n + 1)) ∈ X <;> simp_all
      · have he : i = (n : ZMod (n + 1)) := by
          apply ZMod.val_injective (n + 1)
          rw [ZMod.val_natCast_of_lt (Nat.lt_succ_self n)]
          have := i.val_lt
          omega
        rw [he]
    by_cases hn : (n : ZMod (n + 1)) ∈ X
    · exact Or.inr (Finset.eq_univ_of_forall fun i => (hsame i).mpr hn)
    · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun i hx => hn ((hsame i).mp hx))
  · rintro (rfl | rfl)
    · exact sum_empty
    · funext j
      rw [sum_basisStep_apply]
      simpa using twice_zero (1 : ZMod 2)

private def prefixLabel (n : ℕ) (x : ZMod (n + 1)) (j : Fin n) : ZMod 2 :=
  if j.val < x.val then 1 else 0

private theorem prefixLabel_step {n : ℕ} (hn : 0 < n) (x : ZMod (n + 1)) :
    prefixLabel n (x+1) - prefixLabel n x = basisStep n x := by
  have hone : (1 : ZMod (n + 1)).val = 1 := ZMod.val_one'' (by omega)
  have hval := x.val_lt
  funext j
  change (if j.val < (x + 1).val then (1 : ZMod 2) else 0) -
    (if j.val < x.val then 1 else 0) =
    (if x.val = j.val then 1 else 0) + (if x.val = n then 1 else 0)
  rw [ZMod.val_add, hone]
  by_cases hx : x.val < n
  · rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < n + 1), ite_eq_right (by omega : x.val ≠ n),
      add_zero]
    rcases lt_trichotomy j.val x.val with hj | hj | hj
    · simp [hj, show j.val < x.val+1 by omega, hj.ne']
    · simp [hj]
    · simp [hj.not_gt, show ¬j.val < x.val+1 by omega, hj.ne]
  · have he : x.val = n := by omega
    rw [he, Nat.mod_self]
    simp [j.isLt, j.isLt.ne', neg_eq_self₂]

private theorem cycle_binary_upper_basis {n : ℕ} (hn : 0 < n) :
    AdmitsBinaryMap (residueCycle (n + 1)) n := by
  let g := basisStep n
  let f := prefixLabel n
  let m := n + 1
  refine ⟨Set.range g, f, ?_⟩
  intro x y
  have hm : 2 ≤ m := by dsimp [m]; omega
  rw [residueCycle_edist hm]
  let l := (y-x).val
  have hl : l < m := (y-x).val_lt
  let W := window x l
  have hcard : W.card = l := card_window x hl.le
  have hcompl : Wᶜ.card = m-l := by rw [card_compl, hcard, ZMod.card]
  have hsum : ∑ i ∈ W, g i = f y - f x := by
    dsimp [W]
    simp_rw [show ∀ i : ZMod m, g i = f (i+1) - f i from fun i => (prefixLabel_step hn i).symm]
    rw [sum_window_steps f x l hl.le]
    change f (x + ((y-x).val : ZMod m)) - f x = f y - f x
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have hsum_compl : ∑ i ∈ Wᶜ, g i = f y - f x := by
    have hfull := (basisStep_sum_eq_zero_iff (univ : Finset (ZMod m))).mpr (Or.inr rfl)
    change ∑ i ∈ (univ : Finset (ZMod m)), g i = 0 at hfull
    have h := sum_symmDiff₂ W Wᶜ g
    rw [symmDiff_compl_self] at h
    change (∑ i ∈ (univ : Finset (ZMod m)), g i) = _ at h
    rw [hfull] at h
    rw [← hsum]
    exact add_left_cancel ((by rw [h.symm] : (∑ i ∈ W, g i) + (∑ i ∈ Wᶜ, g i) = 0).trans
      (twice_zero _).symm)
  have subset_bound (X : Finset (ZMod m)) (hX : ∑ i ∈ X, g i = f y - f x) :
      (binaryCayley (Set.range g)).edist (f x) (f y) ≤ X.card := by
    have h := edist_le_subset_sum (Set.range g) (f x) X g (fun i _ => ⟨i, rfl⟩)
    rwa [hX, add_sub_cancel] at h
  have hupper : (binaryCayley (Set.range g)).edist (f x) (f y) ≤ (min l (m-l) : ℕ) := by
    by_cases h : l ≤ m-l
    · rw [min_eq_left h, ← hcard]
      exact subset_bound W hsum
    · rw [min_eq_right (by omega), ← hcompl]
      exact subset_bound Wᶜ hsum_compl
  apply le_antisymm hupper
  have hfinite : (binaryCayley (Set.range g)).edist (f x) (f y) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hupper
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hfinite
  obtain ⟨X, hX, hlen⟩ := walk_subset_sum g p
  have hzero : ∑ i ∈ W ∆ X, g i = 0 := by rw [sum_symmDiff₂, hsum, hX, twice_zero]
  have hrel := (basisStep_sum_eq_zero_iff (W ∆ X)).mp hzero
  have hmin : min l (m-l) ≤ X.card := by
    rcases hrel with hempty | hfull
    · rw [← symmDiff_eq_empty.mp hempty, hcard]
      exact min_le_left _ _
    · have hXcompl : X = Wᶜ := by
        calc
          X = W ∆ (W ∆ X) := (symmDiff_symmDiff_cancel_left W X).symm
          _ = Wᶜ := by rw [hfull]; exact symmDiff_top W
      rw [hXcompl, hcompl]
      exact min_le_right _ _
  rw [← hp]
  exact_mod_cast hmin.trans hlen

/-! ## The exact minimum -/

private theorem hom_edist_le {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G →g H) (u v : α) : H.edist (f u) (f v) ≤ G.edist u v := by
  by_cases h : G.Reachable u v
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_edist
    simpa only [Walk.length_map, hp] using (p.map f).edist_le
  · rw [edist_eq_top_of_not_reachable h]
    exact le_top

private theorem iso_edist {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (x y : α) : H.edist (e x) (e y) = G.edist x y := by
  refine le_antisymm (hom_edist_le e.toHom x y) ?_
  simpa using hom_edist_le e.symm.toHom (e x) (e y)

private theorem admitsBinaryEmbedding_of_iso {α β : Type*}
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) (k : ℕ)
    (h : AdmitsBinaryMap H k) : AdmitsBinaryMap G k := by
  obtain ⟨S, f, hf⟩ := h
  exact ⟨S, f ∘ e, fun x y => (hf (e x) (e y)).trans (iso_edist e x y)⟩

/-- An injective map preserving shortest-walk distances into a binary Cayley graph.
The host connection set ranges over all subsets of the binary vector space. -/
def AdmitsBinaryEmbedding {α : Type*} (G : SimpleGraph α) (k : ℕ) : Prop :=
  ∃ (S : Set (BinarySpace k)) (f : α ↪ BinarySpace k),
    ∀ x y, (SimpleGraph.addCayley S).edist (f x) (f y) = G.edist x y

private theorem binaryCayley_eq_addCayley {k : ℕ} (S : Set (BinarySpace k)) :
    binaryCayley S = SimpleGraph.addCayley S := by
  ext x y
  change (x ≠ y ∧ y - x ∈ S) ↔ _
  rw [SimpleGraph.addCayley_adj S]
  have h₁ : -x + y = y - x := by abel
  have h₂ : -y + x = y - x := by
    calc
      -y + x = x - y := by abel
      _ = -(y - x) := (neg_sub y x).symm
      _ = y - x := neg_eq_self₂ _
  rw [h₁, h₂, or_self]

private theorem admitsBinaryMap_iff_embedding {α : Type*} (G : SimpleGraph α) (k : ℕ) :
    AdmitsBinaryMap G k ↔
      AdmitsBinaryEmbedding G k := by
  constructor
  · rintro ⟨S, f, hf⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      apply edist_eq_zero_iff.mp
      rw [← hf, hxy, edist_self]
    refine ⟨S, ⟨f, hinj⟩, fun x y => ?_⟩
    change (SimpleGraph.addCayley S).edist (f x) (f y) = G.edist x y
    simpa only [binaryCayley_eq_addCayley] using hf x y
  · rintro ⟨S, f, hf⟩
    exact ⟨S, f, by simpa only [binaryCayley_eq_addCayley] using hf⟩

/-- The least dimension admitting an isometric embedding into a binary Cayley host. -/
noncomputable def binaryMinDimension {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {k | AdmitsBinaryEmbedding G k}

/-- The sharp binary Cayley dimension of every odd simple cycle. -/
private theorem oddCycle_binary_dimension_isLeast {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    IsLeast {k | AdmitsBinaryEmbedding (cycleGraph m) k} (m - 1) := by
  obtain ⟨d, rfl⟩ := hodd
  have hd : 0 < d := by omega
  let e := residueCycle_iso (m := 2 * d + 1) (by omega)
  constructor
  · apply (admitsBinaryMap_iff_embedding _ _).mp
    apply admitsBinaryEmbedding_of_iso e
    simpa only [Nat.add_sub_cancel] using cycle_binary_upper_basis (n := 2 * d) (by omega)
  · intro k hk
    have h := admitsBinaryEmbedding_of_iso e.symm k ((admitsBinaryMap_iff_embedding _ _).mpr hk)
    have := oddCycle_binary_lower hd h
    omega

private theorem oddCycle_binary_min_eq {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    binaryMinDimension (cycleGraph m) = m - 1 := by
  exact (oddCycle_binary_dimension_isLeast hm hodd).csInf_eq

/-- Fokam Souop–Bitjoka, Conjecture 1 in arXiv:2607.07939v1. -/
theorem result :
    (∀ (m : ℕ), Odd m → ∀ X : Finset (ZMod m), X.Nonempty → (∃ j : ZMod m, j ∉ X) →
      ∃ i : ZMod m, ∃ l : ℕ, l ≤ m ∧
        (window i l ∆ X).card < min (window i l).card (m - (window i l).card)) ∧
    (∀ (m : ℕ), 3 ≤ m → Odd m → binaryMinDimension (cycleGraph m) = m - 1) := by
  constructor
  · intro m hodd
    obtain ⟨d, rfl⟩ := hodd
    intro X hX hproper
    have hne : X ≠ univ := by
      obtain ⟨j, hj⟩ := hproper
      exact fun he => hj (he.symm ▸ mem_univ j)
    obtain ⟨i, l, hl, hlt⟩ := cyclic_interval_lemma d X hX hne
    exact ⟨i, l, by omega, hlt⟩
  · exact fun _ => oddCycle_binary_min_eq

end D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaOddCycle
