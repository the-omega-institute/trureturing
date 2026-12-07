/- GID: D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke
   generality: G
   mirror-B: D5/B/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bifix-free cyclic updates of equal word length have the same cycle multiplicities. -/

import D5.S1.Dynamics.PeriodicOrbits.OrbitCounting
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.ZMod.Basic

/-! # Cycle counts for bifix-free cyclic updates

Kriepke, *Shift-invariant functions with the polynomial composition property*,
arXiv:2611.41513v1, Conjecture 7.28 (PDF p. 87).
-/

set_option autoImplicit false

namespace D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke

open Function
open OrbitCounting (Orbits fixedCount delta delta_fixed_count multiplicity_eq_orbit_card)
open D5.S1.Descent.FiniteSelfMapConjugacy (cycleLengthMultiplicity)

variable {m n : ℕ}

/-- Every nonempty proper prefix differs from the suffix of the same length. -/
def BifixFree (w : Fin m → ZMod 2) : Prop :=
  ∀ (l : ℕ) (_ : 0 < l) (hlt : l < m), ∃ a : Fin l,
    w ⟨a, a.isLt.trans hlt⟩ ≠ w ⟨m - l + a, by omega⟩

/-- The reference word consisting of zeros followed by a single one. -/
def reference (m : ℕ) (r : Fin m) : ZMod 2 :=
  if r.val + 1 = m then 1 else 0

private theorem reference_bifixFree (m : ℕ) : BifixFree (reference m) := by
  intro l hl hlt
  refine ⟨⟨l - 1, by omega⟩, ?_⟩
  have hleft : l - 1 + 1 ≠ m := by omega
  have hright : m - l + (l - 1) + 1 = m := by omega
  simp [reference, hleft, hright]

/-- The cyclic update adds the occurrence indicator for the word immediately to the right. -/
def update (w : Fin m → ZMod 2) (x : ZMod n → ZMod 2) (s : ZMod n) : ZMod 2 :=
  x s + if ∀ r : Fin m, x (s + 1 + (r.val : ZMod n)) = w r then 1 else 0

private def coordinate (s : ZMod n) (b : ℕ) (r : Fin m) : ZMod n :=
  s + (b * m + r.val : ℕ)

private theorem coordinate_shift (s : ZMod n) (b c : ℕ) (r : Fin m) :
    coordinate (s + ((b * m : ℕ) : ZMod n)) c r = coordinate s (b + c) r := by
  simp [coordinate, Nat.add_mul, add_assoc]

/-- Mask number `j + 1` starts with `j` copies of the prefix with its last bit
unconstrained, and ends with the full word. The start denotes the first letter. -/
private def Occurs (w : Fin m → ZMod 2) (x : ZMod n → ZMod 2) (s : ZMod n) (j : ℕ) : Prop :=
  ∀ (b : ℕ) (r : Fin m), b ≤ j → (r.val + 1 < m ∨ b = j) →
    x (coordinate s b r) = w r

private theorem occurs_zero (w : Fin m → ZMod 2) (x : ZMod n → ZMod 2) (s : ZMod n) :
    Occurs w x s 0 ↔ ∀ r : Fin m, x (s + (r.val : ZMod n)) = w r := by
  constructor
  · intro h r
    simpa [coordinate] using h 0 r le_rfl (Or.inr rfl)
  · intro h b r hb _
    have : b = 0 := by omega
    simpa [coordinate, this] using h r

private theorem coordinate_offset (s : ZMod n) (b : ℕ) (r : Fin m) (d : ℕ)
    (c : ℕ) (a : Fin m) (h : b * m + r.val = d + (c * m + a.val)) :
    coordinate s b r = coordinate (s + (d : ZMod n)) c a := by
  simpa only [coordinate, Nat.cast_add, add_assoc] using
    congrArg (fun v : ℕ => s + (v : ZMod n)) h

private theorem overlap (w : Fin m → ZMod 2) (hw : BifixFree w)
    {x : ZMod n → ZMod 2} {s : ZMod n} {j k d : ℕ}
    (hj : Occurs w x s j) (hk : Occurs w x (s + (d : ZMod n)) k)
    (hd : d < (j + 1) * m) : d % m = 0 := by
  by_contra hne
  let q := d / m
  let r := d % m
  have hm : 0 < m := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hd
  have hr : 0 < r := Nat.pos_of_ne_zero hne
  have hrm : r < m := Nat.mod_lt _ hm
  have hdecomp : d = q * m + r := by
    simpa [q, r, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div d m).symm
  have hq : q ≤ j := by
    by_contra! h
    have := Nat.mul_le_mul_right m (show j + 1 ≤ q by omega)
    omega
  by_cases hlast : j ≤ q + k
  · obtain ⟨a, ha⟩ := hw (m - r) (by omega) (by omega)
    let left : Fin m := ⟨m - (m - r) + a, by omega⟩
    let right : Fin m := ⟨a, by omega⟩
    have hres : left.val = r + right.val := by
      dsimp [left, right]
      omega
    have hpre : right.val + 1 < m := by dsimp [right]; omega
    have hmul : j * m = q * m + (j - q) * m := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hq]
    have hoff : j * m + left.val = d + ((j - q) * m + right.val) := by
      omega
    have hcoord : coordinate s j left = coordinate (s + (d : ZMod n)) (j - q) right :=
      coordinate_offset _ _ _ _ _ _ hoff
    exact ha ((hk (j - q) right (by omega) (Or.inl hpre)).symm.trans
      (hcoord ▸ hj j left le_rfl (Or.inr rfl)))
  · obtain ⟨a, ha⟩ := hw r hr hrm
    let left : Fin m := ⟨a, by omega⟩
    let right : Fin m := ⟨m - r + a, by omega⟩
    have hres : r + right.val = m + left.val := by
      dsimp [left, right]
      omega
    have hpre : left.val + 1 < m := by dsimp [left]; omega
    have hmul : (q + k + 1) * m = q * m + k * m + m := by
      simp [Nat.add_mul]
    have hoff : (q + k + 1) * m + left.val = d + (k * m + right.val) := by omega
    have hcoord : coordinate s (q + k + 1) left = coordinate (s + (d : ZMod n)) k right :=
      coordinate_offset _ _ _ _ _ _ hoff
    exact ha ((hj (q + k + 1) left (by omega) (Or.inl hpre)).symm.trans
      (hcoord.symm ▸ hk k right le_rfl (Or.inr rfl)))

private theorem residue_eq_of_coordinate (w : Fin m → ZMod 2) (hw : BifixFree w)
    {x : ZMod n → ZMod 2} {s t : ZMod n} {j k b c : ℕ} {r a : Fin m}
    (hs : Occurs w x s j) (ht : Occurs w x t k) (hb : b ≤ j) (hc : c ≤ k)
    (he : coordinate s b r = coordinate t c a) : r = a := by
  suffices forward : ∀ {s t : ZMod n} {j k b c : ℕ} {r a : Fin m},
      Occurs w x s j → Occurs w x t k → b ≤ j →
      coordinate s b r = coordinate t c a → c * m + a.val ≤ b * m + r.val → r = a by
    rcases le_total (c * m + a.val) (b * m + r.val) with h | h
    · exact forward hs ht hb he h
    · exact (forward ht hs hc he.symm h).symm
  intro s t j k b c r a hs ht hb he hle
  let d := b * m + r.val - (c * m + a.val)
  have hsum : d + (c * m + a.val) = b * m + r.val := Nat.sub_add_cancel hle
  have hbound : b * m + r.val < (j + 1) * m := by
    have hmul := Nat.mul_le_mul_right m (show b + 1 ≤ j + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact (Nat.add_lt_add_left r.isLt _).trans_le hmul
  have hshift : t = s + (d : ZMod n) := by
    apply add_right_cancel (b := ((c * m + a.val : ℕ) : ZMod n))
    rw [add_assoc, ← Nat.cast_add, hsum]
    exact he.symm
  have hdiv := overlap w hw hs (hshift ▸ ht) (show d < (j + 1) * m by omega)
  apply Fin.ext
  have hres := congrArg (fun v => v % m) hsum
  simpa [Nat.add_mod, hdiv, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt r.isLt] using hres.symm

private noncomputable def indicator (p : Prop) : ZMod 2 := by
  classical
  exact if p then 1 else 0

private theorem update_at (w : Fin m → ZMod 2) (x : ZMod n → ZMod 2) (s : ZMod n) :
    update w x s = x s + indicator (Occurs w x (s + 1) 0) := by
  classical
  simp [update, indicator, occurs_zero]

private def Prefixes (w : Fin m → ZMod 2) (x : ZMod n → ZMod 2) (s : ZMod n)
    (j : ℕ) : Prop :=
  ∀ (b : ℕ) (r : Fin m), b ≤ j → r.val + 1 < m → x (coordinate s b r) = w r

private def last (hm : 0 < m) : Fin m := ⟨m - 1, by omega⟩

private theorem last_next (hm : 0 < m) (s : ZMod n) (j : ℕ) :
    coordinate s j (last hm) + 1 = s + (((j + 1) * m : ℕ) : ZMod n) := by
  have h : j * m + (m - 1) + 1 = (j + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
  simpa only [coordinate, last, Nat.cast_add, Nat.cast_one, add_assoc] using
    congrArg (fun v : ℕ => s + (v : ZMod n)) h

private theorem occurs_iff_prefixes_last (w : Fin m → ZMod 2) (x : ZMod n → ZMod 2)
    (hm : 0 < m) (s : ZMod n) (j : ℕ) :
    Occurs w x s j ↔ Prefixes w x s j ∧
      x (coordinate s j (last hm)) = w (last hm) := by
  constructor
  · intro h
    exact ⟨fun b r hb hr => h b r hb (Or.inl hr), h j (last hm) le_rfl (Or.inr rfl)⟩
  · rintro ⟨hp, hl⟩ b r hb (hr | rfl)
    · exact hp b r hb hr
    · by_cases hr : r.val + 1 < m
      · exact hp b r hb hr
      · have he : r = last hm := Fin.ext (by dsimp [last]; have := r.isLt; omega)
        simpa only [he] using hl

private theorem occurs_succ (w : Fin m → ZMod 2) (x : ZMod n → ZMod 2)
    (hm : 0 < m) (s : ZMod n) (j : ℕ) :
    Occurs w x s (j + 1) ↔ Prefixes w x s j ∧
      Occurs w x (coordinate s j (last hm) + 1) 0 := by
  rw [last_next]
  constructor
  · intro h
    refine ⟨fun b r hb hr => h b r (by omega) (Or.inl hr), ?_⟩
    intro b r hb _
    have he : b = 0 := by omega
    rw [coordinate_shift, he, Nat.add_zero]
    exact h (j + 1) r le_rfl (Or.inr rfl)
  · rintro ⟨hp, hf⟩ b r hb hr
    rcases eq_or_lt_of_le hb with rfl | hlt
    · have hf' := hf 0 r le_rfl (Or.inr rfl)
      rwa [coordinate_shift, Nat.add_zero] at hf'
    · exact hp b r (by omega) (hr.resolve_right (by omega))

private theorem coordinate_next (s : ZMod n) (b : ℕ) (r : Fin m) :
    coordinate s b r + 1 = s + ((b * m + (r.val + 1) : ℕ) : ZMod n) := by
  simp [coordinate, Nat.cast_add, add_assoc]

private theorem prefix_stable_of_input (w : Fin m → ZMod 2) (hw : BifixFree w)
    {x : ZMod n → ZMod 2} {s : ZMod n} {j k : ℕ} (hj : j ≤ k)
    (h : Occurs w x s k) (b : ℕ) (r : Fin m) (hb : b ≤ j) (hr : r.val + 1 < m) :
    update w x (coordinate s b r) = x (coordinate s b r) := by
  have hnone : ¬Occurs w x (coordinate s b r + 1) 0 := by
    rw [coordinate_next]
    intro htrigger
    have hmul := Nat.mul_le_mul_right m (show b + 1 ≤ k + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hbound : b * m + (r.val + 1) < (k + 1) * m :=
      (Nat.add_lt_add_left hr _).trans_le hmul
    have hmod := overlap w hw h htrigger hbound
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr] at hmod
  rw [update_at]
  simp [indicator, hnone]

private theorem prefix_stable_of_output (w : Fin m → ZMod 2) (hw : BifixFree w)
    {x : ZMod n → ZMod 2} {s : ZMod n} {j : ℕ} (ho : Occurs w (update w x) s j)
    (b₀ : ℕ) (r₀ : Fin m) (hb₀ : b₀ ≤ j) (hr₀ : r₀.val + 1 < m) :
    update w x (coordinate s b₀ r₀) = x (coordinate s b₀ r₀) := by
  classical
  let triggers (v : ℕ) : Prop := ∃ (b : ℕ) (r : Fin m), b ≤ j ∧ r.val + 1 < m ∧
    v = b * m + r.val ∧ Occurs w x (coordinate s b r + 1) 0
  have bound (b : ℕ) (r : Fin m) (hb : b ≤ j) : b * m + r.val ≤ j * m + m := by
    have := Nat.mul_le_mul_right m hb
    have := r.isLt
    omega
  by_contra! hn
  have ht₀ : Occurs w x (coordinate s b₀ r₀ + 1) 0 := by
    by_contra h
    exact hn (by simp [update_at, indicator, h])
  let v := Nat.findGreatest triggers (j * m + m)
  have hv : triggers v :=
    Nat.findGreatest_spec (bound b₀ r₀ hb₀) ⟨b₀, r₀, hb₀, hr₀, rfl, ht₀⟩
  obtain ⟨b, r, hb, hr, hv, ht⟩ := hv
  have after (c : ℕ) (a : Fin m) (hc : c ≤ j) (ha : a.val + 1 < m)
      (hlt : b * m + r.val < c * m + a.val) :
      update w x (coordinate s c a) = x (coordinate s c a) := by
    have hn' : ¬Occurs w x (coordinate s c a + 1) 0 := by
      intro h
      have hle : c * m + a.val ≤ v :=
        Nat.le_findGreatest (bound c a hc) ⟨c, a, hc, ha, rfl, h⟩
      omega
    simp [update_at, indicator, hn']
  let gap := r.val + 1
  have hgap : 0 < gap := Nat.succ_pos _
  have hgapm : gap < m := hr
  have ht' := (occurs_zero w x (coordinate s b r + 1)).mp ht
  rw [coordinate_next] at ht'
  by_cases hb' : b < j
  · obtain ⟨a, ha⟩ := hw gap hgap hgapm
    let preIdx : Fin m := ⟨a, by omega⟩
    let suffix : Fin m := ⟨m - gap + a, by omega⟩
    have hpre : preIdx.val + 1 < m := by dsimp [preIdx]; omega
    have hoff : (b + 1) * m + preIdx.val = b * m + gap + (0 * m + suffix.val) := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_add, preIdx, suffix]
      omega
    have hcoord := coordinate_offset s (b + 1) preIdx (b * m + gap) 0 suffix hoff
    have hafter : b * m + r.val < (b + 1) * m + preIdx.val := by
      rw [Nat.add_mul, Nat.one_mul]
      have := r.isLt
      omega
    have he := ho (b + 1) preIdx (by omega) (Or.inl hpre)
    rw [after (b + 1) preIdx (by omega) hpre hafter, hcoord] at he
    exact ha (he.symm.trans (by simpa [coordinate, gap] using ht' suffix))
  · have hbj : b = j := by omega
    have hm : 0 < m := by omega
    have hlast : update w x (coordinate s b (last hm)) = x (coordinate s b (last hm)) := by
      have hnone : ¬Occurs w x (coordinate s b (last hm) + 1) 0 := by
        intro h
        have hstart : coordinate s b (last hm) + 1 =
            (coordinate s b r + 1) + ((m - gap : ℕ) : ZMod n) := by
          rw [last_next, coordinate_next, add_assoc, ← Nat.cast_add]
          have he : (b + 1) * m = b * m + (r.val + 1) + (m - gap) := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
          rw [he]
        have hmod := overlap w hw ht (hstart ▸ h) (show m - gap < (0 + 1) * m by simpa using
          (show m - gap < m by omega))
        rw [Nat.mod_eq_of_lt (show m - gap < m by omega)] at hmod
        omega
      simp [update_at, indicator, hnone]
    obtain ⟨a, ha⟩ := hw (m - gap) (by omega) (by omega)
    let preIdx : Fin m := ⟨a, by omega⟩
    let suffix : Fin m := ⟨m - (m - gap) + a, by omega⟩
    have hoff : b * m + suffix.val = b * m + gap + (0 * m + preIdx.val) := by
      simp only [Nat.zero_mul, Nat.zero_add, preIdx, suffix]
      omega
    have hcoord := coordinate_offset s b suffix (b * m + gap) 0 preIdx hoff
    have hstable : update w x (coordinate s b suffix) = x (coordinate s b suffix) := by
      by_cases hpre : suffix.val + 1 < m
      · exact after b suffix hb hpre (by have h := a.isLt; dsimp [suffix]; omega)
      · have he : suffix = last hm := Fin.ext (by dsimp [last]; have := suffix.isLt; omega)
        simpa only [he] using hlast
    have he := ho b suffix hb (Or.inr hbj)
    rw [hstable, hcoord] at he
    exact ha ((by simpa [coordinate, gap] using (ht' preIdx).symm : w preIdx =
      x (coordinate (s + ((b * m + gap : ℕ) : ZMod n)) 0 preIdx)).trans he)

private theorem indicator_flip (a : ZMod 2) :
    indicator (a + 1 = 1) = indicator (a = 1) + 1 := by
  have toggle : ∀ a : ZMod 2, a + 1 = 1 ↔ a ≠ 1 := by decide
  by_cases h : a = 1
  · have hn : ¬ a + 1 = 1 := fun he => (toggle a).mp he h
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    simp [indicator, h, two]
  · simp [indicator, h, (toggle a).mpr h]

private theorem indicator_update (w : Fin m → ZMod 2) (hw : BifixFree w) (hm : 0 < m)
    (hLast : w (last hm) = 1) (x : ZMod n → ZMod 2) (s : ZMod n) (j : ℕ) :
    indicator (Occurs w (update w x) s j) =
      indicator (Occurs w x s j) + indicator (Occurs w x s (j + 1)) := by
  classical
  by_cases h : Occurs w x s j ∨ Occurs w x s (j + 1) ∨ Occurs w (update w x) s j
  · have hstable (b : ℕ) (r : Fin m) (hb : b ≤ j) (hr : r.val + 1 < m) :
        update w x (coordinate s b r) = x (coordinate s b r) := by
      rcases h with hi | hn | ho
      · exact prefix_stable_of_input w hw le_rfl hi b r hb hr
      · exact prefix_stable_of_input w hw (Nat.le_succ j) hn b r hb hr
      · exact prefix_stable_of_output w hw ho b r hb hr
    have hp : Prefixes w x s j := by
      intro b r hb hr
      rcases h with hi | hn | ho
      · exact hi b r hb (Or.inl hr)
      · exact hn b r (by omega) (Or.inl hr)
      · exact (hstable b r hb hr).symm.trans (ho b r hb (Or.inl hr))
    have hpo : Prefixes w (update w x) s j :=
      fun b r hb hr => (hstable b r hb hr).trans (hp b r hb hr)
    simp only [occurs_iff_prefixes_last w (update w x) hm s j,
      occurs_iff_prefixes_last w x hm s j, occurs_succ w x hm s j, hp, hpo, true_and, update_at]
    by_cases ht : Occurs w x (coordinate s j (last hm) + 1) 0
    · simpa only [show indicator (Occurs w x (coordinate s j (last hm) + 1) 0) = 1 by
          simp [indicator, ht], hLast] using
        (indicator_flip (x (coordinate s j (last hm))))
    · simp [indicator, ht]
  · push Not at h
    simp [indicator, h.1, h.2.1, h.2.2]

private theorem pascal_sum (a : ℕ → ZMod 2) (t : ℕ) :
    a 0 + (∑ j ∈ Finset.range t, (t.choose (j + 1) : ZMod 2) * (a j + a (j + 1))) =
      ∑ j ∈ Finset.range (t + 1), ((t + 1).choose (j + 1) : ZMod 2) * a j := by
  have hsame :
      (∑ j ∈ Finset.range (t + 1), (t.choose (j + 1) : ZMod 2) * a j) =
        ∑ j ∈ Finset.range t, (t.choose (j + 1) : ZMod 2) * a j := by
    rw [Finset.sum_range_succ]
    simp
  have hshift :
      (∑ j ∈ Finset.range (t + 1), (t.choose j : ZMod 2) * a j) =
        a 0 + ∑ j ∈ Finset.range t, (t.choose (j + 1) : ZMod 2) * a (j + 1) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib, hsame, hshift,
    mul_add]
  ac_rfl

private theorem iterate_formula (w : Fin m → ZMod 2) (hw : BifixFree w) (hm : 0 < m)
    (hLast : w (last hm) = 1) (t : ℕ) (x : ZMod n → ZMod 2) (s : ZMod n) :
    (update w)^[t] x s = x s +
      ∑ j ∈ Finset.range t, (t.choose (j + 1) : ZMod 2) * indicator (Occurs w x (s + 1) j) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, update_at]
    simp only [indicator_update w hw hm hLast]
    rw [add_assoc]
    exact congrArg (x s + ·) (pascal_sum (fun j => indicator (Occurs w x (s + 1) j)) t)

private def complement (x : ZMod n → ZMod 2) : ZMod n → ZMod 2 := fun s => x s + 1

private theorem complement_bifix (w : Fin m → ZMod 2) (hw : BifixFree w) :
    BifixFree (fun r => w r + 1) := by
  intro l hl hm
  obtain ⟨a, ha⟩ := hw l hl hm
  exact ⟨a, fun h => ha (add_right_cancel h)⟩

private theorem complement_update (w : Fin m → ZMod 2) :
    Semiconj (complement (n := n)) (update w) (update (fun r => w r + 1)) := by
  intro x
  funext s
  change update w x s + 1 = update (fun r => w r + 1) (complement x) s
  have h : Occurs (fun r => w r + 1) (complement x) (s + 1) 0 ↔
      Occurs w x (s + 1) 0 := by
    simp only [occurs_zero, complement, add_left_inj]
  rw [update_at w x s, update_at (fun r => w r + 1) (complement x) s, h]
  unfold complement
  ac_rfl

private theorem complement_fixed_count [NeZero n] (w : Fin m → ZMod 2) (t : ℕ) :
    fixedCount (update (n := n) w) t = fixedCount (update (n := n) (fun r => w r + 1)) t := by
  classical
  let e : (ZMod n → ZMod 2) ≃ (ZMod n → ZMod 2) := Equiv.addRight (fun _ => 1)
  have he (x : ZMod n → ZMod 2) : e x = complement x := rfl
  unfold fixedCount
  apply Finset.card_equiv e
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := (complement_update (n := n) w).iterate_right t x
  change complement ((update w)^[t] x) = (update (fun r => w r + 1))^[t] (complement x) at h
  rw [he, ← h, ← he]
  exact e.injective.eq_iff.symm

private noncomputable def positiveFiber {ι X : Type*} [Fintype X] (A : ι → X → Prop)
    (p : Finset ι) : Finset X :=
  @Finset.filter _ (fun x => ∀ i ∈ p, A i x) (Classical.decPred _) Finset.univ

private def Joint {ι : Type*} (placement : ι → ℕ × ZMod n) (p : Finset ι)
    (w : Fin m → ZMod 2) (x : ZMod n → ZMod 2) : Prop :=
  ∀ i ∈ p, Occurs w x (placement i).2 (placement i).1

private def Covers {ι : Type*} (placement : ι → ℕ × ZMod n) (p : Finset ι)
    (s : ZMod n) (r : Fin m) : Prop :=
  ∃ i ∈ p, ∃ b ≤ (placement i).1, (r.val + 1 < m ∨ b = (placement i).1) ∧
    coordinate (placement i).2 b r = s

private theorem joint_iff {ι : Type*} (placement : ι → ℕ × ZMod n) (p : Finset ι)
    (w : Fin m → ZMod 2) (x : ZMod n → ZMod 2) :
    Joint placement p w x ↔ ∀ s r, Covers placement p s r → x s = w r := by
  constructor
  · rintro h s r ⟨i, hi, b, hb, hr, rfl⟩
    exact h i hi b r hb hr
  · intro h i hi b r hb hr
    exact h _ r ⟨i, hi, b, hb, hr, rfl⟩

open scoped Classical in
private theorem joint_card [NeZero n] {ι : Type*} (placement : ι → ℕ × ZMod n)
    (p : Finset ι) (w : Fin m → ZMod 2) (hw : BifixFree w) :
    (positiveFiber (fun i x => Occurs w x (placement i).2 (placement i).1) p).card =
      if ∀ s (r a : Fin m), Covers placement p s r → Covers placement p s a → r = a
      then 2 ^ (n - (Finset.univ.filter fun s => ∃ r : Fin m, Covers placement p s r).card)
      else 0 := by
  classical
  let covered : Finset (ZMod n) := Finset.univ.filter fun s => ∃ r : Fin m, Covers placement p s r
  change (positiveFiber (fun i x => Occurs w x (placement i).2 (placement i).1) p).card =
    if ∀ s (r a : Fin m), Covers placement p s r → Covers placement p s a → r = a
    then 2 ^ (n - covered.card) else 0
  by_cases hc : ∀ s (r a : Fin m), Covers placement p s r → Covers placement p s a → r = a
  · rw [ite_eq_left hc, positiveFiber, ← Fintype.card_subtype]
    have hasLetter (s : ZMod n) (hs : s ∈ covered) : ∃ r : Fin m, Covers placement p s r :=
      (Finset.mem_filter.mp hs).2
    let extend (y : (↑(coveredᶜ) : Type) → ZMod 2) (s : ZMod n) : ZMod 2 :=
      if hs : s ∈ covered then w (Classical.choose (hasLetter s hs))
      else y ⟨s, Finset.mem_compl.mpr hs⟩
    let e : {x // ∀ i ∈ p, Occurs w x (placement i).2 (placement i).1} ≃ ((↑(coveredᶜ) : Type) → ZMod 2) :=
      { toFun := fun x s => x.val s.val
        invFun := fun y => ⟨extend y, (joint_iff placement p w _).mpr (by
          intro s r hr
          have hs : s ∈ covered := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hr⟩⟩
          exact (dite_eq_left hs).trans (congrArg w (hc s _ _ (Classical.choose_spec (hasLetter s hs)) hr)))⟩
        left_inv := by
          intro x
          apply Subtype.ext
          funext s
          change extend (fun i => x.val i.val) s = x.val s
          by_cases hs : s ∈ covered
          · dsimp only [extend]
            rw [dite_eq_left hs]
            exact ((joint_iff placement p w _).mp x.property s _
              (Classical.choose_spec (hasLetter s hs))).symm
          · exact dite_eq_right hs
        right_inv := by
          intro y
          funext s
          exact dite_eq_right (Finset.mem_compl.mp s.property) }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Finset.card_compl,
      ZMod.card, ZMod.card]
  · rw [ite_eq_right hc, positiveFiber, ← Fintype.card_subtype]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun x => hc ?_⟩
    rintro s r a ⟨i, hi, b, hb, _, hbi⟩ ⟨k, hk, c, hck, _, hci⟩
    exact residue_eq_of_coordinate w hw (x.property i hi) (x.property k hk) hb hck
      (hbi.trans hci.symm)

open scoped Classical in
private noncomputable def profile {ι X : Type*} [Fintype ι] (A : ι → X → Prop) (x : X) :
    Finset ι := Finset.univ.filter (fun i => A i x)

private noncomputable def profileFiber {ι X : Type*} [Fintype ι] [Fintype X]
    (A : ι → X → Prop) (p : Finset ι) : Finset X :=
  @Finset.filter _ (fun x => profile A x = p) (Classical.decPred _) Finset.univ

open scoped Classical in
private theorem exact_profile_card {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    (A : ι → X → Prop) (p : Finset ι) :
    ((profileFiber A p).card : ℤ) =
      ∑ q ∈ pᶜ.powerset, (-1 : ℤ) ^ q.card *
        (positiveFiber A (p ∪ q)).card := by
  classical
  let S (i : ι) : Finset X := Finset.univ.filter (A i)
  let weight (x : X) : ℤ := if ∀ i ∈ p, A i x then 1 else 0
  have weighted (s : Finset X) :
      (∑ x ∈ s, weight x) = ((s.filter fun x => ∀ i ∈ p, A i x).card : ℤ) := by
    simp only [weight, ← Finset.sum_filter]
    simp
  have mem_inter (s : Finset ι) (B : ι → Finset X) (x : X) :
      x ∈ s.inf B ↔ ∀ i ∈ s, x ∈ B i := by
    constructor
    · intro hx i hi
      exact (Finset.inf_le (f := B) hi) hx
    · intro hx
      exact Finset.singleton_subset_iff.mp (Finset.le_inf fun i hi =>
        Finset.singleton_subset_iff.mpr (hx i hi))
  have hleft :
      (pᶜ.inf fun i => (S i)ᶜ).filter (fun x => ∀ i ∈ p, A i x) =
        profileFiber A p := by
    ext x
    simp only [Finset.mem_filter, mem_inter, Finset.mem_compl, Finset.mem_univ, true_and, S, profileFiber]
    constructor
    · rintro ⟨exclude, include_⟩
      ext i
      simp only [profile, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi => by_contra (fun hn => exclude i hn hi), include_ i⟩
    · intro he
      have hi (i : ι) : A i x ↔ i ∈ p := by
        rw [← he]
        simp [profile]
      exact ⟨fun i hnp hA => hnp ((hi i).mp hA), fun i hp => (hi i).mpr hp⟩
  have hright (q : Finset ι) :
      (q.inf S).filter (fun x => ∀ i ∈ p, A i x) =
        positiveFiber A (p ∪ q) := by
    ext x
    simp only [Finset.mem_filter, mem_inter, Finset.mem_univ, true_and, S,
      positiveFiber, Finset.mem_union, or_imp, forall_and]
    exact and_comm
  have h := Finset.inclusion_exclusion_sum_inf_compl (G := ℤ) pᶜ S weight
  simpa only [weighted, hleft, hright, Int.zsmul_eq_mul] using h

private def EvenProfile {n t : ℕ} (p : Finset (Fin t × ZMod n)) : Prop :=
  ∀ s : ZMod n,
    (∑ j : Fin t, (t.choose (j.val + 1) : ZMod 2) * indicator ((j, s) ∈ p)) = 0

private theorem fixed_iff_even [NeZero n] (w : Fin m → ZMod 2) (hw : BifixFree w)
    (hm : 0 < m) (hLast : w (last hm) = 1) (t : ℕ) (x : ZMod n → ZMod 2) :
    (update w)^[t] x = x ↔
      EvenProfile (profile (fun i : Fin t × ZMod n => fun y => Occurs w y (i.2 + 1) i.1.val) x) := by
  classical
  rw [funext_iff]
  unfold EvenProfile
  refine forall_congr' fun s => ?_
  rw [iterate_formula w hw hm hLast, add_eq_left, ← Fin.sum_univ_eq_sum_range]
  simp [profile]

private theorem fixed_count_of_last_one [NeZero n] (w v : Fin m → ZMod 2)
    (hw : BifixFree w) (hv : BifixFree v) (hm : 0 < m)
    (hw1 : w (last hm) = 1) (hv1 : v (last hm) = 1) (t : ℕ) :
    fixedCount (update (n := n) w) t = fixedCount (update (n := n) v) t := by
  classical
  let placement (i : Fin t × ZMod n) : ℕ × ZMod n := (i.1.val, i.2 + 1)
  let A (u : Fin m → ZMod 2) (i : Fin t × ZMod n) (x : ZMod n → ZMod 2) :=
    Occurs u x (placement i).2 (placement i).1
  have hexact (p : Finset (Fin t × ZMod n)) :
      (profileFiber (A w) p).card =
      (profileFiber (A v) p).card := by
    apply Int.ofNat_inj.mp
    rw [exact_profile_card (A w) p, exact_profile_card (A v) p]
    apply Finset.sum_congr rfl
    intro q _
    congr 2
    exact (joint_card placement (p ∪ q) w hw).trans (joint_card placement (p ∪ q) v hv).symm
  have partition (u : Fin m → ZMod 2) (hu : BifixFree u) (hu1 : u (last hm) = 1) :
      fixedCount (update (n := n) u) t =
        ∑ p ∈ Finset.univ.filter EvenProfile,
          (profileFiber (A u) p).card := by
    let fixed := @Finset.filter _ (fun x => (update (n := n) u)^[t] x = x)
      (Classical.decPred _) Finset.univ
    have hf (x : ZMod n → ZMod 2) : x ∈ fixed ↔ EvenProfile (profile (A u) x) := by
      simpa only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] using
        fixed_iff_even u hu hm hu1 t x
    unfold fixedCount
    change fixed.card = _
    rw [Finset.card_eq_sum_card_fiberwise (f := profile (A u))
      (t := Finset.univ.filter EvenProfile) (fun x hx => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hf x).mp hx⟩)]
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf, profileFiber]
    exact ⟨And.right, fun hx => ⟨hx ▸ (Finset.mem_filter.mp hp).2, hx⟩⟩
  rw [partition w hw hw1, partition v hv hv1]
  exact Finset.sum_congr rfl (fun p _ => hexact p)

/-- Fixed-point counts of every iterate of the actual cyclic update are independent
of the bifix-free word of the given length. -/
theorem fixed_count_eq [NeZero n] (w v : Fin m → ZMod 2)
    (hm : 2 ≤ m) (hw : BifixFree w) (hv : BifixFree v) (t : ℕ) :
    fixedCount (update (n := n) w) t = fixedCount (update (n := n) v) t := by
  have hm0 : 0 < m := by omega
  have normalize (u : Fin m → ZMod 2) (hu : BifixFree u) :
      ∃ v : Fin m → ZMod 2, BifixFree v ∧ v (last hm0) = 1 ∧
        fixedCount (update (n := n) u) t = fixedCount (update (n := n) v) t := by
    by_cases h : u (last hm0) = 1
    · exact ⟨u, hu, h, rfl⟩
    · have hzero : ∀ b : ZMod 2, b ≠ 1 → b = 0 := by decide
      exact ⟨_, complement_bifix u hu, by simp [hzero _ h], complement_fixed_count u t⟩
  obtain ⟨w', hw', hw1, hwe⟩ := normalize w hw
  obtain ⟨v', hv', hv1, hve⟩ := normalize v hv
  exact hwe.trans ((fixed_count_of_last_one w' v' hw' hv' hm0 hw1 hv1 t).trans hve.symm)

/-- Kriepke Conjecture 7.28 for every positive cyclic dimension and cycle length. -/
theorem result [NeZero n] (w : Fin m → ZMod 2) (hm : 2 ≤ m) (hw : BifixFree w)
    (d : ℕ) (hd : 0 < d) :
    Fintype.card (Orbits (update (n := n) w) d) =
      Fintype.card (Orbits (update (n := n) (reference m)) d) := by
  have hfixed : fixedCount (update (n := n) w) =
      fixedCount (update (n := n) (reference m)) :=
    funext (fixed_count_eq w (reference m) hm hw (reference_bifixFree m))
  have hdelta := congrArg (fun f => delta f d) hfixed
  rw [delta_fixed_count _ hd, delta_fixed_count _ hd] at hdelta
  have hmultiplicity := mul_left_cancel₀ (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne') hdelta
  rw [← multiplicity_eq_orbit_card _ hd, ← multiplicity_eq_orbit_card _ hd]
  exact_mod_cast hmultiplicity

#print axioms fixed_count_eq
#print axioms result

end D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke
