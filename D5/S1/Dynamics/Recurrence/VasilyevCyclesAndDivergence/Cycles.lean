/- GID: D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Cycles
   generality: I
   mirror-B: D5/B/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Cycles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Arbitrarily high avoiding returns give distinct cycles for one common up-down map. -/

import D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Disjoint one-turn cycles above arbitrary thresholds can coexist with the all-up orbit of one. -/

set_option autoImplicit false

namespace D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence

open D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
open Filter Function
open scoped Function

/-- The finite sources of one run of steps from the indicated seed. -/
def runSources (f : ℕ → ℕ) (start len : ℕ) : Finset ℕ :=
  (Finset.range len).image (fun j => f^[j] start)

private theorem runSource_mem (f : ℕ → ℕ) (start : ℕ) {j len : ℕ} (hj : j < len) :
    f^[j] start ∈ runSources f start len :=
  Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩

/-- A one-turn cycle whose up and down sources can be prescribed separately. -/
structure OneTurnCycle where
  start : ℕ
  upLen : ℕ
  downLen : ℕ
  start_pos : 0 < start
  upLen_pos : 0 < upLen
  downLen_pos : 0 < downLen
  returns : D^[downLen] (U^[upLen] start) = start
  sources_disjoint :
    Disjoint (runSources U start upLen) (runSources D (U^[upLen] start) downLen)

def OneTurnCycle.upSources (c : OneTurnCycle) : Finset ℕ := runSources U c.start c.upLen

def OneTurnCycle.downSources (c : OneTurnCycle) : Finset ℕ :=
  runSources D (U^[c.upLen] c.start) c.downLen

def OneTurnCycle.vertices (c : OneTurnCycle) : Finset ℕ := c.upSources ∪ c.downSources

private theorem OneTurnCycle.start_mem (c : OneTurnCycle) : c.start ∈ c.vertices := by
  apply Finset.mem_union.mpr
  left
  simpa only [OneTurnCycle.upSources, iterate_zero_apply] using runSource_mem U c.start c.upLen_pos

/-- Every recorded arc agrees with the prescribed function for the whole finite run. -/
private theorem iterate_eq_of_agree {f g : ℕ → ℕ} {x len : ℕ}
    (hagrees : ∀ j < len, f (g^[j] x) = g (g^[j] x)) :
    ∀ j ≤ len, f^[j] x = g^[j] x := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [iterate_succ_apply', iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
    exact hagrees j (Nat.lt_of_succ_le hj)

private theorem OneTurnCycle.realized (c : OneTurnCycle) (S : Set ℕ)
    (hu : ∀ x ∈ c.upSources, x ∈ S) (hd : ∀ x ∈ c.downSources, x ∉ S) :
    IsPeriodicPt (T S) (c.downLen + c.upLen) c.start ∧
      ∀ j, (T S)^[j] c.start ∈ c.vertices := by
  classical
  have hup := iterate_eq_of_agree (f := T S) (g := U) (x := c.start) (len := c.upLen)
    (fun j hj => by simp [T, hu _ (runSource_mem U c.start hj)])
  have hdown := iterate_eq_of_agree (f := T S) (g := D) (x := U^[c.upLen] c.start)
    (len := c.downLen) (fun j hj => by simp [T, hd _ (runSource_mem D _ hj)])
  have hret : IsPeriodicPt (T S) (c.downLen + c.upLen) c.start := by
    change (T S)^[c.downLen + c.upLen] c.start = c.start
    rw [iterate_add_apply, hup _ le_rfl, hdown _ le_rfl, c.returns]
  refine ⟨hret, fun j => ?_⟩
  let k := j % (c.downLen + c.upLen)
  have hk : k < c.downLen + c.upLen := Nat.mod_lt _ (by have := c.upLen_pos; omega)
  rw [← hret.iterate_mod_apply j]
  change (T S)^[k] c.start ∈ c.upSources ∪ c.downSources
  by_cases hku : k < c.upLen
  · rw [hup k hku.le]
    exact Finset.mem_union_left _ (runSource_mem U c.start hku)
  · have hkd : k - c.upLen < c.downLen := by omega
    rw [show k = (k - c.upLen) + c.upLen by omega, iterate_add_apply, hup _ le_rfl,
      hdown _ hkd.le]
    exact Finset.mem_union_right _ (runSource_mem D _ hkd)

def HasUnboundedAvoidingCycles : Prop :=
  ∀ B : ℕ, ∃ c : OneTurnCycle, (∀ x ∈ c.vertices, B < x) ∧
    (∀ x ∈ c.vertices, x ∉ allUp)

private noncomputable def chosenAbove (h : HasUnboundedAvoidingCycles) (b : ℕ) : OneTurnCycle :=
  Classical.choose (h b)

private noncomputable def chosenSequence (h : HasUnboundedAvoidingCycles) : ℕ → OneTurnCycle
  | 0 => chosenAbove h 1
  | n + 1 => chosenAbove h ((chosenSequence h n).vertices.max'
      ⟨(chosenSequence h n).start, (chosenSequence h n).start_mem⟩)

def commonSubset (cycles : ℕ → OneTurnCycle) : Set ℕ :=
  allUp ∪ {x | ∃ j, x ∈ (cycles j).upSources}

def Question73 : Prop :=
  ∃ S : Set ℕ, S ⊆ P ∧ Tendsto (fun k : ℕ => (T S)^[k] 1) atTop atTop ∧
    (periodicOrbit (T S) '' (P ∩ periodicPts (T S))).Infinite

private theorem question73_of_unbounded_cycles (h : HasUnboundedAvoidingCycles) : Question73 := by
  classical
  let cycles := chosenSequence h
  let S := commonSubset cycles
  have habove (i : ℕ) (x y : ℕ) (hx : x ∈ (cycles i).vertices)
      (hy : y ∈ (cycles (i + 1)).vertices) : x < y := by
    let v := (cycles i).vertices
    have hv : v.Nonempty := ⟨(cycles i).start, (cycles i).start_mem⟩
    have hmax : x ≤ v.max' hv := Finset.le_max' _ _ hx
    have hy' : y ∈ (chosenAbove h (v.max' hv)).vertices := hy
    exact hmax.trans_lt ((Classical.choose_spec (h (v.max' hv))).1 y hy')
  have hsep (i j : ℕ) (hij : i < j) (x y : ℕ) (hx : x ∈ (cycles i).vertices)
      (hy : y ∈ (cycles j).vertices) : x < y := by
    induction j generalizing y with
    | zero => omega
    | succ j ih =>
      by_cases he : i = j
      · subst j
        exact habove i x y hx hy
      · have hj : i < j := by omega
        exact (ih hj _ (cycles j).start_mem).trans
          (habove j _ y (cycles j).start_mem hy)
  have hav (i : ℕ) (x : ℕ) (hx : x ∈ (cycles i).vertices) : x ∉ allUp := by
    cases i with
    | zero => exact (Classical.choose_spec (h 1)).2 x hx
    | succ i =>
      let c := cycles i
      exact (Classical.choose_spec (h (c.vertices.max' ⟨c.start, c.start_mem⟩))).2 x hx
  have hpos (i : ℕ) (x : ℕ) (hx : x ∈ (cycles i).vertices) : 0 < x := by
    cases i with
    | zero => exact Nat.zero_lt_one.trans ((Classical.choose_spec (h 1)).1 x hx)
    | succ i =>
      exact (cycles i).start_pos.trans (habove i _ x (cycles i).start_mem hx)
  have hr (i : ℕ) : IsPeriodicPt (T S) ((cycles i).downLen + (cycles i).upLen) (cycles i).start ∧
      ∀ j, (T S)^[j] (cycles i).start ∈ (cycles i).vertices := by
    apply (cycles i).realized S
    · exact fun x hx => Or.inr ⟨i, hx⟩
    · intro x hx hxS
      have hxv : x ∈ (cycles i).vertices := Finset.mem_union_right _ hx
      rcases hxS with hA | ⟨j, hj⟩
      · exact hav i x hxv hA
      · have hjv : x ∈ (cycles j).vertices := Finset.mem_union_left _ hj
        rcases lt_trichotomy i j with hij | hij | hji
        · exact (Nat.lt_irrefl x) (hsep i j hij x x hxv hjv)
        · subst j
          exact (Finset.disjoint_left.mp (cycles i).sources_disjoint) hj hx
        · exact (Nat.lt_irrefl x) (hsep j i hji x x hjv hxv)
  have hper (i : ℕ) : (cycles i).start ∈ periodicPts (T S) :=
    mk_mem_periodicPts (by have := (cycles i).upLen_pos; omega) (hr i).1
  have hdiv (k : ℕ) : (T S)^[k] 1 = U^[k] 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hm : U^[k] 1 ∈ S := Or.inl ⟨k, rfl⟩
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      simp [T, hm]
  refine ⟨S, ?_, ?_, ?_⟩
  · rintro x (⟨k, rfl⟩ | ⟨j, hj⟩)
    · change 0 < U^[k] 1
      have hg := up_iterate_ge Nat.zero_lt_one k
      omega
    · exact hpos _ _ (Finset.mem_union_left _ hj)
  · apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b, fun k hbk => ?_⟩
    rw [hdiv]
    have := up_iterate_ge Nat.zero_lt_one k
    omega
  · let orb (i : ℕ) := periodicOrbit (T S) (cycles i).start
    have hinj : Injective orb := by
      intro i j he
      have ha : (cycles i).start ∈ orb i := self_mem_periodicOrbit (hper i)
      rw [he] at ha
      obtain ⟨k, hk⟩ := (mem_periodicOrbit_iff (hper j)).mp ha
      have hmem : (cycles i).start ∈ (cycles j).vertices := hk ▸ (hr j).2 k
      rcases lt_trichotomy i j with hij | hij | hji
      · exact False.elim ((Nat.lt_irrefl _) (hsep i j hij _ _ (cycles i).start_mem hmem))
      · exact hij
      · exact False.elim ((Nat.lt_irrefl _) (hsep j i hji _ _ hmem (cycles i).start_mem))
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨i, rfl⟩
    exact ⟨(cycles i).start, ⟨(cycles i).start_pos, hper i⟩, rfl⟩

open D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
open Function
open scoped Function

structure AvoidingReturn (B : ℕ) where
  start : ℕ
  r : ℕ
  s : ℕ
  start_large : B < start
  start_ge_two : 2 ≤ start
  r_pos : 0 < r
  s_pos : 0 < s
  returns : D^[s] (U^[r] start) = start
  up_avoids : ∀ i ≤ r, U^[i] start ∉ allUp
  down_avoids : ∀ j ≤ s, D^[j] (U^[r] start) ∉ allUp

private theorem one_turn_simple_cycle {B : ℕ} (w : AvoidingReturn B) :
    ∃ c : OneTurnCycle, c.start = w.start ∧ (∀ x ∈ c.vertices, B < x) ∧
      (∀ x ∈ c.vertices, x ∉ allUp) := by
  classical
  let up (i : ℕ) := U^[i] w.start
  let down (j : ℕ) := D^[j] (up w.r)
  have hup (i : ℕ) : w.start ≤ up i := by
    have := up_iterate_ge (x := w.start) (by have := w.start_ge_two; omega) i
    dsimp [up]
    omega
  have hanti : Antitone down := antitone_nat_of_succ_le fun j => by
    change D^[j + 1] (up w.r) ≤ D^[j] (up w.r)
    rw [iterate_succ_apply']
    exact down_le_self _
  have hret : down w.s = w.start := w.returns
  have hdown (j : ℕ) (hj : j < w.s) : w.start < down j := by
    have hle : w.start ≤ down (j + 1) := hret ▸ hanti (Nat.succ_le_of_lt hj)
    have hjge : w.start ≤ down j := hle.trans (hanti (Nat.le_succ j))
    have h2 := w.start_ge_two
    have hd := down_lt_self (y := down j) (by omega)
    have hs : down (j + 1) = D (down j) := iterate_succ_apply' D j (up w.r)
    omega
  let hit (i : ℕ) : Prop := 0 < i ∧ i ≤ w.r ∧ ∃ j < w.s, up i = down j
  have hex : ∃ i, hit i := ⟨w.r, w.r_pos, le_rfl, 0, w.s_pos, by simp [down]⟩
  let i := Nat.find hex
  obtain ⟨hi, hir, j, hjs, hij⟩ := Nat.find_spec hex
  have htail (k : ℕ) : D^[k] (up i) = down (k + j) := by
    rw [hij]
    change D^[k] (D^[j] (up w.r)) = D^[k + j] (up w.r)
    rw [iterate_add_apply]
  have hcRet : D^[w.s - j] (U^[i] w.start) = w.start := by
    change D^[w.s - j] (up i) = w.start
    rw [htail, show w.s - j + j = w.s by omega, hret]
  have hdisj : Disjoint (runSources U w.start i)
      (runSources D (U^[i] w.start) (w.s - j)) := by
    apply Finset.disjoint_left.mpr
    intro x hxup hxdown
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hxup
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hxdown
    have hai : a < i := Finset.mem_range.mp ha
    have hbjs : b + j < w.s := by have := Finset.mem_range.mp hb; omega
    have hab : up a = down (b + j) := hax.trans (hbx.symm.trans (htail b))
    by_cases ha0 : a = 0
    · subst a
      have hd := hdown (b + j) hbjs
      simp only [up, iterate_zero_apply] at hab
      omega
    · have hamin : i ≤ a := Nat.find_min' hex
        (show hit a from ⟨by omega, hai.le.trans hir, b + j, hbjs, hab⟩)
      omega
  let c : OneTurnCycle :=
    ⟨w.start, i, w.s - j, by have := w.start_ge_two; omega, hi, by omega, hcRet, hdisj⟩
  have hv (x : ℕ) (hx : x ∈ c.vertices) :
      (∃ a < i, up a = x) ∨ ∃ b < w.s - j, D^[b] (up i) = x := by
    change x ∈ runSources U w.start i ∪ runSources D (up i) (w.s - j) at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
      exact Or.inl ⟨a, Finset.mem_range.mp ha, hax⟩
    · obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hx
      exact Or.inr ⟨b, Finset.mem_range.mp hb, hbx⟩
  refine ⟨c, rfl, ?_, ?_⟩
  · intro x hx
    rcases hv x hx with ⟨a, _, rfl⟩ | ⟨b, hb, rfl⟩
    · exact w.start_large.trans_le (hup a)
    · rw [htail]
      exact w.start_large.trans (hdown (b + j) (by omega))
  · intro x hx
    rcases hv x hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact w.up_avoids a (ha.le.trans hir)
    · rw [htail]
      exact w.down_avoids (b + j) (by omega)

theorem question73_of_avoiding_returns (h : ∀ B : ℕ, Nonempty (AvoidingReturn B)) :
    Question73 := by
  apply question73_of_unbounded_cycles
  intro B
  obtain ⟨w⟩ := h B
  obtain ⟨c, _, hlarge, havoids⟩ := one_turn_simple_cycle w
  exact ⟨c, hlarge, havoids⟩

end D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence
