/- GID: D5/S3/Combinatorics/PinwheelCovering/Folding
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PinwheelCovering/Folding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Floor.Div]
   utility: none
   digest: Balanced folding and residual arithmetic progressions in pinwheel covering. -/

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer-slot schedules, the balanced team fold, and a periodic residual calendar. -/

namespace D5.S3.Combinatorics.PinwheelCovering

/-- A total assignment of integer slots with the required separation for each agent. -/
def IsSchedule {α : Type*} (period : α → ℕ) (assign : ℤ → α) : Prop :=
  ∀ ⦃s t : ℤ⦄, s < t → assign s = assign t → (period (assign s) : ℤ) ≤ t - s

/-- Every slot is covered by one agent chosen from the instance. -/
def Schedulable {α : Type*} (period : α → ℕ) : Prop :=
  ∃ assign : ℤ → α, IsSchedule period assign

private theorem splice {α β : Type*} {p : α → ℕ} {q reduced : β → ℕ}
    {calendar : ℤ → Option α} {rank : ℤ → ℤ}
    (hcalendar : ∀ ⦃s t : ℤ⦄ ⦃agent : α⦄, s < t →
      calendar s = some agent → calendar t = some agent → (p agent : ℤ) ≤ t - s)
    (hrank : ∀ ⦃s t : ℤ⦄, s < t → calendar s = none → calendar t = none →
      rank s < rank t)
    (hgap : ∀ ⦃s t : ℤ⦄, s < t → calendar s = none → calendar t = none →
      ∀ agent : β, (reduced agent : ℤ) ≤ rank t - rank s → (q agent : ℤ) ≤ t - s)
    (hresidual : Schedulable reduced) : Schedulable (Sum.elim p q) := by
  rcases hresidual with ⟨next, hnext⟩
  let assign (t : ℤ) : α ⊕ β :=
    match calendar t with
    | some agent => .inl agent
    | none => .inr (next (rank t))
  refine ⟨assign, ?_⟩
  intro s t hst heq
  cases hs : calendar s <;> cases ht : calendar t <;>
    simp only [assign, hs, ht, Sum.inr.injEq, Sum.inl.injEq, Sum.inr_ne_inl, Sum.inl_ne_inr,
      Sum.elim_inl, Sum.elim_inr] at heq ⊢
  · exact hgap hst hs ht _ (hnext (hrank hst hs ht) heq)
  · subst_vars
    exact hcalendar hst hs ht

/-- The smallest team uses the increments of the paper's Beatty prefix count. -/
private def beattyCount (a x : ℕ) (t : ℤ) : ℤ :=
  t * (x : ℤ) / (a : ℤ)

private theorem beatty_bounds {a x : ℕ} (ha : 0 < a) (s t : ℤ) :
    (t - s) * (x : ℤ) / (a : ℤ) ≤ beattyCount a x t - beattyCount a x s ∧
    beattyCount a x t - beattyCount a x s ≤ ((t - s) * (x : ℤ) + a - 1) / a := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hsum : t * (x : ℤ) = s * x + (t - s) * x := by ring
  unfold beattyCount
  constructor
  · have h := Int.ediv_add_ediv_le_add_ediv (x := s * (x : ℤ))
      (y := (t - s) * (x : ℤ)) ha'
    rw [← hsum] at h
    omega
  · rw [Int.le_ediv_iff_mul_le ha']
    have ht := Int.lt_ediv_add_one_mul_self (s * (x : ℤ)) ha'
    have hu := (Int.le_ediv_iff_mul_le ha').mp
      (show t * (x : ℤ) / a ≤ t * (x : ℤ) / a from le_rfl)
    rw [Int.add_mul, Int.one_mul] at ht
    rw [Int.sub_mul]
    omega

private theorem beatty_step {a x : ℕ} (hx : x ≤ a) (ha : 0 < a) (t : ℤ) :
    0 ≤ beattyCount a x t - beattyCount a x (t - 1) ∧
    beattyCount a x t - beattyCount a x (t - 1) ≤ 1 := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hx' : (x : ℤ) ≤ a := by exact_mod_cast hx
  have h := beatty_bounds (x := x) ha (t - 1) t
  have hlen : t - (t - 1) = 1 := by omega
  rw [hlen, Int.one_mul] at h
  refine ⟨?_, ?_⟩
  · exact ((Int.le_ediv_iff_mul_le ha').2 (by omega)).trans h.1
  · apply h.2.trans
    exact (Int.ediv_le_iff_le_mul ha').2 (by omega)

private def roundRobin {n : ℕ} (hn : 0 < n) (t : ℤ) : Fin n :=
  ⟨(t % (n : ℤ)).toNat, by
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hlt := Int.emod_lt_of_pos t hn'
    omega⟩

private theorem roundRobin_gap {n : ℕ} {s t : ℤ} (hn : 0 < n) (hst : s < t)
    (heq : roundRobin hn s = roundRobin hn t) : (n : ℤ) ≤ t - s := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hval := congrArg Fin.val heq
  change (s % (n : ℤ)).toNat = (t % (n : ℤ)).toNat at hval
  have hs := Int.emod_nonneg s (ne_of_gt hn')
  have ht := Int.emod_nonneg t (ne_of_gt hn')
  have hmod : t % (n : ℤ) = s % (n : ℤ) := by omega
  have hdvd : (n : ℤ) ∣ t - s :=
    (Int.dvd_iff_emod_eq_zero ..).mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
  exact Int.le_of_dvd (sub_pos.mpr hst) hdvd

private def beattyCalendar (a : ℕ) {x : ℕ} (hx : 0 < x) (t : ℤ) : Option (Fin x) :=
  if beattyCount a x t - beattyCount a x (t - 1) = 1 then
    some (roundRobin hx (beattyCount a x t))
  else none

private theorem beatty_residual {a x : ℕ} (hx : 0 < x) (hxa : x ≤ a) {t : ℤ}
    (ht : beattyCalendar a hx t = none) :
    beattyCount a x t = beattyCount a x (t - 1) := by
  have hzero : beattyCount a x t - beattyCount a x (t - 1) ≠ 1 := by
    simpa [beattyCalendar, apply_ite (· = none)] using ht
  obtain ⟨hlower, hupper⟩ := beatty_step hxa (hx.trans_le hxa) t
  omega

private theorem beatty_team_gap {a x : ℕ} (hx : 0 < x) (hxa : x ≤ a)
    {s t : ℤ} {agent : Fin x} (hst : s < t)
    (hs : beattyCalendar a hx s = some agent) (ht : beattyCalendar a hx t = some agent) :
    (a : ℤ) ≤ t - s := by
  have ha := lt_of_lt_of_le hx hxa
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  unfold beattyCalendar at hs ht
  split at hs
  next hss =>
    split at ht
    next htt =>
      have hpositive : beattyCount a x s < beattyCount a x t := by
        have hbounds := (beatty_bounds (x := x) ha s (t - 1)).1
        have hn : 0 ≤ (t - 1 - s) * (x : ℤ) / (a : ℤ) :=
          (Int.le_ediv_iff_mul_le ha').2 (by simpa using mul_nonneg (by omega) hx'.le)
        omega
      have hcount : (x : ℤ) ≤ beattyCount a x t - beattyCount a x s :=
        roundRobin_gap hx hpositive (Option.some.inj (hs.trans ht.symm))
      have hbound := (beatty_bounds (x := x) ha (s - 1) t).2
      have hfloor : (x : ℤ) + 1 ≤ ((t - (s - 1)) * (x : ℤ) + a - 1) / a := by
        omega
      have hmul := (Int.le_ediv_iff_mul_le ha').1 hfloor
      rw [Int.add_mul, Int.one_mul] at hmul
      by_contra! hshort
      have hsmall := mul_le_mul_of_nonneg_right (show t - (s - 1) ≤ (a : ℤ) by omega) hx'.le
      rw [Int.mul_comm (a : ℤ)] at hsmall
      omega
    next => cases ht
  next => cases hs

/-- Jalan's balanced team fold on the integer calendar. A remaining period `p` becomes
`⌈p * (a - x) / a⌉` after placing the `x` agents of period `a`. -/
theorem fold_team {β : Type*} {a x : ℕ} (hx : 0 < x) (hxa : x < a) (p : β → ℕ)
    (hfolded : Schedulable (fun agent => (p agent * (a - x)) ⌈/⌉ a)) :
    Schedulable (Sum.elim (fun _ : Fin x => a) p) := by
  have ha : 0 < a := hx.trans hxa
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hx' : (x : ℤ) < a := by exact_mod_cast hxa
  let rank (t : ℤ) := t - beattyCount a x t
  apply splice (calendar := beattyCalendar a hx) (rank := rank)
    (fun {_ _ _} hst hs ht => beatty_team_gap hx hxa.le hst hs ht) ?_ ?_ hfolded
  · intro s t hst _ ht
    have hfinal := beatty_residual hx hxa.le ht
    have hbounds := (beatty_bounds (x := x) ha s (t - 1)).2
    have hmul := mul_le_mul_of_nonneg_left hx'.le (show 0 ≤ t - 1 - s by omega)
    have hupper : ((t - 1 - s) * (x : ℤ) + a - 1) / a ≤ t - 1 - s := by
      apply (Int.ediv_le_iff_le_mul ha').2
      omega
    dsimp [rank]
    omega
  · intro s t _ hs _ agent hgap
    have hinit := beatty_residual hx hxa.le hs
    have hbounds := (beatty_bounds (x := x) ha (s - 1) t).1
    have hceil : p agent * (a - x) ≤ a * ((p agent * (a - x)) ⌈/⌉ a) :=
      le_smul_ceilDiv ha
    have hmul : (p agent : ℤ) * ((a : ℤ) - x) ≤
        (a : ℤ) * ((p agent * (a - x)) ⌈/⌉ a : ℕ) := by
      have hcast : ((a - x : ℕ) : ℤ) = (a : ℤ) - x := Int.ofNat_sub hxa.le
      rw [← hcast, ← Int.natCast_mul, ← Int.natCast_mul]
      exact_mod_cast hceil
    have hrank : (a : ℤ) * (rank t - rank s) <
        (t - s + 1) * ((a : ℤ) - x) := by
      have hlen : t - (s - 1) = t - s + 1 := by omega
      rw [hlen] at hbounds
      have hfloor : (t - s + 1) * (x : ℤ) <
          (beattyCount a x t - beattyCount a x s + 1) * a :=
        (Int.ediv_lt_iff_lt_mul ha').mp (by omega)
      calc
        (a : ℤ) * (rank t - rank s) =
            (t - s + 1) * ((a : ℤ) - x) +
              ((t - s + 1) * (x : ℤ) - (beattyCount a x t - beattyCount a x s + 1) * a) := by
                dsimp [rank]
                ring
        _ < _ := by omega
    have htotal := (hmul.trans (mul_le_mul_of_nonneg_left hgap ha'.le)).trans_lt hrank
    have hperiod := (Int.mul_lt_mul_right (sub_pos.mpr hx')).mp htotal
    omega

private inductive TeamSlot
  | a
  | b (rank : ℕ)
  | c
  | residual

/-- Team word ABBABCBABBABR with B occurrences numbered from zero. -/
private def kernelWord : Fin 13 → TeamSlot :=
  ![.a, .b 0, .b 1, .a, .b 2, .c, .b 3, .a, .b 4, .b 5, .a, .b 6, .residual]

/-- The agents A, B₀, B₁, B₂, C have periods 3, 5, 5, 5, 7. -/
def kernelPeriod : Fin 5 → ℕ := ![3, 5, 5, 5, 7]

private def kernelCycle (r : Fin 39) : Option (Fin 5) :=
  match kernelWord (Fin.ofNat 13 r.val) with
  | .a => some 0
  | .b rank => some ⟨1 + (7 * (r.val / 13) + rank) % 3, by omega⟩
  | .c => some 4
  | .residual => none

private def residue39 (t : ℤ) : Fin 39 :=
  ⟨(t % 39).toNat, by omega⟩

private def kernelCalendar (t : ℤ) : Option (Fin 5) := kernelCycle (residue39 t)

set_option maxRecDepth 4096 in
private theorem kernel_cycle_gap :
    ∀ (r : Fin 39) (gap : Fin 7) (agent : Fin 5), 0 < gap.val →
      kernelCycle r = some agent →
      kernelCycle (Fin.ofNat 39 (r.val + gap.val)) = some agent →
      kernelPeriod agent ≤ gap.val := by decide

private theorem kernel_period_le : ∀ agent, kernelPeriod agent ≤ 7 := by decide

private theorem kernel_cycle_residual :
    ∀ r : Fin 39, kernelCycle r = none ↔ r.val % 13 = 12 := by decide

private theorem kernel_residual_iff (t : ℤ) :
    kernelCalendar t = none ↔ t = 13 * (t / 13) + 12 := by
  unfold kernelCalendar
  rw [kernel_cycle_residual]
  change (t % 39).toNat % 13 = 12 ↔ _
  omega

private theorem kernel_team_gap {s t : ℤ} {agent : Fin 5} (hst : s < t)
    (hs : kernelCalendar s = some agent) (ht : kernelCalendar t = some agent) :
    (kernelPeriod agent : ℤ) ≤ t - s := by
  by_contra! hshort
  have hmax := kernel_period_le agent
  let gap : Fin 7 := ⟨(t - s).toNat, by omega⟩
  have hgap : 0 < gap.val := by dsimp [gap]; omega
  have hshift : Fin.ofNat 39 ((residue39 s).val + gap.val) = residue39 t := by
    apply Fin.ext
    change ((s % 39).toNat + (t - s).toNat) % 39 = (t % 39).toNat
    omega
  have h := kernel_cycle_gap (residue39 s) gap agent hgap hs (hshift ▸ ht)
  dsimp [gap] at h
  omega

/-- Fill the residual slots of `ABBABCBABBABR` with a schedule whose periods are
rounded up after division by 13. The resulting schedule covers every integer slot. -/
theorem cover_kernel {β : Type*} (p : β → ℕ)
    (hresidual : Schedulable (fun agent => p agent ⌈/⌉ 13)) :
    Schedulable (Sum.elim kernelPeriod p) := by
  apply splice (calendar := kernelCalendar) (rank := fun t => t / 13)
    (fun {_ _ _} hst hs ht => kernel_team_gap hst hs ht) ?_ ?_ hresidual
  · intro s t hst hs ht
    have hs' := (kernel_residual_iff s).1 hs
    have ht' := (kernel_residual_iff t).1 ht
    omega
  · intro s t _ hs ht agent hgap
    have hs' := (kernel_residual_iff s).1 hs
    have ht' := (kernel_residual_iff t).1 ht
    have hmul : p agent ≤ 13 * (p agent ⌈/⌉ 13) := le_smul_ceilDiv (by decide : 0 < (13 : ℕ))
    omega

/-- The four-team case with periods `3, 5, 7, p` and multiplicities `1, 3, 1, z`.
The density bound pins the fourth period to at most `⌊280 * z / 23⌋`. -/
theorem cover_kernel_fourth {p z : ℕ} (hp : 0 < p)
    (hdensity : (139 / 120 : ℚ) ≤ 1 / 3 + 3 / 5 + 1 / 7 + (z : ℚ) / p) :
    Schedulable (Sum.elim kernelPeriod (fun _ : Fin z => p)) := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hshare : (23 / 280 : ℚ) ≤ (z : ℚ) / p := by linarith
  have hcross : 23 * p ≤ 280 * z := by
    have h := (le_div_iff₀ hp').mp hshare
    have hq : (23 : ℚ) * p ≤ 280 * z := by linarith
    exact_mod_cast hq
  have hpin : p ≤ 280 * z / 23 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 23)).mpr (by omega)
  have hcapacity : p ≤ 13 * z := by
    have h := Nat.div_mul_le_self (280 * z) 23
    omega
  have hz : 0 < z := by omega
  have hfolded : p ⌈/⌉ 13 ≤ z := (ceilDiv_le_iff_le_mul (by decide : 0 < 13)).mpr hcapacity
  apply cover_kernel
  refine ⟨roundRobin hz, ?_⟩
  intro s t hst heq
  exact (Int.ofNat_le.mpr hfolded).trans (roundRobin_gap hz hst heq)

end D5.S3.Combinatorics.PinwheelCovering
