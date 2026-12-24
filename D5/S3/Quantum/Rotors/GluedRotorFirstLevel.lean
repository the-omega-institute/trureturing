/- GID: D5/S3/Quantum/Rotors/GluedRotorFirstLevel
   generality: G
   mirror-B: D5/B/S3/Quantum/Rotors/GluedRotorFirstLevel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Least positive rotor level and all its minimisers under a parity constraint. -/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The least positive value of `∑ i, a i * k i * (k i + 2)` over the vectors `k` of natural
numbers whose parity pattern lies in a prescribed set `D`, and the vectors that attain it. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Rotors.GluedRotorFirstLevel

open Finset

/-- The value `∑ i, a i * k i * (k i + 2)` of the mode `k` for the scales `a`. -/
def energy {N : ℕ} (a : Fin N → ℝ) (k : Fin N → ℕ) : ℝ :=
  ∑ i, a i * ((k i * (k i + 2) : ℕ) : ℝ)

/-- The parity pattern of a mode. -/
def parity {N : ℕ} (k : Fin N → ℕ) : Fin N → ZMod 2 := fun i => (k i : ZMod 2)

/-- The sum of the scales over the positions at which the pattern `v` equals one. -/
def weight {N : ℕ} (a : Fin N → ℝ) (v : Fin N → ZMod 2) : ℝ := ∑ i with v i = 1, a i

/-- A parity pattern read as a vector with entries zero and one. -/
def lift {N : ℕ} (v : Fin N → ZMod 2) : Fin N → ℕ := fun i => (v i).val

/-- The smallest scale. -/
noncomputable def minScale {N : ℕ} [NeZero N] (a : Fin N → ℝ) : ℝ := univ.inf' univ_nonempty a

/-- The positive values of the modes whose parity pattern lies in `D`. -/
def positiveLevels {N : ℕ} (a : Fin N → ℝ) (D : Set (Fin N → ZMod 2)) : Set ℝ :=
  {e | 0 < e ∧ ∃ k, parity k ∈ D ∧ energy a k = e}

/-- The value `8 * minScale a`, present when `0 ∈ D`, and the values `3 * weight a v` for the
nonzero patterns `v ∈ D`. -/
def candidates {N : ℕ} [NeZero N] (a : Fin N → ℝ) (D : Set (Fin N → ZMod 2)) : Set ℝ :=
  {e | (0 ∈ D ∧ 8 * minScale a = e) ∨ ∃ v ∈ D, v ≠ 0 ∧ 3 * weight a v = e}

private theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- One factor: the cost of an entry is at least the cost of its parity, with equality only at
the entry zero or one. -/
private theorem parity_cost (n : ℕ) :
    (if (n : ZMod 2) = 1 then 3 else 0) ≤ n * (n + 2) ∧
      ((if (n : ZMod 2) = 1 then 3 else 0) = n * (n + 2) ↔ n = (n : ZMod 2).val) := by
  have hv : (n : ZMod 2).val = n % 2 := ZMod.val_natCast 2 n
  have h0 : ((0 : ZMod 2)).val = 0 := rfl
  have h1 : ((1 : ZMod 2)).val = 1 := rfl
  rcases zmod_two_cases (n : ZMod 2) with h | h
  · rw [h, h0] at hv
    rw [h, h0]
    simp
  · rw [h, h1] at hv
    rw [h, h1, ite_eq_left rfl]
    refine ⟨by nlinarith [show 1 ≤ n by omega], fun e => ?_, fun e => by subst e; rfl⟩
    by_contra hn
    have : 3 ≤ n := by omega
    nlinarith

/-- One factor: a nonzero entry of even parity costs at least eight, with equality only at two. -/
private theorem even_cost {n : ℕ} (hp : (n : ZMod 2) = 0) (hn : n ≠ 0) :
    8 ≤ n * (n + 2) ∧ (n * (n + 2) = 8 → n = 2) := by
  have hv : (n : ZMod 2).val = n % 2 := ZMod.val_natCast 2 n
  rw [hp, ZMod.val_zero] at hv
  refine ⟨by nlinarith [show 2 ≤ n by omega], fun e => ?_⟩
  by_contra h
  have : 4 ≤ n := by omega
  nlinarith

section
variable {N : ℕ} {a : Fin N → ℝ}

private theorem three_weight (v : Fin N → ZMod 2) :
    3 * weight a v = ∑ i, a i * ((if v i = 1 then 3 else 0 : ℕ) : ℝ) := by
  rw [weight, sum_filter, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_comm]

private theorem parity_lift (v : Fin N → ZMod 2) : parity (lift v) = v := by
  funext i
  exact ZMod.natCast_zmod_val (v i)

private theorem parity_bound (ha : ∀ i, 0 < a i) (k : Fin N → ℕ) :
    3 * weight a (parity k) ≤ energy a k ∧
      (energy a k = 3 * weight a (parity k) ↔ k = lift (parity k)) := by
  have hle : ∀ i ∈ univ, a i * ((if parity k i = 1 then 3 else 0 : ℕ) : ℝ) ≤
      a i * ((k i * (k i + 2) : ℕ) : ℝ) := fun i _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (parity_cost (k i)).1) (ha i).le
  rw [three_weight, energy]
  refine ⟨sum_le_sum hle, eq_comm.trans ((sum_eq_sum_iff_of_le hle).trans ?_)⟩
  rw [funext_iff]
  refine ⟨fun h i => (parity_cost (k i)).2.mp ?_, fun h i _ => ?_⟩
  · exact Nat.cast_injective (mul_left_cancel₀ (ha i).ne' (h i (mem_univ i)))
  · exact congrArg (fun n : ℕ => a i * (n : ℝ)) ((parity_cost (k i)).2.mpr (h i))

private theorem energy_single (i : Fin N) : energy a (Pi.single i 2) = 8 * a i := by
  rw [energy, sum_eq_single i]
  · rw [Pi.single_eq_same]; norm_num [mul_comm]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem parity_single (i : Fin N) : parity (Pi.single i 2) = 0 := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp only [parity, Pi.single_eq_same, Pi.zero_apply]; rfl
  · simp [parity, Pi.single_eq_of_ne h]

private theorem even_bound (ha : ∀ i, 0 < a i) {k : Fin N → ℕ} (hk : parity k = 0) {i : Fin N}
    (hi : k i ≠ 0) :
    8 * a i ≤ energy a k ∧ (energy a k = 8 * a i → k = Pi.single i 2) := by
  have hc := even_cost (congrFun hk i) hi
  have hi8 : 8 * a i ≤ a i * ((k i * (k i + 2) : ℕ) : ℝ) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc.1) (ha i).le
  have hnn : ∀ j ∈ univ.erase i, 0 ≤ a j * ((k j * (k j + 2) : ℕ) : ℝ) := fun j _ =>
    mul_nonneg (ha j).le (Nat.cast_nonneg _)
  have hsum : energy a k = a i * ((k i * (k i + 2) : ℕ) : ℝ) +
      ∑ j ∈ univ.erase i, a j * ((k j * (k j + 2) : ℕ) : ℝ) :=
    (add_sum_erase _ _ (mem_univ i)).symm
  have hrest := sum_nonneg hnn
  refine ⟨by linarith, fun he => funext fun j => ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same]
    refine hc.2 (Nat.cast_injective (R := ℝ) (mul_left_cancel₀ (ha j).ne' ?_))
    push_cast at *
    linarith
  · have hz := (sum_eq_zero_iff_of_nonneg hnn).mp (by linarith) j (mem_erase.mpr ⟨hj, mem_univ j⟩)
    rw [Pi.single_eq_of_ne hj]
    have := (mul_eq_zero.mp hz).resolve_left (ha j).ne'
    have := Nat.cast_eq_zero.mp this
    rcases Nat.mul_eq_zero.mp this with h | h <;> omega

private theorem weight_pos (ha : ∀ i, 0 < a i) {v : Fin N → ZMod 2} (hv : v ≠ 0) :
    0 < weight a v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact sum_pos (fun j _ => ha j)
    ⟨i, mem_filter.mpr ⟨mem_univ i, (zmod_two_cases (v i)).resolve_left hi⟩⟩

variable [NeZero N]

private theorem minScale_le (i : Fin N) : minScale a ≤ a i := inf'_le _ (mem_univ i)

private theorem exists_minScale (a : Fin N → ℝ) : ∃ i, a i = minScale a := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty a
  exact ⟨i, hi.symm⟩

private theorem zero_class (ha : ∀ i, 0 < a i) {k : Fin N → ℕ} (hk0 : k ≠ 0)
    (hk : parity k = 0) :
    8 * minScale a ≤ energy a k ∧
      (energy a k = 8 * minScale a ↔ ∃ i, a i = minScale a ∧ k = Pi.single i 2) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk0
  obtain ⟨hb, he⟩ := even_bound ha hk hi
  have hm := minScale_le (a := a) i
  refine ⟨by linarith, fun h => ?_, ?_⟩
  · have hai : a i = minScale a := by linarith
    exact ⟨i, hai, he (by rw [h, hai])⟩
  · rintro ⟨j, hj, rfl⟩
    rw [energy_single, hj]

/-- **First level of glued rotors.** For positive scales `a` and an arbitrary set `D` of parity
patterns: every mode costs at least three times the weight of its parity pattern, with equality
only at the pattern itself; every nonzero mode of even entries costs at least eight times the
smallest scale, with equality only at an entry two in a position of smallest scale. A least
positive level exists exactly when `D` is nonempty, it is the least candidate, the modes
attaining it are exactly those of the attaining candidates, and patterns with more than two ones
never attain it when the zero pattern is allowed. -/
theorem glued_first_level (ha : ∀ i, 0 < a i) (D : Set (Fin N → ZMod 2)) :
    (∀ k : Fin N → ℕ, 3 * weight a (parity k) ≤ energy a k ∧
      (energy a k = 3 * weight a (parity k) ↔ k = lift (parity k))) ∧
    (∀ k : Fin N → ℕ, k ≠ 0 → parity k = 0 →
      8 * minScale a ≤ energy a k ∧
      (energy a k = 8 * minScale a ↔ ∃ i, a i = minScale a ∧ k = Pi.single i 2)) ∧
    ((∃ e, IsLeast (positiveLevels a D) e) ↔ D.Nonempty) ∧
    ∀ e : ℝ, (IsLeast (positiveLevels a D) e ↔ IsLeast (candidates a D) e) ∧
      (IsLeast (positiveLevels a D) e →
        (∀ k : Fin N → ℕ, (parity k ∈ D ∧ energy a k = e) ↔
          (0 ∈ D ∧ 8 * minScale a = e ∧ ∃ i, a i = minScale a ∧ k = Pi.single i 2) ∨
          ∃ v ∈ D, v ≠ 0 ∧ 3 * weight a v = e ∧ k = lift v) ∧
        (0 ∈ D → ∀ v ∈ D, 2 < #{i | v i = 1} → e < 3 * weight a v)) := by
  classical
  have hmpos : 0 < minScale a := by
    obtain ⟨i, hi⟩ := exists_minScale a
    exact hi ▸ ha i
  have hlift (v : Fin N → ZMod 2) : energy a (lift v) = 3 * weight a v := by
    have h := (parity_bound ha (lift v)).2.mpr (by rw [parity_lift])
    rwa [parity_lift] at h
  have hsub : candidates a D ⊆ positiveLevels a D := by
    rintro e (⟨h0, rfl⟩ | ⟨v, hv, hv0, rfl⟩)
    · obtain ⟨i, hi⟩ := exists_minScale a
      exact ⟨by linarith, Pi.single i 2, by rwa [parity_single], by rw [energy_single, hi]⟩
    · exact ⟨by linarith [weight_pos ha hv0], lift v, by rwa [parity_lift], hlift v⟩
  have hdom : ∀ e ∈ positiveLevels a D, ∃ c ∈ candidates a D, c ≤ e := by
    rintro e ⟨he, k, hk, rfl⟩
    by_cases hp : parity k = 0
    · have hk0 : k ≠ 0 := by
        rintro rfl
        simp [energy] at he
      exact ⟨_, Or.inl ⟨hp ▸ hk, rfl⟩, (zero_class ha hk0 hp).1⟩
    · exact ⟨_, Or.inr ⟨_, hk, hp, rfl⟩, (parity_bound ha k).1⟩
  have hleast (e : ℝ) : IsLeast (positiveLevels a D) e ↔ IsLeast (candidates a D) e := by
    constructor
    · rintro ⟨he, hl⟩
      obtain ⟨c, hc, hce⟩ := hdom e he
      exact ⟨le_antisymm hce (hl (hsub hc)) ▸ hc, fun x hx => hl (hsub hx)⟩
    · rintro ⟨he, hl⟩
      refine ⟨hsub he, fun x hx => ?_⟩
      obtain ⟨c, hc, hcx⟩ := hdom x hx
      exact (hl hc).trans hcx
  have hfin : (candidates a D).Finite := by
    refine ((Set.finite_singleton (8 * minScale a)).union
      (Set.finite_range fun v : Fin N → ZMod 2 => 3 * weight a v)).subset ?_
    rintro e (⟨-, rfl⟩ | ⟨v, -, -, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨v, rfl⟩
  refine ⟨parity_bound ha, fun k => zero_class ha, ⟨?_, ?_⟩, fun e => ⟨hleast e, fun he => ⟨fun k =>
    ⟨?_, ?_⟩, ?_⟩⟩⟩
  · rintro ⟨e, ⟨-, k, hk, -⟩, -⟩
    exact ⟨_, hk⟩
  · rintro ⟨v, hv⟩
    have hne : (candidates a D).Nonempty := by
      by_cases h0 : v = 0
      · exact ⟨_, Or.inl ⟨h0 ▸ hv, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨v, hv, h0, rfl⟩⟩
    obtain ⟨e, he, hl⟩ := Set.exists_min_image _ id hfin hne
    exact ⟨e, (hleast e).mpr ⟨he, hl⟩⟩
  · rintro ⟨hk, hke⟩
    by_cases hp : parity k = 0
    · have hk0 : k ≠ 0 := by
        rintro rfl
        have := he.1.1
        simp [← hke, energy] at this
      obtain ⟨hb, hiff⟩ := zero_class ha hk0 hp
      have h0 : (0 : Fin N → ZMod 2) ∈ D := hp ▸ hk
      have hm : 8 * minScale a = e :=
        le_antisymm (hke ▸ hb) (he.2 (hsub (Or.inl ⟨h0, rfl⟩)))
      exact Or.inl ⟨h0, hm, hiff.mp (hke.trans hm.symm)⟩
    · obtain ⟨hb, hiff⟩ := parity_bound ha k
      have hw : 3 * weight a (parity k) = e :=
        le_antisymm (hke ▸ hb) (he.2 (hsub (Or.inr ⟨_, hk, hp, rfl⟩)))
      exact Or.inr ⟨_, hk, hp, hw, hiff.mp (hke.trans hw.symm)⟩
  · rintro (⟨h0, hm, i, hi, rfl⟩ | ⟨v, hv, -, hw, rfl⟩)
    · exact ⟨by rwa [parity_single], by rw [energy_single, hi, hm]⟩
    · exact ⟨by rwa [parity_lift], by rw [hlift, hw]⟩
  · intro h0 v _ hcard
    have h1 : e ≤ 8 * minScale a := he.2 (hsub (Or.inl ⟨h0, rfl⟩))
    have h2 : (#{i | v i = 1} : ℝ) * minScale a ≤ weight a v := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun i _ => minScale_le i
    have h3 : (3 : ℝ) ≤ (#{i | v i = 1} : ℝ) := by exact_mod_cast hcard
    nlinarith

end

end D5.S3.Quantum.Rotors.GluedRotorFirstLevel
