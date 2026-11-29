/- GID: D5/S3/Combinatorics/Permutation/PainCubicMaximum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/PainCubicMaximum
   mirror-E: none(waiver:cubic-permutation-exchange)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Perm]
   utility: none
   digest: A shift followed by a reversed block attains the cubic displacement maximum. -/

import OmegaBuild.Commands
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-! # The signed cubic displacement maximum of a permutation -/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutation.PainCubicMaximum

open scoped BigOperators

/-- The signed cubic displacement on zero-based indices. -/
def score {n : ℕ} (p : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i : Fin n, ((i.val : ℤ) - (p i).val) ^ 3

/-- The one-line permutation in Pain's equation (3), with zero-based indices. -/
def IsShiftReverse {n : ℕ} (s : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (p i).val = if i.val < n - s then i.val + s else n - 1 - i.val

private def PairCondition {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i.val < j.val →
    ((p i).val < (p j).val → i.val + j.val ≤ (p i).val + (p j).val) ∧
    ((p j).val < (p i).val → (p i).val + (p j).val ≤ i.val + j.val)

private theorem swap_gain {n : ℕ} (p : Equiv.Perm (Fin n)) {i j : Fin n} (h : i ≠ j) :
    score ((Equiv.swap i j).trans p) - score p =
      3 * ((j.val : ℤ) - i.val) * ((p j).val - (p i).val) *
        ((i.val : ℤ) + j.val - (p i).val - (p j).val) := by
  classical
  let term (q : Equiv.Perm (Fin n)) (k : Fin n) : ℤ :=
    ((k.val : ℤ) - (q k).val) ^ 3
  let q := (Equiv.swap i j).trans p
  change (∑ k, term q k) - (∑ k, term p k) = _
  rw [← Finset.sum_sub_distrib]
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ.erase i : Finset (Fin n)) :=
    Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
  let d := fun k => term q k - term p k
  change (∑ k, d k) = _
  rw [← Finset.sum_erase_add _ d hi, ← Finset.sum_erase_add _ d hj]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, d k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [d, term, q, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [hrest]
  dsimp [d, term, q]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

private theorem pairCondition_of_max {n : ℕ} (p : Equiv.Perm (Fin n))
    (hp : ∀ q : Equiv.Perm (Fin n), score q ≤ score p) : PairCondition p := by
  intro i j hij
  have hne : i ≠ j := fun e => (Nat.ne_of_lt hij) (congrArg Fin.val e)
  have hg := sub_nonpos.mpr (hp ((Equiv.swap i j).trans p))
  rw [swap_gain p hne] at hg
  have hrows : 0 < (j.val : ℤ) - i.val := by omega
  constructor
  · intro hab
    by_contra! hsum
    have hab' : 0 < ((p j).val : ℤ) - (p i).val := by omega
    have hsum' : 0 < (i.val : ℤ) + j.val - (p i).val - (p j).val := by omega
    exact (not_lt_of_ge hg) (mul_pos (mul_pos (mul_pos (by decide) hrows) hab') hsum')
  · intro hab
    by_contra! hsum
    have hab' : ((p j).val : ℤ) - (p i).val < 0 := by omega
    have hsum' : (i.val : ℤ) + j.val - (p i).val - (p j).val < 0 := by omega
    exact (not_lt_of_ge hg)
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (by decide) hrows) hab') hsum')

private def RightPrefix {n : ℕ} (p : Equiv.Perm (Fin n)) (s : ℕ) : Prop :=
  ∀ i : Fin n, n - s ≤ i.val → (p i).val = n - 1 - i.val

private def LeftPrefix {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) : Prop :=
  ∀ i : Fin n, i.val < t → (p i).val = i.val + s

private theorem remaining_lower {n s t : ℕ} (p : Equiv.Perm (Fin n))
    (hr : RightPrefix p s) (hl : LeftPrefix p s t) (i : Fin n)
    (hit : t ≤ i.val) (his : i.val < n - s) : s + t ≤ (p i).val := by
  by_contra! h
  have hs : s ≤ n := by omega
  have hpi := (p i).isLt
  by_cases hv : (p i).val < s
  · let j : Fin n := ⟨n - 1 - (p i).val, by omega⟩
    have hj : n - s ≤ j.val := by dsimp [j]; omega
    have hjv := hr j hj
    have he : p j = p i := by
      apply Fin.ext
      change (p j).val = n - 1 - (n - 1 - (p i).val) at hjv
      omega
    have heq := congrArg Fin.val (p.injective he)
    omega
  · let j : Fin n := ⟨(p i).val - s, by omega⟩
    have hj : j.val < t := by dsimp [j]; omega
    have hjv := hl j hj
    have he : p j = p i := by
      apply Fin.ext
      change (p j).val = (p i).val - s + s at hjv
      omega
    have heq := congrArg Fin.val (p.injective he)
    omega

private theorem endpoints {n s t : ℕ} (p : Equiv.Perm (Fin n))
    (hp : PairCondition p) (hr : RightPrefix p s) (hl : LeftPrefix p s t)
    (ht : s + t < n) :
    (p ⟨t, by omega⟩).val = s + t ∨ (p ⟨n - s - 1, by omega⟩).val = s + t := by
  let a : Fin n := ⟨s + t, ht⟩
  let i := p.symm a
  let l : Fin n := ⟨t, by omega⟩
  let r : Fin n := ⟨n - s - 1, by omega⟩
  have hlv : l.val = t := rfl
  have hrv : r.val = n - s - 1 := rfl
  have hi : (p i).val = s + t := congrArg Fin.val (p.apply_symm_apply a)
  have hil : l.val ≤ i.val := by
    by_contra! h
    have he := hl i (show i.val < t from h)
    omega
  have hir : i.val ≤ r.val := by
    by_contra! h
    have he := hr i (by omega)
    have hit := i.isLt
    omega
  change (p l).val = s + t ∨ (p r).val = s + t
  rcases eq_or_lt_of_le hil with e | hli
  · left
    rwa [Fin.ext e]
  rcases eq_or_lt_of_le hir with e | hir'
  · right
    rwa [← Fin.ext e]
  exfalso
  have hlow := remaining_lower p hr hl l (by dsimp [l]; omega) (by dsimp [l]; omega)
  have hne : (p i).val ≠ (p l).val := by
    intro e
    exact (Nat.ne_of_lt hli) (congrArg Fin.val (p.injective (Fin.ext e.symm)))
  have hleft := (hp l i hli).2 (by omega)
  have hright := (hp i r hir').1 (by
    have hlow' := remaining_lower p hr hl r (by dsimp [r]; omega) (by dsimp [r]; omega)
    have hne' : (p i).val ≠ (p r).val := by
      intro e
      exact (Nat.ne_of_lt hir') (congrArg Fin.val (p.injective (Fin.ext e)))
    omega)
  have htop := (p r).isLt
  omega

private theorem right_length_arithmetic {n s t x : ℕ}
    (ht : s + t + 1 < n) (hx : s + t < x)
    (h : x + (s + t) ≤ t + (n - s - 1)) : 3 * s + 3 * t + 2 ≤ n + t := by
  omega

private theorem right_bound {n s t : ℕ} (p : Equiv.Perm (Fin n))
    (hp : PairCondition p) (hr : RightPrefix p s) (hl : LeftPrefix p s t)
    (ht : s + t + 1 < n) (hmin : (p ⟨n - s - 1, by omega⟩).val = s + t) :
    3 * s + 3 * t + 2 ≤ n + t := by
  let l : Fin n := ⟨t, by omega⟩
  let r : Fin n := ⟨n - s - 1, by omega⟩
  have hlv : l.val = t := rfl
  have hrv : r.val = n - s - 1 := rfl
  have hlt : l.val < r.val := by omega
  have hlow := remaining_lower p hr hl l (by dsimp [l]; omega) (by dsimp [l]; omega)
  have hmin' : (p r).val = s + t := hmin
  have hne : (p r).val ≠ (p l).val := by
    intro e
    exact (Nat.ne_of_lt hlt) (congrArg Fin.val (p.injective (Fin.ext e.symm)))
  have hstrict : s + t < (p l).val := by omega
  have he := (hp l r hlt).2 (by omega)
  exact right_length_arithmetic ht hstrict (by simpa only [hlv, hrv, hmin'] using he)

private theorem right_mono {n : ℕ} {p : Equiv.Perm (Fin n)} {s u : ℕ}
    (h : s ≤ u) (hu : RightPrefix p u) : RightPrefix p s :=
  fun i hi => hu i (by omega)

private theorem full_left {n : ℕ} (p : Equiv.Perm (Fin n))
    (hp : PairCondition p) {s : ℕ} (hr : RightPrefix p s)
    (hfirst : LeftPrefix p s 1) (k : ℕ) (hk : k ≤ n - s) : LeftPrefix p s k := by
  induction k with
  | zero => intro i hi; omega
  | succ t ih =>
    by_cases ht : t = 0
    · simpa [ht] using hfirst
    have hl := ih (by omega)
    have hst : s + t < n := by omega
    let l : Fin n := ⟨t, by omega⟩
    let r : Fin n := ⟨n - s - 1, by omega⟩
    have hmin : (p l).val = s + t := by
      rcases endpoints p hp hr hl hst with h | h
      · exact h
      have hrmin : (p r).val = s + t := h
      by_cases hsingle : l = r
      · exact hsingle ▸ hrmin
      have hlv : l.val = t := rfl
      have hrv : r.val = n - s - 1 := rfl
      have hlen : s + t + 1 < n := by
        have hne := fun e : l.val = r.val => hsingle (Fin.ext e)
        omega
      have hb := right_bound p hp hr hl hlen h
      let prev : Fin n := ⟨t - 1, by omega⟩
      have hprev := hl prev (by dsimp [prev]; omega)
      have hpv' : (p prev).val = (t - 1) + s := hprev
      have hpv : (p prev).val < (p r).val := by omega
      have hord : prev.val < r.val := by dsimp [prev, r]; omega
      have hupper := (hp prev r hord).1 hpv
      have hpval : prev.val = t - 1 := rfl
      omega
    intro i hi
    by_cases hit : i.val < t
    · exact hl i hit
    have e : l = i := Fin.ext (by dsimp [l]; omega)
    have he := congrArg Fin.val e
    have hlv : l.val = t := rfl
    rw [e] at hmin
    omega

private theorem shape_of_pairCondition {n : ℕ} (p : Equiv.Perm (Fin n))
    (hn : 0 < n) (hp : PairCondition p) :
    ∃ s, 3 * s ≤ n + 1 ∧ IsShiftReverse s p := by
  classical
  let s := Nat.findGreatest (RightPrefix p) (n - 1)
  have hs : s ≤ n - 1 := Nat.findGreatest_le _
  have hr : RightPrefix p s := Nat.findGreatest_spec (Nat.zero_le _) (by
    intro i hi
    have := i.isLt
    omega : RightPrefix p 0)
  have hnextr : s + 1 ≤ n - 1 → ¬ RightPrefix p (s + 1) :=
    fun h => Nat.findGreatest_is_greatest (show s < s + 1 by omega) h
  have hlzero : LeftPrefix p s 0 := by intro i hi; omega
  have hfirst : LeftPrefix p s 1 := by
    intro i hi
    have hv : i.val = 0 := by omega
    rcases endpoints p hp hr hlzero (by omega) with h | h
    · have he : (⟨0, hn⟩ : Fin n) = i := Fin.ext hv.symm
      simpa [he, hv] using h
    let r : Fin n := ⟨n - s - 1, by omega⟩
    have hmin : (p r).val = s := by simpa only [Nat.add_zero] using h
    have hrv : r.val = n - s - 1 := rfl
    by_cases hsingle : r = i
    · simpa [hsingle, hv] using hmin
    have hpos : s + 1 ≤ n - 1 := by
      have hne := fun e : r.val = i.val => hsingle (Fin.ext e)
      omega
    exfalso
    apply hnextr hpos
    intro j hj
    by_cases hjs : n - s ≤ j.val
    · exact hr j hjs
    have he : r = j := Fin.ext (by dsimp [r]; omega)
    have heq := congrArg Fin.val (congrArg p he)
    rw [hmin] at heq
    omega
  have hl := full_left p hp hr hfirst (n - s) le_rfl
  refine ⟨s, ?_, ?_⟩
  · by_cases hsz : s = 0
    · omega
    let u := s - 1
    have hru : RightPrefix p u := right_mono (by dsimp [u]; omega) hr
    have hlu : LeftPrefix p u 0 := by intro i hi; omega
    have hlen : u + 0 + 1 < n := by dsimp [u]; omega
    let r : Fin n := ⟨n - u - 1, by omega⟩
    have hm := hr r (by dsimp [r, u]; omega)
    have hrv : r.val = n - u - 1 := rfl
    have hmin : (p r).val = u + 0 := by omega
    have hb := right_bound p hp hru hlu hlen hmin
    dsimp [u] at hb
    omega
  · intro i
    split_ifs with hi
    · exact hl i hi
    · exact hr i (by omega)

private theorem exists_shiftReverse (n s : ℕ) (hs : s ≤ n) :
    ∃ p : Equiv.Perm (Fin n), IsShiftReverse s p := by
  let f (i : Fin n) : Fin n :=
    ⟨if i.val < n - s then i.val + s else n - 1 - i.val, by split <;> omega⟩
  have hf (i : Fin n) :
      (f i).val = if i.val < n - s then i.val + s else n - 1 - i.val := rfl
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have h := congrArg Fin.val hij
      rw [hf, hf] at h
      apply Fin.ext
      split_ifs at h <;> omega
    · intro j
      let i : Fin n := ⟨if s ≤ j.val then j.val - s else n - 1 - j.val, by
        split <;> omega⟩
      refine ⟨i, Fin.ext ?_⟩
      rw [hf]
      dsimp [i]
      split_ifs <;> omega
  exact ⟨Equiv.ofBijective f hbij, hf⟩

private theorem score_shift_one {n : ℕ} (hn : 2 ≤ n) (p : Equiv.Perm (Fin n))
    (hp : IsShiftReverse 1 p) :
    score p = ((n : ℤ) - 1) ^ 3 - ((n : ℤ) - 1) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let term (i : Fin n) : ℤ := ((i.val : ℤ) - (p i).val) ^ 3
  have hval : last.val = n - 1 := rfl
  have hlast : term last = ((n : ℤ) - 1) ^ 3 := by
    have hpl := hp last
    rw [ite_eq_right (by omega)] at hpl
    have hz : (p last).val = 0 := by omega
    have he : (last.val : ℤ) = (n : ℤ) - 1 := by dsimp [last]; omega
    simp [term, hz, he]
  have hrest : ∑ i ∈ (Finset.univ.erase last), term i =
      ∑ _i ∈ (Finset.univ.erase last), (-1 : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hv : i.val < n - 1 := by
      have hne : i.val ≠ n - 1 := fun e =>
        (Finset.mem_erase.mp hi).1 (Fin.ext (e.trans hval.symm))
      have hiLt := i.isLt
      omega
    have hpi := hp i
    rw [ite_eq_left hv] at hpi
    have he : (i.val : ℤ) - (p i).val = -1 := by omega
    norm_num [term, he]
  change (∑ i, term i) = _
  rw [← Finset.sum_erase_add _ term (Finset.mem_univ last), hrest, hlast,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [he]
  ring

private theorem optimal_shape {n : ℕ} (hn : 3 ≤ n) (p : Equiv.Perm (Fin n))
    (hp : ∀ q : Equiv.Perm (Fin n), score q ≤ score p) :
    ∃ s, 1 ≤ s ∧ 3 * s ≤ n + 1 ∧ IsShiftReverse s p := by
  obtain ⟨s, hb, hf⟩ := shape_of_pairCondition p (by omega) (pairCondition_of_max p hp)
  refine ⟨s, ?_, hb, hf⟩
  by_contra! h
  have hz : s = 0 := by omega
  have hid : p = Equiv.refl _ := by
    ext i
    simpa [hz, i.isLt] using hf i
  have hzero : score p = 0 := by simp [hid, score]
  obtain ⟨q, hq⟩ := exists_shiftReverse n 1 (by omega)
  have hle := hp q
  rw [hzero, score_shift_one (by omega) q hq] at hle
  let x : ℤ := (n : ℤ) - 1
  have hpos : 0 < x * (x - 1) * (x + 1) := by
    have hx : 2 ≤ x := by dsimp [x]; omega
    exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have he : x * (x - 1) * (x + 1) = x ^ 3 - x := by ring
  rw [he] at hpos
  exact (not_lt_of_ge hle) hpos

private theorem score_two (p : Equiv.Perm (Fin 2)) : score p = 0 := by
  let i : Fin 2 := 0
  let j : Fin 2 := 1
  have hi : i.val = 0 := rfl
  have hj : j.val = 1 := rfl
  have hne : (p i).val ≠ (p j).val := by
    intro e
    have h := congrArg Fin.val (p.injective (Fin.ext e))
    omega
  have hs : (Finset.univ : Finset (Fin 2)) = {i, j} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (show k.val = 0 ∨ k.val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext (h.trans hi.symm))
    · exact Or.inr (Fin.ext (h.trans hj.symm))
  unfold score
  rw [hs, Finset.sum_insert (by simp [i, j]), Finset.sum_singleton]
  rcases (show ((p i).val = 0 ∧ (p j).val = 1) ∨
      ((p i).val = 1 ∧ (p j).val = 0) by omega) with h | h <;>
    norm_num [hi, hj, h.1, h.2]

/-- Pain's cubic conjecture, with the singleton boundary and the structure of every
maximizer for at least three letters. -/
theorem result (n : ℕ) :
    (n = 1 → ∀ p : Equiv.Perm (Fin n), score p = 0) ∧
    (2 ≤ n → ∃ s : ℕ, 1 ≤ s ∧ s ≤ n / 2 ∧
      ∃ p : Equiv.Perm (Fin n), IsShiftReverse s p ∧
        ∀ q : Equiv.Perm (Fin n), score q ≤ score p) ∧
    (3 ≤ n → ∀ p : Equiv.Perm (Fin n),
      (∀ q : Equiv.Perm (Fin n), score q ≤ score p) →
        ∃ s : ℕ, 1 ≤ s ∧ 3 * s ≤ n + 1 ∧ IsShiftReverse s p) := by
  refine ⟨?_, ?_, fun hn p hp => optimal_shape hn p hp⟩
  · intro hn p
    subst n
    apply Finset.sum_eq_zero
    intro i _
    rw [Subsingleton.elim (p i) i, sub_self, zero_pow (by decide)]
  · intro hn
    by_cases ht : n = 2
    · subst n
      obtain ⟨p, hp⟩ := exists_shiftReverse 2 1 (by decide)
      exact ⟨1, le_rfl, by decide, p, hp, fun q => by rw [score_two p, score_two q]⟩
    obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (@score n)
      ⟨Equiv.refl _, Finset.mem_univ _⟩
    have hmax (q : Equiv.Perm (Fin n)) := hp q (Finset.mem_univ q)
    obtain ⟨s, hs, hb, hf⟩ := optimal_shape (by omega) p hmax
    exact ⟨s, hs, by omega, p, hf, hmax⟩

end D5.S3.Combinatorics.Permutation.PainCubicMaximum
