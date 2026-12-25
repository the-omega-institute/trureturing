/- GID: D5/S3/Combinatorics/Polycubes/FiveRowEvenRadius
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FiveRowEvenRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The original rectangle grid attains the even floor of the five-row score at even radius. -/
import D5.S3.Combinatorics.Polycubes.FiveRowVertex
import D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Powerset

/-! At even radius the normalized score box permits simultaneous integer rounding
of every row at an optimum. Half-integral and third-integral vertices require
different choices of an adjacent corner. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FiveRowEvenRadius

open Finset Set
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FiveRowVertex
open D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
open D5.S3.Combinatorics.Polycubes.FourRowParityFill
open D5.S3.Combinatorics.Polycubes.FourRowVertex
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

private def sign (b : Bool) : ℤ := if b then 1 else -1

private def signSum {n : ℕ} (row : Fin n → Bool) : ℤ :=
  ∑ i, sign (row i)

private def numeratorChange {n : ℕ} (d : ℤ) (row vertex : Fin n → Bool) : ℤ :=
  ∑ i, sign (row i) * ((if vertex i then d else 0) - 1)

private theorem thirds_residue_one_corner :
    ∀ row : Fin 4 → Bool, signSum row % 3 = 1 →
      -1 ≤ numeratorChange 3 row (fun i => decide (i = 0)) := by
  decide

private theorem thirds_residue_two_corner :
    ∀ row : Fin 4 → Bool, signSum row % 3 = 2 →
      -2 ≤ numeratorChange 3 row (fun _ => false) := by
  decide

private def opposite {n : ℕ} (row : Fin n → Bool) := fun i => !(row i)

private theorem half_three_corner_change :
    ∀ row vertex : Fin 3 → Bool, vertex ≠ opposite row →
      -1 ≤ numeratorChange 2 row vertex := by
  decide

private theorem half_three_common_corner (rows : Finset (Fin 3 → Bool)) (hrows : rows.card ≤ 5) :
    ∃ vertex : Fin 3 → Bool, ∀ row ∈ rows, -1 ≤ numeratorChange 2 row vertex := by
  have hsmall : (rows.image opposite).card ≤ 5 := Finset.card_image_le.trans hrows
  have hsize : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by decide
  have hnot : ¬ (Finset.univ : Finset (Fin 3 → Bool)) ⊆ rows.image opposite := by
    intro h
    have hc := Finset.card_le_card h
    omega
  obtain ⟨vertex, _, hv⟩ := Finset.not_subset.mp hnot
  refine ⟨vertex, fun row hr => half_three_corner_change row vertex ?_⟩
  intro he
  exact hv (he ▸ Finset.mem_image_of_mem opposite hr)

private def fourParity (row : Fin 4 → Bool) : Bool :=
  decide ((Finset.univ.filter fun i => row i = true).card % 2 = 1)

private theorem four_parity_count :
    ∀ b : Bool, (Finset.univ.filter (fun row : Fin 4 → Bool => fourParity row = b)).card = 8 := by
  decide

private theorem half_four_corner_change :
    ∀ row vertex : Fin 4 → Bool, fourParity vertex = fourParity row →
      vertex ≠ opposite row → 0 ≤ numeratorChange 2 row vertex := by
  decide

private theorem half_four_common_corner (rows : Finset (Fin 4 → Bool)) (b : Bool)
    (hrows : rows.card ≤ 5) (hparity : ∀ row ∈ rows, fourParity row = b) :
    ∃ vertex : Fin 4 → Bool, ∀ row ∈ rows, 0 ≤ numeratorChange 2 row vertex := by
  let corners := Finset.univ.filter (fun row : Fin 4 → Bool => fourParity row = b)
  have hcount : corners.card = 8 := four_parity_count b
  have hsmall : (rows.image opposite).card ≤ 5 := Finset.card_image_le.trans hrows
  have hnot : ¬ corners ⊆ rows.image opposite := by
    intro h
    have hc := Finset.card_le_card h
    omega
  obtain ⟨vertex, hc, hv⟩ := Finset.not_subset.mp hnot
  have hb : fourParity vertex = b := (Finset.mem_filter.mp hc).2
  refine ⟨vertex, fun row hr => half_four_corner_change row vertex (hb.trans (hparity row hr).symm) ?_⟩
  intro he
  exact hv (he ▸ Finset.mem_image_of_mem opposite hr)

private def smallThirdsKernel {n : ℕ} (reference : Fin n → Bool) (i : Fin n) : ℤ :=
  if n = 3 ∧ signSum reference % 3 = 0 then
    if i.val = 0 then 1 else if i.val = 1 then -1 else 0
  else 1

private theorem thirds_at_most_three_kernel {n : ℕ} (hlo : 1 ≤ n) (hhi : n ≤ 3) :
    ∀ reference : Fin n → Bool,
      (∃ i, smallThirdsKernel reference i ≠ 0) ∧
      ∀ row : Fin n → Bool, signSum row % 3 = signSum reference % 3 →
        ∑ i, (sign (row i) - sign (reference i)) * smallThirdsKernel reference i = 0 := by
  interval_cases n <;> decide

private theorem thirds_four_zero_residue_kernel :
    ∀ row : Fin 4 → Bool, signSum row % 3 = 0 → signSum row = 0 := by
  decide

private def rowParity {n : ℕ} (row : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => row i = true).card % 2

private theorem half_one_same_sum :
    ∀ reference row : Fin 1 → Bool, rowParity row = rowParity reference →
      signSum row = signSum reference := by
  decide

private theorem half_two_orthogonal :
    ∀ reference row : Fin 2 → Bool, rowParity row = rowParity reference →
      sign (row 0) * sign (reference 1) - sign (row 1) * sign (reference 0) = 0 := by
  decide

open Finset

/-- Orient the fractional coordinates so each residual is either zero or one.
The integer row bases retain common parity, and a scaled row value is a sum of
the scaled integer base and the signed residual count. -/
private theorem orient_small_denominator_rows {ι κ : Type*} [Fintype ι]
    (a : κ → ι → ℤ) (c : κ → ℤ) (d : ℕ) (x : ι → ℝ) (z : ι → ℤ)
    (ha : ∀ j i, a j i = 1 ∨ a j i = -1)
    (hc : ∀ j k, (c j - c k) % 2 = 0)
    (hd : d = 2 ∨ d = 3) (hz : ∀ i, (d : ℝ) * x i = z i) :
    ∃ f n e : ι → ℤ, (∀ i, f i = 1 ∨ f i = -1) ∧
      (∀ i, e i = 0 ∨ e i = 1) ∧
      (∀ i, (d : ℝ) * ((f i : ℝ) * x i) = (d : ℝ) * (n i : ℝ) + (e i : ℝ)) ∧
      ∃ b w : κ → ℤ, (∀ j k, (b j - b k) % 2 = 0) ∧
        (∀ j, w j = ∑ i, (a j i * f i) * e i) ∧
        ∀ j, (d : ℝ) * ((c j : ℝ) + ∑ i, (a j i : ℝ) * x i) =
          (d : ℝ) * (b j : ℝ) + (w j : ℝ) := by
  let f (i : ι) : ℤ := if d = 3 ∧ z i % 3 = 2 then -1 else 1
  let n (i : ι) := f i * z i / (d : ℤ)
  let e (i : ι) := (f i * z i) % (d : ℤ)
  have hf (i : ι) : f i = 1 ∨ f i = -1 := by
    dsimp [f]
    split <;> simp
  have he (i : ι) : e i = 0 ∨ e i = 1 := by
    rcases hd with h | h
    · simp [e, f, h]
      have h0 := Int.emod_nonneg (z i) (by decide : (2 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (z i) (by decide : 0 < (2 : ℤ))
      omega
    · by_cases h2 : z i % 3 = 2
      · simp [e, f, h, h2]
        omega
      · simp [e, f, h, h2]
        have h0 := Int.emod_nonneg (z i) (by decide : (3 : ℤ) ≠ 0)
        have h3 := Int.emod_lt_of_pos (z i) (by decide : 0 < (3 : ℤ))
        omega
  have heq (i : ι) : (d : ℝ) * ((f i : ℝ) * x i) = (d : ℝ) * (n i : ℝ) + (e i : ℝ) := by
    have h : (d : ℤ) * n i + e i = f i * z i := by
      dsimp [n,e]
      rcases hd with rfl | rfl <;> push_cast <;> omega
    have hr : (d : ℝ) * (n i : ℝ) + (e i : ℝ) = (f i : ℝ) * (z i : ℝ) := by exact_mod_cast h
    rw [hr, ← hz i]
    ring
  let b (j : κ) := c j + ∑ i, (a j i * f i) * n i
  let w (j : κ) := ∑ i, (a j i * f i) * e i
  refine ⟨f, n, e, hf, he, heq, b, w, ?_, fun _ => rfl, ?_⟩
  · intro j k
    have hdvd (i : ι) : (2 : ℤ) ∣ (a j i * f i) * n i - (a k i * f i) * n i := by
      rcases ha j i with hj | hj <;> rcases ha k i with hk | hk <;>
        rcases hf i with hfi | hfi <;> rw [hj, hk, hfi] <;> simp <;> omega
    have hsum := Finset.dvd_sum (s := Finset.univ) (fun i _ => hdvd i)
    have hbase := Int.dvd_iff_emod_eq_zero.mpr (hc j k)
    apply Int.dvd_iff_emod_eq_zero.mp
    have hdiff : b j - b k = (c j - c k) +
        ∑ i, ((a j i * f i) * n i - (a k i * f i) * n i) := by
      simp only [b, sum_sub_distrib]
      ring
    rw [hdiff]
    exact dvd_add hbase hsum
  · intro j
    dsimp [b,w]
    push_cast
    rw [mul_add, mul_add, mul_sum, mul_sum, add_assoc, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    have h := heq i
    rcases hf i with hfi | hfi <;> rw [hfi] at h ⊢ <;> push_cast at h ⊢ <;>
      nlinarith only [congrArg (fun t : ℝ => (a j i : ℝ) * t) h]

/-- Equal scaled scores force equal signed residuals modulo twice the
denominator when their integer bases have common parity. -/
private theorem tight_scores_same_residue {d : ℕ} (hd : d = 2 ∨ d = 3)
    (bj bk vj vk : ℤ) (hb : (bj - bk) % 2 = 0)
    (h : (d : ℤ) * bj + vj = (d : ℤ) * bk + vk) :
    vj % (2 * (d : ℤ)) = vk % (2 * (d : ℤ)) := by
  rcases hd with rfl | rfl <;> push_cast at h ⊢ <;> omega

open Finset

private def cornerBit (e : ℤ) (b : Bool) : ℤ := if e = 1 ∧ b then 1 else 0

private theorem adjacent_scaled_bounds {d : ℕ} (hd : 1 < d) (l u n e : ℤ) (y : ℝ)
    (he : e = 0 ∨ e = 1) (hl : (l : ℝ) ≤ y) (hu : y ≤ (u : ℝ))
    (hy : (d : ℝ) * y = (d : ℝ) * (n : ℝ) + (e : ℝ)) (b : Bool) :
    l ≤ n + cornerBit e b ∧ n + cornerBit e b ≤ u := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  rcases he with rfl | rfl
  · have hy' : y = (n : ℝ) := by
      apply mul_left_cancel₀ (show (d : ℝ) ≠ 0 by linarith)
      simpa only [Int.cast_zero, add_zero] using hy
    rw [hy'] at hl hu
    simpa [cornerBit] using
      (show l ≤ n ∧ n ≤ u from ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩)
  · have hleft : (n : ℝ) < y := by
      have hp : 0 < (d : ℝ) * (y - n) := by push_cast at hy; linarith
      exact sub_pos.mp ((mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < d)).mp hp)
    have hright : y < (n : ℝ) + 1 := by
      have hp : 0 < (d : ℝ) * ((n : ℝ) + 1 - y) := by push_cast at hy; linarith
      exact sub_pos.mp ((mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < d)).mp hp)
    have hln : l ≤ n := by
      by_contra! h
      have hn : ((n + 1 : ℤ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show n + 1 ≤ l by omega)
      push_cast at hn
      linarith only [hl, hright, hn]
    have hnu : n + 1 ≤ u := by
      by_contra! h
      have hn : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show u ≤ n by omega)
      linarith only [hu, hleft, hn]
    cases b <;> simp [cornerBit] <;> omega

private theorem oriented_corner_bounds {d : ℕ} (hd : 1 < d)
    (l u f n e : ℤ) (x : ℝ) (hf : f = 1 ∨ f = -1) (he : e = 0 ∨ e = 1)
    (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ))
    (hclear : (d : ℝ) * ((f : ℝ) * x) = (d : ℝ) * (n : ℝ) + (e : ℝ))
    (b : Bool) :
    l ≤ f * (n + cornerBit e b) ∧ f * (n + cornerBit e b) ≤ u := by
  rcases hf with rfl | rfl
  · simp only [Int.cast_one, one_mul] at hclear ⊢
    exact adjacent_scaled_bounds hd l u n e x he hl hu hclear b
  · have hclear' : (d : ℝ) * (-x) = (d : ℝ) * (n : ℝ) + (e : ℝ) := by
      simpa using hclear
    have hL : ((-u : ℤ) : ℝ) ≤ -x := by push_cast; linarith
    have hU : -x ≤ ((-l : ℤ) : ℝ) := by push_cast; linarith
    have h := adjacent_scaled_bounds hd (-u) (-l) n e (-x) he hL hU hclear' b
    omega

private theorem oriented_corner_change {ι : Type*} [Fintype ι]
    (d : ℕ) (a f n e : ι → ℤ) (x : ι → ℝ) (b : ι → Bool)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hclear : ∀ i, (d : ℝ) * ((f i : ℝ) * x i) = (d : ℝ) * (n i : ℝ) + (e i : ℝ)) :
    let q (i : ι) := f i * (n i + cornerBit (e i) (b i))
    (d : ℝ) * (∑ i, (a i : ℝ) * ((q i : ℝ) - x i)) =
      ∑ i, ((a i * f i) * ((d : ℤ) * cornerBit (e i) (b i) - e i) : ℤ) := by
  intro q
  rw [mul_sum]
  push_cast
  apply sum_congr rfl
  intro i _
  have h := hclear i
  dsimp [q]
  push_cast
  rcases hf i with hi | hi <;> rw [hi] at h ⊢ <;> push_cast at h ⊢ <;>
    nlinarith only [congrArg (fun t : ℝ => (a i : ℝ) * t) h]

private theorem oriented_fraction_strict_interior {d : ℕ} (hd : 1 < d)
    (l u f n : ℤ) (x : ℝ) (hf : f = 1 ∨ f = -1)
    (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ))
    (hclear : (d : ℝ) * ((f : ℝ) * x) = (d : ℝ) * (n : ℝ) + 1) :
    (l : ℝ) < x ∧ x < (u : ℝ) := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hdR : (0 : ℝ) < d := by linarith only [hd']
  have hleft : (n : ℝ) < (f : ℝ) * x := by
    have hp : 0 < (d : ℝ) * ((f : ℝ) * x - n) := by
      rw [mul_sub, hclear]
      linarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hdR).mp hp)
  have hright : (f : ℝ) * x < (n : ℝ) + 1 := by
    have hp : 0 < (d : ℝ) * ((n : ℝ) + 1 - (f : ℝ) * x) := by
      rw [mul_sub, hclear, mul_add, mul_one]
      linarith only [hd']
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hdR).mp hp)
  have h0 := oriented_corner_bounds hd l u f n 1 x hf (Or.inr rfl) hl hu
    (by simpa only [Int.cast_one] using hclear) false
  have h1 := oriented_corner_bounds hd l u f n 1 x hf (Or.inr rfl) hl hu
    (by simpa only [Int.cast_one] using hclear) true
  rcases hf with rfl | rfl
  · simp only [cornerBit, Bool.false_eq_true, and_false, ite_false, add_zero, one_mul] at h0
    simp only [cornerBit, and_self, ite_true, one_mul] at h1
    simp only [Int.cast_one, one_mul] at hleft hright
    exact ⟨(show (l : ℝ) ≤ n by exact_mod_cast h0.1).trans_lt hleft,
      hright.trans_le (show (n : ℝ) + 1 ≤ u by exact_mod_cast h1.2)⟩
  · simp [cornerBit] at h0 h1
    push_cast at hleft hright
    have hloZ : l ≤ -(n + 1) := by
      have h := h1.1
      omega
    have hlo : (l : ℝ) ≤ -((n : ℝ) + 1) := by exact_mod_cast hloZ
    have hhi : -(n : ℝ) ≤ u := by exact_mod_cast h0.2
    constructor
    · linarith only [hright, hlo]
    · linarith only [hleft, hhi]

private theorem common_denominator_floor {d : ℕ} (hpos : 0 < d) (hd : d ≤ 3)
    (s : ℝ) (z : ℤ) (hs : (d : ℝ) * s = z) :
    s - (⌊s⌋ : ℤ) = 0 ∨ s - (⌊s⌋ : ℤ) = 1 / 3 ∨
      s - (⌊s⌋ : ℤ) = 1 / 2 ∨ s - (⌊s⌋ : ℤ) = 2 / 3 := by
  let q := z / (d : ℤ)
  let t := z % (d : ℤ)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hpos
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hpos
  have ht₀ : 0 ≤ t := Int.emod_nonneg _ hdZ.ne'
  have htd : t < d := Int.emod_lt_of_pos _ hdZ
  have hdiv : (d : ℤ) * q + t = z := by
    dsimp [q,t]
    interval_cases d <;> push_cast <;> omega
  have hq : s = (q : ℝ) + (t : ℝ) / d := by
    have he : (d : ℝ) * s = (d : ℝ) * (q : ℝ) + (t : ℝ) := by
      rw [hs]
      exact_mod_cast hdiv.symm
    calc
      s = ((d : ℝ) * (q : ℝ) + (t : ℝ)) / (d : ℝ) :=
        (eq_div_iff hdR.ne').mpr (by linarith only [he])
      _ = (q : ℝ) + (t : ℝ) / (d : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ _ hdR.ne']
  have hfloor : ⌊s⌋ = q := by
    apply Int.floor_eq_iff.mpr
    rw [hq]
    have hlow : (0 : ℝ) ≤ t := by exact_mod_cast ht₀
    have hhigh : (t : ℝ) < d := by exact_mod_cast htd
    exact ⟨le_add_of_nonneg_right (div_nonneg hlow hdR.le), by
      linarith only [(div_lt_one hdR).mpr hhigh]⟩
  rw [hfloor,hq,add_sub_cancel_left]
  interval_cases d <;> norm_num at htd ⊢
  · have he : t = 0 := by omega
    simp [he]
  · have h : t = 0 ∨ t = 1 := by omega
    rcases h with h | h <;> simp [h]
  · have h : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases h with h | h | h <;> simp [h]

private theorem even_grid_floor (U : ℝ) (P : ℤ) (hEven : (2 : ℤ) ∣ P)
    (hUpper : (P : ℝ) ≤ U) (hWitness : 2 * ⌊U / 2⌋ ≤ P) :
    P = 2 * ⌊U / 2⌋ := by
  obtain ⟨q, rfl⟩ := hEven
  have hq : (q : ℝ) ≤ U / 2 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by
    push_cast at hUpper
    linarith)
  have hfloor : q ≤ ⌊U / 2⌋ := Int.le_floor.mpr hq
  omega

open D5.S3.Combinatorics.Polycubes.FourRowVertex
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding
open Finset Set

/-- An extreme point needs more tight rows than strictly interior coordinates. -/
theorem tight_rows_outnumber_interior {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lo hi : ι → ℝ) (a : κ → ι → ℝ) (c : κ → ℝ) (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore lo hi a c).extremePoints ℝ) :
    Fintype.card (interiorAxes lo hi x) + 1 ≤
      Fintype.card {j // x none = c j + ∑ i, a j i * x (some i)} := by
  classical
  let I := interiorAxes lo hi x
  let J := {j // x none = c j + ∑ i, a j i * x (some i)}
  have hJ : Nonempty J := by
    by_contra hNo
    let d : Option ι → ℝ := fun i => if i = none then 1 else 0
    have hd := active_kernel_zero lo hi a c x hx d
      (fun i _ => by simp [d]) (fun j hj => (hNo ⟨⟨j,hj⟩⟩).elim)
    simpa [d] using congrFun hd none
  let j₀ := hJ.some
  let P := {j : J // j ≠ j₀}
  let A : (I → ℝ) →ₗ[ℝ] (P → ℝ) := LinearMap.pi fun j =>
    ∑ i : I, (a j.val.val i.val - a j₀.val i.val) • LinearMap.proj i
  have he (v : I → ℝ) (j : P) : A v j =
      ∑ i : I, (a j.val.val i.val - a j₀.val i.val) * v i := by
    simp [A, LinearMap.sum_apply]
  have hinj : Function.Injective A := by
    intro v w hvw
    apply active_row_differences lo hi a c x hx j₀.val
    funext j
    change (∑ i : I, (a j.val i.val - a j₀.val i.val) * v i) =
      ∑ i : I, (a j.val i.val - a j₀.val i.val) * w i
    by_cases h : j = j₀
    · subst j
      simp
    · simpa only [he] using congrFun hvw ⟨j,h⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi] at hd
  have hc : Fintype.card P = Fintype.card J - 1 := by
    have h := Fintype.card_subtype_compl (fun j : J => j = j₀)
    simp [P]
  change Fintype.card I + 1 ≤ Fintype.card J
  have hpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr hJ
  omega

private theorem parity_of_residue {n : ℕ} (hn : n ≤ 4) :
    ∀ a b : Fin n → Bool, signSum a % 4 = signSum b % 4 → rowParity a = rowParity b := by
  interval_cases n <;> decide

private theorem sign_sum_odd_three : ∀ a : Fin 3 → Bool, signSum a % 2 = 1 := by
  decide

private theorem sign_sum_even_four : ∀ a : Fin 4 → Bool, signSum a % 2 = 0 := by
  decide

/-- The normalized corner attains the floor dictated by the tight row residue. -/
private theorem normalized_corner_choice {κ : Type*} [Fintype κ] {m d : ℕ}
    (hm : m ≤ 4) (hd : d = 2 ∨ d = 3) (hκ : Fintype.card κ ≤ 5)
    (row : κ → Fin m → Bool) (tight : κ → Prop) (ref : κ) (href : tight ref)
    (hall : m = 4 → ∀ j, tight j)
    (hres : ∀ j, tight j → signSum (row j) % (2 * (d : ℤ)) =
      signSum (row ref) % (2 * (d : ℤ)))
    (hker : ∀ v : Fin m → ℤ, (∀ j, tight j →
      ∑ i, (sign (row j i) - sign (row ref i)) * v i = 0) → ∀ i, v i = 0) :
    ∃ vertex : Fin m → Bool, ∀ j,
      -(signSum (row ref) % (d : ℤ)) ≤ numeratorChange d (row j) vertex := by
  classical
  by_cases hz : m = 0
  · subst m
    exact ⟨fun _ => false, fun _ => by simp [signSum, numeratorChange]⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero hz
  rcases hd with rfl | rfl
  · have hp (j : κ) (hj : tight j) : rowParity (row j) = rowParity (row ref) := by
      apply parity_of_residue hm
      simpa using hres j hj
    interval_cases m
    · exfalso
      have h := hker (fun _ => 1) (fun j hj => by
        have h := half_one_same_sum (row ref) (row j) (hp j hj)
        simpa only [mul_one, sum_sub_distrib, signSum] using sub_eq_zero.mpr h) 0
      norm_num at h
    · exfalso
      let v (i : Fin 2) : ℤ := if i = 0 then sign (row ref 1) else -sign (row ref 0)
      have hker' (j : κ) (hj : tight j) :
          ∑ i, (sign (row j i) - sign (row ref i)) * v i = 0 := by
        have h := half_two_orthogonal (row ref) (row j) (hp j hj)
        simp [Fin.sum_univ_two, v]
        linarith only [h]
      have h := hker v hker' 0
      cases hr : row ref 1 <;> simp [v, sign, hr] at h
    · have hcard : (Finset.univ.image row).card ≤ 5 :=
        card_image_le.trans (by simpa using hκ)
      obtain ⟨vertex, hv⟩ := half_three_common_corner (Finset.univ.image row) hcard
      exact ⟨vertex, fun j => by
        simpa [sign_sum_odd_three] using hv (row j) (Finset.mem_image_of_mem row (Finset.mem_univ j))⟩
    · have hcard : (Finset.univ.image row).card ≤ 5 :=
        card_image_le.trans (by simpa using hκ)
      have hparity : ∀ r ∈ Finset.univ.image row, fourParity r = fourParity (row ref) := by
        intro r hr
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
        unfold fourParity
        have h := hp j (hall rfl j)
        unfold rowParity at h
        rw [h]
      obtain ⟨vertex, hv⟩ := half_four_common_corner (Finset.univ.image row)
        (fourParity (row ref)) hcard hparity
      exact ⟨vertex, fun j => by
        simpa [sign_sum_even_four] using hv (row j) (Finset.mem_image_of_mem row (Finset.mem_univ j))⟩
  · have hres' (j : κ) (hj : tight j) : signSum (row j) % 3 = signSum (row ref) % 3 := by
      have h := hres j hj
      norm_num at h
      omega
    have hm₄ : m = 4 := by
      by_contra hh
      obtain ⟨⟨i, hi⟩, hk⟩ := thirds_at_most_three_kernel (by omega : 1 ≤ m)
        (by omega : m ≤ 3) (row ref)
      exact hi (hker _ (fun j hj => hk (row j) (hres' j hj)) i)
    subst m
    have hne : signSum (row ref) % 3 ≠ 0 := by
      intro hzero
      have hz (j : κ) (hj : tight j) : signSum (row j) = 0 :=
        thirds_four_zero_residue_kernel _ ((hres' j hj).trans hzero)
      have h := hker (fun _ => 1) (fun j hj => by
        simp only [mul_one, sum_sub_distrib]
        change signSum (row j) - signSum (row ref) = 0
        rw [hz _ hj, hz _ href, sub_self]) 0
      norm_num at h
    have hcases : signSum (row ref) % 3 = 1 ∨ signSum (row ref) % 3 = 2 := by omega
    rcases hcases with h | h
    · refine ⟨fun i => decide (i = 0), fun j => ?_⟩
      have hh := thirds_residue_one_corner (row j) ((hres' j (hall rfl j)).trans h)
      simpa [h] using hh
    · refine ⟨fun _ => false, fun j => ?_⟩
      have hh := thirds_residue_two_corner (row j) ((hres' j (hall rfl j)).trans h)
      simpa [h] using hh

private theorem sum_restrict_nonzero {ι G : Type*} [Fintype ι] [AddCommMonoid G]
    (p : ι → Prop) [DecidablePred p] (v : ι → G) (h : ∀ i, ¬ p i → v i = 0) :
    ∑ i, v i = ∑ i : {i // p i}, v i.val := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype p v]
  have hz : ∑ i : {i // ¬ p i}, v i.val = 0 :=
    sum_eq_zero fun i _ => h _ i.property
  rw [hz, add_zero]

private theorem scaled_floor_from_row {d : ℕ} (hd : 0 < d)
    (s : ℝ) (b w : ℤ)
    (hs : (d : ℝ) * s = (d : ℝ) * (b : ℝ) + (w : ℝ)) :
    (d : ℝ) * (⌊s⌋ : ℤ) = (d : ℝ) * s - (w % (d : ℤ) : ℤ) := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let r := w % (d : ℤ)
  let q := b + w / (d : ℤ)
  have hw : (d : ℤ) * q + r = (d : ℤ) * b + w := by
    dsimp [q, r]
    rw [mul_add, add_assoc, Int.mul_ediv_add_emod]
  have hq : (d : ℝ) * s = (d : ℝ) * (q : ℝ) + (r : ℝ) := by
    rw [hs]
    exact_mod_cast hw.symm
  have hloZ : 0 ≤ r := Int.emod_nonneg _ hd'.ne'
  have hhiZ : r < (d : ℤ) := Int.emod_lt_of_pos _ hd'
  have hlo : (0 : ℝ) ≤ r := by exact_mod_cast hloZ
  have hhi : (r : ℝ) < d := by exact_mod_cast hhiZ
  have hfloor : ⌊s⌋ = q := by
    apply Int.floor_eq_iff.mpr
    constructor
    · apply (mul_le_mul_iff_of_pos_left hdR).mp
      linarith only [hq, hlo]
    · apply (mul_lt_mul_iff_of_pos_left hdR).mp
      rw [mul_add, mul_one]
      linarith only [hq, hhi]
  rw [hfloor, hq, add_sub_cancel_right]

open D5.S3.Combinatorics.Polycubes.FiveRowVertex in
/-- The floor of the score at a signed-box vertex with at most five rows
can be attained by an integer point of that box. -/
private theorem floor_score_of_vertex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l u : ι → ℤ) (a : κ → ι → ℤ) (c : κ → ℤ)
    (ha : ∀ j i, a j i = 1 ∨ a j i = -1)
    (hc : ∀ j k, (c j - c k) % 2 = 0) (hκ : Fintype.card κ ≤ 5)
    (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i)
      (fun j i => a j i) (fun j => c j)).extremePoints ℝ) :
    ∃ y : ι → ℤ, (∀ i, l i ≤ y i ∧ y i ≤ u i) ∧
      ∀ j, ⌊x none⌋ ≤ c j + ∑ i, a j i * y i := by
  classical
  let lo (i : ι) : ℝ := l i
  let hi (i : ι) : ℝ := u i
  let aR (j : κ) (i : ι) : ℝ := a j i
  let cR (j : κ) : ℝ := c j
  let tight (j : κ) := x none = cR j + ∑ i, aR j i * x (some i)
  have hbox := (mem_extremePoints_iff_left.mp hx).1
  have hbound (i : ι) : (l i : ℝ) ≤ x (some i) ∧ x (some i) ≤ (u i : ℝ) := hbox.1 i
  have hscore (j : κ) : x none ≤ (c j : ℝ) + ∑ i, (a j i : ℝ) * x (some i) := hbox.2 j
  obtain ⟨d, hpos, hle, z, hz⟩ := common_denominator_vertex l u a c ha hc hκ x hx
  by_cases h1 : d = 1
  · subst d
    have hz' (i : Option ι) : x i = (z i : ℝ) := by simpa using hz i
    refine ⟨fun i => z (some i), fun i => ?_, fun j => ?_⟩
    · have h := hbound i
      rw [hz'] at h
      exact_mod_cast h
    · have h := hscore j
      simp only [hz'] at h
      exact_mod_cast ((Int.floor_le (x none)).trans ((hz' none).le.trans h))
  have hd : d = 2 ∨ d = 3 := by omega
  have hd1 : 1 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hpos
  obtain ⟨f, n, e, hf, he, hn, b, w, hb, hw, hs⟩ :=
    orient_small_denominator_rows a c d (x ∘ some) (z ∘ some) ha hc hd (fun i => hz (some i))
  let I := {i : ι // e i = 1}
  let J := {j : κ // tight j}
  let m := Fintype.card I
  let q : I ≃ Fin m := Fintype.equivFin I
  have hI (i : I) : x (some i.val) ∈ Ioo (lo i.val) (hi i.val) := by
    have h := hn i.val
    rw [i.property, Int.cast_one] at h
    exact oriented_fraction_strict_interior hd1 (l i.val) (u i.val) (f i.val)
      (n i.val) (x (some i.val)) (hf i.val) (hbound i.val).1 (hbound i.val).2 h
  have hcardI : m ≤ Fintype.card (interiorAxes lo hi x) := by
    apply Fintype.card_le_of_injective (fun i : I => (⟨i.val, hI i⟩ : interiorAxes lo hi x))
    intro i j h
    exact Subtype.ext (congrArg (fun v : interiorAxes lo hi x => v.val) h)
  have hcardJ : Fintype.card (interiorAxes lo hi x) + 1 ≤ Fintype.card J :=
    tight_rows_outnumber_interior lo hi aR cR x hx
  have hJ : 0 < Fintype.card J := by omega
  let j₀ : J := (Fintype.card_pos_iff.mp hJ).some
  have hJC : Fintype.card J ≤ Fintype.card κ := Fintype.card_le_of_injective _ Subtype.val_injective
  have hm : m ≤ 4 := by omega
  have hall (h4 : m = 4) (j : κ) : tight j := by
    by_contra hj
    have h := Fintype.card_subtype_compl tight
    change Fintype.card {j : κ // ¬ tight j} = Fintype.card κ - Fintype.card J at h
    have hpos' : 0 < Fintype.card {j : κ // ¬ tight j} :=
      Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩
    omega
  let s (j : κ) (i : ι) := a j i * f i
  let row (j : κ) (k : Fin m) : Bool := decide (s j (q.symm k).val = 1)
  have hrow (j : κ) (i : I) : sign (row j (q i)) = s j i.val := by
    have hh : s j i.val = 1 ∨ s j i.val = -1 := by
      rcases ha j i.val with h | h <;> rcases hf i.val with g | g <;> simp [s, h, g]
    rcases hh with h | h <;> simp [row, sign, h]
  have hsum (j : κ) : signSum (row j) = w j := by
    rw [hw j, sum_restrict_nonzero (fun i => e i = 1) _ (fun i h => by
      rcases he i with h0 | h1
      · simp [h0]
      · exact (h h1).elim)]
    rw [signSum, ← Equiv.sum_comp q]
    exact sum_congr rfl fun i _ => by simp [hrow, s, i.property]
  have hres (j : κ) (hj : tight j) :
      signSum (row j) % (2 * (d : ℤ)) = signSum (row j₀.val) % (2 * (d : ℤ)) := by
    rw [hsum, hsum]
    have hj' := hs j
    have hj₀' := hs j₀.val
    simp only [Function.comp_apply] at hj' hj₀'
    change x none = (c j : ℝ) + ∑ i, (a j i : ℝ) * x (some i) at hj
    have hj₀ : x none = (c j₀.val : ℝ) + ∑ i, (a j₀.val i : ℝ) * x (some i) := j₀.property
    rw [← hj] at hj'
    rw [← hj₀] at hj₀'
    have h : (d : ℝ) * (b j : ℝ) + (w j : ℝ) =
        (d : ℝ) * (b j₀.val : ℝ) + (w j₀.val : ℝ) := hj'.symm.trans hj₀'
    exact tight_scores_same_residue hd _ _ _ _ (hb _ _) (by exact_mod_cast h)
  have hker (v : Fin m → ℤ) (hv : ∀ j, tight j →
      ∑ k, (sign (row j k) - sign (row j₀.val k)) * v k = 0) : ∀ k, v k = 0 := by
    let wv (i : ι) : ℝ := if h : e i = 1 then (f i : ℝ) * (v (q ⟨i,h⟩) : ℝ) else 0
    let δ (o : Option ι) : ℝ := o.elim (∑ i, aR j₀.val i * wv i) wv
    have hsumv (j : κ) : (∑ i, aR j i * wv i) =
        ((∑ k, sign (row j k) * v k : ℤ) : ℝ) := by
      rw [sum_restrict_nonzero (fun i => e i = 1) _ (fun i h => by simp [wv, h])]
      push_cast
      rw [← Equiv.sum_comp q]
      apply sum_congr rfl
      intro i _
      simp only [hrow, s, Int.cast_mul, wv, dite_eq_left i.property, aR]
      ring
    have hδ : δ = 0 := by
      apply active_kernel_zero lo hi aR cR x hx δ
      · intro i hi'
        exact show wv i = 0 from dite_eq_right (fun he' => hi' (hI ⟨i,he'⟩))
      · intro j hj
        change (∑ i, aR j₀.val i * wv i) = ∑ i, aR j i * wv i
        rw [hsumv, hsumv]
        have h := hv j hj
        simp only [sub_mul, sum_sub_distrib, sub_eq_zero] at h
        exact_mod_cast h.symm
    intro k
    let i := q.symm k
    have h : wv i.val = 0 := congrFun hδ (some i.val)
    have hh : (f i.val : ℝ) * (v k : ℝ) = 0 := by
      dsimp only [wv] at h
      rw [dite_eq_left i.property] at h
      change (f i.val : ℝ) * (v (q i) : ℝ) = 0 at h
      simpa only [i, Equiv.apply_symm_apply] using h
    have hnz : (f i.val : ℝ) ≠ 0 := by rcases hf i.val with h' | h' <;> norm_num [h']
    have hvz := (mul_eq_zero.mp hh).resolve_left hnz
    exact_mod_cast hvz
  obtain ⟨corner, hcorner⟩ := normalized_corner_choice hm hd hκ row tight j₀.val j₀.property
    hall hres hker
  let bit (i : ι) : Bool := if h : e i = 1 then corner (q ⟨i,h⟩) else false
  let y (i : ι) : ℤ := f i * (n i + cornerBit (e i) (bit i))
  refine ⟨y, fun i => oriented_corner_bounds hd1 _ _ _ _ _ _ (hf i) (he i)
    (hbound i).1 (hbound i).2 (hn i) (bit i), fun j => ?_⟩
  have hchange := oriented_corner_change d (a j) f n e (x ∘ some) bit hf hn
  dsimp only [Function.comp_apply] at hchange
  change (d : ℝ) * (∑ i, (a j i : ℝ) * ((y i : ℝ) - x (some i))) =
      ((∑ i, s j i * ((d : ℤ) * cornerBit (e i) (bit i) - e i) : ℤ) : ℝ) at hchange
  have hnum : (∑ i, s j i * ((d : ℤ) * cornerBit (e i) (bit i) - e i)) =
      numeratorChange d (row j) corner := by
    rw [sum_restrict_nonzero (fun i => e i = 1) _ (fun i h => by
      rcases he i with h0 | h1
      · simp [h0, cornerBit]
      · exact (h h1).elim)]
    rw [numeratorChange, ← Equiv.sum_comp q]
    exact sum_congr rfl fun i _ => by simp [hrow, bit, cornerBit, i.property]
  rw [hnum] at hchange
  simp only [mul_sub, sum_sub_distrib] at hchange
  have hcorner' := hcorner j
  rw [hsum] at hcorner'
  have hlow : (-((w j₀.val % (d : ℤ) : ℤ) : ℝ)) ≤
      (numeratorChange d (row j) corner : ℝ) := by exact_mod_cast hcorner'
  have hs0 := hs j₀.val
  have ht0 : x none = (c j₀.val : ℝ) + ∑ i, (a j₀.val i : ℝ) * x (some i) := j₀.property
  simp only [Function.comp_apply] at hs0
  rw [← ht0] at hs0
  have hfloor := scaled_floor_from_row hpos _ _ _ hs0
  have hresult : (⌊x none⌋ : ℝ) ≤ (c j : ℝ) + ∑ i, (a j i : ℝ) * (y i : ℝ) := by
    apply (mul_le_mul_iff_of_pos_left hdR).mp
    have hscaled := mul_le_mul_of_nonneg_left (hscore j) hdR.le
    simp only [mul_add] at hscaled ⊢
    linarith only [hchange, hlow, hfloor, hscaled]
  exact_mod_cast hresult

/-- At even radius and up to five covering rows, the original grid attains
the largest even integer no greater than the continuous optimum. -/
theorem rectangle_even_floor {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k)))
    (hM : M.Nonempty) (hm : M.card ≤ 5) (hr : r % 2 = 0) :
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℤ := coefficient S.val W.val
    let c (S : M) : ℤ := ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W
    let lo (W : mixed M) : ℝ := low M r W.val
    let hi (W : mixed M) : ℝ := high M r W.val
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∃ hS : (signFamily L R D).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        gridLevel (signFamily L R D) hS r = 2 * ⌊x none / 2⌋ ∧
        let P := (gridLevel (signFamily L R D) hS r : ℝ)
        x none - P = 0 ∨ x none - P = 2 / 3 ∨ x none - P = 1 ∨ x none - P = 4 / 3 := by
  classical
  intro F hsub hgen a c lo hi K
  let _ : Nonempty M := ⟨⟨hM.choose, hM.choose_spec⟩⟩
  have hS : (signFamily L R D).Nonempty := by
    obtain ⟨s, hs, _⟩ := mem_image.mp (hsub hM.choose_spec)
    obtain ⟨q, hq, _⟩ := exists_originalSign e hs
    exact ⟨q, hq⟩
  let P := gridLevel (signFamily L R D) hS r
  have htest := rectangle_score_test L R D r e M hS hsub hgen
  obtain ⟨w, hw, hread⟩ := (htest P).mp le_rfl
  let v (o : Option (mixed M)) : ℝ := o.elim (P : ℝ) fun i => (w i.val : ℝ)
  have hv : v ∈ K := by
    constructor
    · intro i
      have hi' := hw i.val (mem_filter.mp i.property).1
      change (low M r i.val : ℝ) ≤ (w i.val : ℝ) ∧ (w i.val : ℝ) ≤ (high M r i.val : ℝ)
      exact ⟨by exact_mod_cast hi'.1, by exact_mod_cast hi'.2.1⟩
    · intro S
      have h := (hread S.val S.property).trans
        (fixed_mono M r _ S.property w fun W hW => ⟨(hw W hW).1, (hw W hW).2.1⟩)
      rw [← sum_coe_sort] at h
      change (P : ℝ) ≤ (c S : ℝ) + ∑ i, (a S i : ℝ) * (w i.val : ℝ)
      rw [add_comm]
      exact_mod_cast h
  obtain ⟨x, hx, hmax⟩ := best_score_vertex lo hi (fun j i => a j i) (fun j => c j) ⟨v,hv⟩
  have hupper : (P : ℝ) ≤ x none := hmax v hv
  refine ⟨hS, x, hx, hmax, ?_⟩
  have hlow (W : Finset (Finset (Fin k))) : low M r W = 0 := by simp [low, hr]
  have h2 (W : Finset (Finset (Fin k))) :
      high M r W = 2 * ((axesAt M W).card * (r / 2) : ℕ) := by
    simpa [high, hr] using span (axesAt M W).card r
  have hPeven : (2 : ℤ) ∣ P := by
    apply Int.dvd_iff_emod_eq_zero.mpr
    by_contra hp
    have hnext : P + 1 ≤ P := (htest (P + 1)).mpr ⟨w, hw, fun S hS' => by
      have he : (∑ W ∈ groups M, coefficient S W * w W) % 2 = 0 := by
        apply Int.dvd_iff_emod_eq_zero.mp
        apply dvd_sum
        intro W hW
        have hparity := (hw W hW).2.2
        rw [hlow, sub_zero] at hparity
        exact (Int.dvd_iff_emod_eq_zero.mpr hparity).mul_left _
      have h := hread S hS'
      omega⟩
    omega
  let u (i : mixed M) : ℤ := (axesAt M i.val).card * (r / 2)
  have hleft (i : mixed M) : lo i = 0 := by simp [lo, hlow]
  have hright (i : mixed M) : hi i = 2 * (u i : ℝ) := by
    change (high M r i.val : ℝ) = 2 * (u i : ℝ)
    exact_mod_cast (show high M r i.val = 2 * u i from h2 i.val)
  have hsign (S : M) (i : mixed M) : a S i = 1 ∨ a S i = -1 := by
    dsimp [a, coefficient]
    split <;> simp
  let S₀ : M := ⟨hM.choose, hM.choose_spec⟩
  let b := c S₀
  have hc (S : M) : c S = b := by
    dsimp [b, c]
    apply sum_congr rfl
    intro W hW
    by_cases h : W = M
    · simp [h, coefficient, S.property, S₀.property]
    · have hz : W = ∅ := not_nonempty_iff_eq_empty.mp
        (fun hn => (mem_sdiff.mp hW).2 (mem_filter.mpr ⟨(mem_sdiff.mp hW).1, hn, h⟩))
      simp [hz, coefficient]
  have hb : (2 : ℤ) ∣ b := by
    apply dvd_sum
    intro W _
    have hd : (2 : ℤ) ∣ fixedValue M r W := by
      by_cases hw : W = M
      · rw [fixedValue, ite_eq_left hw, h2]
        exact dvd_mul_right _ _
      · rw [fixedValue, ite_eq_right hw, hlow]
        exact dvd_zero _
    exact hd.mul_left _
  let y (o : Option (mixed M)) := (x o - (if o = none then (b : ℝ) else 0)) / 2
  have hy : y ∈ (boundedScore (fun _ => ((0 : ℤ) : ℝ)) (fun i => (u i : ℝ))
      (fun j i => (a j i : ℝ)) (fun _ : M => ((0 : ℤ) : ℝ))).extremePoints ℝ := by
    simp only [Int.cast_zero]
    apply half_vertex
    have hh : K = boundedScore (fun _ => 0) (fun i => 2 * (u i : ℝ))
        (fun j i => (a j i : ℝ)) (fun _ : M => b) := by
      simp only [K, show lo = fun _ => 0 from funext hleft,
        show hi = fun i => 2 * (u i : ℝ) from funext hright, hc]
    rwa [← hh]
  obtain ⟨z, hz, hrows⟩ := floor_score_of_vertex (fun _ => 0) u a (fun _ => 0)
    hsign (by simp) ((Fintype.card_coe M).trans_le hm) y hy
  have hlegal (i : mixed M) : parityOK (low M r i.val) (high M r i.val) (2 * z i) := by
    rw [parityOK, hlow, h2]
    have hh := hz i
    change 0 ≤ z i ∧ z i ≤ u i at hh
    change 0 ≤ 2 * z i ∧ 2 * z i ≤ 2 * u i ∧ (2 * z i - 0) % 2 = 0
    omega
  obtain ⟨w', hw', hread'⟩ := extend_mixed M r (fun i => 2 * z i) hlegal
  have hwitness : b + 2 * ⌊y none⌋ ≤ P := (htest (b + 2 * ⌊y none⌋)).mpr
    ⟨w', hw', fun S hS' => by
      rw [hread']
      let A : M := ⟨S, hS'⟩
      have h := hrows A
      simp only [zero_add] at h
      have h' : ⌊y none⌋ ≤ ∑ i, a A i * z i := h
      have hh : (∑ i : mixed M, coefficient S i.val * (2 * z i)) =
          2 * ∑ i, a A i * z i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        change a A i * (2 * z i) = 2 * (a A i * z i)
        ring
      rw [hh]
      change b + 2 * ⌊y none⌋ ≤ (2 * ∑ i, a A i * z i) + c A
      rw [hc]
      linarith only [h']⟩
  obtain ⟨bb, hbb⟩ := hb
  have ht : y none = x none / 2 - (bb : ℝ) := by
    simp only [y, ite_true, hbb, Int.cast_mul, Int.cast_ofNat]
    ring
  have htarget : b + 2 * ⌊y none⌋ = 2 * ⌊x none / 2⌋ := by
    rw [ht, Int.floor_sub_intCast, hbb]
    ring
  rw [htarget] at hwitness
  have hP : P = 2 * ⌊x none / 2⌋ := even_grid_floor _ _ hPeven hupper hwitness
  refine ⟨hP, ?_⟩
  obtain ⟨m, h0, h3, t, ht'⟩ := common_denominator_vertex (fun _ => 0) u a (fun _ => 0)
    hsign (by simp) ((Fintype.card_coe M).trans_le hm) y hy
  have hcases := common_denominator_floor h0 h3 _ _ (ht' none)
  change x none - (P : ℝ) = 0 ∨ x none - (P : ℝ) = 2 / 3 ∨
    x none - (P : ℝ) = 1 ∨ x none - (P : ℝ) = 4 / 3
  rw [ht, Int.floor_sub_intCast, Int.cast_sub] at hcases
  rw [hP, Int.cast_mul, Int.cast_ofNat]
  rcases hcases with h | h | h | h
  · exact Or.inl (by linarith only [h])
  · exact Or.inr (Or.inl (by linarith only [h]))
  · exact Or.inr (Or.inr (Or.inl (by linarith only [h])))
  · exact Or.inr (Or.inr (Or.inr (by linarith only [h])))

end D5.S3.Combinatorics.Polycubes.FiveRowEvenRadius
