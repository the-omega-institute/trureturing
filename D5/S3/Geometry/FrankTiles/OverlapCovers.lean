/- GID: D5/S3/Geometry/FrankTiles/OverlapCovers
   generality: I
   mirror-B: D5/B/S3/Geometry/FrankTiles/OverlapCovers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Covers of signed overlaps and the exact description of the tile frontier. -/

import D5.S3.Geometry.FrankTiles.ContactRadius
import D5.S3.Geometry.FrankTiles.IntegerOverlaps
import Mathlib.Topology.MetricSpace.Dilation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Covers of signed overlaps and the exact description of the tile frontier. -/

set_option autoImplicit false
open scoped BigOperators Topology ENNReal NNReal
open Filter Set MeasureTheory FrankAbsorption

namespace FrankContact

noncomputable section

/-- The largest absolute displacement of an actual integer overlap. -/
def overlapRadius (k : ℕ) : ℕ := ((modulus k + 1) / 2).toNat

private theorem overlapRadius_cast (k : ℕ) :
    (overlapRadius k : ℤ) = (modulus k + 1) / 2 := by
  apply Int.toNat_of_nonneg
  unfold modulus
  omega

private theorem step_in_overlap_range (k : ℕ) (s : ℤ) (d : Digit)
    (hs : s.natAbs ≤ overlapRadius k) : (step k s d).natAbs ≤ overlapRadius k := by
  have hm : 1 ≤ modulus k := by unfold modulus; omega
  have hr := overlapRadius_cast k
  have hd (a : Digit) : -1 ≤ digitValue k a ∧ digitValue k a ≤ modulus k := by
    obtain ⟨h0, h1, h2⟩ := digitValue_alphabet k
    fin_cases a <;> simp [h0, h1, h2] <;> omega
  have h₁ := hd d
  have h₂ := hd (outputDigit k s d)
  have he := step_spec k s d
  omega

private theorem run_in_overlap_range (k : ℕ) (s : ℤ) {n : ℕ} (w : Word n)
    (hs : s.natAbs ≤ overlapRadius k) : (run k s w).1.natAbs ≤ overlapRadius k := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    exact ih _ (Fin.tail w) (step_in_overlap_range k s (w 0) hs)

private theorem run_eq_of_accounting (k n : ℕ) (s t : ℤ) (w v : Word n)
    (h : s = (3 : ℤ) ^ n * t + (wordValue k v - wordValue k w)) :
    run k s w = (t, v) := by
  have hr := run_wordValue_accounting k s w
  dsimp only at hr
  have he : (3 : ℤ) ^ n * (run k s w).1 + wordValue k (run k s w).2 =
      (3 : ℤ) ^ n * t + wordValue k v := by omega
  have hmod := congrArg (fun a : ℤ => a % (3 : ℤ) ^ n) he
  have hv : (run k s w).2 = v := wordValue_mod_injective k n (by
    simpa only [Int.add_emod, Int.mul_emod, Int.emod_self, zero_mul, Int.zero_emod,
      zero_add, Int.emod_emod] using hmod)
  have hm : (3 : ℤ) ^ n ≠ 0 := by positivity
  rw [hv, add_left_inj] at he
  exact Prod.ext ((mul_right_inj' hm).mp he) hv

private theorem wordValue_append (k m n : ℕ) (u : Word m) (v : Word n) :
    wordValue k (Fin.append u v) = wordValue k u + (3 : ℤ) ^ m * wordValue k v := by
  simp only [wordValue, ternaryValue]
  rw [Fin.sum_univ_add, Finset.mul_sum]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd,
    pow_add, mul_assoc]

private theorem run_append_state (k m n : ℕ) (s : ℤ) (u : Word m) (v : Word n) :
    (run k s (Fin.append u v)).1 = (run k (run k s u).1 v).1 := by
  let p := run k s u
  let q := run k p.1 v
  have hp : s = (3 : ℤ) ^ m * p.1 + (wordValue k p.2 - wordValue k u) :=
    run_wordValue_accounting k s u
  have hq : p.1 = (3 : ℤ) ^ n * q.1 + (wordValue k q.2 - wordValue k v) :=
    run_wordValue_accounting k p.1 v
  have he : s = (3 : ℤ) ^ (m + n) * q.1 +
      (wordValue k (Fin.append p.2 q.2) - wordValue k (Fin.append u v)) := by
    rw [hp, hq, wordValue_append, wordValue_append, pow_add]
    ring
  exact congrArg Prod.fst (run_eq_of_accounting k (m + n) s q.1 _ _ he)

private def survivingWords (k : ℕ) (s : ℤ) (n : ℕ) : Finset (Word n) :=
  Finset.univ.filter fun w => (run k s w).1 ≠ 0

@[simp] private theorem mem_survivingWords {k n : ℕ} {s : ℤ} {w : Word n} :
    w ∈ survivingWords k s n ↔ (run k s w).1 ≠ 0 := by
  simp [survivingWords]

private theorem survivingWords_card_add (k m n A B : ℕ) (s : ℤ)
    (hm : (survivingWords k s m).card ≤ A)
    (hn : ∀ u ∈ survivingWords k s m, (survivingWords k (run k s u).1 n).card ≤ B) :
    (survivingWords k s (m + n)).card ≤ A * B := by
  let V := survivingWords k s m
  let next (u : Word m) := (survivingWords k (run k s u).1 n).image (Fin.append u)
  have hsub : survivingWords k s (m + n) ⊆ V.biUnion next := by
    intro w hw
    let u : Word m := fun i => w (Fin.castAdd n i)
    let v : Word n := fun j => w (Fin.natAdd m j)
    have huv : Fin.append u v = w := funext (Fin.addCases_castAdd_natAdd w)
    have h : (run k (run k s u).1 v).1 ≠ 0 := by
      rw [← run_append_state, huv]
      exact mem_survivingWords.mp hw
    have hu : (run k s u).1 ≠ 0 := by
      intro he
      rw [he, run_zero_state] at h
      exact h rfl
    exact Finset.mem_biUnion.mpr ⟨u, mem_survivingWords.mpr hu,
      Finset.mem_image.mpr ⟨v, mem_survivingWords.mpr h, huv⟩⟩
  calc
    _ ≤ (V.biUnion next).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ V, (next u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ V, B :=
      Finset.sum_le_sum fun u hu => Finset.card_image_le.trans (hn u hu)
    _ ≤ A * B := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      exact Nat.mul_le_mul_right _ hm

private theorem survivingWords_card_le_all (k : ℕ) (s : ℤ) (n : ℕ) :
    (survivingWords k s n).card ≤ 3 ^ n := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Finset.card_le_univ (survivingWords k s n)

private theorem survivingWords_card (k N b : ℕ) (s : ℤ)
    (hN : 2 * overlapRadius k + 1 ≤ 3 ^ N) (hs : s.natAbs ≤ overlapRadius k) :
    (survivingWords k s (N * b)).card ≤ (3 ^ N - 1) ^ b := by
  induction b generalizing s with
  | zero => simpa using survivingWords_card_le_all k s 0
  | succ b ih =>
    rw [Nat.mul_succ, Nat.add_comm (N * b) N, pow_succ']
    have hN' : (2 : ℤ) * overlapRadius k + 1 ≤ 3 ^ N := by exact_mod_cast hN
    exact survivingWords_card_add k N (N * b) _ _ s
      (surviving_card_le k N s (by omega) (by omega))
      (fun u _ => ih _ (run_in_overlap_range k s u hs))

private theorem wordValue_snoc (k n : ℕ) (w : Word n) (d : Digit) :
    wordValue k (Fin.snoc w d) = wordValue k w + (3 : ℤ) ^ n * digitValue k d := by
  simp [wordValue, ternaryValue, Fin.sum_univ_castSucc]

private theorem wordHomeomorph_snoc (k n : ℕ) (w : Word n) (d : Digit) (y : ℝ) :
    wordHomeomorph k (Fin.snoc w d) y =
      ((digitValue k d : ℝ) + wordHomeomorph k w y) / 3 := by
  simp only [wordHomeomorph_apply, wordValue_snoc, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, pow_succ]
  have hn : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hn]
  ring

/-- The final displacement after reading two forward prefixes. The geometric
prefixes are stored in reverse order to match `wordValue`. -/
def forwardWordDisplacement (k n : ℕ) (s : ℤ) (d e : Word n) : ℤ :=
  (3 : ℤ) ^ n * s + (wordValue k d - wordValue k e)

private theorem forwardWordDisplacement_snoc (k n : ℕ) (s : ℤ) (u v : Word n) (d e : Digit) :
    forwardWordDisplacement k (n + 1) s (Fin.snoc u d) (Fin.snoc v e) =
      forwardWordDisplacement k n (forwardDisplacement k s d e) u v := by
  simp only [forwardWordDisplacement, wordValue_snoc, forwardDisplacement, pow_succ]
  ring

theorem run_reverse_forward_word (k n : ℕ) (s : ℤ) (d e : Word n) :
    run k (forwardWordDisplacement k n s d e) e = (s, d) :=
  run_eq_of_accounting k n _ s e d rfl

private theorem run_neg_swap (k n : ℕ) (s t : ℤ) (w v : Word n)
    (h : run k s w = (t, v)) : run k (-s) v = (-t, w) := by
  have he := run_wordValue_accounting k s w
  dsimp only at he
  rw [h] at he
  exact run_eq_of_accounting k n _ _ _ _ (by dsimp at he; linarith)

private theorem forwardWordDisplacement_of_run (k n : ℕ) (s t : ℤ) (d e : Word n)
    (h : run k t e = (s, d)) : forwardWordDisplacement k n s d e = t := by
  have he := run_wordValue_accounting k t e
  dsimp only at he
  rw [h] at he
  exact he.symm

/-- Folding the signed terminal displacement gives the exact forward pair count
in each power of the already checked contact matrix. -/
theorem folded_forward_word_count (k n : ℕ) (i j : State k) :
    (Finset.univ.filter fun p : Word n × Word n =>
      (forwardWordDisplacement k n (displacement i) p.1 p.2).natAbs = height j).card =
      (contact k ^ n) i j := by
  have htranspose : (contact k ^ n) i j = (transition k ^ n) j i := by
    rw [transition_eq_contact_transpose, ← Matrix.transpose_pow, Matrix.transpose_apply]
  rw [htranspose, powers_count_endpoint]
  let s := displacement i
  let t := displacement j
  let endpoint (p : Word n × Word n) := forwardWordDisplacement k n s p.1 p.2
  let back (w : Word n) := run k t w
  let F (p : Word n × Word n) := if 0 ≤ endpoint p then p.2 else p.1
  let G (w : Word n) := if 0 ≤ (back w).1 then ((back w).2, w) else (w, (back w).2)
  have hs : 0 < s := by
    dsimp [s, displacement, height]
    exact_mod_cast Nat.succ_pos i.val
  have ht : 0 < t := by
    dsimp [t, displacement, height]
    exact_mod_cast Nat.succ_pos j.val
  have hsignT (p : Word n × Word n) (h : (endpoint p).natAbs = height j) :
      endpoint p = t ∨ endpoint p = -t := by dsimp [t, displacement]; omega
  have hsignS (w : Word n) (h : (back w).1.natAbs = height i) :
      (back w).1 = s ∨ (back w).1 = -s := by dsimp [s, displacement]; omega
  have hforward (p : Word n × Word n) (hp : (endpoint p).natAbs = height j) :
      (back (F p)).1.natAbs = height i ∧ G (F p) = p := by
    have hrun := run_reverse_forward_word k n s p.1 p.2
    change run k (endpoint p) p.2 = (s, p.1) at hrun
    rcases hsignT p hp with h | h
    · change run k (endpoint p) p.2 = _ at hrun
      rw [h] at hrun
      have hb : back p.2 = (s, p.1) := hrun
      simp [F, G, h, ht.le, hb, s, displacement]
    · have hr := run_neg_swap k n _ _ _ _ hrun
      rw [h, neg_neg] at hr
      have hb : back p.1 = (-s, p.2) := hr
      have hf : F p = p.1 := by simp [F, h, ht.not_ge]
      have hg : G p.1 = p := by simp [G, hb, hs.not_ge]
      rw [hf, hb]
      exact ⟨by simp [s, displacement], hg⟩
  have hreverse (w : Word n) (hw : (back w).1.natAbs = height i) :
      (endpoint (G w)).natAbs = height j ∧ F (G w) = w := by
    rcases hsignS w hw with h | h
    · have hr : run k t w = (s, (back w).2) := Prod.ext h rfl
      have he : endpoint ((back w).2, w) = t := forwardWordDisplacement_of_run k n _ _ _ _ hr
      simp [F, G, h, hs.le, he, t, displacement]
    · have hr : run k t w = (-s, (back w).2) := Prod.ext h rfl
      have hn := run_neg_swap k n _ _ _ _ hr
      rw [neg_neg] at hn
      have he : endpoint (w, (back w).2) = -t := forwardWordDisplacement_of_run k n _ _ _ _ hn
      have hg : G w = (w, (back w).2) := by simp [G, h, hs.not_ge]
      have hf : F (w, (back w).2) = w := by simp [F, he, ht.not_ge]
      rw [hg, he]
      exact ⟨by simp [t, displacement], hf⟩
  refine Finset.card_bij' (fun p _ => F p) (fun w _ => G w) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hforward p (Finset.mem_filter.mp hp).2).1⟩
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hreverse w (Finset.mem_filter.mp hw).2).1⟩
  · intro p hp
    exact (hforward p (Finset.mem_filter.mp hp).2).2
  · intro w hw
    exact (hreverse w (Finset.mem_filter.mp hw).2).2

/-- A point of the overlap has an actual length-`n` affine cylinder. Running the
ordered digit pairs backwards gives the transducer from the final signed overlap
displacement to the starting displacement. -/
theorem overlap_cylinder_witness (k n : ℕ) (s : ℤ) (x : ℝ) (hx : x ∈ overlap k s) :
    ∃ (t : ℤ) (w : Word n) (y : ℝ),
      y ∈ overlap k t ∧ (run k t w).1 = s ∧ x = wordHomeomorph k w y := by
  induction n generalizing s x with
  | zero =>
    refine ⟨s, Fin.elim0, x, hx, rfl, ?_⟩
    simp [wordValue, ternaryValue]
  | succ n ih =>
    obtain ⟨d, e, he⟩ := (mem_overlap_iff_forward k s x).mp hx
    let p := forwardDisplacement k s d e
    let z := 3 * x - (digitValue k e : ℝ)
    obtain ⟨t, w, y, hy, ht, hz⟩ := ih p z he
    let v := (run k t w).2
    have hvalue : forwardWordDisplacement k n p v w = t :=
      forwardWordDisplacement_of_run k n _ _ _ _ (Prod.ext ht rfl)
    have hfull : forwardWordDisplacement k (n + 1) s (Fin.snoc v d) (Fin.snoc w e) = t :=
      (forwardWordDisplacement_snoc k n s v w d e).trans hvalue
    have hr := run_reverse_forward_word k (n + 1) s (Fin.snoc v d) (Fin.snoc w e)
    rw [hfull] at hr
    refine ⟨t, Fin.snoc w e, y, hy, congrArg Prod.fst hr, ?_⟩
    rw [wordHomeomorph_snoc, ← hz]
    dsimp [z]
    ring

/-- Each reversed word carries its whole terminal overlap into the initial one. -/
private theorem cylinder_overlap_subset (k n : ℕ) (s t : ℤ) (w : Word n)
    (h : (run k t w).1 = s) :
    wordHomeomorph k w '' overlap k t ⊆ overlap k s := by
  rintro _ ⟨y, hy, rfl⟩
  let v := (run k t w).2
  have hp : t = (3 : ℤ) ^ n * s + (wordValue k v - wordValue k w) := by
    simpa only [h] using run_wordValue_accounting k t w
  have hp' : (t : ℝ) = (3 : ℝ) ^ n * (s : ℝ) +
      ((wordValue k v : ℝ) - (wordValue k w : ℝ)) := by exact_mod_cast hp
  have heq : wordHomeomorph k w y - (s : ℝ) =
      wordHomeomorph k v (y - (t : ℝ)) := by
    have hpow : (3 : ℝ) ^ n ≠ 0 := by positivity
    rw [wordHomeomorph_apply, wordHomeomorph_apply]
    apply (eq_div_iff hpow).2
    rw [sub_mul, div_mul_cancel₀ _ hpow]
    linarith only [hp']
  refine ⟨word_image_subset_tile k w ⟨y, hy.1, rfl⟩, ?_⟩
  rw [heq]
  exact word_image_subset_tile k v ⟨_, hy.2, rfl⟩

/-- Decomposing an overlap to depth `n` gives exactly the affine images of
the terminal overlaps selected by the signed reverse words. -/
theorem overlap_eq_signed_cylinders (k n : ℕ) (s : ℤ) :
    overlap k s = ⋃ t ∈ Finset.Icc (-(overlapRadius k : ℤ)) (overlapRadius k : ℤ),
      ⋃ w ∈ (Finset.univ.filter fun w : Word n => (run k t w).1 = s),
        wordHomeomorph k w '' overlap k t := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, w, y, hy, ht, rfl⟩ := overlap_cylinder_witness k n s x hx
    have ha : t.natAbs ≤ overlapRadius k := overlap_displacement_bound k ⟨y, hy⟩
    exact mem_iUnion₂.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_iUnion₂.mpr ⟨w, by simp [ht], y, hy, rfl⟩⟩
  · intro hx
    obtain ⟨t, _, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨w, hw, hx⟩ := mem_iUnion₂.mp hx
    exact cylinder_overlap_subset k n s t w (Finset.mem_filter.mp hw).2 hx

/-- Candidate cylinders are the words obtained by reversing signed overlap paths. -/
private def overlapCoverWords (k : ℕ) (s : ℤ) (n : ℕ) : Finset (Word n) :=
  (Finset.Icc (-(overlapRadius k : ℤ)) (overlapRadius k : ℤ)).biUnion fun t =>
    Finset.univ.filter fun w => (run k t w).1 = s

private theorem overlap_subset_cylinders (k n : ℕ) (s : ℤ) :
    overlap k s ⊆ ⋃ w ∈ overlapCoverWords k s n, wordHomeomorph k w '' tile k := by
  intro x hx
  obtain ⟨t, w, y, hy, ht, rfl⟩ := overlap_cylinder_witness k n s x hx
  have ha : t.natAbs ≤ overlapRadius k := overlap_displacement_bound k ⟨y, hy⟩
  have hm : w ∈ overlapCoverWords k s n :=
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ht]⟩
  exact mem_iUnion₂.mpr ⟨w, hm, y, hy.1, rfl⟩

private theorem overlapCoverWords_card_of_survival (k n A : ℕ) (s : ℤ) (hs : s ≠ 0)
    (hA : ∀ t : ℤ, t.natAbs ≤ overlapRadius k → (survivingWords k t n).card ≤ A) :
    (overlapCoverWords k s n).card ≤ (2 * overlapRadius k + 1) * A := by
  let I := Finset.Icc (-(overlapRadius k : ℤ)) (overlapRadius k : ℤ)
  have hI : I.card = 2 * overlapRadius k + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ ∑ t ∈ I, (Finset.univ.filter fun w : Word n => (run k t w).1 = s).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ I, A := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ht
      refine (Finset.card_le_card ?_).trans (hA t (by omega))
      intro w hw
      rw [mem_survivingWords, (Finset.mem_filter.mp hw).2]
      exact hs
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hI]

private theorem overlapCoverWords_card (k N b : ℕ) (s : ℤ) (hs : s ≠ 0)
    (hN : 2 * overlapRadius k + 1 ≤ 3 ^ N) :
    (overlapCoverWords k s (N * b)).card ≤
      (2 * overlapRadius k + 1) * (3 ^ N - 1) ^ b :=
  overlapCoverWords_card_of_survival k _ _ s hs
    (fun t ht => survivingWords_card k N b t hN ht)

theorem cylinder_diam (k n : ℕ) (w : Word n) :
    Metric.diam (wordHomeomorph k w '' tile k) = Metric.diam (tile k) / (3 : ℝ) ^ n := by
  let r : ℝ≥0 := ⟨((3 : ℝ) ^ n)⁻¹, by positivity⟩
  have hd (x y : ℝ) :
      dist (wordHomeomorph k w x) (wordHomeomorph k w y) = (r : ℝ) * dist x y := by
    simp only [wordHomeomorph_apply, Real.dist_eq, ← sub_div, add_sub_add_left_eq_sub,
      abs_div, abs_of_pos (show 0 < (3 : ℝ) ^ n by positivity)]
    change _ = ((3 : ℝ) ^ n)⁻¹ * _
    rw [div_eq_inv_mul]
  let f : ℝ →ᵈ ℝ := Dilation.mkOfDistEq (wordHomeomorph k w)
    ⟨r, by exact_mod_cast (show 0 < (r : ℝ) by change 0 < ((3 : ℝ) ^ n)⁻¹; positivity).ne', hd⟩
  have hr : Dilation.ratio f = r :=
    (Dilation.ratio_unique_of_dist_ne_zero (f := f) (by simp : dist (0 : ℝ) 1 ≠ 0) (hd 0 1)).symm
  change Metric.diam (f '' tile k) = _
  rw [Dilation.diam_image (f := f), hr]
  exact (div_eq_inv_mul _ _).symm

private def tileIntervalLength (k : ℕ) : ℝ := ((modulus k : ℝ) + 1) / 2

private theorem tileIntervalLength_nonneg (k : ℕ) : 0 ≤ tileIntervalLength k := by
  unfold tileIntervalLength modulus
  positivity

private theorem volume_cylinder_le (k n : ℕ) (w : Word n) :
    volume (wordHomeomorph k w '' tile k) ≤
      ENNReal.ofReal (tileIntervalLength k / (3 : ℝ) ^ n) := by
  let a := wordHomeomorph k w (-(1 / 2 : ℝ))
  let b := wordHomeomorph k w ((modulus k : ℝ) / 2)
  have hsub : wordHomeomorph k w '' tile k ⊆ Icc a b := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hl, hu⟩ := tile_bounds k hx
    have hd : 0 ≤ (3 : ℝ) ^ n := by positivity
    exact ⟨div_le_div_of_nonneg_right (by linarith) hd,
      div_le_div_of_nonneg_right (by linarith) hd⟩
  calc
    _ ≤ volume (Icc a b) := measure_mono hsub
    _ = _ := by
      rw [Real.volume_Icc]
      congr 1
      simp only [a, b, wordHomeomorph_apply, ← sub_div, tileIntervalLength]
      ring

/-- Every nonzero integer overlap is Lebesgue null, including the odd singleton
overlaps and the empty overlaps beyond the integer displacement range. -/
theorem volume_overlap_eq_zero (k : ℕ) (s : ℤ) (hs : s ≠ 0) :
    volume (overlap k s) = 0 := by
  let N := 2 * overlapRadius k + 1
  have hN : N ≤ 3 ^ N := (Nat.lt_pow_self (by decide : 1 < 3)).le
  let A := 3 ^ N - 1
  let P := (3 : ℝ) ^ N
  let q := (A : ℝ) / P
  let C := (N : ℝ) * tileIntervalLength k
  have hP : 0 < P := by dsimp [P]; positivity
  have hA : (A : ℝ) + 1 = P := by
    have h : A + 1 = 3 ^ N := Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
    change (A : ℝ) + 1 = (3 : ℝ) ^ N
    exact_mod_cast h
  have hq₀ : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hP.le
  have hq₁ : q < 1 := (div_lt_one hP).2 (by linarith)
  have hlim : Tendsto (fun b : ℕ => ENNReal.ofReal (C * q ^ b)) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).const_mul C)
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' hlim
  intro b
  let words := overlapCoverWords k s (N * b)
  let L := tileIntervalLength k / (3 : ℝ) ^ (N * b)
  have hL : 0 ≤ L := div_nonneg (tileIntervalLength_nonneg k) (by positivity)
  have hc : words.card ≤ N * A ^ b := overlapCoverWords_card k N b s hs hN
  calc
    _ ≤ volume (⋃ w ∈ words, wordHomeomorph k w '' tile k) :=
      measure_mono (overlap_subset_cylinders k (N * b) s)
    _ ≤ ∑ w ∈ words, volume (wordHomeomorph k w '' tile k) := measure_biUnion_finset_le ..
    _ ≤ ∑ _w ∈ words, ENNReal.ofReal L :=
      Finset.sum_le_sum fun w _ => volume_cylinder_le k (N * b) w
    _ = ENNReal.ofReal ((words.card : ℝ) * L) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp
    _ ≤ ENNReal.ofReal (((N * A ^ b : ℕ) : ℝ) * L) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hL)
    _ = _ := by
      congr 1
      simp only [L, C, q, P, Nat.cast_mul, Nat.cast_pow, pow_mul, div_pow]
      ring

theorem nonzeroIntegerOverlapsHaveEmptyInterior (k : ℕ) :
    NonzeroIntegerOverlapsHaveEmptyInterior k := by
  intro s hs
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds hx)
  have h := measure_mono_null (hab.trans interior_subset) (volume_overlap_eq_zero k s hs)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h
  linarith

/-- The finite boundary identity, with the geometric hypothesis discharged. -/
theorem frontier_tile_eq_overlaps (k : ℕ) :
    frontier (tile k) = ⋃ s ∈ nonzeroOverlapIndices k, overlap k s :=
  frontier_tile_eq_finite_union_overlaps k (nonzeroIntegerOverlapsHaveEmptyInterior k)

end

end FrankContact
