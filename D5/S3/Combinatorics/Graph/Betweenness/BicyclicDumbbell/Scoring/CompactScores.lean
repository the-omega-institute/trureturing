/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/CompactScores
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/NormalizedMargin.normalizedMargin_of_compact; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0000To0005.scaled0
   digest: Check the common scale and exact scaled betweenness scores. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactBfs
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.IndexedMargin

import Mathlib.Data.Nat.Digits.Defs

namespace MostafaCompact

open MostafaIndexedMargin

def readEntry (w : Witness) (i j : Nat) : Entry := entry (w.getD i []) j

def scaleCheck (n scale : Nat) (w : Witness) : Bool :=
  (0 < scale) && (List.range n).all fun s =>
    (List.range n).all fun t =>
      let c := (readEntry w s t).2
      (0 < c) && (scale % c == 0)

def scaledTerm (w : Witness) (scale x s t : Nat) : Nat :=
  if s < t && s != x && t != x then
    let (d, c) := readEntry w s t
    let (e, p) := readEntry w s x
    let (f, q) := readEntry w x t
    if e + f == d then p * q * (scale / c) else 0
  else 0

def scaledScore (n scale : Nat) (w : Witness) (x : Nat) : Nat :=
  ((List.range n).map fun s =>
    ((List.range n).map (scaledTerm w scale x s)).sum).sum

def scoresCheck (n scale : Nat) (w : Witness) (b : List Nat) : Bool :=
  scaleCheck n scale w && (List.range n).all fun x =>
    scaledScore n scale w x == b.getD x 0

@[simp] theorem readEntry_get {n : Nat} (w : Vector (Vector Entry n) n)
    (i j : Fin n) : readEntry (witnessData w) i.val j.val = (w.get i).get j := by
  simp only [readEntry, witnessData_get, entry_get]

private theorem val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem sum_range_cast {n : Nat} (f : Nat → Nat) :
    (((List.range n).map f).sum : ℚ) =
      ((List.finRange n).map fun i => (f i.val : ℚ)).sum := by
  rw [Nat.cast_list_sum, ← val_finRange n, List.map_map, List.map_map]
  rfl

private theorem scaledTerm_eq {n scale : Nat} (w : Vector (Vector Entry n) n)
    (h : scaleCheck n scale (witnessData w) = true) (x s t : Fin n) :
    (scaledTerm (witnessData w) scale x.val s.val t.val : ℚ) =
      (scale : ℚ) * (if s < t ∧ s ≠ x ∧ t ≠ x then
        indexedFraction (w.map fun row => row.map some) x s t else 0) := by
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 s.val (List.mem_range.mpr s.isLt))
    t.val (List.mem_range.mpr t.isLt)
  simp only [readEntry_get, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  have hc0 : (((w.get s).get t).2 : ℚ) ≠ 0 := by exact_mod_cast hc.1.ne'
  have hdiv := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hc.2)
  have hdivQ : ((scale / ((w.get s).get t).2 : Nat) : ℚ) *
      (((w.get s).get t).2 : ℚ) = (scale : ℚ) := by exact_mod_cast hdiv
  simp only [scaledTerm, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, readEntry_get,
    indexedFraction, Vector.get_map, beq_iff_eq]
  have ho : (s.val < t.val ∧ s.val ≠ x.val ∧ t.val ≠ x.val) ↔
      (s < t ∧ s ≠ x ∧ t ≠ x) := by
    simp only [Fin.lt_def, ne_eq, Fin.val_inj]
  simp only [and_assoc, ho]
  split_ifs
  · push_cast
    have he := (eq_div_iff hc0).mpr hdivQ
    rw [he]
    ring
  all_goals simp

theorem scaledScores_exact {n scale : Nat} (w : Vector (Vector Entry n) n)
    (b : Vector Nat n) (h : scoresCheck n scale (witnessData w) b.toList = true) :
    0 < scale ∧ ∀ x : Fin n,
      (b.get x : ℚ) = (scale : ℚ) *
        (indexedScores (w.map fun row => row.map some)).get x := by
  have hscale : scaleCheck n scale (witnessData w) = true := (Bool.and_eq_true_iff.mp h).1
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hscale).1, ?_⟩
  intro x
  have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 x.val (List.mem_range.mpr x.isLt)
  have hget : b.toList.getD x.val 0 = b.get x := by
    simp [List.getD_eq_getElem?_getD, x.isLt, Vector.get]
  rw [hget] at hx
  rw [← beq_iff_eq.mp hx]
  simp only [scaledScore, indexedScores, Vector.get_ofFn, sum_range_cast,
    ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro s _
  congr 1
  apply List.map_congr_left
  intro t _
  exact scaledTerm_eq w hscale x s t

private def packScores (base : Nat) (l : List Nat) : Nat :=
  l.foldr (fun a s => a + base * s) 0

private def packedPairScore (n scale base : Nat) (w : Witness) (s t : Nat) : Nat :=
  if s < t then
    let row := w.getD s []
    let (d, c) := entry row t
    (scale / c) * packScores base ((List.range n).map fun x =>
      if s != x && t != x then
        let (e, p) := entry row x
        let (f, q) := readEntry w x t
        if e + f == d then p * q else 0
      else 0)
  else 0

private def pairFirstPackedScores (n scale base : Nat) (w : Witness) : Nat :=
  ((List.range n).map fun s =>
    ((List.range n).map (packedPairScore n scale base w s)).sum).sum

/-- Compute the common scale check and verify the scaled scores in one packed sum.
For each endpoint pair, the factor `scale / count(s, t)` is shared across all vertex scores.
When the scale check succeeds, the base exceeds every computed score. The claimed scores
are checked against the same bound, so the packed sum determines every coordinate. -/
def pairFirstScoresCheck (n scale : Nat) (w : Witness) (b : List Nat) : Bool :=
  let base := n * n * scale ^ 3 + 2
  scaleCheck n scale w &&
    (List.range n).all (fun x => b.getD x 0 < base) &&
    pairFirstPackedScores n scale base w == packScores base ((List.range n).map (fun x => b.getD x 0))

private theorem packScores_cons (base a : Nat) (l : List Nat) :
    packScores base (a :: l) = a + base * packScores base l := rfl

private theorem packScores_map_mul {α : Type} (base factor : Nat) (xs : List α) (f : α → Nat) :
    factor * packScores base (xs.map f) = packScores base (xs.map fun x => factor * f x) := by
  induction xs with
  | nil => simp [packScores]
  | cons a l ih =>
    simp only [List.map_cons, packScores_cons, Nat.mul_add, ← ih]
    ring

private theorem packScores_map_zero {α : Type} (base : Nat) (xs : List α) :
    packScores base (xs.map fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, packScores_cons, ih, Nat.mul_zero, Nat.add_zero]

private theorem packScores_sum_swap {α β : Type} (base : Nat) (xs : List α) (ys : List β)
    (f : α → β → Nat) :
    packScores base (xs.map (fun x => (ys.map (f x)).sum)) =
    (ys.map (fun y => packScores base (xs.map fun x => f x y))).sum := by
  induction xs with
  | nil => simp [packScores, List.sum_replicate]
  | cons a l ih =>
    simp only [List.map_cons, packScores_cons, ih, List.sum_map_add, List.sum_map_mul_left]

private theorem packedPairScore_eq (n scale base : Nat) (w : Witness) (s t : Nat) :
    packedPairScore n scale base w s t =
      packScores base ((List.range n).map fun x => scaledTerm w scale x s t) := by
  by_cases h : s < t
  · simp only [packedPairScore, h, ite_true, packScores_map_mul]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [scaledTerm, h, decide_true, Bool.true_and, readEntry]
    split_ifs <;> simp_all only [ite_true, Bool.false_eq_true, ite_false, Nat.mul_zero] <;> ring
  · simp only [packedPairScore, scaledTerm, h, ite_false, decide_false, Bool.false_and,
      Bool.false_eq_true, packScores_map_zero]

private theorem pairFirstPackedScores_eq (n scale base : Nat) (w : Witness) :
    pairFirstPackedScores n scale base w =
      packScores base ((List.range n).map (scaledScore n scale w)) := by
  change ((List.range n).map fun s => ((List.range n).map fun t =>
      packedPairScore n scale base w s t).sum).sum =
      packScores base ((List.range n).map fun x =>
        ((List.range n).map fun s => ((List.range n).map fun t => scaledTerm w scale x s t).sum).sum)
  simp_rw [packedPairScore_eq]
  rw [packScores_sum_swap]
  congr 1
  apply List.map_congr_left
  intro s _
  exact (packScores_sum_swap base _ _ (fun x t => scaledTerm w scale x s t)).symm

private theorem readCount_le {n scale : Nat} {w : Witness}
    (h : scaleCheck n scale w = true) {s t : Nat} (hs : s < n) (ht : t < n) :
    (readEntry w s t).2 ≤ scale := by
  have hpos := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 s (List.mem_range.mpr hs))
    t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  exact Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hc.2)

private theorem scaledTerm_le {n scale : Nat} {w : Witness}
    (h : scaleCheck n scale w = true) {x s t : Nat} (hx : x < n) (hs : s < n) (ht : t < n) :
    scaledTerm w scale x s t ≤ scale ^ 3 := by
  change (if s < t && s != x && t != x then
    if (readEntry w s x).1 + (readEntry w x t).1 == (readEntry w s t).1 then
      (readEntry w s x).2 * (readEntry w x t).2 * (scale / (readEntry w s t).2)
    else 0 else 0) ≤ scale ^ 3
  split_ifs
  · calc
      _ ≤ (scale * scale) * scale :=
        Nat.mul_le_mul (Nat.mul_le_mul (readCount_le h hs hx) (readCount_le h hx ht))
          (Nat.div_le_self _ _)
      _ = _ := by ring
  all_goals exact Nat.zero_le _

private theorem sum_map_le {α : Type} (l : List α) (f : α → Nat) (m : Nat)
    (h : ∀ x ∈ l, f x ≤ m) : (l.map f).sum ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))).trans_eq
      (Nat.add_comm _ _)

private theorem scaledScore_lt {n scale : Nat} {w : Witness}
    (h : scaleCheck n scale w = true) {x : Nat} (hx : x < n) :
    scaledScore n scale w x < n * n * scale ^ 3 + 2 := by
  have hb : scaledScore n scale w x ≤ n * (n * scale ^ 3) := by
    unfold scaledScore
    simpa using sum_map_le (List.range n)
      (fun s => ((List.range n).map (scaledTerm w scale x s)).sum) (n * scale ^ 3)
      (fun s hs => by
        simpa using sum_map_le (List.range n) (scaledTerm w scale x s) (scale ^ 3)
          (fun t ht => scaledTerm_le h hx (List.mem_range.mp hs) (List.mem_range.mp ht)))
  rw [← Nat.mul_assoc] at hb
  omega

private theorem scoresCheck_of_pairFirst {n scale : Nat} {w : Witness} {b : List Nat}
    (h : pairFirstScoresCheck n scale w b = true) : scoresCheck n scale w b = true := by
  let base := n * n * scale ^ 3 + 2
  simp only [pairFirstScoresCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hscale, hbound⟩, hpacked⟩ := h
  rw [pairFirstPackedScores_eq] at hpacked
  have hlist : (List.range n).map (scaledScore n scale w) =
      (List.range n).map (fun x => b.getD x 0) := by
    apply Nat.ofDigits_inj_of_len_eq (b := base) (by dsimp [base]; omega)
    · simp
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact scaledScore_lt hscale (List.mem_range.mp hx)
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact of_decide_eq_true (List.all_eq_true.mp hbound x hx)
    · simpa only [Nat.ofDigits_eq_foldr, Nat.cast_id, packScores] using hpacked
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hscale, List.all_eq_true.mpr ?_⟩
  intro x hx
  apply beq_iff_eq.mpr
  have hx' := List.mem_range.mp hx
  have he := congrArg (fun l : List Nat => l.getD x 0) hlist
  simpa [List.getD_eq_getElem?_getD, hx'] using he

/-- The pair-first checker agrees with `scoresCheck` on every witness and score list. -/
theorem pairFirstScoresCheck_eq_scoresCheck (n scale : Nat) (w : Witness) (b : List Nat) :
    pairFirstScoresCheck n scale w b = scoresCheck n scale w b := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨scoresCheck_of_pairFirst, ?_⟩
  intro h
  have hscale := (Bool.and_eq_true_iff.mp h).1
  have hall := (Bool.and_eq_true_iff.mp h).2
  have he (x : Nat) (hx : x ∈ List.range n) :
      scaledScore n scale w x = b.getD x 0 := beq_iff_eq.mp (List.all_eq_true.mp hall x hx)
  simp only [pairFirstScoresCheck, Bool.and_eq_true, beq_iff_eq, pairFirstPackedScores_eq]
  refine ⟨⟨hscale, List.all_eq_true.mpr ?_⟩, ?_⟩
  · intro x hx
    rw [← he x hx]
    exact decide_eq_true (scaledScore_lt hscale (List.mem_range.mp hx))
  · congr 1
    exact List.map_congr_left he

end MostafaCompact
