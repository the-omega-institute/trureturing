/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanMod32
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanPacketCounts.no_normalized_packet_reversal; instance=D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanMod32.no_permissible_packets
   digest: Modulo 32 residue constraints exclude the packet profiles used by the normalized reversal maps. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases

/-! Signed residue obstruction for the three affine involution packet tables. -/

namespace Rozman38798

inductive PacketKind
  | reflection
  | negativeSlope
  | positiveSlope
  deriving DecidableEq

abbrev Seed := Fin 4 → ℤ
abbrev Centers (t : ℕ) := Fin 3 → Fin t → ℤ

/-- The seed coordinates are `A, B, C, E`, in that order, in each row of the table. -/
def offsetTable (kind : PacketKind) (seed : Seed) : Fin 3 → Fin 4 → ℤ :=
  let a := seed 0
  let b := seed 1
  let c := seed 2
  let e := seed 3
  match kind with
  | .reflection =>
    ![![a, e, -b - c, a + b - c - e],
      ![b, c - a, -c - e, a + b - e],
      ![c, e - b, a - c - e, a + b]]
  | .negativeSlope =>
    ![![a + c - e, c, -a - b - e, b],
      ![b + e, -c + e, a + c, -a - b],
      ![a, -b + c - e, -e, a + b + c]]
  | .positiveSlope =>
    ![![a + e, b, c, b + a - c - e],
      ![-b + c + e, a - c, e, b + a],
      ![-b - a + c, a, -c - e, -b + e]]

/-- For odd inputs and the moduli 8, 16 and 32, class `j` is the pair of residues
`±(2*j+1)`. -/
def signedResidueClass (m : ℕ) (label : ℤ) : ℕ :=
  let residue := (label % (m : ℤ)).toNat
  min residue (m - residue) / 2

/-- Each sum and difference is counted separately, including repetitions. -/
def signedResidueCount (m t : ℕ) (kind : PacketKind) (seed : Seed)
    (centers : Centers t) (j : ℕ) : ℕ :=
  ∑ k, ∑ i, ∑ l,
    ((if signedResidueClass m (centers k i + offsetTable kind seed k l) = j then 1 else 0) +
    (if signedResidueClass m (centers k i - offsetTable kind seed k l) = j then 1 else 0))

/-- Oddness of the sum in each pair also forces oddness of the difference. -/
def PacketsOdd (t : ℕ) (kind : PacketKind) (seed : Seed) (centers : Centers t) : Prop :=
  ∀ k i l, (centers k i + offsetTable kind seed k l) % 2 = 1

def HasClassCounts (m t : ℕ) (kind : PacketKind) (seed : Seed) (centers : Centers t) : Prop :=
  ∀ j < m / 4, signedResidueCount m t kind seed centers j = (96 / m) * t

private theorem offsets_modEq {m : ℤ} {left right : Seed}
    (h : ∀ l, left l ≡ right l [ZMOD m]) (kind : PacketKind) (k : Fin 3) (l : Fin 4) :
    offsetTable kind left k l ≡ offsetTable kind right k l [ZMOD m] := by
  cases kind <;> fin_cases k <;> fin_cases l <;>
    simp only [offsetTable, Fin.isValue] <;>
    (repeat first | apply h | apply Int.ModEq.add | apply Int.ModEq.neg)

private def weight (row : List ℕ) (j : ℕ) : ℕ := row[j]?.getD 0

private def pairScore (m : ℕ) (row : List ℕ) (center offset : ℤ) : ℕ :=
  weight row (signedResidueClass m (center + offset)) +
  weight row (signedResidueClass m (center - offset))

private def packetScore (m : ℕ) (row : List ℕ) (center : ℤ) (offsets : Fin 4 → ℤ) : ℕ :=
  pairScore m row center (offsets 0) + pairScore m row center (offsets 1) +
    pairScore m row center (offsets 2) + pairScore m row center (offsets 3)

private def shapeScore (m : ℕ) (row : List ℕ) (center : ℤ) (offsets : List ℤ) : ℕ :=
  (offsets.map (pairScore m row center)).sum

private def reference (offsets : List ℤ) : ℤ := 1 - offsets.headD 0 % 2

private def separates (m modulus : ℕ) (shapes : List (List ℤ)) (row : List ℕ) : Bool :=
  decide (row.length = m / 4) &&
  decide (((96 / m) * row.sum) % modulus ≠
    (shapes.map (fun zs => shapeScore m row (reference zs) zs)).sum % modulus) &&
  shapes.all (fun zs =>
    let base := reference zs
    let score := shapeScore m row base zs % modulus
    (List.range (m / 2)).all (fun a =>
      shapeScore m row (2 * (a : ℤ) + base) zs % modulus == score))

private def canonicalOffset (m : ℕ) (z : ℤ) : ℤ :=
  min (z % (m : ℤ)) ((-z) % (m : ℤ))

private def canonicalShape (m : ℕ) (offsets : Fin 4 → ℤ) : List ℤ :=
  (List.ofFn fun l => canonicalOffset m (offsets l)).insertionSort (· ≤ ·)

private def canonicalShapes (m : ℕ) (offsets : Fin 3 → Fin 4 → ℤ) : List (List ℤ) :=
  List.ofFn fun k => canonicalShape m (offsets k)

private def parityCompatible (offsets : Fin 3 → Fin 4 → ℤ) : Bool :=
  (List.finRange 3).all fun k =>
    (List.finRange 4).all fun l => offsets k l % 2 == offsets k 0 % 2

/-- The three stages enumerate seeds in strides 1, 2 and 4. A carry is allowed
whenever the seed is already divisible by the next stride. -/
private def checkShard (m stride : ℕ) (carry : Bool) (keys : List (List (List ℤ)))
    (kind : PacketKind) (a : Fin 8) : Bool :=
  let digits := List.finRange 8
  digits.all fun b => digits.all fun c => digits.all fun e =>
    let seed : Seed := ![a.val * stride, b.val * stride, c.val * stride, e.val * stride]
    let offsets := offsetTable kind seed
    ((carry && (List.finRange 4).all (fun l => seed l % (2 * (stride : ℤ)) == 0)) ||
      !parityCompatible offsets) || keys.contains (canonicalShapes m offsets)

private theorem class_congr {m : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (m : ℤ)]) :
    signedResidueClass m a = signedResidueClass m b := by
  unfold signedResidueClass
  rw [show a % (m : ℤ) = b % (m : ℤ) from h]

private theorem canonicalOffset_cases (m : ℕ) (z : ℤ) :
    canonicalOffset m z ≡ z [ZMOD (m : ℤ)] ∨
    canonicalOffset m z ≡ -z [ZMOD (m : ℤ)] := by
  simp only [canonicalOffset, Int.min_def]
  split
  · exact Or.inl (show _ % _ = _ from Int.emod_emod _ _)
  · exact Or.inr (show _ % _ = _ from Int.emod_emod _ _)

private theorem canonicalShape_mem {m : ℕ} {offsets : Fin 4 → ℤ} {z : ℤ}
    (h : z ∈ canonicalShape m offsets) :
    ∃ l, z = canonicalOffset m (offsets l) := by
  unfold canonicalShape at h
  obtain ⟨l, hl⟩ := List.mem_ofFn.mp ((List.perm_insertionSort _ _).mem_iff.mp h)
  exact ⟨l, hl.symm⟩

private theorem canonicalShape_head_mem (m : ℕ) (offsets : Fin 4 → ℤ) :
    (canonicalShape m offsets).headD 0 ∈ canonicalShape m offsets := by
  have hn : canonicalShape m offsets ≠ [] := by
    have hlen : (canonicalShape m offsets).length = 4 := by
      unfold canonicalShape
      rw [(List.perm_insertionSort _ _).length_eq, List.length_ofFn]
    intro h
    rw [h] at hlen
    contradiction
  cases h : canonicalShape m offsets with
  | nil => exact False.elim (hn h)
  | cons x xs => simp

private theorem packetScore_eq_shapeScore {m : ℕ} {row : List ℕ} {c d : ℤ}
    {offsets others : Fin 4 → ℤ} (hc : c ≡ d [ZMOD (m : ℤ)])
    (hs : ∀ l, offsets l ≡ others l [ZMOD (m : ℤ)]) :
    packetScore m row c offsets = shapeScore m row d (canonicalShape m others) := by
  have hp (l : Fin 4) : pairScore m row c (offsets l) =
      pairScore m row d (canonicalOffset m (others l)) := by
    unfold pairScore
    rcases canonicalOffset_cases m (others l) with hp | hn
    · have h := (hs l).trans hp.symm
      rw [class_congr (hc.add h), class_congr (hc.sub h)]
    · have hn' : others l ≡ -canonicalOffset m (others l) [ZMOD (m : ℤ)] := by
        simpa only [neg_neg] using hn.neg.symm
      have h := (hs l).trans hn'
      rw [show d + canonicalOffset m (others l) = d - (-canonicalOffset m (others l))
        by simp, show d - canonicalOffset m (others l) = d + (-canonicalOffset m (others l))
        by simp [sub_eq_add_neg], class_congr (hc.add h), class_congr (hc.sub h), Nat.add_comm]
  unfold shapeScore canonicalShape
  rw [((List.perm_insertionSort _ _).map (pairScore m row d)).sum_eq]
  simp [packetScore, hp, add_assoc]

private theorem weight_eq_sum (row : List ℕ) (j : ℕ) :
    weight row j = ∑ l ∈ Finset.range row.length, if l = j then weight row l else 0 := by
  by_cases h : j < row.length
  · simp [h]
  · have hn : ∀ l ∈ Finset.range row.length, l ≠ j := by
      intro l hl
      have := Finset.mem_range.mp hl
      omega
    rw [Finset.sum_eq_zero (fun l hl => ite_eq_right (hn l hl))]
    simp [weight, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem sum_weights (row : List ℕ) :
    ∑ j ∈ Finset.range row.length, weight row j = row.sum := by
  induction row with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [weight, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.sum_cons, Nat.add_comm] at ih ⊢
    rw [ih]

private theorem totalScore_eq {m t : ℕ} {kind : PacketKind} {seed : Seed}
    {centers : Centers t} {row : List ℕ} (hlen : row.length = m / 4)
    (hcounts : HasClassCounts m t kind seed centers) :
    ∑ k, ∑ i, packetScore m row (centers k i) (offsetTable kind seed k) =
      ((96 / m) * row.sum) * t := by
  have pair (c z : ℤ) : pairScore m row c z =
      ∑ j ∈ Finset.range row.length, weight row j *
        ((if signedResidueClass m (c + z) = j then 1 else 0) +
         (if signedResidueClass m (c - z) = j then 1 else 0)) := by
    unfold pairScore
    rw [weight_eq_sum row (signedResidueClass m (c + z)),
      weight_eq_sum row (signedResidueClass m (c - z)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Nat.mul_add, mul_ite, mul_one, mul_zero, eq_comm]
  have packet (c : ℤ) (zs : Fin 4 → ℤ) :
      packetScore m row c zs = ∑ l, pairScore m row c (zs l) := by
    simp [packetScore, Fin.sum_univ_succ, add_assoc]
  simp only [packet, pair]
  have commute (k : Fin 3) (i : Fin t) :
      (∑ l : Fin 4, ∑ j ∈ Finset.range row.length, weight row j *
        ((if signedResidueClass m (centers k i + offsetTable kind seed k l) = j then 1 else 0) +
         (if signedResidueClass m (centers k i - offsetTable kind seed k l) = j then 1 else 0))) =
      ∑ j ∈ Finset.range row.length, ∑ l : Fin 4, weight row j *
        ((if signedResidueClass m (centers k i + offsetTable kind seed k l) = j then 1 else 0) +
         (if signedResidueClass m (centers k i - offsetTable kind seed k l) = j then 1 else 0)) :=
    Finset.sum_comm
  simp only [commute]
  conv_lhs =>
    congr
    · skip
    · ext k
      rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Eq.trans _ (show (∑ j ∈ Finset.range row.length,
      weight row j * ((96 / m) * t)) = ((96 / m) * row.sum) * t from by
        rw [← Finset.sum_mul, sum_weights]
        ac_rfl)
  apply Finset.sum_congr rfl
  intro j hj
  simp only [← Finset.mul_sum]
  change weight row j * signedResidueCount m t kind seed centers j = _
  rw [hcounts j (hlen ▸ Finset.mem_range.mp hj)]

private theorem odd_cancel {modulus t a b : ℕ} (hm : modulus = 2 ∨ modulus = 4)
    (ht : t % 2 = 1) (h : t * a ≡ t * b [MOD modulus]) :
    a ≡ b [MOD modulus] := by
  have hh : t * t ≡ 1 [MOD modulus] := by
    rcases hm with rfl | rfl
    · simp [Nat.ModEq, Nat.mul_mod t t, ht]
    · have hres : t % 4 = 1 ∨ t % 4 = 3 := by omega
      rcases hres with h₁ | h₃
      · simp [Nat.ModEq, Nat.mul_mod t t, h₁]
      · simp [Nat.ModEq, Nat.mul_mod t t, h₃]
  have h' := (h.mul_left t)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h'
  simpa using ((hh.mul_right a).symm.trans h').trans (hh.mul_right b)

private theorem center_reduction {m : ℕ} (hm : m = 8 ∨ m = 16 ∨ m = 32)
    {c offset : ℤ} (hodd : (c + offset) % 2 = 1) :
    ∃ a ∈ List.range (m / 2),
      c ≡ 2 * (a : ℤ) + (1 - offset % 2) [ZMOD (m : ℤ)] := by
  let a := ((c % (m : ℤ)).toNat / 2)
  refine ⟨a, List.mem_range.mpr ?_, ?_⟩ <;>
    rcases hm with rfl | rfl | rfl <;>
    simp only [a, Int.ModEq, Nat.reduceDiv, Nat.cast_ofNat] at * <;> omega

private theorem separator_sound {m modulus t : ℕ} {kind : PacketKind}
    {seed reduced : Seed} {centers : Centers t} {row : List ℕ}
    (hm : m = 8 ∨ m = 16 ∨ m = 32) (hk : modulus = 2 ∨ modulus = 4)
    (hr : ∀ l, seed l ≡ reduced l [ZMOD (m : ℤ)])
    (ht : t % 2 = 1) (hodd : PacketsOdd t kind seed centers)
    (hcounts : HasClassCounts m t kind seed centers)
    (hsep : separates m modulus (canonicalShapes m (offsetTable kind reduced)) row = true) :
    False := by
  simp only [separates, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hsep
  obtain ⟨⟨hlen, htarget⟩, hcenters⟩ := hsep
  let offsets := offsetTable kind reduced
  let shape (k : Fin 3) := canonicalShape m (offsets k)
  have hm2 : (2 : ℤ) ∣ (m : ℤ) := by rcases hm with rfl | rfl | rfl <;> decide
  have hpacket (k : Fin 3) (i : Fin t) :
      packetScore m row (centers k i) (offsetTable kind seed k) ≡
        shapeScore m row (reference (shape k)) (shape k) [MOD modulus] := by
    obtain ⟨l, hl⟩ := canonicalShape_mem (canonicalShape_head_mem m (offsets k))
    have hz l := offsets_modEq hr kind k l
    have hhead : (shape k).headD 0 ≡ offsetTable kind seed k l [ZMOD 2] := by
      change (canonicalShape m (offsets k)).headD 0 ≡ _ [ZMOD 2]
      rw [hl]
      rcases canonicalOffset_cases m (offsets k l) with hc | hc
      · exact (hc.trans (hz l).symm).of_dvd hm2
      · have h := (hc.trans (hz l).symm.neg).of_dvd hm2
        simp only [Int.ModEq] at h ⊢
        omega
    have ho : (centers k i + (shape k).headD 0) % 2 = 1 :=
      (hhead.add_left _).trans (show _ ≡ 1 [ZMOD 2] from hodd k i l)
    obtain ⟨a, ha, hc⟩ := center_reduction hm ho
    rw [packetScore_eq_shapeScore hc hz]
    exact hcenters (shape k) (List.mem_ofFn.mpr ⟨k, rfl⟩) a ha
  have hsum := Nat.ModEq.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) =>
    Nat.ModEq.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin t))) => hpacket k i
  rw [totalScore_eq hlen hcounts] at hsum
  have href :
      ∑ k : Fin 3, ∑ _i : Fin t, shapeScore m row (reference (shape k)) (shape k) =
        t * ((canonicalShapes m offsets).map (fun zs => shapeScore m row (reference zs) zs)).sum := by
    simp [canonicalShapes, Fin.sum_univ_succ, ← Finset.mul_sum, shape]
  rw [href, Nat.mul_comm _ t] at hsum
  exact htarget (odd_cancel hk ht hsum)

private theorem parityCompatible_of_packets {m t : ℕ} {kind : PacketKind} {seed reduced : Seed}
    {centers : Centers t} (hm : (2 : ℤ) ∣ (m : ℤ))
    (hseed : ∀ l, seed l ≡ reduced l [ZMOD (m : ℤ)])
    (ht : t % 2 = 1) (hodd : PacketsOdd t kind seed centers) :
    parityCompatible (offsetTable kind reduced) = true := by
  simp only [parityCompatible, List.all_eq_true, beq_iff_eq]
  intro k _ l _
  let i : Fin t := ⟨0, by omega⟩
  have h₀ := (offsets_modEq hseed kind k 0).of_dvd hm
  have hl := (offsets_modEq hseed kind k l).of_dvd hm
  have hc : centers k i + offsetTable kind seed k l ≡
      centers k i + offsetTable kind seed k 0 [ZMOD 2] :=
    (hodd k i l).trans (hodd k i 0).symm
  exact hl.symm.trans ((Int.ModEq.add_left_cancel' _ hc).trans h₀)

private def certificate8 : List (List ℕ × List (List (List ℤ))) :=
  [
    ([1, 0], [
      [[0, 0, 0, 2], [1, 1, 1, 1], [1, 1, 1, 1]],
      [[0, 0, 0, 2], [3, 3, 3, 3], [3, 3, 3, 3]],
      [[0, 0, 2, 4], [1, 1, 3, 3], [1, 1, 3, 3]],
      [[0, 2, 2, 2], [1, 1, 1, 3], [1, 1, 1, 3]],
      [[0, 2, 2, 2], [1, 3, 3, 3], [1, 3, 3, 3]],
      [[0, 2, 4, 4], [1, 1, 3, 3], [1, 1, 3, 3]],
      [[1, 1, 1, 1], [0, 0, 0, 2], [1, 1, 1, 1]],
      [[1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 0, 2]],
      [[1, 1, 1, 1], [2, 4, 4, 4], [3, 3, 3, 3]],
      [[1, 1, 1, 1], [3, 3, 3, 3], [2, 4, 4, 4]],
      [[1, 1, 1, 3], [0, 2, 2, 2], [1, 1, 1, 3]],
      [[1, 1, 1, 3], [1, 1, 1, 3], [0, 2, 2, 2]],
      [[1, 1, 1, 3], [1, 3, 3, 3], [2, 2, 2, 4]],
      [[1, 1, 1, 3], [2, 2, 2, 4], [1, 3, 3, 3]],
      [[1, 1, 3, 3], [0, 0, 2, 4], [1, 1, 3, 3]],
      [[1, 1, 3, 3], [0, 2, 4, 4], [1, 1, 3, 3]],
      [[1, 1, 3, 3], [1, 1, 3, 3], [0, 0, 2, 4]],
      [[1, 1, 3, 3], [1, 1, 3, 3], [0, 2, 4, 4]],
      [[1, 3, 3, 3], [0, 2, 2, 2], [1, 3, 3, 3]],
      [[1, 3, 3, 3], [1, 1, 1, 3], [2, 2, 2, 4]],
      [[1, 3, 3, 3], [1, 3, 3, 3], [0, 2, 2, 2]],
      [[1, 3, 3, 3], [2, 2, 2, 4], [1, 1, 1, 3]],
      [[2, 2, 2, 4], [1, 1, 1, 3], [1, 3, 3, 3]],
      [[2, 2, 2, 4], [1, 3, 3, 3], [1, 1, 1, 3]],
      [[2, 4, 4, 4], [1, 1, 1, 1], [3, 3, 3, 3]],
      [[2, 4, 4, 4], [3, 3, 3, 3], [1, 1, 1, 1]],
      [[3, 3, 3, 3], [0, 0, 0, 2], [3, 3, 3, 3]],
      [[3, 3, 3, 3], [1, 1, 1, 1], [2, 4, 4, 4]],
      [[3, 3, 3, 3], [2, 4, 4, 4], [1, 1, 1, 1]],
      [[3, 3, 3, 3], [3, 3, 3, 3], [0, 0, 0, 2]]
    ])
  ]

private def certificate16 : List (List ℕ × List (List (List ℤ))) :=
  [
    ([2, 2, 0, 0], [
      [[0, 0, 0, 4], [2, 2, 2, 2], [2, 2, 2, 2]],
      [[0, 0, 0, 4], [6, 6, 6, 6], [6, 6, 6, 6]],
      [[0, 0, 4, 8], [2, 2, 6, 6], [2, 2, 6, 6]],
      [[0, 2, 2, 4], [0, 2, 2, 4], [0, 2, 2, 4]],
      [[0, 2, 2, 4], [4, 6, 6, 8], [4, 6, 6, 8]],
      [[0, 2, 4, 6], [0, 2, 4, 6], [0, 2, 4, 6]],
      [[0, 2, 4, 6], [2, 4, 6, 8], [2, 4, 6, 8]],
      [[0, 4, 4, 4], [2, 2, 2, 6], [2, 2, 2, 6]],
      [[0, 4, 4, 4], [2, 6, 6, 6], [2, 6, 6, 6]],
      [[0, 4, 6, 6], [0, 4, 6, 6], [0, 4, 6, 6]],
      [[0, 4, 6, 6], [2, 2, 4, 8], [2, 2, 4, 8]],
      [[0, 4, 8, 8], [2, 2, 6, 6], [2, 2, 6, 6]],
      [[2, 2, 2, 2], [0, 0, 0, 4], [2, 2, 2, 2]],
      [[2, 2, 2, 2], [2, 2, 2, 2], [0, 0, 0, 4]],
      [[2, 2, 2, 2], [4, 8, 8, 8], [6, 6, 6, 6]],
      [[2, 2, 2, 2], [6, 6, 6, 6], [4, 8, 8, 8]],
      [[2, 2, 2, 6], [0, 4, 4, 4], [2, 2, 2, 6]],
      [[2, 2, 2, 6], [2, 2, 2, 6], [0, 4, 4, 4]],
      [[2, 2, 2, 6], [2, 6, 6, 6], [4, 4, 4, 8]],
      [[2, 2, 2, 6], [4, 4, 4, 8], [2, 6, 6, 6]],
      [[2, 2, 4, 8], [0, 4, 6, 6], [2, 2, 4, 8]],
      [[2, 2, 4, 8], [2, 2, 4, 8], [0, 4, 6, 6]],
      [[2, 2, 6, 6], [0, 0, 4, 8], [2, 2, 6, 6]],
      [[2, 2, 6, 6], [0, 4, 8, 8], [2, 2, 6, 6]],
      [[2, 2, 6, 6], [2, 2, 6, 6], [0, 0, 4, 8]],
      [[2, 2, 6, 6], [2, 2, 6, 6], [0, 4, 8, 8]],
      [[2, 4, 6, 8], [0, 2, 4, 6], [2, 4, 6, 8]],
      [[2, 4, 6, 8], [2, 4, 6, 8], [0, 2, 4, 6]],
      [[2, 6, 6, 6], [0, 4, 4, 4], [2, 6, 6, 6]],
      [[2, 6, 6, 6], [2, 2, 2, 6], [4, 4, 4, 8]],
      [[2, 6, 6, 6], [2, 6, 6, 6], [0, 4, 4, 4]],
      [[2, 6, 6, 6], [4, 4, 4, 8], [2, 2, 2, 6]],
      [[4, 4, 4, 8], [2, 2, 2, 6], [2, 6, 6, 6]],
      [[4, 4, 4, 8], [2, 6, 6, 6], [2, 2, 2, 6]],
      [[4, 6, 6, 8], [0, 2, 2, 4], [4, 6, 6, 8]],
      [[4, 6, 6, 8], [4, 6, 6, 8], [0, 2, 2, 4]],
      [[4, 8, 8, 8], [2, 2, 2, 2], [6, 6, 6, 6]],
      [[4, 8, 8, 8], [6, 6, 6, 6], [2, 2, 2, 2]],
      [[6, 6, 6, 6], [0, 0, 0, 4], [6, 6, 6, 6]],
      [[6, 6, 6, 6], [2, 2, 2, 2], [4, 8, 8, 8]],
      [[6, 6, 6, 6], [4, 8, 8, 8], [2, 2, 2, 2]],
      [[6, 6, 6, 6], [6, 6, 6, 6], [0, 0, 0, 4]]
    ]),
    ([0, 1, 1, 0], [
      [[0, 0, 2, 2], [0, 0, 2, 2], [0, 0, 2, 2]],
      [[0, 0, 2, 2], [6, 6, 8, 8], [6, 6, 8, 8]],
      [[0, 0, 6, 6], [0, 0, 6, 6], [0, 0, 6, 6]],
      [[0, 0, 6, 6], [2, 2, 8, 8], [2, 2, 8, 8]],
      [[0, 2, 2, 8], [2, 4, 4, 6], [2, 4, 4, 6]],
      [[0, 6, 6, 8], [2, 4, 4, 6], [2, 4, 4, 6]],
      [[2, 2, 8, 8], [0, 0, 6, 6], [2, 2, 8, 8]],
      [[2, 2, 8, 8], [2, 2, 8, 8], [0, 0, 6, 6]],
      [[2, 4, 4, 6], [0, 2, 2, 8], [2, 4, 4, 6]],
      [[2, 4, 4, 6], [0, 6, 6, 8], [2, 4, 4, 6]],
      [[2, 4, 4, 6], [2, 4, 4, 6], [0, 2, 2, 8]],
      [[2, 4, 4, 6], [2, 4, 4, 6], [0, 6, 6, 8]],
      [[6, 6, 8, 8], [0, 0, 2, 2], [6, 6, 8, 8]],
      [[6, 6, 8, 8], [6, 6, 8, 8], [0, 0, 2, 2]]
    ]),
    ([2, 0, 0, 0], [
      [[0, 0, 2, 6], [2, 2, 4, 4], [2, 2, 4, 4]],
      [[0, 0, 2, 6], [4, 4, 6, 6], [4, 4, 6, 6]],
      [[0, 2, 6, 8], [0, 2, 6, 8], [0, 2, 6, 8]],
      [[2, 2, 4, 4], [0, 0, 2, 6], [2, 2, 4, 4]],
      [[2, 2, 4, 4], [2, 2, 4, 4], [0, 0, 2, 6]],
      [[2, 2, 4, 4], [2, 6, 8, 8], [4, 4, 6, 6]],
      [[2, 2, 4, 4], [4, 4, 6, 6], [2, 6, 8, 8]],
      [[2, 6, 8, 8], [2, 2, 4, 4], [4, 4, 6, 6]],
      [[2, 6, 8, 8], [4, 4, 6, 6], [2, 2, 4, 4]],
      [[4, 4, 6, 6], [0, 0, 2, 6], [4, 4, 6, 6]],
      [[4, 4, 6, 6], [2, 2, 4, 4], [2, 6, 8, 8]],
      [[4, 4, 6, 6], [2, 6, 8, 8], [2, 2, 4, 4]],
      [[4, 4, 6, 6], [4, 4, 6, 6], [0, 0, 2, 6]]
    ])
  ]

private def certificate32 : List (List ℕ × List (List (List ℤ))) :=
  [
    ([2, 2, 2, 2, 0, 0, 0, 0], [
      [[0, 0, 0, 8], [4, 4, 4, 4], [4, 4, 4, 4]],
      [[0, 0, 0, 8], [12, 12, 12, 12], [12, 12, 12, 12]],
      [[0, 0, 8, 16], [4, 4, 12, 12], [4, 4, 12, 12]],
      [[0, 4, 4, 8], [0, 4, 4, 8], [0, 4, 4, 8]],
      [[0, 4, 4, 8], [8, 12, 12, 16], [8, 12, 12, 16]],
      [[0, 4, 8, 12], [0, 4, 8, 12], [0, 4, 8, 12]],
      [[0, 4, 8, 12], [4, 8, 12, 16], [4, 8, 12, 16]],
      [[0, 8, 8, 8], [4, 4, 4, 12], [4, 4, 4, 12]],
      [[0, 8, 8, 8], [4, 12, 12, 12], [4, 12, 12, 12]],
      [[0, 8, 12, 12], [0, 8, 12, 12], [0, 8, 12, 12]],
      [[0, 8, 12, 12], [4, 4, 8, 16], [4, 4, 8, 16]],
      [[0, 8, 16, 16], [4, 4, 12, 12], [4, 4, 12, 12]],
      [[4, 4, 4, 4], [0, 0, 0, 8], [4, 4, 4, 4]],
      [[4, 4, 4, 4], [4, 4, 4, 4], [0, 0, 0, 8]],
      [[4, 4, 4, 4], [8, 16, 16, 16], [12, 12, 12, 12]],
      [[4, 4, 4, 4], [12, 12, 12, 12], [8, 16, 16, 16]],
      [[4, 4, 4, 12], [0, 8, 8, 8], [4, 4, 4, 12]],
      [[4, 4, 4, 12], [4, 4, 4, 12], [0, 8, 8, 8]],
      [[4, 4, 4, 12], [4, 12, 12, 12], [8, 8, 8, 16]],
      [[4, 4, 4, 12], [8, 8, 8, 16], [4, 12, 12, 12]],
      [[4, 4, 8, 16], [0, 8, 12, 12], [4, 4, 8, 16]],
      [[4, 4, 8, 16], [4, 4, 8, 16], [0, 8, 12, 12]],
      [[4, 4, 12, 12], [0, 0, 8, 16], [4, 4, 12, 12]],
      [[4, 4, 12, 12], [0, 8, 16, 16], [4, 4, 12, 12]],
      [[4, 4, 12, 12], [4, 4, 12, 12], [0, 0, 8, 16]],
      [[4, 4, 12, 12], [4, 4, 12, 12], [0, 8, 16, 16]],
      [[4, 8, 12, 16], [0, 4, 8, 12], [4, 8, 12, 16]],
      [[4, 8, 12, 16], [4, 8, 12, 16], [0, 4, 8, 12]],
      [[4, 12, 12, 12], [0, 8, 8, 8], [4, 12, 12, 12]],
      [[4, 12, 12, 12], [4, 4, 4, 12], [8, 8, 8, 16]],
      [[4, 12, 12, 12], [4, 12, 12, 12], [0, 8, 8, 8]],
      [[4, 12, 12, 12], [8, 8, 8, 16], [4, 4, 4, 12]],
      [[8, 8, 8, 16], [4, 4, 4, 12], [4, 12, 12, 12]],
      [[8, 8, 8, 16], [4, 12, 12, 12], [4, 4, 4, 12]],
      [[8, 12, 12, 16], [0, 4, 4, 8], [8, 12, 12, 16]],
      [[8, 12, 12, 16], [8, 12, 12, 16], [0, 4, 4, 8]],
      [[8, 16, 16, 16], [4, 4, 4, 4], [12, 12, 12, 12]],
      [[8, 16, 16, 16], [12, 12, 12, 12], [4, 4, 4, 4]],
      [[12, 12, 12, 12], [0, 0, 0, 8], [12, 12, 12, 12]],
      [[12, 12, 12, 12], [4, 4, 4, 4], [8, 16, 16, 16]],
      [[12, 12, 12, 12], [8, 16, 16, 16], [4, 4, 4, 4]],
      [[12, 12, 12, 12], [12, 12, 12, 12], [0, 0, 0, 8]]
    ]),
    ([2, 0, 0, 0, 0, 0, 0, 0], [
      [[0, 0, 0, 16], [8, 8, 8, 8], [8, 8, 8, 8]],
      [[0, 0, 4, 4], [0, 0, 4, 4], [0, 0, 4, 4]],
      [[0, 0, 4, 4], [12, 12, 16, 16], [12, 12, 16, 16]],
      [[0, 0, 8, 8], [0, 0, 8, 8], [0, 0, 8, 8]],
      [[0, 0, 8, 8], [8, 8, 16, 16], [8, 8, 16, 16]],
      [[0, 0, 12, 12], [0, 0, 12, 12], [0, 0, 12, 12]],
      [[0, 0, 12, 12], [4, 4, 16, 16], [4, 4, 16, 16]],
      [[0, 8, 8, 16], [0, 8, 8, 16], [0, 8, 8, 16]],
      [[0, 16, 16, 16], [8, 8, 8, 8], [8, 8, 8, 8]],
      [[4, 4, 16, 16], [0, 0, 12, 12], [4, 4, 16, 16]],
      [[4, 4, 16, 16], [4, 4, 16, 16], [0, 0, 12, 12]],
      [[8, 8, 8, 8], [0, 0, 0, 16], [8, 8, 8, 8]],
      [[8, 8, 8, 8], [0, 16, 16, 16], [8, 8, 8, 8]],
      [[8, 8, 8, 8], [8, 8, 8, 8], [0, 0, 0, 16]],
      [[8, 8, 8, 8], [8, 8, 8, 8], [0, 16, 16, 16]],
      [[8, 8, 16, 16], [0, 0, 8, 8], [8, 8, 16, 16]],
      [[8, 8, 16, 16], [8, 8, 16, 16], [0, 0, 8, 8]],
      [[12, 12, 16, 16], [0, 0, 4, 4], [12, 12, 16, 16]],
      [[12, 12, 16, 16], [12, 12, 16, 16], [0, 0, 4, 4]]
    ]),
    ([2, 2, 0, 0, 0, 0, 0, 0], [
      [[0, 0, 4, 12], [4, 4, 8, 8], [4, 4, 8, 8]],
      [[0, 0, 4, 12], [8, 8, 12, 12], [8, 8, 12, 12]],
      [[0, 4, 12, 16], [0, 4, 12, 16], [0, 4, 12, 16]],
      [[4, 4, 8, 8], [0, 0, 4, 12], [4, 4, 8, 8]],
      [[4, 4, 8, 8], [4, 4, 8, 8], [0, 0, 4, 12]],
      [[4, 4, 8, 8], [4, 12, 16, 16], [8, 8, 12, 12]],
      [[4, 4, 8, 8], [8, 8, 12, 12], [4, 12, 16, 16]],
      [[4, 12, 16, 16], [4, 4, 8, 8], [8, 8, 12, 12]],
      [[4, 12, 16, 16], [8, 8, 12, 12], [4, 4, 8, 8]],
      [[8, 8, 12, 12], [0, 0, 4, 12], [8, 8, 12, 12]],
      [[8, 8, 12, 12], [4, 4, 8, 8], [4, 12, 16, 16]],
      [[8, 8, 12, 12], [4, 12, 16, 16], [4, 4, 8, 8]],
      [[8, 8, 12, 12], [8, 8, 12, 12], [0, 0, 4, 12]]
    ]),
    ([0, 0, 1, 1, 1, 1, 0, 0], [
      [[0, 4, 4, 16], [4, 8, 8, 12], [4, 8, 8, 12]],
      [[0, 12, 12, 16], [4, 8, 8, 12], [4, 8, 8, 12]],
      [[4, 8, 8, 12], [0, 4, 4, 16], [4, 8, 8, 12]],
      [[4, 8, 8, 12], [0, 12, 12, 16], [4, 8, 8, 12]],
      [[4, 8, 8, 12], [4, 8, 8, 12], [0, 4, 4, 16]],
      [[4, 8, 8, 12], [4, 8, 8, 12], [0, 12, 12, 16]]
    ]),
    ([1, 0, 0, 0, 0, 0, 0, 0], [
      [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
      [[0, 0, 0, 0], [16, 16, 16, 16], [16, 16, 16, 16]],
      [[0, 0, 16, 16], [0, 0, 16, 16], [0, 0, 16, 16]],
      [[16, 16, 16, 16], [0, 0, 0, 0], [16, 16, 16, 16]],
      [[16, 16, 16, 16], [16, 16, 16, 16], [0, 0, 0, 0]]
    ])
  ]

private abbrev Certificate := List (List ℕ × List (List (List ℤ)))

private def keys (cert : Certificate) : List (List (List ℤ)) := cert.flatMap Prod.snd

private def checkRows (m modulus : ℕ) (cert : Certificate) : Bool :=
  cert.all fun (row, shapes) => shapes.all fun zs => separates m modulus zs row

set_option maxHeartbeats 0 in
private theorem rows8_checked : checkRows 8 2 certificate8 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem rows16_checked : checkRows 16 4 certificate16 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem rows32_checked : checkRows 32 4 certificate32 = true := by decide +kernel

private theorem separator_of_key {m modulus : ℕ} {cert : Certificate} {zs : List (List ℤ)}
    (hrows : checkRows m modulus cert = true) (hkey : (keys cert).contains zs = true) :
    ∃ row, separates m modulus zs row = true := by
  obtain ⟨⟨row, entries⟩, hgroup, hentry⟩ :=
    List.mem_flatMap.mp (List.contains_iff_mem.mp hkey)
  exact ⟨row, List.all_eq_true.mp (List.all_eq_true.mp hrows _ hgroup) _ hentry⟩

private theorem check_one {m stride : ℕ} {carry : Bool} {cert : Certificate}
    {kind : PacketKind} {digits : Fin 4 → Fin 8}
    (h : checkShard m stride carry (keys cert) kind (digits 0) = true) :
    let seed : Seed := fun l => ((digits l).val : ℤ) * (stride : ℤ)
    let offsets := offsetTable kind seed
    ((carry && (List.finRange 4).all (fun l => seed l % (2 * (stride : ℤ)) == 0)) ||
      !parityCompatible offsets) || (keys cert).contains (canonicalShapes m offsets) := by
  simp only [checkShard, List.all_eq_true] at h
  have he := h (digits 1) (List.mem_finRange _) (digits 2) (List.mem_finRange _)
    (digits 3) (List.mem_finRange _)
  have hfun : (![↑(digits 0).val * (stride : ℤ), ↑(digits 1).val * (stride : ℤ),
      ↑(digits 2).val * (stride : ℤ), ↑(digits 3).val * (stride : ℤ)] : Seed) =
      fun l => ((digits l).val : ℤ) * (stride : ℤ) := by
    funext l
    fin_cases l <;> rfl
  rw [hfun] at he
  exact he

private theorem stage {stride modulus t : ℕ} {carry : Bool} {cert : Certificate}
    {kind : PacketKind} {seed : Seed} {centers : Centers t}
    (hs : stride = 1 ∨ stride = 2 ∨ stride = 4) (hk : modulus = 2 ∨ modulus = 4)
    (hrows : checkRows (8 * stride) modulus cert = true)
    (hshards : ∀ a, checkShard (8 * stride) stride carry (keys cert) kind a = true)
    (ht : t % 2 = 1) (hodd : PacketsOdd t kind seed centers)
    (hcounts : HasClassCounts (8 * stride) t kind seed centers)
    (hstride : ∀ l, seed l % (stride : ℤ) = 0) :
    carry = true ∧ ∀ l, seed l % (2 * (stride : ℤ)) = 0 := by
  let m := 8 * stride
  let digits (l : Fin 4) : Fin 8 := ⟨(seed l % (m : ℤ)).toNat / stride, by
    rcases hs with rfl | rfl | rfl <;>
      simp only [m, Nat.reduceMul, Nat.cast_ofNat] <;> omega⟩
  let reduced : Seed := fun l => ((digits l).val : ℤ) * (stride : ℤ)
  have hr (l : Fin 4) : seed l ≡ reduced l [ZMOD (m : ℤ)] := by
    have hz := hstride l
    simp only [Int.ModEq, reduced, digits, m]
    rcases hs with rfl | rfl | rfl <;>
      simp only [Nat.cast_ofNat, Nat.reduceMul] at * <;> omega
  have hm : m = 8 ∨ m = 16 ∨ m = 32 := by
    rcases hs with rfl | rfl | rfl <;> decide
  have hm2 : (2 : ℤ) ∣ (m : ℤ) := by rcases hm with h | h | h <;> rw [h] <;> decide
  have hp := parityCompatible_of_packets hm2 hr ht hodd
  have hc := check_one (cert := cert) (digits := digits) (hshards (digits 0))
  change (((carry && (List.finRange 4).all
    (fun l => reduced l % (2 * (stride : ℤ)) == 0)) ||
      !parityCompatible (offsetTable kind reduced)) ||
    (keys cert).contains (canonicalShapes m (offsetTable kind reduced))) = true at hc
  simp only [hp, Bool.not_true, Bool.or_false, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
    refine ⟨hc.1, fun l => ?_⟩
    have hdiv : 2 * (stride : ℤ) ∣ (m : ℤ) := by
      rcases hs with rfl | rfl | rfl <;> decide
    have hred := hc.2 l (List.mem_finRange l)
    have hmod : seed l % (2 * (stride : ℤ)) = reduced l % (2 * (stride : ℤ)) :=
      (hr l).of_dvd hdiv
    exact Eq.trans hmod hred
  · obtain ⟨row, hrow⟩ := separator_of_key hrows hc
    exact False.elim (separator_sound hm hk hr ht hodd hcounts hrow)

set_option maxHeartbeats 0 in
private theorem shards8_checked (kind : PacketKind) (a : Fin 8) :
    checkShard 8 1 true (keys certificate8) kind a = true := by
  cases kind <;> fin_cases a <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem shards16_checked (kind : PacketKind) (a : Fin 8) :
    checkShard 16 2 true (keys certificate16) kind a = true := by
  cases kind <;> fin_cases a <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem shards32_checked (kind : PacketKind) (a : Fin 8) :
    checkShard 32 4 false (keys certificate32) kind a = true := by
  cases kind <;> fin_cases a <;> decide +kernel

/-- Three types of odd packets with an odd common multiplicity cannot have the
required signed residue counts at 8, 16 and 32. -/
theorem no_permissible_packets {t : ℕ} (ht : t % 2 = 1) (kind : PacketKind)
    (seed : Seed) (centers : Centers t) (hodd : PacketsOdd t kind seed centers)
    (h8 : HasClassCounts 8 t kind seed centers) (h16 : HasClassCounts 16 t kind seed centers)
    (h32 : HasClassCounts 32 t kind seed centers) : False := by
  have evenSeed := stage (stride := 1) (Or.inl rfl) (Or.inl rfl) rows8_checked
    (shards8_checked kind) ht hodd h8 (fun l => Int.emod_one (seed l))
  have fourSeed := stage (stride := 2) (Or.inr (Or.inl rfl)) (Or.inr rfl) rows16_checked
    (shards16_checked kind) ht hodd h16 evenSeed.2
  have rejected := stage (stride := 4) (Or.inr (Or.inr rfl)) (Or.inr rfl) rows32_checked
    (shards32_checked kind) ht hodd h32 fourSeed.2
  cases rejected.1

end Rozman38798
