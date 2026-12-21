/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveReadout
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Readout for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveRX3C
import Mathlib.Data.Finset.Max

set_option autoImplicit false

namespace Foucaud45946.Positive

private theorem rank_lt {S V : Type} [Fintype S] [LinearOrder S] [DecidableEq V]
    (label : S → V) (v : V) (i j : Fin (bucket label v).card) :
    byBucket label ⟨v,i⟩ < byBucket label ⟨v,j⟩ ↔ i < j :=
  (bucketOrder label v).lt_iff_lt

private theorem rank_le {S V : Type} [Fintype S] [LinearOrder S] [DecidableEq V]
    (label : S → V) (v : V) (i j : Fin (bucket label v).card) :
    byBucket label ⟨v,i⟩ ≤ byBucket label ⟨v,j⟩ ↔ i ≤ j :=
  (bucketOrder label v).le_iff_le

private theorem rotate_order {n : ℕ} (i : Fin n) :
    (i < finRotate n i ∧ ∀ j, i < j → finRotate n i ≤ j) ∨
      (finRotate n i ≤ i ∧ ∀ j, j ≤ i ∧ finRotate n i ≤ j) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases h : i = Fin.last n
    · subst i
      rw [finRotate_last]
      exact Or.inr ⟨Fin.zero_le _, fun j => ⟨Fin.le_last j, Fin.zero_le j⟩⟩
    · have hval := coe_finRotate_of_ne_last h
      left
      constructor
      · change i.val < (finRotate (n+1) i).val
        omega
      · intro j hj
        change i.val < j.val at hj
        change (finRotate (n+1) i).val ≤ j.val
        omega

/-- In slot order, the successor is the least later match, or the first match at wraparound. -/
theorem nextOccurrence_order {S V : Type} [Fintype S] [LinearOrder S] [DecidableEq V]
    (label : S → V) (s : S) :
    let t := nextOccurrence label s
    (s < t ∧ ∀ u, label u = label s → s < u → t ≤ u) ∨
      (t ≤ s ∧ ∀ u, label u = label s → u ≤ s ∧ t ≤ u) := by
  obtain ⟨⟨v,i⟩, rfl⟩ := (byBucket label).surjective s
  dsimp only
  rw [nextOccurrence_byBucket, byBucket_label label]
  rcases rotate_order i with ⟨h, hmin⟩ | ⟨h,hall⟩
  · left
    refine ⟨(rank_lt label v _ _).2 h, ?_⟩
    intro u hu hlt
    obtain ⟨⟨w,j⟩, rfl⟩ := (byBucket label).surjective u
    rw [byBucket_label label] at hu
    subst w
    exact (rank_le label v _ _).2 (hmin j ((rank_lt label v _ _).1 hlt))
  · right
    refine ⟨(rank_le label v _ _).2 h, ?_⟩
    intro u hu
    obtain ⟨⟨w,j⟩, rfl⟩ := (byBucket label).surjective u
    rw [byBucket_label label] at hu
    subst w
    exact ⟨(rank_le label v _ _).2 (hall j).1, (rank_le label v _ _).2 (hall j).2⟩

def laterMatches {n : ℕ} {V : Type} [DecidableEq V]
    (label : Fin n → V) (s : Fin n) : Finset (Fin n) :=
  (bucket label (label s)).filter (fun t => s < t)

@[simp] theorem mem_laterMatches {n : ℕ} {V : Type} [DecidableEq V]
    (label : Fin n → V) (s t : Fin n) :
    t ∈ laterMatches label s ↔ label t = label s ∧ s < t := by
  simp [laterMatches]

def scanNext {n : ℕ} {V : Type} [DecidableEq V]
    (label : Fin n → V) (s : Fin n) : Fin n :=
  if h : (laterMatches label s).Nonempty then (laterMatches label s).min' h
  else (bucket label (label s)).min' ⟨s, (mem_bucket label s _).2 rfl⟩

theorem scanNext_eq {n : ℕ} {V : Type} [DecidableEq V]
    (label : Fin n → V) (s : Fin n) :
    scanNext label s = nextOccurrence label s := by
  let t := nextOccurrence label s
  have ht : label t = label s := nextOccurrence_label label s
  rcases nextOccurrence_order label s with ⟨h, hmin⟩ | ⟨_,hall⟩
  · have hmem : t ∈ laterMatches label s := (mem_laterMatches label s t).2 ⟨ht,h⟩
    have hne : (laterMatches label s).Nonempty := ⟨t,hmem⟩
    rw [scanNext, dite_eq_left hne]
    apply le_antisymm (Finset.min'_le _ _ hmem)
    obtain ⟨he,hl⟩ := (mem_laterMatches label s _).1 (Finset.min'_mem _ hne)
    exact hmin _ he hl
  · have hne : ¬(laterMatches label s).Nonempty := by
      rintro ⟨u,hu⟩
      obtain ⟨he,hlt⟩ := (mem_laterMatches label s u).1 hu
      exact (not_lt_of_ge (hall u he).1) hlt
    rw [scanNext, dite_eq_right hne]
    apply le_antisymm (Finset.min'_le _ _ ((mem_bucket label t _).2 ht))
    exact (hall _ ((mem_bucket label _ _).1 (Finset.min'_mem _ _))).2

private theorem finRotate_two (i : Fin 2) : finRotate 2 (finRotate 2 i) = i := by
  fin_cases i <;> decide

theorem nextOccurrence_two_cycle {S V : Type} [Fintype S] [LinearOrder S] [DecidableEq V]
    (label : S → V) (s : S) (h : (bucket label (label s)).card = 2) :
    nextOccurrence label s ≠ s ∧ nextOccurrence label (nextOccurrence label s) = s := by
  refine ⟨nextOccurrence_no_fixed label s (by omega), ?_⟩
  obtain ⟨⟨v,i⟩, rfl⟩ := (byBucket label).surjective s
  rw [byBucket_label label] at h
  rw [nextOccurrence_byBucket, nextOccurrence_byBucket]
  have htwo (n : ℕ) (j : Fin n) (hn : n = 2) : finRotate n (finRotate n j) = j := by
    subst n
    exact finRotate_two j
  rw [htwo _ i h]

theorem recover_missing {S V : Type} [Fintype S] [LinearOrder S] [DecidableEq V]
    (label : S → V) (value : S → Bool) (v : V) (h : ∀ s, label s ≠ v) :
    recover label value v = false := by
  have hempty : bucket label v = ∅ := by
    ext s
    simp [h s]
  simp [recover, hempty]

theorem slotNumber_val {m : ℕ} (b : Fin m) (s : Fin 3) :
    (slotNumber (b,s)).val = 3 * b.val + s.val := by
  change s.val + 3 * b.val = 3 * b.val + s.val
  omega

theorem doubleNumber_val {m : ℕ} (b : Fin m) (j : Fin 5) :
    (doubleNumber (b,j)).val = 5 * b.val + j.val := by
  change j.val + 5 * b.val = 5 * b.val + j.val
  omega

theorem rowTagNumber_port (k s : Fin 3) :
    (rowTagNumber (port k s)).val = 3 * k.val + s.val := by
  change s.val + 3 * k.val = 3 * k.val + s.val
  omega

theorem rowTagNumber_core (j : Fin 6) : (rowTagNumber (core j)).val = 9 + j.val := rfl

theorem rowTagNumber_leg (s : Fin 3) (j : Fin 9) :
    (rowTagNumber (legInternal s j)).val = 15 + 9 * s.val + j.val := by
  change 9 + (6 + (j.val + 9 * s.val)) = _
  omega

theorem columnTagNumber_right (s : Fin 3) :
    (columnTagNumber (.inl s)).val = s.val := rfl

theorem columnTagNumber_original : (columnTagNumber (.inr original)).val = 3 := rfl

theorem columnTagNumber_left (s : Fin 3) :
    (columnTagNumber (.inr (leftEq s))).val = 4 + s.val := by
  change 3 + (1 + s.val) = _
  omega

theorem columnTagNumber_double (j : Fin 5) :
    (columnTagNumber (.inr (double j))).val = 7 + j.val := by
  change 3 + (4 + j.val) = _
  omega

theorem columnTagNumber_leg (s : Fin 3) (j : Fin 10) :
    (columnTagNumber (.inr (leg s j))).val = 12 + 10 * s.val + j.val := by
  change 3 + (4 + (5 + (j.val + 10 * s.val))) = _
  omega

theorem rowNumber_val (m : ℕ) (b : Fin m) (r : RowTag) :
    (rowNumber m (b,r)).val = 42 * b.val + (rowTagNumber r).val := by
  change (rowTagNumber r).val + 42 * b.val = _
  omega

theorem columnNumber_right_val (m : ℕ) (b : Fin m) (s : Fin 3) :
    (columnNumber m (.inl (b,s))).val = 42 * b.val + s.val := by
  change s.val + 42 * b.val = _
  omega

theorem columnNumber_static_val (m : ℕ) (b : Fin m) (c : StaticTag) :
    (columnNumber m (.inr (b,c))).val = 42 * b.val + (columnTagNumber (.inr c)).val := by
  change (columnTagNumber (.inr c)).val + 42 * b.val = _
  omega

/-- A matrix cell can be emitted from three row addresses, using bounded equality comparisons. -/
def readCell {m : ℕ} (step : Equiv.Perm (Slot m))
    (i c : Fin (3 * blockParameter m)) : Bool :=
  let addr := columnRows step c
  (i.val == (addr 0).val) || (i.val == (addr 1).val) || (i.val == (addr 2).val)

theorem readCell_eq_bits {m : ℕ} (step : Equiv.Perm (Slot m))
    (i c : Fin (3 * blockParameter m)) :
    readCell step i c = bits step i c := by
  apply Bool.eq_iff_iff.mpr
  simp only [readCell, Bool.or_eq_true, beq_iff_eq, bits_true_iff, touch]
  have he (j : Fin 3) : rowAt step ((columnNumber m).symm c) j = (rowNumber m).symm i ↔
      i.val = (columnRows step c j).val := by
    rw [Equiv.eq_symm_apply, columnRows_apply]
    exact ⟨fun h => congrArg Fin.val h.symm, fun h => (Fin.ext h).symm⟩
  simp only [he]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨j,h⟩
    fin_cases j
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem payloadIndex_val {n : ℕ} (i c : Fin n) :
    (finProdFinEquiv (i,c)).val = n * i.val + c.val := by
  change c.val + n * i.val = _
  exact Nat.add_comm _ _

/-- A successor query can scan numbered slots and compare their decoded labels. -/
theorem wire_apply_scan {m : ℕ} {V : Type} [DecidableEq V]
    (f : Fin m → Fin 3 → V) (s : Slot m) :
    wire f s = slotNumber.symm (scanNext (slotLabel f) (slotNumber s)) := by
  rw [scanNext_eq]
  rfl

/-- Consecutive labels for old variables, dummy variables, and clause-local primes. -/
def normalizedLabelNumber (m n : ℕ) :
    ((Fin n ⊕ Fin 3) ⊕ (Fin (m + 1) × Fin 3)) ≃ Fin (n + 3 + (m + 1) * 3) :=
  (Equiv.sumCongr finSumFinEquiv finProdFinEquiv).trans finSumFinEquiv

theorem normalizedLabel_read {m n : ℕ} (f : Fin m → Fin 3 → Fin n)
    (b : Fin (m + 1)) (j : Fin 5) (s : Fin 3) :
    let t := doubleTable j s
    let v := unprime t
    (normalizedLabelNumber m n (normalize f (doubleNumber (b,j)) s)).val =
      if t.val < 3 then
        if h : b.val < m then (f ⟨b.val,h⟩ v).val else n + v.val
      else n + 3 + 3 * b.val + v.val := by
  dsimp only
  unfold normalize
  rw [allDoubles_number]
  unfold doubleVariable
  split
  · have hm : (if h : b.val < m then (f ⟨b.val,h⟩ (unprime (doubleTable j s))).val
        else n + (unprime (doubleTable j s)).val) =
        (normalizedLabelNumber m n (.inl (withDummy f b (unprime (doubleTable j s))))).val := by
      refine Fin.lastCases ?_ (fun a => ?_) b
      · simp only [Fin.val_last, lt_irrefl, dite_false, withDummy, Fin.lastCases_last]
        rfl
      · simp only [Fin.val_castSucc, a.isLt, dite_true, withDummy, Fin.lastCases_castSucc]
        rfl
    exact hm.symm
  · change n + 3 + ((unprime (doubleTable j s)).val + 3 * b.val) = _
    omega

theorem parameter_ge_eight (m : ℕ) : 8 ≤ parameter m := by
  rw [parameter_eq]
  omega

theorem encode_prefix_bit {p : ℕ} (I : Instance p) (j : ℕ) (h : j < p) :
    I.encode[j]? = some true := by
  unfold Instance.encode
  rw [List.getElem?_append_left (by simpa only [List.length_replicate] using h)]
  simp [h]

theorem encode_delimiter {p : ℕ} (I : Instance p) : I.encode[p]? = some false := by
  unfold Instance.encode
  rw [List.getElem?_append_right (by rw [List.length_replicate])]
  simp

theorem encode_matrix_bit {p : ℕ} (I : Instance p) (i c : Fin (3 * p)) :
    I.encode[p + 1 + (3 * p) * i.val + c.val]? = some (I.bits i c) := by
  let k := finProdFinEquiv (i,c)
  have hk : k.val = (3 * p) * i.val + c.val := payloadIndex_val i c
  have hi : p + 1 + (3 * p) * i.val + c.val - p = k.val + 1 := by omega
  unfold Instance.encode
  rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
    List.length_replicate, hi, List.getElem?_cons_succ, List.getElem?_ofFn,
    dite_eq_left k.isLt]
  change some (I.bits (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) = _
  rw [Equiv.symm_apply_apply]

theorem toRX3CWord_matrix_read {m : ℕ} {V : Type} [DecidableEq V] (f : Fin m → Fin 3 → V)
    (i c : Fin (3 * parameter m)) :
    (toRX3CWord f)[parameter m + 1 + (3 * parameter m) * i.val + c.val]? =
      some (readCell (wire (normalize f)) i c) := by
  exact (encode_matrix_bit (toRX3C f) i c).trans
    (congrArg some (readCell_eq_bits (wire (normalize f)) i c).symm)

theorem toRX3CWord_packing {m : ℕ} {V : Type} [DecidableEq V] (f : Fin m → Fin 3 → V) :
    GraphDomination45946.thresholdLanguage 4 1 (rx3cToPacking (toRX3CWord f)) ↔ Satisfiable f :=
  (rx3cToPacking_correct (toRX3CWord f)).symm.trans (toRX3CWord_correct f)

end Foucaud45946.Positive
