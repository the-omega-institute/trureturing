import D5.S3.Combinatorics.Graph.UniDomination.RX3C.Theorem9Source
import D5.S3.Combinatorics.Graph.UniDomination.AdjacencyEncoding
import D5.S3.Combinatorics.Graph.UniDomination.ExplicitPolarity
import D5.S0.Computability.BinaryMachine.Reductions

set_option autoImplicit false

namespace Foucaud45946
open GraphDomination45946

abbrev Incidence (p : ℕ) := Fin (3 * p) → Fin (3 * p) → Bool

def triples {p : ℕ} (bits : Incidence p) (i : Fin (3 * p)) : Finset (Fin (3 * p)) :=
  Finset.univ.filter fun x => bits i x = true

@[simp] theorem mem_triples {p : ℕ} (bits : Incidence p) (i x : Fin (3 * p)) :
    x ∈ triples bits i ↔ bits i x = true := by simp [triples]

/-- Positive instances with a collection of distinct triples. -/
def IncidenceValid {p : ℕ} (bits : Incidence p) : Prop :=
  0 < p ∧ (∀ i, (triples bits i).card = 3) ∧
    (∀ x, (incident (triples bits) x).card = 3) ∧
    (∀ i j, i ≠ j → ∃ x, bits i x ≠ bits j x)

instance {p : ℕ} (bits : Incidence p) : Decidable (IncidenceValid bits) := by
  unfold IncidenceValid
  infer_instance

structure Instance (p : ℕ) where
  bits : Incidence p
  valid : IncidenceValid bits

/-- Unary p, a zero delimiter, and the square incidence matrix in row-major order. -/
def Instance.encode {p : ℕ} (I : Instance p) : List Bool :=
  List.replicate p true ++ false :: List.ofFn
    (fun k => I.bits (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

def payloadBits (p : ℕ) (data : List Bool) : Incidence p :=
  fun i x => data[(finProdFinEquiv (i, x)).val]?.getD false

def Instance.decode (word : List Bool) : Option (Σ p, Instance p) := do
  let (p, data) ← readOrder word
  if data.length = (3 * p) * (3 * p) then
    let bits := payloadBits p data
    if h : IncidenceValid bits then some ⟨p, ⟨bits, h⟩⟩ else none
  else none

@[simp] theorem Instance.decode_encode {p : ℕ} (I : Instance p) :
    decode I.encode = some ⟨p, I⟩ := by
  unfold encode decode
  rw [readOrder_encode]
  let data : List Bool := List.ofFn
    (fun k => I.bits (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  have hbits : payloadBits p data = I.bits := by
    funext i x
    simp only [payloadBits, data, List.getElem?_ofFn, (finProdFinEquiv (i,x)).isLt,
      dite_true, Option.getD_some]
    change I.bits (finProdFinEquiv.symm (finProdFinEquiv (i,x))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,x))).2 = _
    rw [Equiv.symm_apply_apply]
  change (if data.length = (3 * p) * (3 * p) then
      if h : IncidenceValid (payloadBits p data) then
        some (⟨p, ⟨payloadBits p data, h⟩⟩ : Σ q, Instance q)
      else none else none) = _
  have hl : data.length = (3 * p) * (3 * p) := List.length_ofFn
  rw [ite_eq_left hl, hbits, dite_eq_left I.valid]

def rx3cLanguage (word : Complexity.Word) : Prop :=
  ∃ (p : ℕ) (I : Instance p), Instance.decode word = some ⟨p, I⟩ ∧
    HasExactCover (triples I.bits)

/-- Explicit label arithmetic for the two consecutive groups of gadgets. -/
def gadgetBase (p : ℕ) : ℕ := p / 3 - 1

def gadgetBonusCount (p : ℕ) : ℕ := (p % 3) * p

def gadgetBoundary (p : ℕ) : ℕ := gadgetBonusCount p * (gadgetBase p + 1)

theorem gadgetSize_arithmetic (p : ℕ) (i : Fin (3 * p)) :
    gadgetSize p i = gadgetBase p + (if i.val < gadgetBonusCount p then 1 else 0) := rfl

theorem gadgetBonusCount_le (p : ℕ) : gadgetBonusCount p ≤ 3 * p :=
  Nat.mul_le_mul_right _ (by omega)

theorem sourceOrder_arithmetic (p : ℕ) (hp : 8 ≤ p) :
    p * p = 3 * p + (gadgetBoundary p + (3 * p - gadgetBonusCount p) * gadgetBase p) := by
  have hq : gadgetBase p + 1 = p / 3 := by unfold gadgetBase; omega
  have hb : gadgetBonusCount p ≤ 3 * p := Nat.mul_le_mul_right _ (by omega)
  have hd := Nat.div_add_mod p 3
  unfold gadgetBoundary
  have h : gadgetBonusCount p + (3 * p - gadgetBonusCount p) = 3 * p := by omega
  calc
    p * p = (3 * (gadgetBase p + 1) + p % 3) * p := by rw [hq, hd]
    _ = 3 * p + ((gadgetBonusCount p + (3 * p - gadgetBonusCount p)) * gadgetBase p +
        gadgetBonusCount p) := by rw [h, gadgetBonusCount]; ring
    _ = 3 * p + (gadgetBonusCount p * (gadgetBase p + 1) +
        (3 * p - gadgetBonusCount p) * gadgetBase p) := by ring

def vertexAt (p : ℕ) (hp : 8 ≤ p) (u : Fin (p * p)) : Vertex p (Fin (3 * p)) :=
  if hu : u.val < 3 * p then .inl ⟨u.val, hu⟩ else
    let t := u.val - 3 * p
    if ht : t < gadgetBoundary p then
      let i : Fin (3 * p) := ⟨t / (gadgetBase p + 1), by
        have h : t / (gadgetBase p + 1) < gadgetBonusCount p :=
          (Nat.div_lt_iff_lt_mul (by omega)).2 ht
        exact h.trans_le (Nat.mul_le_mul_right _ (by omega))⟩
      .inr ⟨i, ⟨t % (gadgetBase p + 1), by
        have hi : i.val < gadgetBonusCount p :=
          (Nat.div_lt_iff_lt_mul (by omega)).2 ht
        simpa [gadgetSize_arithmetic, hi] using
          Nat.mod_lt t (show 0 < gadgetBase p + 1 by omega)⟩⟩
    else
      let v := t - gadgetBoundary p
      have hpos : 0 < gadgetBase p := by unfold gadgetBase; omega
      have hv : v < (3 * p - gadgetBonusCount p) * gadgetBase p := by
        have h := Nat.lt_of_lt_of_eq u.isLt (sourceOrder_arithmetic p hp)
        omega
      let i : Fin (3 * p) := ⟨gadgetBonusCount p + v / gadgetBase p, by
        have h := (Nat.div_lt_iff_lt_mul hpos).2 hv
        have hb := gadgetBonusCount_le p
        omega⟩
      .inr ⟨i, ⟨v % gadgetBase p, by
        have hi : ¬i.val < gadgetBonusCount p := Nat.not_lt_of_ge (Nat.le_add_right _ _)
        simpa [gadgetSize_arithmetic, hi] using
          Nat.mod_lt v hpos⟩⟩

private theorem fin_heq {m n : ℕ} (h : m = n) {i : Fin m} {j : Fin n}
    (hval : i.val = j.val) : i ≍ j := by
  subst n
  exact heq_of_eq (Fin.ext hval)

theorem vertexAt_surjective (p : ℕ) (hp : 8 ≤ p) :
    Function.Surjective (vertexAt p hp) := by
  intro v
  rcases v with u | ⟨i, j⟩
  · refine ⟨⟨u.val, ?_⟩, ?_⟩
    · have h := u.isLt
      rw [sourceOrder_arithmetic p hp]
      omega
    · simp [vertexAt, u.isLt]
  · have hb : gadgetBonusCount p ≤ 3 * p := Nat.mul_le_mul_right _ (by omega)
    by_cases hi : i.val < gadgetBonusCount p
    · let a := gadgetBase p + 1
      have hj : j.val < a := by
        simpa [gadgetSize_arithmetic, hi, a] using j.isLt
      let t := j.val + i.val * a
      have ht : t < gadgetBoundary p := by
        change t < gadgetBonusCount p * a
        have h := Nat.mul_le_mul_right a (show i.val + 1 ≤ gadgetBonusCount p by omega)
        rw [Nat.add_mul, Nat.one_mul] at h
        dsimp [t]
        omega
      refine ⟨⟨3 * p + t, ?_⟩, ?_⟩
      · rw [sourceOrder_arithmetic p hp]
        omega
      · have hn : ¬3 * p + t < 3 * p := by omega
        have hdiv : t / a = i.val := by
          dsimp [t]
          rw [Nat.mul_comm i.val, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
        have hmod : t % a = j.val := by
          dsimp [t]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
        simp only [vertexAt, hn, dite_false, Nat.add_sub_cancel_left, ht, dite_true, Sum.inr.injEq]
        apply Sigma.ext
        · apply Fin.ext
          change (3 * p + t - 3 * p) / a = i.val
          rw [show 3 * p + t - 3 * p = t by omega, hdiv]
        · apply fin_heq ?_ hmod
          apply congrArg (gadgetSize p)
          apply Fin.ext
          change (3 * p + t - 3 * p) / a = i.val
          rw [show 3 * p + t - 3 * p = t by omega, hdiv]
    · let a := gadgetBase p
      have ha : 0 < a := by dsimp [a, gadgetBase]; omega
      have hj : j.val < a := by
        simpa [gadgetSize_arithmetic, hi, a] using j.isLt
      let z := i.val - gadgetBonusCount p
      let t := j.val + z * a
      have hz : z < 3 * p - gadgetBonusCount p := by
        have h := i.isLt
        dsimp [z]
        omega
      have ht : t < (3 * p - gadgetBonusCount p) * a := by
        have h := Nat.mul_le_mul_right a (show z + 1 ≤ 3 * p - gadgetBonusCount p by omega)
        rw [Nat.add_mul, Nat.one_mul] at h
        dsimp [t]
        omega
      refine ⟨⟨3 * p + (gadgetBoundary p + t), ?_⟩, ?_⟩
      · rw [sourceOrder_arithmetic p hp]
        exact Nat.add_lt_add_left (Nat.add_lt_add_left ht _) _
      · have hn : ¬3 * p + (gadgetBoundary p + t) < 3 * p := by omega
        have ht' : ¬gadgetBoundary p + t < gadgetBoundary p := by omega
        have hdiv : t / a = z := by
          dsimp [t]
          rw [Nat.mul_comm z, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hj, Nat.zero_add]
        have hmod : t % a = j.val := by
          dsimp [t]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
        simp only [vertexAt, hn, dite_false, Nat.add_sub_cancel_left, ht', Sum.inr.injEq]
        apply Sigma.ext
        · apply Fin.ext
          change gadgetBonusCount p +
            (3 * p + (gadgetBoundary p + t) - 3 * p - gadgetBoundary p) / a = i.val
          rw [show 3 * p + (gadgetBoundary p + t) - 3 * p - gadgetBoundary p = t by omega, hdiv]
          dsimp [z]
          omega
        · apply fin_heq ?_ hmod
          apply congrArg (gadgetSize p)
          apply Fin.ext
          change gadgetBonusCount p +
            (3 * p + (gadgetBoundary p + t) - 3 * p - gadgetBoundary p) / a = i.val
          rw [show 3 * p + (gadgetBoundary p + t) - 3 * p - gadgetBoundary p = t by omega, hdiv]
          dsimp [z]
          omega

theorem vertexAt_bijective (p : ℕ) (hp : 8 ≤ p) :
    Function.Bijective (vertexAt p hp) := by
  have hcard : Fintype.card (Fin (p * p)) =
      Fintype.card (Vertex p (Fin (3 * p))) := by
    rw [sourceGraph_order hp (Fintype.card_fin (3 * p)), Fintype.card_fin, pow_two]
  exact ⟨(Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq hcard)).2 (vertexAt_surjective p hp), vertexAt_surjective p hp⟩

instance sourceAdjDecidable {p : ℕ} (C : Fin (3 * p) → Finset (Fin (3 * p))) :
    DecidableRel (sourceGraph C).Adj := fun u v => by
  cases u <;> cases v
  · exact inferInstanceAs (Decidable (_ ≠ _))
  · exact inferInstanceAs (Decidable (_ ∈ _))
  · exact inferInstanceAs (Decidable (_ ∈ _))
  · exact inferInstanceAs (Decidable False)

def sourceMatrix {p : ℕ} (bits : Incidence p) (hp : 8 ≤ p) : AdjacencyMatrix (p * p) :=
  AdjacencyMatrix.ofGraph ((sourceGraph (triples bits)).comap (vertexAt p hp))

theorem sourceMatrix_value {p : ℕ} (bits : Incidence p) (hp : 8 ≤ p) :
    packingValue (sourceMatrix bits hp).graph = packingValue (sourceGraph (triples bits)) := by
  rw [sourceMatrix, AdjacencyMatrix.graph_ofGraph]
  exact packingValue_iso (⟨Equiv.ofBijective _ (vertexAt_bijective p hp), Iff.rfl⟩ :
    (sourceGraph (triples bits)).comap (vertexAt p hp) ≃g sourceGraph (triples bits))


def edgelessWord (n : ℕ) : Complexity.Word :=
  (AdjacencyMatrix.ofGraph (⊥ : SimpleGraph (Fin n))).encode

def yesWord : Complexity.Word := edgelessWord 16

def noWord : Complexity.Word := edgelessWord 1

theorem yesWord_mem : thresholdLanguage 4 1 yesWord := by
  rw [yesWord, edgelessWord, sourceLanguage_encode_iff, AdjacencyMatrix.graph_ofGraph,
    packingValue_bot, Fintype.card_fin]
  decide

theorem noWord_not_mem : ¬thresholdLanguage 4 1 noWord := by
  rw [noWord, edgelessWord, sourceLanguage_encode_iff, AdjacencyMatrix.graph_ofGraph,
    packingValue_bot, Fintype.card_fin]
  decide

def rx3cToPacking (word : Complexity.Word) : Complexity.Word :=
  match Instance.decode word with
  | none => noWord
  | some ⟨p, I⟩ =>
      if hp : 8 ≤ p then (sourceMatrix I.bits hp).encode
      else if exhaustiveCheck (triples I.bits) then yesWord else noWord

theorem rx3cToPacking_malformed (word : Complexity.Word) (h : Instance.decode word = none) :
    rx3cToPacking word = noWord ∧ ¬rx3cLanguage word ∧
      ¬thresholdLanguage 4 1 (rx3cToPacking word) := by
  simp [rx3cToPacking, rx3cLanguage, h, noWord_not_mem]

theorem sourceMatrix_threshold {p : ℕ} (I : Instance p) (hp : 8 ≤ p) :
    HasExactCover (triples I.bits) ↔ thresholdLanguage 4 1 (sourceMatrix I.bits hp).encode := by
  rw [thresholdLanguage_encode_iff 4 1 (by decide), sourceMatrix_value]
  have hc := exactCover_iff_threshold (triples I.bits) hp (Fintype.card_fin (3 * p))
    I.valid.2.1 I.valid.2.2.1
  rw [sourceGraph_order hp (Fintype.card_fin (3 * p)), pow_two] at hc
  simpa [targetThreshold] using hc

theorem rx3cToPacking_correct (word : Complexity.Word) :
    rx3cLanguage word ↔ thresholdLanguage 4 1 (rx3cToPacking word) := by
  cases h : Instance.decode word with
  | none =>
    exact iff_of_false (rx3cToPacking_malformed word h).2.1
      (rx3cToPacking_malformed word h).2.2
  | some entry =>
    obtain ⟨p, I⟩ := entry
    have hsrc : rx3cLanguage word ↔ HasExactCover (triples I.bits) := by
      unfold rx3cLanguage
      constructor
      · rintro ⟨q, J, hj, hcover⟩
        rw [h] at hj
        cases Option.some.inj hj
        exact hcover
      · exact fun hcover => ⟨p, I, h, hcover⟩
    rw [hsrc, rx3cToPacking, h]
    by_cases hp : 8 ≤ p
    · simpa only [hp, dite_true] using sourceMatrix_threshold I hp
    · simp only [hp, dite_false]
      cases hc : exhaustiveCheck (triples I.bits) with
      | true => simp [← exhaustiveCheck_eq_true, hc, yesWord_mem]
      | false => simp [← exhaustiveCheck_eq_true, hc, noWord_not_mem]

theorem Instance.decode_length {word : Complexity.Word} {p : ℕ} {I : Instance p}
    (h : decode word = some ⟨p,I⟩) :
    word.length = p + 1 + (3 * p) * (3 * p) := by
  unfold decode at h
  cases hp : readOrder word with
  | none => simp [hp] at h
  | some pair =>
    obtain ⟨q, data⟩ := pair
    rw [hp] at h
    change (if data.length = (3 * q) * (3 * q) then
      if v : IncidenceValid (payloadBits q data) then
        some (⟨q, ⟨payloadBits q data, v⟩⟩ : Σ r, Instance r)
      else none else none) = _ at h
    split at h
    next hlen =>
      split at h
      · cases Option.some.inj h
        rw [readOrder_spec hp]
        simp only [List.length_append, List.length_cons, List.length_replicate, hlen]
        omega
      · simp at h
    next => simp at h

theorem rx3c_small_subset_bound {p : ℕ} (I : Instance p) (hp : p ≤ 7) :
    (Finset.univ : Finset (Fin (3 * p))).powerset.card ≤ 2 ^ 21 ∧
      (exhaustiveCheck (triples I.bits) = true ↔ HasExactCover (triples I.bits)) :=
  rx3c_small_instances (p := p) (triples I.bits) hp (Fintype.card_fin (3 * p))
    I.valid.2.1 I.valid.2.2.1

theorem rx3cToPacking_length (word : Complexity.Word) :
    (rx3cToPacking word).length ≤ word.length ^ 2 + 273 := by
  have hy : yesWord.length = 273 := by
    unfold yesWord edgelessWord
    rw [AdjacencyMatrix.encode_length]
  have hn : noWord.length = 3 := by
    unfold noWord edgelessWord
    rw [AdjacencyMatrix.encode_length]
  unfold rx3cToPacking
  split
  · rw [hn]; omega
  next p I hd =>
    split
    next hp =>
      rw [AdjacencyMatrix.encode_length]
      have hin := Instance.decode_length hd
      have hpn : p * p ≤ word.length := by nlinarith only [hin]
      have hsq := Nat.mul_le_mul hpn hpn
      rw [pow_two]
      nlinarith only [hin, hpn, hsq]
    next =>
      split
      · rw [hy]; omega
      · rw [hn]; omega

/-- The independent source-hardness premise for this specific word encoding. -/
abbrev PositiveRX3CNPSource : Prop := Complexity.NPHard rx3cLanguage

theorem rx3cToPacking_polyRed_of_polyTime
    (h : Complexity.PolyTime rx3cToPacking) :
    Complexity.PolyRed rx3cLanguage (thresholdLanguage 4 1) :=
  ⟨rx3cToPacking, h, rx3cToPacking_correct⟩

theorem packing_nphard_of_rx3c (hsource : PositiveRX3CNPSource)
    (htime : Complexity.PolyTime rx3cToPacking) :
    Complexity.NPHard (thresholdLanguage 4 1) :=
  Complexity.NPHard.of_reduction hsource (rx3cToPacking_polyRed_of_polyTime htime)

#check rx3cToPacking_correct
#check rx3cToPacking_malformed
#check rx3cToPacking_length
#check rx3c_small_subset_bound
#print axioms rx3cToPacking
#print axioms rx3cToPacking_correct
#print axioms rx3cToPacking_malformed
#print axioms rx3cToPacking_length
#print axioms packing_nphard_of_rx3c

end Foucaud45946
