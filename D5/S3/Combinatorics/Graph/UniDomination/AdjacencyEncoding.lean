/- GID: D5/S3/Combinatorics/Graph/UniDomination/AdjacencyEncoding
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/UniDomination/AdjacencyEncoding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adjacency words and the weak graph threshold. -/

import D5.S3.Combinatorics.Graph.UniDomination.PolarityValue
import Mathlib.Logic.Equiv.Fin.Basic

namespace GraphDomination45946

open scoped BigOperators

/-- Row-major adjacency bits for a labelled finite simple graph. -/
def MatrixValid (n : ℕ) (bits : Fin (n * n) → Bool) : Prop :=
  (∀ i : Fin n, bits (finProdFinEquiv (i, i)) = false) ∧
  (∀ i j : Fin n, bits (finProdFinEquiv (i, j)) = bits (finProdFinEquiv (j, i)))

instance (n : ℕ) (bits : Fin (n * n) → Bool) : Decidable (MatrixValid n bits) := by
  unfold MatrixValid
  infer_instance

structure AdjacencyMatrix (n : ℕ) where
  bits : Fin (n * n) → Bool
  valid : MatrixValid n bits

def AdjacencyMatrix.edge {n : ℕ} (A : AdjacencyMatrix n) (i j : Fin n) : Bool :=
  A.bits (finProdFinEquiv (i, j))

def AdjacencyMatrix.graph {n : ℕ} (A : AdjacencyMatrix n) : SimpleGraph (Fin n) where
  Adj i j := A.edge i j = true
  symm := ⟨fun i j h => (A.valid.2 j i).trans h⟩
  loopless := ⟨fun i h => Bool.false_ne_true ((A.valid.1 i).symm.trans h)⟩

def AdjacencyMatrix.ofGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    AdjacencyMatrix n where
  bits k := decide (G.Adj (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  valid := by
    constructor
    · intro i
      simp
    · intro i j
      simp [G.adj_comm]

@[simp] theorem AdjacencyMatrix.graph_ofGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (ofGraph G).graph = G := by
  ext i j
  change decide (G.Adj (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2) = true ↔ G.Adj i j
  rw [Equiv.symm_apply_apply, decide_eq_true_eq]

/-- One unary order header followed by the entire adjacency matrix. -/
def AdjacencyMatrix.encode {n : ℕ} (A : AdjacencyMatrix n) : List Bool :=
  List.replicate n true ++ false :: List.ofFn A.bits

@[simp] theorem AdjacencyMatrix.encode_length {n : ℕ} (A : AdjacencyMatrix n) :
    A.encode.length = n + 1 + n * n := by
  simp [encode]
  omega

def readOrder : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: bits => some (0, bits)
  | true :: tail => (readOrder tail).map fun (n, bits) => (n + 1, bits)

@[simp] theorem readOrder_encode (n : ℕ) (bits : List Bool) :
    readOrder (List.replicate n true ++ false :: bits) = some (n, bits) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readOrder, ih]

theorem readOrder_spec {word : List Bool} {n : ℕ} {bits : List Bool}
    (h : readOrder word = some (n, bits)) :
    word = List.replicate n true ++ false :: bits := by
  induction word generalizing n with
  | nil => simp [readOrder] at h
  | cons b word ih =>
    cases b with
    | false =>
      simp [readOrder] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | true =>
      cases htail : readOrder word with
      | none => simp [readOrder, htail] at h
      | some entry =>
        obtain ⟨m, data⟩ := entry
        simp [readOrder, htail] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ih htail, List.replicate_succ, List.cons_append]

def AdjacencyMatrix.decode (word : List Bool) : Option (Σ n, AdjacencyMatrix n) := do
  let (n, data) ← readOrder word
  if h : data.length = n * n then
    let bits : Fin (n * n) → Bool := fun i => data[i.val]'(h.symm ▸ i.isLt)
    if hv : MatrixValid n bits then some ⟨n, ⟨bits, hv⟩⟩ else none
  else none

@[simp] theorem AdjacencyMatrix.decode_encode {n : ℕ} (A : AdjacencyMatrix n) :
    decode A.encode = some ⟨n, A⟩ := by
  rw [encode, decode, readOrder_encode]
  simp [A.valid]

theorem AdjacencyMatrix.encode_of_decode {word : List Bool} {n : ℕ}
    {A : AdjacencyMatrix n} (h : decode word = some ⟨n, A⟩) : A.encode = word := by
  unfold decode at h
  cases hhead : readOrder word with
  | none => simp [hhead] at h
  | some entry =>
    obtain ⟨m, data⟩ := entry
    rw [hhead] at h
    change (if hlen : data.length = m * m then
        if hv : MatrixValid m (fun i => data[i.val]'(hlen.symm ▸ i.isLt))
        then some (⟨m, ⟨fun i => data[i.val]'(hlen.symm ▸ i.isLt), hv⟩⟩ : Σ k, AdjacencyMatrix k) else none
      else none) = some ⟨n, A⟩ at h
    split at h
    next hlen =>
      split at h
      next hv =>
        injection h with h
        cases h
        have hbits : List.ofFn (fun i : Fin (n * n) =>
            data[i.val]'(hlen.symm ▸ i.isLt)) = data := by
          apply List.ext_getElem
          · simp [hlen]
          · intros
            simp
        rw [encode, hbits]
        exact (readOrder_spec hhead).symm
      next _ => simp at h
    next _ => simp at h

/-- A certificate gives one bit per vertex. -/
def certificateSet {n : ℕ} (cert : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => cert i = true

@[simp] theorem mem_certificateSet {n : ℕ} {cert : Fin n → Bool} {i : Fin n} :
    i ∈ certificateSet cert ↔ cert i = true := by
  simp [certificateSet]

@[simp] theorem certificateSet_ofFinset {n : ℕ} (S : Finset (Fin n)) :
    certificateSet (fun i => decide (i ∈ S)) = S := by
  ext i
  simp

def closedBit {n : ℕ} (A : AdjacencyMatrix n) (i j : Fin n) : Bool :=
  decide (j = i) || A.edge i j

@[simp] theorem closedBit_iff {n : ℕ} (A : AdjacencyMatrix n) (i j : Fin n) :
    closedBit A i j = true ↔ j ∈ closedNeighborhood A.graph i := by
  simp [closedBit, AdjacencyMatrix.graph]

def selectedNeighbors {n : ℕ} (A : AdjacencyMatrix n) (cert : Fin n → Bool)
    (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => cert i = true ∧ closedBit A i j = true

/-- Check that each vertex belongs to at most one selected closed neighborhood. -/
def packingCheck {n : ℕ} (A : AdjacencyMatrix n) (cert : Fin n → Bool) : Bool :=
  decide (∀ j : Fin n, (selectedNeighbors A cert j).card ≤ 1)

theorem packingCheck_iff {n : ℕ} (A : AdjacencyMatrix n) (cert : Fin n → Bool) :
    packingCheck A cert = true ↔ IsTwoPacking A.graph (certificateSet cert) := by
  simp only [packingCheck, decide_eq_true_eq, Finset.card_le_one, selectedNeighbors,
    Finset.mem_filter, Finset.mem_univ, true_and, closedBit_iff, IsTwoPacking,
    mem_certificateSet, Finset.disjoint_left]
  constructor
  · intro h i hi k hk hik j hji hjk
    exact hik (h j i ⟨hi, hji⟩ k ⟨hk, hjk⟩)
  · intro h j i hi k hk
    by_contra hik
    exact h hi.1 hk.1 hik hi.2 hk.2

def certificateWeight {n : ℕ} (A : AdjacencyMatrix n) (cert : Fin n → Bool) : ℕ :=
  ∑ i ∈ certificateSet cert, (Finset.univ.filter fun j => closedBit A i j = true).card

theorem certificateWeight_eq {n : ℕ} (A : AdjacencyMatrix n) (cert : Fin n → Bool) :
    certificateWeight A cert = packingWeight A.graph (certificateSet cert) := by
  unfold certificateWeight packingWeight
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext j
  simp

/-- A positive denominator and the squared integer comparison suffice. -/
def verify {n : ℕ} (a d : ℕ) (A : AdjacencyMatrix n) (cert : Fin n → Bool) : Bool :=
  decide (0 < d) && packingCheck A cert &&
    decide (a ^ 2 * n ≤ d ^ 2 * (certificateWeight A cert) ^ 2)

theorem verify_iff {n : ℕ} (a d : ℕ) (hd : 0 < d)
    (A : AdjacencyMatrix n) (cert : Fin n → Bool) :
    verify a d A cert = true ↔ IsTwoPacking A.graph (certificateSet cert) ∧
      targetThreshold ((a : ℚ) / d) n ≤ (packingWeight A.graph (certificateSet cert) : ℝ) := by
  simp [verify, hd, packingCheck_iff, certificateWeight_eq,
    threshold_le_iff_integer _ _ _ _ hd]

theorem exists_certificate_iff {n : ℕ} (a d : ℕ) (hd : 0 < d) (A : AdjacencyMatrix n) :
    (∃ cert : Fin n → Bool, verify a d A cert = true) ↔
      targetThreshold ((a : ℚ) / d) n ≤ (packingValue A.graph : ℝ) := by
  constructor
  · rintro ⟨cert, hc⟩
    obtain ⟨hp, hw⟩ := (verify_iff a d hd A cert).mp hc
    exact hw.trans (by exact_mod_cast packingWeight_le_value hp)
  · intro h
    obtain ⟨S, hS, hw⟩ := exists_maximizing_packing A.graph
    refine ⟨fun i => decide (i ∈ S), (verify_iff a d hd A _).mpr ?_⟩
    simpa [hw] using And.intro hS h

def verifyWord (a d : ℕ) (word cert : List Bool) : Bool :=
  match AdjacencyMatrix.decode word with
  | none => false
  | some ⟨n, A⟩ =>
      if h : cert.length = n then
        verify a d A (fun i => cert[i.val]'(h.symm ▸ i.isLt))
      else false

theorem verifyWord_encode_iff {n : ℕ} (a d : ℕ) (A : AdjacencyMatrix n)
    (cert : Fin n → Bool) : verifyWord a d A.encode (List.ofFn cert) = verify a d A cert := by
  simp [verifyWord]

/-- The squared-threshold decision language on valid adjacency words. -/
def thresholdLanguage (a d : ℕ) (word : List Bool) : Prop :=
  ∃ (n : ℕ) (A : AdjacencyMatrix n), AdjacencyMatrix.decode word = some ⟨n, A⟩ ∧
    0 < d ∧ targetThreshold ((a : ℚ) / d) n ≤ (packingValue A.graph : ℝ)

theorem thresholdLanguage_encode_iff {n : ℕ} (a d : ℕ) (hd : 0 < d)
    (A : AdjacencyMatrix n) : thresholdLanguage a d A.encode ↔
      targetThreshold ((a : ℚ) / d) n ≤ (packingValue A.graph : ℝ) := by
  constructor
  · rintro ⟨k, B, h, _, hB⟩
    rw [AdjacencyMatrix.decode_encode] at h
    injection h with h
    cases h
    exact hB
  · exact fun h => ⟨n, A, AdjacencyMatrix.decode_encode A, hd, h⟩

theorem verifyWord_accepted_length (a d : ℕ) (word cert : List Bool)
    (h : verifyWord a d word cert = true) : cert.length ≤ word.length := by
  unfold verifyWord at h
  split at h
  next => simp at h
  next n A hdecode =>
    split at h
    next hlen =>
      rw [hlen, ← AdjacencyMatrix.encode_of_decode hdecode, AdjacencyMatrix.encode_length]
      omega
    next => simp at h

theorem verifyWord_sound_and_complete (a d : ℕ) (word : List Bool) :
    thresholdLanguage a d word ↔
      ∃ cert : List Bool, cert.length ≤ word.length ∧ verifyWord a d word cert = true := by
  constructor
  · rintro ⟨n, A, hdecode, hd, hthreshold⟩
    obtain ⟨cert, hcert⟩ := (exists_certificate_iff a d hd A).mpr hthreshold
    rw [← AdjacencyMatrix.encode_of_decode hdecode]
    refine ⟨List.ofFn cert, ?_, ?_⟩
    · simp only [List.length_ofFn, AdjacencyMatrix.encode_length]
      omega
    · rwa [verifyWord_encode_iff]
  · rintro ⟨cert, _, h⟩
    unfold verifyWord at h
    split at h
    next => simp at h
    next n A hdecode =>
      split at h
      next hlen =>
        have hd : 0 < d := by
          unfold verify at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.1.1
        exact ⟨n, A, hdecode, hd, (exists_certificate_iff a d hd A).mp ⟨_, h⟩⟩
      next => simp at h

theorem sourceLanguage_encode_iff {n : ℕ} (A : AdjacencyMatrix n) :
    thresholdLanguage 4 1 A.encode ↔ 16 * n ≤ packingValue A.graph ^ 2 := by
  rw [thresholdLanguage_encode_iff 4 1 (by decide) A,
    threshold_le_iff_integer 4 1 n (packingValue A.graph) (by decide)]
  norm_num

end GraphDomination45946
