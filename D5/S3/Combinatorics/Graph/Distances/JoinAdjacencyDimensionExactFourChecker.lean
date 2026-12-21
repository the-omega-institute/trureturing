/- GID: D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourChecker
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourChecker
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourSmall.card_le_seven_of_generator; instance=D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourSmall.card_le_seven_of_generator
   digest: Triangular codes and a separated-mask search certify bounds on the number of outside vertices. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFourMasks

/-! # Finite checker for four-adjacency generators

The strict upper triangle enumerates loopless symmetric basis rows. For each
array, the checker tests basis pairs, filters eligible outside masks, and
checks whether enough of those masks are pairwise separated.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour

/-- Number of strict upper triangular entries in a square matrix. -/
def edgeCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => edgeCount n + n

private theorem edgeCount_mono : Monotone edgeCount :=
  monotone_nat_of_le_succ fun n => Nat.le_add_right (edgeCount n) n

private theorem edgeIndex_lt {t i j : ℕ} (hij : i < j) (hj : j < t) :
    edgeCount j + i < edgeCount t :=
  (Nat.add_lt_add_left hij _).trans_le (edgeCount_mono (Nat.succ_le_of_lt hj))

private theorem edgeIndex_inj {i j k l : ℕ} (hij : i < j) (hkl : k < l)
    (h : edgeCount j + i = edgeCount l + k) : i = k ∧ j = l := by
  have hjl : j = l := by
    rcases lt_trichotomy j l with hlt | heq | hgt
    · have hbound := edgeIndex_lt hij hlt
      omega
    · exact heq
    · have hbound := edgeIndex_lt hkl hgt
      omega
  subst l
  exact ⟨Nat.add_left_cancel h, rfl⟩

/-- Expand the strict upper triangle of a loopless symmetric adjacency array. -/
def rowsOfCode {t : ℕ} (code : Mask (edgeCount t)) (i : Fin t) : Mask t :=
  encode fun j =>
    if i < j then code.getLsbD (edgeCount j + i)
    else if j < i then code.getLsbD (edgeCount i + j)
    else false

theorem rowsOfCode_covers {t : ℕ} (A : Fin t → Mask t)
    (hd : ∀ i : Fin t, (A i).getLsbD i = false)
    (hs : ∀ i j : Fin t, (A i).getLsbD j = (A j).getLsbD i) :
    ∃ code : Mask (edgeCount t), rowsOfCode code = A := by
  classical
  let code : Mask (edgeCount t) := encode fun k =>
    decide (∃ i j : Fin t, i < j ∧ edgeCount j + i = k.val ∧ (A i).getLsbD j = true)
  have hbit (i j : Fin t) (hij : i < j) :
      code.getLsbD (edgeCount j + i) = (A i).getLsbD j := by
    let k : Fin (edgeCount t) := ⟨edgeCount j + i, edgeIndex_lt hij j.isLt⟩
    change code.getLsbD k = _
    apply Bool.eq_iff_iff.mpr
    simp only [code, encode_bit, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, hab, he, hb⟩
      obtain ⟨ha, hbb⟩ := edgeIndex_inj hab hij he
      rw [show a = i from Fin.ext ha, show b = j from Fin.ext hbb] at hb
      exact hb
    · intro h
      exact ⟨i, j, hij, rfl, h⟩
  refine ⟨code, ?_⟩
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let j : Fin t := ⟨k, hk⟩
  change (rowsOfCode code i).getLsbD j = (A i).getLsbD j
  simp only [rowsOfCode, encode_bit]
  rcases lt_trichotomy i j with hij | h | hji
  · simpa only [ite_eq_left hij] using hbit i j hij
  · subst i
    simpa only [lt_irrefl, ↓reduceIte] using (hd j).symm
  · simpa only [ite_eq_right (not_lt_of_gt hji), ite_eq_left hji, hs j i] using hbit j i hji

/-- Check all unordered pairs of basis vertices. -/
def basisOK {t : ℕ} (A : Fin t → Mask t) : Bool :=
  (List.finRange t).all fun i => (List.finRange t).all fun j =>
    if i < j then 4 ≤ weight (A i ^^^ A j ||| singleton i ||| singleton j) else true

private theorem basisPair_comm {t : ℕ} (A : Fin t → Mask t) (i j : Fin t) :
    A i ^^^ A j ||| singleton i ||| singleton j = A j ^^^ A i ||| singleton j ||| singleton i := by
  rw [BitVec.xor_comm, BitVec.or_assoc, BitVec.or_assoc, BitVec.or_comm (singleton i)]

theorem basisOK_iff {t : ℕ} (A : Fin t → Mask t) : basisOK A = true ↔ basisCompatible A := by
  simp only [basisOK, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simpa [hlt] using h i j
    · rw [basisPair_comm]
      simpa [hgt] using h j i
  · intro h i j
    split
    · rename_i hij
      simpa using h i j hij.ne
    · rfl

/-- Check a single outside mask against every basis row. -/
def maskOK {t : ℕ} (A : Fin t → Mask t) (b : Mask t) : Bool :=
  (List.finRange t).all fun i => 4 ≤ weight (A i ^^^ b ||| singleton i)

theorem maskOK_iff {t : ℕ} (A : Fin t → Mask t) (b : Mask t) :
    maskOK A b = true ↔ maskCompatible A b := by
  simp [maskOK, maskCompatible, List.all_eq_true]

def admissibleMasks {t : ℕ} (A : Fin t → Mask t) : List (Mask t) :=
  ((List.range (2 ^ t)).map (BitVec.ofNat t)).filter (maskOK A)

theorem mem_admissibleMasks {t : ℕ} (A : Fin t → Mask t) (b : Mask t) :
    b ∈ admissibleMasks A ↔ maskCompatible A b := by
  simp only [admissibleMasks, List.mem_filter, maskOK_iff, List.mem_map, List.mem_range]
  exact ⟨And.right, fun h => ⟨⟨b.toNat, b.isLt, by simp⟩, h⟩⟩

/-- Search for `k` mutually separated masks. Repeated choices fail the distance test. -/
def hasSeparated {t : ℕ} : ℕ → List (Mask t) → Bool
  | 0, _ => true
  | k + 1, candidates => candidates.any fun b =>
    hasSeparated k (candidates.filter fun c => 4 ≤ weight (b ^^^ c))

theorem hasSeparated_iff {t : ℕ} (k : ℕ) (candidates : List (Mask t)) :
    hasSeparated k candidates = true ↔
      ∃ chosen : List (Mask t), chosen.length = k ∧
        (∀ b ∈ chosen, b ∈ candidates) ∧ chosen.Pairwise separated := by
  induction k generalizing candidates with
  | zero => exact ⟨fun _ => ⟨[], rfl, by simp, .nil⟩, fun _ => rfl⟩
  | succ k ih =>
    rw [hasSeparated, List.any_eq_true]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨cs, hlen, hmem, hp⟩ := (ih _).mp h
      refine ⟨b :: cs, by simpa, ?_, .cons ?_ hp⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hb
        · exact (List.mem_filter.mp (hmem c hc)).1
      · intro c hc
        simpa [separated] using (List.mem_filter.mp (hmem c hc)).2
    · rintro ⟨cs, hlen, hmem, hp⟩
      cases cs with
      | nil => simp at hlen
      | cons b cs =>
        refine ⟨b, hmem b (by simp), (ih _).mpr ⟨cs, by simpa using hlen, ?_, hp.tail⟩⟩
        intro c hc
        exact List.mem_filter.mpr ⟨hmem c (List.mem_cons_of_mem _ hc),
          by simpa [separated] using (List.pairwise_cons.mp hp).1 c hc⟩

def violatesOutsideBound (t k code : ℕ) : Bool :=
  let A := rowsOfCode (BitVec.ofNat (edgeCount t) code)
  basisOK A && hasSeparated k (admissibleMasks A)

def checkRange (t k start length : ℕ) : Bool :=
  (List.range' start length).all fun code => !violatesOutsideBound t k code

theorem checkRange_sound {t k start length code : ℕ} (h : checkRange t k start length = true)
    (hlo : start ≤ code) (hhi : code < start + length) : violatesOutsideBound t k code = false := by
  have hc := List.all_eq_true.mp h code (List.mem_range'.mpr ⟨code - start, by omega, by omega⟩)
  simpa using hc

/-- Each outside vertex yields a distinct basis-coordinate mask. An injection
of `k` outside labels therefore produces a clique accepted by the checker. -/
theorem generator_excluded_by_check {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {S : Finset V} {t k : ℕ} (e : Fin t ≃ S)
    (hcheck : ∀ code < 2 ^ edgeCount t, violatesOutsideBound t k code = false)
    (f : Fin k ↪ {x : V // x ∉ S}) : ¬ Generator H 4 S := by
  intro hS
  obtain ⟨hbb, hbo, hoo⟩ := (generator_iff_masks H e).mp hS
  obtain ⟨code, hcode⟩ := rowsOfCode_covers (basisRows H e)
    (basisRows_loopless H e) (basisRows_symmetric H e)
  have hbad := hcheck code.toNat code.isLt
  change (basisOK (rowsOfCode (BitVec.ofNat (edgeCount t) code.toNat)) &&
    hasSeparated k (admissibleMasks (rowsOfCode (BitVec.ofNat (edgeCount t) code.toNat)))) = false at hbad
  rw [show BitVec.ofNat (edgeCount t) code.toNat = code by simp, hcode,
    (basisOK_iff _).mpr hbb] at hbad
  have hex : hasSeparated k (admissibleMasks (basisRows H e)) = true := by
    apply (hasSeparated_iff _ _).mpr
    let b (i : Fin k) := neighborMask H e (f i).val
    refine ⟨List.ofFn b, List.length_ofFn, ?_, ?_⟩
    · intro m hm
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      exact (mem_admissibleMasks _ _).mpr (hbo _ (f i).property)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      apply hoo _ _ (f _).property (f _).property
      intro he
      have hij' := f.injective (Subtype.ext he)
      exact (Nat.ne_of_lt hij) (congrArg Fin.val hij')
  rw [hex] at hbad
  contradiction

theorem card_outside_lt_of_check {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {S : Finset V} {t k : ℕ} (hcard : S.card = t)
    (hcheck : ∀ code < 2 ^ edgeCount t, violatesOutsideBound t k code = false)
    (hS : Generator H 4 S) : Fintype.card V - t < k := by
  by_contra! hge
  have hc : Fintype.card {x : V // x ∉ S} = Fintype.card V - t := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
  let f : Fin k ↪ {x : V // x ∉ S} :=
    (Fin.castLEEmb (hc.symm ▸ hge)).trans (Fintype.equivFin _).symm.toEmbedding
  exact generator_excluded_by_check H (S.equivFinOfCardEq hcard).symm hcheck f hS

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour
