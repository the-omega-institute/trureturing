/- GID: D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.result; instance=D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.hasSpanningFamily_eight; result=D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.result
   digest: Lin–Pierson Question 4.3.6 with checked spanning families in orders eight and nine. -/

module

public import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
public import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource.TwoBlockObstruction
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Sort
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.ZMod.Basic

/-! Fixed-source spanning certificates for a disjoint edge and complete bipartite graph. -/

@[expose] public section

namespace D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource

/-- The edge on vertices 0 and 1, disjoint from the complete bipartite
graph with sides 2 through 4 and 5 through 4 + t. -/
def bipartiteSource (t : ℕ) : LoopedGraph (Fin (5 + t)) where
  Adj x y :=
    (x.val = 0 ∧ y.val = 1) ∨ (y.val = 0 ∧ x.val = 1) ∨
    (2 ≤ x.val ∧ x.val < 5 ∧ 5 ≤ y.val) ∨
    (2 ≤ y.val ∧ y.val < 5 ∧ 5 ≤ x.val)
  symm := by
    intro x y h
    tauto

private def maskAdj {n : ℕ} (mask : ℕ) (x y : Fin n) : Bool :=
  let i := min x.val y.val
  let j := max x.val y.val
  mask.testBit (i + j * (j + 1) / 2)

private def maskTarget (n mask : ℕ) : LoopedGraph (Fin n) where
  Adj x y := maskAdj mask x y
  symm := by
    intro x y h
    simpa only [maskAdj, min_comm y.val x.val, max_comm y.val x.val] using h

private def prependChoices {α : Type*} (s : List α) (tail : α → List (List α)) :
    List (List α) :=
  s.flatMap fun x => (tail x).map (x :: ·)

private theorem mem_prependChoices {α : Type*} {s : List α} {tail : α → List (List α)}
    {x : α} {l : List α} : x :: l ∈ prependChoices s tail ↔ x ∈ s ∧ l ∈ tail x := by
  simp [prependChoices, List.mem_flatMap, List.mem_map, eq_comm]

private theorem nodup_prependChoices {α : Type*} {s : List α} {tail : α → List (List α)}
    (hs : s.Nodup) (ht : ∀ x ∈ s, (tail x).Nodup) : (prependChoices s tail).Nodup := by
  rw [prependChoices, List.nodup_flatMap]
  refine ⟨fun x hx => (ht x hx).map List.cons_injective, ?_⟩
  apply hs.imp
  intro x y hxy
  simp only [List.disjoint_left, List.mem_map]
  rintro l ⟨a, _, rfl⟩ ⟨b, _, h⟩
  exact hxy (List.cons.inj h).1.symm

private def words {α : Type*} (s : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => prependChoices s fun _ => words s k

private theorem words_nodup {α : Type*} {s : List α} (hs : s.Nodup) (k : ℕ) :
    (words s k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih => exact nodup_prependChoices hs fun _ _ => ih

private theorem mem_words_iff {α : Type*} {s l : List α} {k : ℕ} :
    l ∈ words s k ↔ l.length = k ∧ ∀ x ∈ l, x ∈ s := by
  induction k generalizing l with
  | zero => cases l <;> simp [words]
  | succ k ih =>
    cases l with
    | nil => simp [words, prependChoices]
    | cons x l => simp [words, mem_prependChoices, ih, and_left_comm]

private def homWords (t mask : ℕ) : List (List (Fin (5 + t))) :=
  let vertices := List.finRange (5 + t)
  prependChoices vertices fun a =>
  prependChoices (vertices.filter (maskAdj mask a)) fun _ =>
  prependChoices vertices fun c =>
  prependChoices vertices fun d =>
  prependChoices vertices fun e =>
  words (vertices.filter fun w => maskAdj mask c w && maskAdj mask d w && maskAdj mask e w) t

private theorem homWords_nodup (t mask : ℕ) : (homWords t mask).Nodup := by
  unfold homWords
  apply nodup_prependChoices (List.nodup_finRange _)
  intro _ _
  apply nodup_prependChoices ((List.nodup_finRange _).filter _)
  intro _ _
  apply nodup_prependChoices (List.nodup_finRange _)
  intro _ _
  apply nodup_prependChoices (List.nodup_finRange _)
  intro _ _
  apply nodup_prependChoices (List.nodup_finRange _)
  intro _ _
  exact words_nodup ((List.nodup_finRange _).filter _) _

private theorem homWords_length {t mask : ℕ} {l : List (Fin (5 + t))}
    (h : l ∈ homWords t mask) : l.length = 5 + t := by
  simp only [homWords, prependChoices, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a, _, _, ⟨b, _, _, ⟨c, _, _, ⟨d, _, _, ⟨e, _, rest, hr, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩ := h
  simp only [List.length_cons, (mem_words_iff.mp hr).1]
  omega

private theorem preserves_iff {t mask : ℕ} (f : Fin (5 + t) → Fin (5 + t)) :
    (∀ ⦃x y⦄, (bipartiteSource t).Adj x y → (maskTarget (5 + t) mask).Adj (f x) (f y)) ↔
    maskAdj mask (f (Fin.castAdd t (0 : Fin 5))) (f (Fin.castAdd t (1 : Fin 5))) ∧
    ∀ j : Fin t,
      maskAdj mask (f (Fin.castAdd t (2 : Fin 5))) (f (Fin.natAdd 5 j)) ∧
      maskAdj mask (f (Fin.castAdd t (3 : Fin 5))) (f (Fin.natAdd 5 j)) ∧
      maskAdj mask (f (Fin.castAdd t (4 : Fin 5))) (f (Fin.natAdd 5 j)) := by
  constructor
  · intro h
    exact ⟨h (by left; exact ⟨rfl, rfl⟩), fun j =>
      ⟨h (by right; right; left; simp),
       h (by right; right; left; simp),
       h (by right; right; left; simp)⟩⟩
  · rintro ⟨hEdge, hBipartite⟩
    have edge (x y : Fin (5 + t)) (hx : x.val = 0) (hy : y.val = 1) :
        (maskTarget (5 + t) mask).Adj (f x) (f y) := by
      have hx' : x = Fin.castAdd t (0 : Fin 5) := Fin.ext hx
      have hy' : y = Fin.castAdd t (1 : Fin 5) := Fin.ext hy
      rw [hx', hy']
      exact hEdge
    have bip (x y : Fin (5 + t)) (hx : 2 ≤ x.val) (hx' : x.val < 5) (hy : 5 ≤ y.val) :
        (maskTarget (5 + t) mask).Adj (f x) (f y) := by
      let j : Fin t := ⟨y.val - 5, by have := y.isLt; omega⟩
      have hy' : Fin.natAdd 5 j = y := Fin.ext (by simp [j]; omega)
      have h := hBipartite j
      rw [hy'] at h
      have cases : x.val = 2 ∨ x.val = 3 ∨ x.val = 4 := by omega
      rcases cases with h₂ | h₃ | h₄
      · rw [show x = Fin.castAdd t (2 : Fin 5) from Fin.ext h₂]
        exact h.1
      · rw [show x = Fin.castAdd t (3 : Fin 5) from Fin.ext h₃]
        exact h.2.1
      · rw [show x = Fin.castAdd t (4 : Fin 5) from Fin.ext h₄]
        exact h.2.2
    intro x y h
    rcases h with h | h | h | h
    · exact edge x y h.1 h.2
    · exact (maskTarget _ _).symm (edge y x h.1 h.2)
    · exact bip x y h.1 h.2.1 h.2.2
    · exact (maskTarget _ _).symm (bip y x h.1 h.2.1 h.2.2)

private theorem ofFn_mem_homWords_iff {t mask : ℕ} (f : Fin (5 + t) → Fin (5 + t)) :
    List.ofFn f ∈ homWords t mask ↔
    ∀ ⦃x y⦄, (bipartiteSource t).Adj x y → (maskTarget (5 + t) mask).Adj (f x) (f y) := by
  rw [preserves_iff, List.ofFn_add]
  have hprefix : List.ofFn (fun i : Fin 5 => f (i.castLE (Nat.le_add_right 5 t))) =
      [f (Fin.castAdd t (0 : Fin 5)), f (Fin.castAdd t (1 : Fin 5)),
       f (Fin.castAdd t (2 : Fin 5)), f (Fin.castAdd t (3 : Fin 5)),
       f (Fin.castAdd t (4 : Fin 5))] := rfl
  simp only [hprefix, List.cons_append, List.nil_append, homWords, mem_prependChoices,
    List.mem_filter, List.mem_finRange, true_and, mem_words_iff, List.length_ofFn,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, Bool.and_eq_true, and_assoc]

private def positiveCounts {n : ℕ} (word : List (Fin n)) : List ℕ :=
  ((List.finRange n).map fun v => word.count v).filter (· != 0)

private def insertPart (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: bs => if b ≤ a then a :: b :: bs else b :: insertPart a bs

private theorem insertPart_eq (a : ℕ) (parts : List ℕ) :
    insertPart a parts = List.orderedInsert (· ≥ ·) a parts := by
  induction parts with
  | nil => simp [insertPart]
  | cons b bs ih => simp [insertPart, ih]

private def sortParts : List ℕ → List ℕ
  | [] => []
  | a :: as => insertPart a (sortParts as)

private theorem sortParts_eq (parts : List ℕ) :
    sortParts parts = parts.insertionSort (· ≥ ·) := by
  induction parts with
  | nil => simp [sortParts]
  | cons a as ih => simp [sortParts, ih, insertPart_eq]

private def profile {n : ℕ} (word : List (Fin n)) : List ℕ :=
  sortParts (positiveCounts word)

private theorem count_ofFn_eq_card {m n : ℕ} (f : Fin m → Fin n) (v : Fin n) :
    (List.ofFn f).count v = Nat.card {x // f x = v} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, List.ofFn_eq_map,
    List.count_eq_length_filter, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext x
  simp

open PointDeterminingBlowup in
private theorem profile_coe {m n : ℕ} (f : Fin m → Fin n) :
    (profile (List.ofFn f) : Multiset ℕ) = fiberSizes f := by
  classical
  rw [profile, sortParts_eq, Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ _)]
  let a (v : Fin n) := Nat.card {x // f x = v}
  have hmem (v : Fin n) : a v ≠ 0 ↔ v ∈ Set.range f := by
    rw [← Nat.pos_iff_ne_zero, Nat.card_pos_iff]
    exact ⟨fun h => let ⟨⟨x, hx⟩⟩ := h.1; ⟨x, hx⟩,
      fun ⟨x, hx⟩ => ⟨⟨⟨x, hx⟩⟩, inferInstance⟩⟩
  simp only [positiveCounts, count_ofFn_eq_card]
  change (((List.finRange n : List (Fin n)) : Multiset (Fin n)).map a).filter
    (fun v => v ≠ 0) = _
  rw [← Finset.val_univ_fin, Multiset.filter_map]
  change ((Finset.univ : Finset (Fin n)).val.filter (fun v => a v ≠ 0)).map a = _
  rw [show (Finset.univ : Finset (Fin n)).val.filter (fun v => a v ≠ 0) =
      (Finset.univ.filter (· ∈ Set.range f)).val from by
        simp only [Finset.filter_val]
        apply Multiset.filter_congr
        intro v _
        exact hmem v]
  let _ := Fintype.ofFinite (Set.range f)
  exact (Finset.univ_val_map_subtype_restrict a (· ∈ Set.range f)).symm

private theorem profile_eq_iff {m n : ℕ} (f : Fin m → Fin n) {parts : List ℕ}
    (hparts : parts.Pairwise (· ≥ ·)) :
    profile (List.ofFn f) = parts ↔
      PointDeterminingBlowup.fiberSizes f = (parts : Multiset ℕ) := by
  rw [← profile_coe]
  refine ⟨fun h => congrArg ((↑) : List ℕ → Multiset ℕ) h, fun h => ?_⟩
  apply (Multiset.coe_eq_coe.mp h).eq_of_pairwise' (r := (· ≥ ·)) _ hparts
  rw [profile, sortParts_eq]
  exact List.pairwise_insertionSort _ _

private def listPartition (n : ℕ) (parts : List ℕ) (hsum : parts.sum = n) : n.Partition :=
  Nat.Partition.ofSums n parts hsum

private theorem listPartition_parts {n : ℕ} {parts : List ℕ} {hsum : parts.sum = n}
    (hpos : ∀ a ∈ parts, 0 < a) : (listPartition n parts hsum).parts = parts := by
  change Multiset.filter (· ≠ 0) (parts : Multiset ℕ) = _
  exact Multiset.filter_eq_self.mpr fun a ha => (hpos a (by simpa using ha)).ne'

private def countRow {n : ℕ} (profiles : List (List ℕ)) (ws : List (List (Fin n))) :
    List ℕ :=
  ws.foldl (fun counts word =>
    let shape := profile word
    (profiles.zip counts).map fun (p, c) => c + if shape == p then 1 else 0)
    (profiles.map fun _ => 0)

private theorem countRow_eq {n : ℕ} (profiles : List (List ℕ)) (ws : List (List (Fin n))) :
    countRow profiles ws = profiles.map (fun p => ws.countP (fun w => profile w == p)) := by
  have step (xs : List (List ℕ)) (w : List (Fin n)) (g : List ℕ → ℕ) :
      (xs.zip (xs.map g)).map (fun (p, c) => c + if profile w == p then 1 else 0) =
      xs.map (fun p => g p + if profile w == p then 1 else 0) := by
    induction xs with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, List.zip_cons_cons, ih]
  have go (xs : List (List (Fin n))) (g : List ℕ → ℕ) :
      xs.foldl (fun counts word =>
        (profiles.zip counts).map fun (p, c) => c + if profile word == p then 1 else 0)
        (profiles.map g) =
      profiles.map (fun p => g p + xs.countP (fun w => profile w == p)) := by
    induction xs generalizing g with
    | nil => simp
    | cons w ws ih =>
      rw [List.foldl_cons, step, ih]
      congr 1
      funext p
      by_cases h : (profile w == p) = true
      · simp [h]; omega
      · simp [h]
  rw [countRow, go]
  simp

open PointDeterminingBlowup in
private theorem fiberRow_eq_countP (t mask : ℕ) (parts : List ℕ) (hsum : parts.sum = 5 + t)
    (hpos : ∀ a ∈ parts, 0 < a) (hsorted : parts.Pairwise (· ≥ ·)) :
    fiberRow (bipartiteSource t) (maskTarget (5 + t) mask) (listPartition _ parts hsum) =
      ((homWords t mask).countP (fun w => profile w == parts) : ℚ) := by
  classical
  let goodWords := (homWords t mask).filter (fun w => profile w == parts)
  have goodLength (l : {l // l ∈ goodWords}) : l.val.length = 5 + t :=
    homWords_length (List.mem_filter.mp l.2).1
  let fromWord (l : {l // l ∈ goodWords}) (i : Fin (5 + t)) :=
    l.val.get (i.cast (goodLength l).symm)
  have recover (l : {l // l ∈ goodWords}) : List.ofFn (fromWord l) = l.val := by
    apply List.ext_getElem
    · simpa using (goodLength l).symm
    · simp [fromWord, List.get_eq_getElem]
  have toWord (f : Fin (5 + t) → Fin (5 + t)) :
      List.ofFn f ∈ goodWords ↔
        (∀ ⦃x y⦄, (bipartiteSource t).Adj x y →
          (maskTarget (5 + t) mask).Adj (f x) (f y)) ∧
        fiberSizes f = (listPartition _ parts hsum).parts := by
    rw [List.mem_filter, ofFn_mem_homWords_iff, beq_iff_eq, profile_eq_iff f hsorted,
      listPartition_parts hpos]
  unfold fiberRow
  apply congrArg (fun n : ℕ => (n : ℚ))
  calc
    _ = Nat.card {l // l ∈ goodWords} := Nat.card_congr
      { toFun := fun f => ⟨List.ofFn f.val, (toWord f.val).mpr f.2⟩
        invFun := fun l => ⟨fromWord l, (toWord (fromWord l)).mp ((recover l).symm ▸ l.2)⟩
        left_inv := by
          intro f
          apply Subtype.ext
          funext i
          simp [fromWord, List.get_eq_getElem]
        right_inv := fun l => Subtype.ext (recover l) }
    _ = goodWords.length := by
      let e : {l // l ∈ goodWords} ≃ ↥goodWords.toFinset :=
        Equiv.subtypeEquivRight fun l => by simp
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
        List.toFinset_card_of_nodup ((homWords_nodup _ _).filter _)]
    _ = _ := List.countP_eq_length_filter.symm

private def tableEntry (table : List (List ℕ)) (i j : ℕ) : ℕ :=
  (table.getD i []).getD j 0

private def checksInverse (k : ℕ) (rows inverse : List (List ℕ)) : Bool :=
  (List.finRange k).all fun i =>
    (List.finRange k).all fun j =>
      ((List.ofFn fun l : Fin k =>
        tableEntry inverse i l * tableEntry rows l j).sum % 101) ==
        (if i = j then 1 else 0)

private theorem det_ne_zero_of_checksInverse (k : ℕ) (rows inverse : List (List ℕ))
    (h : checksInverse k rows inverse = true) :
    (Matrix.of (fun i j : Fin k => (tableEntry rows i j : ℚ))).det ≠ 0 := by
  let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => (tableEntry rows i j : ℤ)
  let B : Matrix (Fin k) (Fin k) (ZMod 101) :=
    Matrix.of fun i j => (tableEntry inverse i j : ZMod 101)
  let r : ℤ →+* ZMod 101 := Int.castRingHom _
  have mul_eq_one : B * A.map r = 1 := by
    ext i j
    have hij := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j
      (List.mem_finRange j)
    rw [beq_iff_eq, List.sum_ofFn] at hij
    have hc := congrArg (fun x : ℕ => (x : ZMod 101)) hij
    rw [ZMod.natCast_mod, Nat.cast_sum] at hc
    simpa [B, A, r, Matrix.mul_apply, Matrix.one_apply, apply_ite] using hc
  have hmod : (A.map r).det ≠ 0 := by
    intro hz
    have hd := congrArg Matrix.det mul_eq_one
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at hd
    exact (by decide : (0 : ZMod 101) ≠ 1) hd
  have hInt : A.det ≠ 0 := fun hzero => hmod (by
    change (r.mapMatrix A).det = 0
    rw [← RingHom.map_det, hzero, map_zero])
  change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  exact fun hz => hInt (Int.cast_eq_zero.mp hz)

/-! The tabulated certificates. -/

private def parts8 : List (List ℕ) := [
  [8],
  [7, 1],
  [6, 2],
  [6, 1, 1],
  [5, 3],
  [5, 2, 1],
  [5, 1, 1, 1],
  [4, 4],
  [4, 3, 1],
  [4, 2, 2],
  [4, 2, 1, 1],
  [4, 1, 1, 1, 1],
  [3, 3, 2],
  [3, 3, 1, 1],
  [3, 2, 2, 1],
  [3, 2, 1, 1, 1],
  [3, 1, 1, 1, 1, 1],
  [2, 2, 2, 2],
  [2, 2, 2, 1, 1],
  [2, 2, 1, 1, 1, 1],
  [2, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 1]]

private def masks8 : List ℕ :=
  [1, 2, 5, 17, 3, 10, 258, 7, 21, 19, 145, 4354, 26, 290, 74, 4386, 135426, 338, 6529,
    405506, 25571330, 7575830530]

private def rows8 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 8, 18, 0, 14, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 8, 32, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 16, 56, 0, 112, 0, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 8, 20, 2, 14, 6, 0, 4, 0, 6, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 8, 18, 2, 14, 12, 0, 8, 50, 24, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 4, 0, 0, 0, 8, 32, 24, 0, 0, 4, 0, 12, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 32, 24, 0, 0, 0, 16, 0, 24, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 96, 72, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 8, 18, 2, 14, 0, 12, 8, 0, 0, 12, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 96, 72, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 16, 36, 38, 28, 84, 24, 12, 32, 24, 24, 24, 2, 16, 0, 24, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 16, 96, 72, 144, 0, 0, 24, 0, 72, 24, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 16, 128, 96, 0, 0, 0, 256, 384, 0, 0, 144, 0, 0, 0, 0],
  [1, 0, 0, 8, 0, 0, 0, 16, 128, 96, 0, 0, 8, 256, 432, 0, 0, 144, 72, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 20, 128, 96, 0, 0, 0, 288, 384, 96, 0, 144, 0, 144, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 28, 288, 216, 288, 0, 0, 816, 1152, 1368, 48, 432, 864, 432, 144, 0],
  [0, 0, 0, 0, 0, 0, 0, 40, 576, 432, 864, 0, 0, 2376, 3456, 7344, 144, 1296, 5184, 6480, 864, 144]]

private def inverse8 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [48, 77, 58, 0, 17, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [100, 0, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [50, 71, 0, 51, 0, 80, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [82, 93, 60, 0, 12, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [22, 71, 92, 88, 88, 20, 0, 0, 9, 4, 0, 0, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [59, 78, 0, 42, 42, 40, 42, 0, 0, 0, 0, 0, 0, 59, 54, 0, 0, 0, 0, 0, 0, 0],
  [0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [92, 72, 6, 3, 3, 75, 0, 0, 95, 3, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [12, 47, 93, 97, 97, 81, 0, 0, 8, 97, 0, 0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 40, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0],
  [50, 70, 82, 49, 96, 12, 59, 0, 19, 87, 0, 21, 58, 42, 0, 80, 0, 0, 0, 0, 0, 0],
  [0, 80, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 25, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [59, 17, 0, 84, 0, 42, 0, 0, 0, 0, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 38, 0, 0, 0, 21, 42, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 84, 0, 0, 0, 38, 38, 0, 0, 0, 0, 63, 0, 0, 21, 0, 80, 0, 0, 0, 0, 0],
  [11, 87, 0, 79, 0, 3, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0],
  [7, 28, 0, 73, 0, 73, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 7, 94, 0, 0, 0],
  [0, 68, 0, 0, 0, 87, 87, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 54, 0, 47, 0, 0],
  [59, 80, 0, 67, 0, 0, 89, 0, 0, 0, 34, 86, 0, 0, 0, 0, 7, 59, 42, 61, 47, 0],
  [0, 30, 0, 0, 0, 100, 18, 0, 0, 0, 0, 64, 0, 0, 0, 0, 80, 76, 0, 44, 21, 47]]

private theorem inverse8_checked : checksInverse 22 rows8 inverse8 = true := by
  decide +kernel

private def parts9 : List (List ℕ) := [
  [9],
  [8, 1],
  [7, 2],
  [7, 1, 1],
  [6, 3],
  [6, 2, 1],
  [6, 1, 1, 1],
  [5, 4],
  [5, 3, 1],
  [5, 2, 2],
  [5, 2, 1, 1],
  [5, 1, 1, 1, 1],
  [4, 4, 1],
  [4, 3, 2],
  [4, 3, 1, 1],
  [4, 2, 2, 1],
  [4, 2, 1, 1, 1],
  [4, 1, 1, 1, 1, 1],
  [3, 3, 3],
  [3, 3, 2, 1],
  [3, 3, 1, 1, 1],
  [3, 2, 2, 2],
  [3, 2, 2, 1, 1],
  [3, 2, 1, 1, 1, 1],
  [3, 1, 1, 1, 1, 1, 1],
  [2, 2, 2, 2, 1],
  [2, 2, 2, 1, 1, 1],
  [2, 2, 1, 1, 1, 1, 1],
  [2, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 1, 1]]

private def masks9 : List ℕ :=
  [1, 2, 5, 17, 3, 10, 258, 7, 21, 19, 145, 4354, 26, 11, 290, 266, 2193, 135426, 53, 74,
    4386, 149, 4362, 405506, 8524034, 6529, 67729, 25571330, 3246796802, 1931721179138]

private def rows9 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 9, 23, 0, 23, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 8, 16, 12, 0, 0, 20, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 18, 72, 0, 168, 0, 0, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 9, 25, 2, 23, 7, 0, 13, 0, 9, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 9, 23, 2, 23, 14, 0, 17, 38, 12, 0, 0, 31, 51, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 4, 0, 0, 0, 8, 16, 12, 0, 0, 20, 44, 0, 6, 0, 0, 0, 8, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 16, 12, 0, 0, 20, 40, 16, 0, 12, 0, 0, 0, 16, 0, 12, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 48, 36, 0, 0, 60, 204, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 18, 46, 46, 46, 138, 0, 26, 88, 66, 0, 0, 20, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 9, 23, 2, 23, 0, 14, 17, 0, 0, 18, 0, 0, 2, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 32, 24, 0, 0, 40, 80, 36, 12, 0, 0, 0, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 6, 0, 0, 0, 12, 48, 36, 72, 0, 60, 126, 120, 198, 6, 0, 0, 24, 0, 18, 36, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 16, 48, 36, 72, 0, 60, 120, 144, 180, 36, 12, 0, 0, 48, 0, 36, 72, 0, 0, 0, 0, 0, 0],
  [3, 18, 76, 2, 168, 14, 0, 252, 0, 42, 0, 0, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 48, 36, 72, 0, 60, 120, 120, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 18, 46, 48, 46, 138, 28, 30, 88, 66, 36, 36, 20, 42, 32, 0, 60, 0, 0, 0, 16, 0, 12, 0, 0, 0, 0, 0, 0, 0],
  [2, 18, 48, 50, 46, 152, 0, 26, 88, 84, 18, 0, 20, 52, 0, 30, 0, 0, 0, 8, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 16, 64, 48, 72, 0, 80, 160, 192, 204, 24, 0, 0, 80, 40, 0, 60, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 20, 64, 48, 0, 0, 80, 160, 352, 240, 48, 0, 0, 640, 64, 480, 48, 192, 0, 0, 144, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 20, 96, 72, 288, 48, 120, 240, 512, 720, 552, 48, 0, 0, 96, 0, 72, 288, 48, 0, 0, 0, 0, 0],
  [1, 0, 0, 8, 0, 0, 0, 16, 64, 48, 0, 0, 80, 168, 320, 264, 0, 0, 0, 672, 0, 504, 96, 0, 0, 72, 0, 0, 0, 0],
  [1, 0, 0, 8, 0, 0, 0, 16, 96, 72, 288, 48, 120, 248, 480, 756, 504, 0, 0, 48, 0, 36, 144, 24, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 28, 144, 108, 144, 0, 180, 360, 1248, 1080, 828, 24, 0, 1920, 1104, 1440, 3708, 720, 96, 1080, 432, 504, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 36, 256, 192, 576, 96, 320, 640, 2944, 2880, 4032, 576, 0, 3840, 4096, 2880, 14592, 6528, 480, 4320, 3744, 2016, 288, 0],
  [0, 0, 0, 0, 0, 0, 0, 52, 480, 360, 1152, 144, 600, 1200, 7776, 7200, 14760, 1632, 0, 11520, 17760, 8640, 65160, 53568, 4752, 19440, 63072, 30672, 4320, 288]]

private def inverse9 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [26, 16, 15, 0, 57, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [100, 0, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [66, 99, 16, 6, 71, 74, 0, 75, 33, 75, 0, 0, 59, 62, 0, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [83, 43, 9, 0, 48, 0, 0, 77, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [59, 24, 73, 52, 61, 93, 0, 85, 97, 11, 0, 0, 10, 67, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [55, 26, 5, 46, 46, 7, 82, 0, 91, 0, 96, 0, 0, 96, 65, 0, 0, 0, 0, 33, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [35, 9, 92, 85, 4, 86, 0, 41, 91, 5, 0, 0, 78, 51, 0, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [40, 93, 40, 18, 85, 84, 0, 57, 74, 36, 0, 0, 97, 54, 0, 0, 0, 0, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [19, 81, 41, 82, 82, 17, 82, 0, 19, 0, 60, 0, 0, 60, 0, 0, 0, 0, 0, 8, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0],
  [9, 78, 0, 1, 73, 69, 43, 0, 0, 0, 86, 29, 0, 14, 28, 12, 5, 0, 0, 1, 87, 0, 95, 0, 0, 0, 0, 0, 0, 0],
  [81, 45, 96, 13, 7, 44, 0, 83, 70, 84, 0, 0, 58, 71, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [85, 52, 85, 45, 30, 27, 0, 26, 68, 26, 0, 0, 42, 39, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 25, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [53, 57, 24, 48, 48, 42, 90, 0, 53, 0, 77, 0, 0, 77, 0, 0, 0, 0, 0, 95, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0],
  [29, 74, 0, 14, 0, 64, 73, 0, 0, 0, 87, 14, 0, 0, 0, 92, 72, 0, 0, 75, 0, 0, 55, 0, 0, 0, 0, 0, 0, 0],
  [78, 86, 0, 77, 68, 100, 60, 0, 0, 0, 7, 33, 0, 67, 33, 74, 15, 59, 0, 65, 34, 0, 64, 0, 0, 0, 25, 0, 0, 0],
  [71, 5, 71, 97, 31, 80, 0, 74, 77, 74, 0, 0, 90, 10, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [75, 69, 13, 26, 26, 53, 60, 0, 75, 0, 88, 0, 0, 88, 0, 48, 0, 0, 0, 22, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0],
  [85, 55, 0, 48, 0, 23, 30, 0, 0, 0, 53, 86, 0, 0, 0, 94, 16, 0, 0, 31, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0],
  [66, 87, 26, 18, 52, 5, 32, 0, 49, 0, 92, 0, 0, 75, 0, 37, 0, 0, 0, 44, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0],
  [26, 97, 0, 23, 0, 82, 72, 0, 0, 0, 78, 65, 0, 0, 0, 52, 75, 0, 0, 52, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0],
  [88, 81, 0, 4, 56, 97, 70, 0, 0, 0, 83, 66, 0, 73, 45, 55, 48, 0, 0, 13, 28, 0, 23, 0, 0, 0, 80, 0, 0, 0],
  [4, 30, 0, 61, 28, 99, 77, 0, 0, 0, 54, 71, 0, 87, 73, 78, 83, 42, 0, 57, 14, 0, 62, 0, 40, 0, 0, 0, 0, 0],
  [2, 82, 80, 25, 59, 43, 80, 0, 42, 0, 0, 48, 0, 21, 0, 99, 1, 0, 0, 79, 0, 80, 1, 0, 0, 94, 0, 0, 0, 0],
  [49, 18, 40, 87, 39, 31, 48, 0, 21, 0, 62, 27, 0, 31, 41, 95, 37, 0, 0, 40, 30, 40, 3, 47, 0, 0, 28, 0, 0, 0],
  [58, 6, 45, 15, 51, 53, 58, 0, 11, 0, 49, 73, 0, 25, 39, 53, 20, 95, 0, 71, 31, 45, 24, 3, 2, 15, 0, 100, 0, 0],
  [68, 37, 4, 46, 11, 95, 91, 0, 93, 0, 5, 17, 0, 45, 98, 30, 17, 56, 0, 83, 52, 4, 86, 75, 54, 0, 62, 7, 74, 0],
  [58, 67, 83, 56, 1, 6, 37, 0, 36, 0, 57, 44, 0, 50, 64, 71, 95, 51, 0, 4, 69, 83, 15, 29, 34, 87, 69, 52, 1, 74]]

private theorem inverse9_checked : checksInverse 30 rows9 inverse9 = true := by
  decide +kernel

private def boundedParts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | fuel + 1, n, bound =>
    if n = 0 then [[]] else
      prependChoices (List.range' 1 (min n bound)).reverse fun x =>
        boundedParts fuel (n - x) x

private theorem mem_boundedParts {parts : List ℕ} (n bound fuel : ℕ)
    (hs : parts.sum = n) (hpos : ∀ x ∈ parts, 0 < x)
    (hsorted : parts.Pairwise (· ≥ ·)) (hbound : ∀ x ∈ parts, x ≤ bound)
    (hfuel : parts.length ≤ fuel) : parts ∈ boundedParts fuel n bound := by
  induction fuel generalizing parts n bound with
  | zero =>
    have hm : parts = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst parts
    simp_all [boundedParts]
  | succ fuel ih =>
    cases parts with
    | nil => simp_all [boundedParts]
    | cons x xs =>
      have hx : 0 < x := hpos x (by simp)
      have hxb := hbound x (by simp)
      simp only [List.sum_cons] at hs
      simp only [boundedParts, show n ≠ 0 by omega, ite_false, mem_prependChoices,
        List.mem_reverse, List.mem_range'_1, Nat.min_def]
      have hxn : x ≤ n := by omega
      refine ⟨by split <;> omega, ?_⟩
      have hp := List.pairwise_cons.mp hsorted
      exact ih (n - x) x (by omega) (fun a ha => hpos a (by simp [ha])) hp.2 hp.1
        (by simpa using hfuel)

private theorem sortedPartition_mem {n : ℕ} (p : n.Partition) :
    p.parts.sort (· ≥ ·) ∈ boundedParts n n n := by
  have hs := Multiset.pairwise_sort (s := p.parts) (· ≥ ·)
  have hn : (p.parts.sort (· ≥ ·)).sum = n := by
    change ((p.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ).sum = n
    rw [Multiset.sort_eq, p.parts_sum]
  have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun x hx => p.parts_pos (by simpa using hx)
  apply mem_boundedParts n n n hn hp hs
  · exact fun x hx => p.le_of_mem_parts (by simpa using hx)
  · exact (List.length_le_sum_of_one_le _ (fun x hx => hp x hx)).trans_eq hn

private abbrev partsAt {k : ℕ} (parts : List (List ℕ)) (hlen : parts.length = k)
    (i : Fin k) : List ℕ :=
  parts.get (i.cast hlen.symm)

private noncomputable def partitionOrder {n k : ℕ} (parts : List (List ℕ))
    (hlen : parts.length = k) (hnd : parts.Nodup)
    (hsum : ∀ p ∈ parts, p.sum = n) (hpos : ∀ p ∈ parts, ∀ x ∈ p, 0 < x)
    (hsorted : ∀ p ∈ parts, p.Pairwise (· ≥ ·))
    (hcovers : boundedParts n n n = parts) :
    Fin k ≃ n.Partition := by
  let f := fun i => listPartition n (partsAt parts hlen i) (hsum _ (List.get_mem _ _))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have hparts := congrArg Nat.Partition.parts h
    change (listPartition n (partsAt parts hlen i) _).parts =
      (listPartition n (partsAt parts hlen j) _).parts at hparts
    rw [listPartition_parts (hpos _ (List.get_mem _ _)),
      listPartition_parts (hpos _ (List.get_mem _ _))] at hparts
    have he := (Multiset.coe_eq_coe.mp hparts).eq_of_pairwise' (r := (· ≥ ·))
      (hsorted _ (List.get_mem _ _)) (hsorted _ (List.get_mem _ _))
    apply Fin.ext
    exact congrArg (fun q : Fin parts.length => q.val) (hnd.injective_get he)
  · intro p
    have hp := sortedPartition_mem p
    rw [hcovers] at hp
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
    refine ⟨i.cast hlen, Nat.Partition.ext ?_⟩
    change (listPartition n (partsAt parts hlen (i.cast hlen)) _).parts = p.parts
    rw [listPartition_parts (hpos _ (List.get_mem _ _))]
    rw [show (i.cast hlen).cast hlen.symm = i by rfl, hi, Multiset.sort_eq]

private theorem partitionOrder_apply {n k : ℕ} (parts : List (List ℕ))
    (hlen : parts.length = k) (hnd : parts.Nodup)
    (hsum : ∀ p ∈ parts, p.sum = n) (hpos : ∀ p ∈ parts, ∀ x ∈ p, 0 < x)
    (hsorted : ∀ p ∈ parts, p.Pairwise (· ≥ ·))
    (hcovers : boundedParts n n n = parts) (i : Fin k) :
    partitionOrder parts hlen hnd hsum hpos hsorted hcovers i =
      listPartition n (partsAt parts hlen i) (hsum _ (List.get_mem _ _)) := rfl

private def activeVertices (n mask : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun v => (List.finRange n).any (maskAdj mask v)

private theorem homWords_mem_active {t mask : ℕ} {l : List (Fin (5 + t))}
    (ht : 0 < t) (hl : l ∈ homWords t mask) : l ⊆ activeVertices (5 + t) mask := by
  let f (i : Fin (5 + t)) := l.get (i.cast (homWords_length hl).symm)
  have hf : List.ofFn f = l := by
    apply List.ext_getElem
    · exact (List.length_ofFn).trans (homWords_length hl).symm
    · simp [f, List.get_eq_getElem]
  have hadj := (ofFn_mem_homWords_iff (mask := mask) f).mp
    (hf.symm ▸ hl : List.ofFn f ∈ homWords t mask)
  intro v hv
  rw [← hf, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  refine List.mem_filter.mpr ⟨List.mem_finRange _, List.any_eq_true.mpr ?_⟩
  have hi := i.isLt
  by_cases h₀ : i.val < 2
  · let j : Fin (5 + t) := ⟨1 - i.val, by omega⟩
    refine ⟨f j, List.mem_finRange _, hadj ?_⟩
    change (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
    · exact Or.inl ⟨h, by simp [j, h]⟩
    · exact Or.inr (Or.inl ⟨by simp [j, h], h⟩)
  · by_cases h₁ : i.val < 5
    · let j : Fin (5 + t) := ⟨5, by omega⟩
      exact ⟨f j, List.mem_finRange _, hadj (Or.inr (Or.inr (Or.inl ⟨by omega, h₁, le_rfl⟩)))⟩
    · let j : Fin (5 + t) := ⟨2, by omega⟩
      exact ⟨f j, List.mem_finRange _,
        hadj (Or.inr (Or.inr (Or.inr ⟨le_rfl, (show 2 < 5 by decide), by omega⟩)))⟩

private def coverWords {n : ℕ} (alphabet : List (Fin n)) :
    ℕ → List (Fin n) → List (List (Fin n))
  | 0, required => if required.isEmpty then [[]] else []
  | k + 1, required =>
    if required.length > k + 1 || !(required.all (alphabet.contains ·)) then [] else
      prependChoices alphabet fun x => coverWords alphabet k (required.filter (· != x))

private theorem coverWords_nodup {n k : ℕ} {s q : List (Fin n)} (hs : s.Nodup) :
    (coverWords s k q).Nodup := by
  induction k generalizing q with
  | zero => cases q <;> simp [coverWords]
  | succ k ih =>
    unfold coverWords
    split
    · simp
    · exact nodup_prependChoices hs fun _ _ => ih

private theorem mem_coverWords {n k : ℕ} {s q l : List (Fin n)} (hq : q.Nodup) :
    l ∈ coverWords s k q ↔ l ∈ words s k ∧ q ⊆ l := by
  induction k generalizing q l with
  | zero =>
    cases l with
    | nil => cases q <;> simp [coverWords, words, List.subset_nil]
    | cons x xs => cases q <;> simp [coverWords, words]
  | succ k ih =>
    have valid (hwl : l ∈ words s (k + 1)) (hql : q ⊆ l) :
        (decide (q.length > k + 1) || !q.all (s.contains ·)) = false := by
      have ⟨hlen, hsub⟩ := mem_words_iff.mp hwl
      have hlen' := (hq.length_le_of_subset hql).trans_eq hlen
      have hs : q.all (s.contains ·) = true :=
        List.all_eq_true.mpr (fun a ha => List.contains_iff_mem.mpr (hsub a (hql ha)))
      simp only [hs, Bool.not_true, Bool.or_false]
      exact decide_eq_false (Nat.not_lt_of_ge hlen')
    cases l with
    | nil => simp [coverWords, words, prependChoices]
    | cons x l =>
      unfold coverWords
      split
      · exact ⟨by simp, fun ⟨hl, hq'⟩ => by grind [valid hl hq']⟩
      · rw [mem_prependChoices, ih (hq.filter _)]
        simp only [words, mem_prependChoices]
        constructor
        · rintro ⟨hx, hl, hsubset⟩
          refine ⟨⟨hx, hl⟩, fun y hy => ?_⟩
          by_cases h : y = x
          · simp [h]
          · exact List.mem_cons_of_mem _ (hsubset (List.mem_filter.mpr ⟨hy, by simp [h]⟩))
        · rintro ⟨⟨hx, hl⟩, hsubset⟩
          refine ⟨hx, hl, fun y hy => ?_⟩
          have ⟨hy₁, hy₂⟩ := List.mem_filter.mp hy
          exact (List.mem_cons.mp (hsubset hy₁)).resolve_left (by simpa using hy₂)

private def ontoWords (t mask : ℕ) : List (List (Fin (5 + t))) :=
  let all := List.finRange (5 + t)
  let active := activeVertices (5 + t) mask
  prependChoices active fun a =>
  prependChoices (all.filter (maskAdj mask a)) fun b =>
  prependChoices active fun c =>
  prependChoices active fun d =>
  prependChoices active fun e =>
  coverWords (all.filter fun w => maskAdj mask c w && maskAdj mask d w && maskAdj mask e w) t
    (active.filter fun w => !([a, b, c, d, e].contains w))

private theorem ontoWords_nodup (t mask : ℕ) : (ontoWords t mask).Nodup := by
  unfold ontoWords activeVertices
  apply nodup_prependChoices ((List.nodup_finRange _).filter _)
  intro _ _
  apply nodup_prependChoices ((List.nodup_finRange _).filter _)
  intro _ _
  apply nodup_prependChoices ((List.nodup_finRange _).filter _)
  intro _ _
  apply nodup_prependChoices ((List.nodup_finRange _).filter _)
  intro _ _
  apply nodup_prependChoices ((List.nodup_finRange _).filter _)
  intro _ _
  exact coverWords_nodup ((List.nodup_finRange _).filter _)

private theorem mem_ontoWords {t mask : ℕ} (ht : 0 < t) {l : List (Fin (5 + t))} :
    l ∈ ontoWords t mask ↔ l ∈ homWords t mask ∧ activeVertices (5 + t) mask ⊆ l := by
  let s := activeVertices (5 + t) mask
  have hs : s.Nodup := (List.nodup_finRange _).filter _
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  all_goals try
    solve
    | constructor
      · intro h
        simp [ontoWords, prependChoices, List.mem_flatMap, List.mem_map] at h
      · intro h
        have := homWords_length h.1
        simp at this
        omega
  change _ ∈ ontoWords t mask ↔ _ ∈ homWords t mask ∧ s ⊆ _
  simp only [ontoWords, homWords, mem_prependChoices, List.mem_finRange, true_and]
  change _ ∈ s ∧ _ ∧ _ ∈ s ∧ _ ∈ s ∧ _ ∈ s ∧ _ ↔ _
  rw [mem_coverWords (hs.filter _)]
  constructor
  · rintro ⟨_, hb, _, _, _, hl, hsub⟩
    refine ⟨⟨hb, hl⟩, fun x hx => ?_⟩
    by_cases hx' : x ∈ [a, b, c, d, e]
    · simpa only [List.cons_append, List.nil_append] using List.mem_append_left l hx'
    · have h := hsub (List.mem_filter.mpr ⟨hx, by simpa using hx'⟩)
      simpa only [List.cons_append, List.nil_append] using List.mem_append_right [a,b,c,d,e] h
  · rintro ⟨⟨hb, hl⟩, hsub⟩
    have hm : a :: b :: c :: d :: e :: l ∈ homWords t mask := by
      simpa only [homWords, mem_prependChoices, List.mem_finRange, true_and] using And.intro hb hl
    have hc := homWords_mem_active ht hm
    refine ⟨hc (by simp), hb, hc (by simp), hc (by simp), hc (by simp), hl, fun x hx => ?_⟩
    obtain ⟨hx, hm⟩ := List.mem_filter.mp hx
    have hx' : x ∉ [a,b,c,d,e] := by simpa using hm
    have hall : x ∈ [a,b,c,d,e] ++ l := hsub hx
    exact (List.mem_append.mp hall).resolve_left hx'

private theorem profile_length {n : ℕ} (w : List (Fin n)) :
    (profile w).length = ((List.finRange n).filter (w.contains ·)).length := by
  rw [profile, sortParts_eq, (List.perm_insertionSort _ _).length_eq, positiveCounts,
    List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  simp [List.count_eq_zero]

private theorem fiberRow_zero_of_active_lt {t mask : ℕ} (ht : 0 < t)
    (parts : List ℕ) (hsum : parts.sum = 5 + t)
    (hpos : ∀ a ∈ parts, 0 < a) (hsorted : parts.Pairwise (· ≥ ·))
    (h : (activeVertices (5 + t) mask).length < parts.length) :
    fiberRow (bipartiteSource t) (maskTarget (5 + t) mask) (listPartition _ parts hsum) = 0 := by
  rw [fiberRow_eq_countP t mask parts hsum hpos hsorted]
  have hz : (homWords t mask).countP (fun w => profile w == parts) = 0 := by
    apply List.countP_eq_zero.mpr
    intro w hw he
    have hlen := (List.nodup_finRange (5 + t)).filter (w.contains ·) |>.length_le_of_subset
      (l₂ := activeVertices (5 + t) mask) (fun x hx =>
        homWords_mem_active ht hw (List.contains_iff_mem.mp (List.mem_filter.mp hx).2))
    rw [← profile_length, beq_iff_eq.mp he] at hlen
    omega
  simp [hz]

private theorem countP_ontoWords {t mask : ℕ} (ht : 0 < t) {parts : List ℕ}
    (hlen : (activeVertices (5 + t) mask).length = parts.length) :
    (homWords t mask).countP (fun w => profile w == parts) =
      (ontoWords t mask).countP (fun w => profile w == parts) := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((homWords_nodup _ _).filter _)
    ((ontoWords_nodup _ _).filter _)).mpr
  intro w
  simp only [List.mem_filter, mem_ontoWords ht]
  constructor
  · rintro ⟨hw, hp⟩
    refine ⟨⟨hw, ?_⟩, hp⟩
    let used := (List.finRange (5 + t)).filter (w.contains ·)
    let active := activeVertices (5 + t) mask
    have hsub : used ⊆ active := fun _ hx =>
      homWords_mem_active ht hw (List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
    have hcard : used.length = active.length := by
      change _ = (activeVertices (5 + t) mask).length
      rw [← profile_length, beq_iff_eq.mp hp, hlen]
    have hu : used.Nodup := (List.nodup_finRange _).filter _
    have ha : active.Nodup := (List.nodup_finRange _).filter _
    have he : used.toFinset = active.toFinset := by
      apply Finset.eq_of_subset_of_card_le (fun x hx => by simpa using hsub (by simpa using hx))
      rw [List.toFinset_card_of_nodup hu,
        List.toFinset_card_of_nodup ha, hcard]
    intro x hx
    have hx' : x ∈ used.toFinset := he ▸ (List.mem_toFinset.mpr hx)
    exact List.contains_iff_mem.mp (List.mem_filter.mp (List.mem_toFinset.mp hx')).2
  · exact fun ⟨⟨hw, _⟩, hp⟩ => ⟨hw, hp⟩

private def diagonalEntries (t mask : ℕ) (parts : List (List ℕ)) (row : List ℕ) :
    List (List ℕ × ℕ) :=
  (parts.zip row).filter (fun entry => entry.1.length == (activeVertices (5 + t) mask).length)

private def checksDiagonal (t mask : ℕ) (parts : List (List ℕ)) (row : List ℕ) : Prop :=
  let selected := diagonalEntries t mask parts row
  countRow (selected.map Prod.fst) (ontoWords t mask) = selected.map Prod.snd

private instance (t mask : ℕ) (parts : List (List ℕ)) (row : List ℕ) :
    Decidable (checksDiagonal t mask parts row) :=
  inferInstanceAs (Decidable (_ = _))

private theorem fiberRow_eq_of_checksDiagonal {t mask : ℕ} (ht : 0 < t)
    {parts : List (List ℕ)} {row : List ℕ} (h : checksDiagonal t mask parts row)
    (j : Fin parts.length) (hj : j.val < row.length)
    (hsize : (parts.get j).length = (activeVertices (5 + t) mask).length)
    (hsum : (parts.get j).sum = 5 + t)
    (hpos : ∀ x ∈ parts.get j, 0 < x) (hsorted : (parts.get j).Pairwise (· ≥ ·)) :
    fiberRow (bipartiteSource t) (maskTarget (5 + t) mask)
      (listPartition _ (parts.get j) hsum) = (row.getD j 0 : ℚ) := by
  let selected := diagonalEntries t mask parts row
  have mem : (parts.get j, row.getD j 0) ∈ selected := by
    apply List.mem_filter.mpr
    refine ⟨?_, beq_iff_eq.mpr hsize⟩
    have hz : j.val < (parts.zip row).length := by simp [List.length_zip, j.isLt, hj]
    have hm := List.getElem_mem (l := parts.zip row) hz
    rw [List.getElem_zip, ← List.getD_eq_getElem row 0 hj] at hm
    exact hm
  have hc : selected.map (fun e => (ontoWords t mask).countP (fun w => profile w == e.1)) =
      selected.map Prod.snd := by
    change countRow (selected.map Prod.fst) (ontoWords t mask) = _ at h
    rw [countRow_eq, List.map_map] at h
    exact h
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp mem
  have he := congrArg (fun xs : List ℕ => xs.getD i.val 0) hc
  have h₁ : i.val < (selected.map
      (fun e => (ontoWords t mask).countP (fun w => profile w == e.1))).length := by simp
  have h₂ : i.val < (selected.map Prod.snd).length := by simp
  rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂, List.getElem_map,
    List.getElem_map] at he
  change (ontoWords t mask).countP (fun w => profile w == (selected.get i).1) =
    (selected.get i).2 at he
  rw [hi] at he
  rw [fiberRow_eq_countP t mask _ hsum hpos hsorted, countP_ontoWords ht hsize.symm, he]

private theorem det_eq_of_diagonal {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℚ} (size : Fin k → ℕ)
    (ha : ∀ i j, size i < size j → A i j = 0)
    (hb : ∀ i j, size i < size j → B i j = 0)
    (hd : ∀ i j, size i = size j → A i j = B i j) : A.det = B.det := by
  classical
  have hA : A.BlockTriangular (OrderDual.toDual ∘ size) := fun i j h => ha i j h
  have hB : B.BlockTriangular (OrderDual.toDual ∘ size) := fun i j h => hb i j h
  rw [hA.det, hB.det]
  apply Finset.prod_congr rfl
  intro b _
  congr 1
  ext i j
  exact hd i j (i.property.trans j.property.symm)

set_option maxHeartbeats 0 in
-- Each target has a separate finite computation on its full-image maps.
set_option maxRecDepth 50000 in
private theorem diagonals8 (i : Fin 22) :
    checksDiagonal 3 (masks8.getD i 0) parts8 (rows8.getD i []) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
-- Each target has a separate finite computation on its full-image maps.
set_option maxRecDepth 50000 in
private theorem diagonals9 (i : Fin 30) :
    checksDiagonal 4 (masks9.getD i 0) parts9 (rows9.getD i []) := by
  fin_cases i <;> decide +kernel

private def checksUpper (k : ℕ) (parts rows : List (List ℕ)) : Bool :=
  (List.finRange k).all fun i => (List.finRange k).all fun j =>
    if (parts.getD i []).length < (parts.getD j []).length then
      tableEntry rows i j == 0
    else true

private theorem hasSpanningFamily_of_diagonal {t k : ℕ} (ht : 0 < t)
    (parts : List (List ℕ)) (hlen : parts.length = k) (hnd : parts.Nodup)
    (hsum : ∀ p ∈ parts, p.sum = 5 + t) (hpos : ∀ p ∈ parts, ∀ x ∈ p, 0 < x)
    (hsorted : ∀ p ∈ parts, p.Pairwise (· ≥ ·))
    (hcovers : boundedParts (5 + t) (5 + t) (5 + t) = parts)
    (masks : List ℕ) (rows inverse : List (List ℕ))
    (hsize : ∀ i : Fin k,
      (activeVertices (5 + t) (masks.getD i 0)).length = (partsAt parts hlen i).length)
    (hwidth : ∀ i : Fin k, (rows.getD i []).length = k)
    (hupper : checksUpper k parts rows = true)
    (hdiag : ∀ i : Fin k, checksDiagonal t (masks.getD i 0) parts (rows.getD i []))
    (hinverse : checksInverse k rows inverse = true) :
    HasSpanningFamily (bipartiteSource t) := by
  classical
  rw [hasSpanningFamily_iff_fiberRow]
  let order := partitionOrder parts hlen hnd hsum hpos hsorted hcovers
  let H (p : (5 + t).Partition) := maskTarget (5 + t) (masks.getD (order.symm p) 0)
  refine ⟨H, ?_⟩
  let A : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j =>
    fiberRow (bipartiteSource t) (maskTarget (5 + t) (masks.getD i 0)) (order j)
  let B : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => (tableEntry rows i j : ℚ)
  let size (i : Fin k) := (partsAt parts hlen i).length
  have getParts (i : Fin k) : parts.getD i [] = partsAt parts hlen i :=
    List.getD_eq_get parts [] (i.cast hlen.symm)
  have hdet : A.det = B.det := by
    apply det_eq_of_diagonal size
    · intro i j hij
      change fiberRow _ _ (order j) = 0
      rw [partitionOrder_apply]
      apply fiberRow_zero_of_active_lt ht _ _ (hpos _ (List.get_mem _ _))
        (hsorted _ (List.get_mem _ _))
      rw [hsize i]
      exact hij
    · intro i j hij
      have hij' := List.all_eq_true.mp (List.all_eq_true.mp hupper i (List.mem_finRange i))
        j (List.mem_finRange j)
      change (if (parts.getD i []).length < (parts.getD j []).length then
        tableEntry rows i j == 0 else true) = true at hij'
      rw [getParts, getParts, ite_eq_left hij, beq_iff_eq] at hij'
      simp [B, hij']
    · intro i j hij
      change fiberRow _ _ (order j) = _
      rw [partitionOrder_apply]
      exact fiberRow_eq_of_checksDiagonal ht (hdiag i) (j.cast hlen.symm)
        (by rw [hwidth i]; exact j.isLt) (hij.symm.trans (hsize i).symm)
        _ (hpos _ (List.get_mem _ _)) (hsorted _ (List.get_mem _ _))
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (hdet ▸ det_ne_zero_of_checksInverse _ _ _ hinverse))
  let reindex : ((5 + t).Partition → ℚ) ≃ₗ[ℚ] (Fin k → ℚ) :=
    LinearEquiv.funCongrLeft ℚ ℚ order
  have hrange : reindex '' (Set.range fun p => fiberRow (bipartiteSource t) (H p)) =
      Set.range A.row := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨order.symm p, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨_, ⟨order i, rfl⟩, funext fun j => ?_⟩
      change fiberRow (bipartiteSource t) (H (order i)) (order j) = _
      simp [H, A, Matrix.row]
  apply (Submodule.map_eq_top_iff (e := reindex)).mp
  rw [Submodule.map_span]
  change Submodule.span ℚ (reindex '' _) = ⊤
  rw [hrange, ← range_vecMulLinear]
  exact LinearMap.range_eq_top.mpr (Matrix.vecMul_surjective_iff_isUnit.mpr hA)

/-- The source consisting of an edge and a disjoint (K_{3,3}) has a
fixed-source spanning family of loop-permitted targets on eight vertices. -/
theorem hasSpanningFamily_eight : HasSpanningFamily (bipartiteSource 3) := by
  apply hasSpanningFamily_of_diagonal (t := 3) (k := 22) (by decide) parts8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    masks8 rows8 inverse8
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact diagonals8
  · exact inverse8_checked

/-- The source consisting of an edge and a disjoint (K_{3,4}) has a
fixed-source spanning family of loop-permitted targets on nine vertices. -/
theorem hasSpanningFamily_nine : HasSpanningFamily (bipartiteSource 4) := by
  apply hasSpanningFamily_of_diagonal (t := 4) (k := 30) (by decide) parts9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    masks9 rows9 inverse9
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact diagonals9
  · exact inverse9_checked

/-- Lin–Pierson Question 4.3.6. Orders eight and nine admit fixed-source spanning
families of loop-permitted targets, and no such family exists from order ten. -/
theorem result :
    (∃ G : LoopedGraph (Fin 8), HasSpanningFamily G) ∧
    (∃ G : LoopedGraph (Fin 9), HasSpanningFamily G) ∧
    (∀ (n : ℕ) (G : LoopedGraph (Fin n)), 10 ≤ n → ¬ HasSpanningFamily G) :=
  ⟨⟨bipartiteSource 3, hasSpanningFamily_eight⟩, ⟨bipartiteSource 4, hasSpanningFamily_nine⟩,
    fun _ G hn => not_hasSpanningFamily_of_ten_le G hn⟩

end D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
