/- GID: D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-source spanning witnesses in orders eight and nine. -/

module

public import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.List.Sort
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

private def profile {n : ℕ} (word : List (Fin n)) : List ℕ :=
  (positiveCounts word).insertionSort (· ≥ ·)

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
  rw [profile, Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ _)]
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
  apply (Multiset.coe_eq_coe.mp h).eq_of_pairwise' (r := (· ≥ ·))
    (List.pairwise_insertionSort _ _) hparts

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

private theorem hasSpanningFamily_of_table (t k : ℕ) (order : Fin k ≃ (5 + t).Partition)
    (masks : Fin k → ℕ) (rows inverse : List (List ℕ))
    (hrows : ∀ i j : Fin k,
      fiberRow (bipartiteSource t) (maskTarget (5 + t) (masks i)) (order j) =
        (tableEntry rows i j : ℚ))
    (hcert : checksInverse k rows inverse = true) : HasSpanningFamily (bipartiteSource t) := by
  classical
  rw [hasSpanningFamily_iff_fiberRow]
  let H (p : (5 + t).Partition) := maskTarget (5 + t) (masks (order.symm p))
  refine ⟨H, ?_⟩
  let A : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => (tableEntry rows i j : ℚ)
  have hA : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det A).mpr
      (isUnit_iff_ne_zero.mpr (det_ne_zero_of_checksInverse _ _ _ hcert))
  let reindex : ((5 + t).Partition → ℚ) ≃ₗ[ℚ] (Fin k → ℚ) :=
    LinearEquiv.funCongrLeft ℚ ℚ order
  have hrange : reindex '' (Set.range fun p => fiberRow (bipartiteSource t) (H p)) =
      Set.range A.row := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨order.symm p, funext fun j => (hrows (order.symm p) j).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨_, ⟨order i, rfl⟩, funext fun j => ?_⟩
      change fiberRow (bipartiteSource t) (H (order i)) (order j) = _
      simp only [H, Equiv.symm_apply_apply]
      exact hrows i j
  apply (Submodule.map_eq_top_iff (e := reindex)).mp
  rw [Submodule.map_span]
  change Submodule.span ℚ (reindex '' _) = ⊤
  rw [hrange, ← range_vecMulLinear]
  exact LinearMap.range_eq_top.mpr (Matrix.vecMul_surjective_iff_isUnit.mpr hA)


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
  [1, 2, 5, 17, 258, 3, 10, 21, 145, 290, 4354, 19, 26, 7, 74, 4386, 135426, 338, 6529,
    405506, 25571330, 7575830530]

private def rows8 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 8, 18, 0, 14, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 8, 32, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 8, 20, 2, 14, 6, 0, 4, 0, 6, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 4, 0, 0, 0, 8, 32, 24, 0, 0, 4, 0, 12, 0, 0, 0, 0, 0, 0, 0],
  [1, 8, 18, 2, 14, 0, 12, 8, 0, 0, 12, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 32, 24, 0, 0, 0, 16, 0, 24, 0, 0, 0, 0, 0, 0],
  [1, 8, 18, 2, 14, 12, 0, 8, 50, 24, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 96, 72, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 16, 56, 0, 112, 0, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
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
  [48, 77, 58, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0],
  [100, 0, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [50, 71, 0, 51, 0, 0, 80, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [82, 93, 60, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0],
  [22, 71, 92, 88, 0, 88, 20, 9, 0, 0, 0, 4, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [59, 78, 0, 42, 42, 42, 40, 0, 0, 59, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0],
  [0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [92, 72, 6, 3, 0, 3, 75, 95, 0, 0, 0, 3, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [12, 47, 93, 97, 0, 97, 81, 8, 0, 0, 0, 97, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 40, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0],
  [50, 70, 82, 49, 59, 96, 12, 19, 0, 42, 21, 87, 58, 0, 0, 80, 0, 0, 0, 0, 0, 0],
  [0, 80, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 25, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [59, 17, 0, 84, 0, 0, 42, 0, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 38, 0, 0, 42, 0, 21, 0, 0, 0, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 84, 0, 0, 38, 0, 38, 0, 0, 0, 63, 0, 0, 0, 21, 0, 80, 0, 0, 0, 0, 0],
  [11, 87, 0, 79, 11, 0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0],
  [7, 28, 0, 73, 0, 0, 73, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 7, 94, 0, 0, 0],
  [0, 68, 0, 0, 87, 0, 87, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 54, 0, 47, 0, 0],
  [59, 80, 0, 67, 89, 0, 0, 0, 34, 0, 86, 0, 0, 0, 0, 0, 7, 59, 42, 61, 47, 0],
  [0, 30, 0, 0, 18, 0, 100, 0, 0, 0, 64, 0, 0, 0, 0, 0, 80, 76, 0, 44, 21, 47]]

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
  [1, 2, 5, 17, 258, 3, 10, 21, 145, 290, 4354, 19, 266, 26, 7, 11, 53, 74, 149, 2193, 4386,
    135426, 4362, 6529, 405506, 67729, 8524034, 25571330, 3246796802, 1931721179138]

private def rows9 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 9, 23, 0, 23, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 8, 16, 12, 0, 0, 20, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 9, 25, 2, 23, 7, 0, 13, 0, 9, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 4, 0, 0, 0, 8, 16, 12, 0, 0, 20, 44, 0, 6, 0, 0, 0, 8, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 9, 23, 2, 23, 0, 14, 17, 0, 0, 18, 0, 0, 2, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 16, 12, 0, 0, 20, 40, 16, 0, 12, 0, 0, 0, 16, 0, 12, 0, 0, 0, 0,
    0, 0, 0],
  [1, 9, 23, 2, 23, 14, 0, 17, 38, 12, 0, 0, 31, 51, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 32, 24, 0, 0, 40, 80, 36, 12, 0, 0, 0, 40, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 48, 36, 0, 0, 60, 204, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 18, 72, 0, 168, 0, 0, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 18, 46, 46, 46, 138, 0, 26, 88, 66, 0, 0, 20, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0],
  [3, 18, 76, 2, 168, 14, 0, 252, 0, 42, 0, 0, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 12, 48, 36, 72, 0, 60, 120, 120, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0],
  [2, 18, 48, 50, 46, 152, 0, 26, 88, 84, 18, 0, 20, 52, 0, 30, 0, 0, 0, 8, 0, 6, 0, 0, 0, 0,
    0, 0, 0, 0],
  [1, 0, 0, 6, 0, 0, 0, 12, 48, 36, 72, 0, 60, 126, 120, 198, 6, 0, 0, 24, 0, 18, 36, 0, 0, 0,
    0, 0, 0, 0],
  [1, 18, 46, 48, 46, 138, 28, 30, 88, 66, 36, 36, 20, 42, 32, 0, 60, 0, 0, 0, 16, 0, 12, 0,
    0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 16, 48, 36, 72, 0, 60, 120, 144, 180, 36, 12, 0, 0, 48, 0, 36, 72, 0,
    0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 16, 64, 48, 72, 0, 80, 160, 192, 204, 24, 0, 0, 80, 40, 0, 60, 0, 0,
    0, 0, 0, 0, 0],
  [1, 0, 0, 8, 0, 0, 0, 16, 64, 48, 0, 0, 80, 168, 320, 264, 0, 0, 0, 672, 0, 504, 96, 0, 0,
    72, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 20, 64, 48, 0, 0, 80, 160, 352, 240, 48, 0, 0, 640, 64, 480, 48, 192,
    0, 0, 144, 0, 0, 0],
  [1, 0, 0, 8, 0, 0, 0, 16, 96, 72, 288, 48, 120, 248, 480, 756, 504, 0, 0, 48, 0, 36, 144,
    24, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 20, 96, 72, 288, 48, 120, 240, 512, 720, 552, 48, 0, 0, 96, 0, 72,
    288, 48, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 28, 144, 108, 144, 0, 180, 360, 1248, 1080, 828, 24, 0, 1920, 1104,
    1440, 3708, 720, 96, 1080, 432, 504, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 36, 256, 192, 576, 96, 320, 640, 2944, 2880, 4032, 576, 0, 3840, 4096,
    2880, 14592, 6528, 480, 4320, 3744, 2016, 288, 0],
  [0, 0, 0, 0, 0, 0, 0, 52, 480, 360, 1152, 144, 600, 1200, 7776, 7200, 14760, 1632, 0, 11520,
    17760, 8640, 65160, 53568, 4752, 19440, 63072, 30672, 4320, 288]]

private def inverse9 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [26, 16, 15, 0, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [100, 0, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [66, 99, 16, 6, 0, 71, 74, 33, 0, 0, 0, 75, 0, 59, 75, 62, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0],
  [83, 43, 9, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 77, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [59, 24, 73, 52, 0, 61, 93, 97, 0, 0, 0, 11, 0, 10, 85, 67, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0],
  [55, 26, 5, 46, 82, 46, 7, 91, 96, 65, 0, 0, 0, 0, 0, 96, 0, 33, 5, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0],
  [0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [35, 9, 92, 85, 0, 4, 86, 91, 0, 0, 0, 5, 0, 78, 41, 51, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0],
  [40, 93, 40, 18, 0, 85, 84, 74, 0, 0, 0, 36, 0, 97, 57, 54, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0],
  [19, 81, 41, 82, 82, 82, 17, 19, 60, 0, 0, 0, 0, 0, 0, 60, 0, 8, 41, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0],
  [9, 78, 0, 1, 43, 73, 69, 0, 86, 28, 29, 0, 12, 0, 0, 14, 0, 1, 0, 5, 87, 0, 95, 0, 0, 0, 0,
    0, 0, 0],
  [81, 45, 96, 13, 0, 7, 44, 70, 0, 0, 0, 84, 0, 58, 83, 71, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0],
  [85, 52, 85, 45, 0, 30, 27, 68, 0, 0, 0, 26, 0, 42, 26, 39, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0],
  [0, 25, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [53, 57, 24, 48, 90, 48, 42, 53, 77, 0, 0, 0, 0, 0, 0, 77, 0, 95, 24, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0],
  [29, 74, 0, 14, 73, 0, 64, 0, 87, 0, 14, 0, 92, 0, 0, 0, 0, 75, 0, 72, 0, 0, 55, 0, 0, 0, 0,
    0, 0, 0],
  [78, 86, 0, 77, 60, 68, 100, 0, 7, 33, 33, 0, 74, 0, 0, 67, 0, 65, 0, 15, 34, 59, 64, 0, 0,
    25, 0, 0, 0, 0],
  [71, 5, 71, 97, 0, 31, 80, 77, 0, 0, 0, 74, 0, 90, 74, 10, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0],
  [75, 69, 13, 26, 60, 26, 53, 75, 88, 0, 0, 0, 48, 0, 0, 88, 0, 22, 13, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0],
  [85, 55, 0, 48, 30, 0, 23, 0, 53, 0, 86, 0, 94, 0, 0, 0, 0, 31, 0, 16, 0, 0, 54, 0, 0, 0, 0,
    0, 0, 0],
  [66, 87, 26, 18, 32, 52, 5, 49, 92, 0, 0, 0, 37, 0, 0, 75, 0, 44, 26, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0],
  [26, 97, 0, 23, 72, 0, 82, 0, 78, 0, 65, 0, 52, 0, 0, 0, 0, 52, 0, 75, 0, 0, 75, 0, 0, 0, 0,
    0, 0, 0],
  [88, 81, 0, 4, 70, 56, 97, 0, 83, 45, 66, 0, 55, 0, 0, 73, 0, 13, 0, 48, 28, 0, 23, 0, 0,
    80, 0, 0, 0, 0],
  [4, 30, 0, 61, 77, 28, 99, 0, 54, 73, 71, 0, 78, 0, 0, 87, 0, 57, 0, 83, 14, 42, 62, 0, 0,
    0, 40, 0, 0, 0],
  [2, 82, 80, 25, 80, 59, 43, 42, 0, 0, 48, 0, 99, 0, 0, 21, 0, 79, 80, 1, 0, 0, 1, 94, 0, 0,
    0, 0, 0, 0],
  [49, 18, 40, 87, 48, 39, 31, 21, 62, 41, 27, 0, 95, 0, 0, 31, 0, 40, 40, 37, 30, 0, 3, 0,
    47, 28, 0, 0, 0, 0],
  [58, 6, 45, 15, 58, 51, 53, 11, 49, 39, 73, 0, 53, 0, 0, 25, 0, 71, 45, 20, 31, 95, 24, 15,
    3, 0, 2, 100, 0, 0],
  [68, 37, 4, 46, 91, 11, 95, 93, 5, 98, 17, 0, 30, 0, 0, 45, 0, 83, 4, 17, 52, 56, 86, 0, 75,
    62, 54, 7, 74, 0],
  [58, 67, 83, 56, 37, 1, 6, 36, 57, 64, 44, 0, 71, 0, 0, 50, 0, 4, 83, 95, 69, 51, 15, 87,
    29, 69, 34, 52, 1, 74]]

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

end D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
