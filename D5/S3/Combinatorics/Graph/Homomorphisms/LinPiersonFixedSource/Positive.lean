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
  (positiveCounts word).mergeSort (· ≥ ·)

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
  rw [profile, Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)]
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
    (List.pairwise_mergeSort' _ _) hparts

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
    (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (det_ne_zero_of_checksInverse _ _ _ hcert))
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

end D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
