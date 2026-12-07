/- GID: D5/S3/Combinatorics/Compositions/PrellbergThirteenPart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergThirteenPart
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: []
   utility: none
   digest: The thirteen-part composition statistic realizes the Gaussian quotient. -/

import D5.S3.Combinatorics.Compositions.PrellbergSevenPart
import D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck

/-! A strict cut statistic for the noncoprime thirteen-part case of Prellberg's Problem 2. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergThirteenPart

open PrellbergSevenPart (Composition Point compositionEquiv gauss_lattice)
open PrellbergFourPart (series series_mul_step)
open CylindricPartition.LiUncuDefs (gauss)
open Polynomial
open scoped BigOperators

open PrellbergThirteenPartDyck

private abbrev Vertex := List ℕ

/-- The twelve strictly increasing prefix cuts, shifted to start at zero. -/
def StrictCuts (n : ℕ) :=
  {cuts : List ℕ // cuts.length = 12 ∧ cuts.Pairwise (· < ·) ∧ ∀ t ∈ cuts, t < n - 1}

private def strictList {L : ℕ} (p : Point 12 L) : Vertex :=
  List.ofFn (fun i : Fin 12 => p.val i + i.val)

private theorem strictList_valid {L : ℕ} (p : Point 12 L) :
    (strictList p).length = 12 ∧ (strictList p).Pairwise (· < ·) ∧
      ∀ t ∈ strictList p, t < L + 12 := by
  refine ⟨List.length_ofFn, List.pairwise_iff_getElem.mpr ?_, ?_⟩
  · intro i j hi hj hij
    simp only [strictList, List.getElem_ofFn]
    have hm := p.property.1 (show (⟨i, by simpa [strictList] using hi⟩ : Fin 12) ≤
      ⟨j, by simpa [strictList] using hj⟩ from Nat.le_of_lt hij)
    omega
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    have hm := p.property.2 i
    have hi := i.isLt
    omega

private def cutAt {n : ℕ} (cuts : StrictCuts n) (i : Fin 12) : ℕ :=
  cuts.val[i.val]'(by rw [cuts.property.1]; exact i.isLt)

private theorem cutAt_strict {n : ℕ} (cuts : StrictCuts n) :
    StrictMono (cutAt cuts) := by
  intro i j hij
  exact List.pairwise_iff_get.mp cuts.property.2.1
    (i.cast cuts.property.1.symm) (j.cast cuts.property.1.symm) hij

private theorem cutAt_lower {n : ℕ} (cuts : StrictCuts n) (i : Fin 12) :
    i.val ≤ cutAt cuts i := by
  refine Fin.inductionOn i (Nat.zero_le _) (fun j h => ?_)
  have hs := cutAt_strict cuts (Fin.castSucc_lt_succ (i := j))
  change j.val ≤ cutAt cuts j.castSucc at h
  change j.val + 1 ≤ cutAt cuts j.succ
  omega

private theorem cutAt_upper {n : ℕ} (cuts : StrictCuts n) (i : Fin 12) :
    cutAt cuts i ≤ n - 13 + i.val := by
  refine Fin.reverseInduction ?_ (fun j h => ?_) i
  · have ht : 11 < cuts.val.length := by rw [cuts.property.1]; decide
    have h := cuts.property.2.2 _ (List.getElem_mem ht)
    change cutAt cuts (Fin.last 11) < n - 1 at h
    change cutAt cuts (Fin.last 11) ≤ n - 13 + 11
    omega
  · have hs := cutAt_strict cuts (Fin.castSucc_lt_succ (i := j))
    change cutAt cuts j.succ ≤ n - 13 + (j.val + 1) at h
    change cutAt cuts j.castSucc ≤ n - 13 + j.val
    omega
private def slackPoint {n : ℕ} (cuts : StrictCuts n) : Point 12 (n - 13) :=
  ⟨fun i => cutAt cuts i - i.val, Fin.monotone_iff_le_succ.mpr (fun i => by
    have h := cutAt_strict cuts (Fin.castSucc_lt_succ (i := i))
    change cutAt cuts i.castSucc - i.val ≤ cutAt cuts i.succ - (i.val + 1)
    omega), fun i => by
      change cutAt cuts i - i.val ≤ n - 13
      have h := cutAt_upper cuts i
      omega⟩

private def strictEquiv {n : ℕ} (hn : 13 ≤ n) : Point 12 (n - 13) ≃ StrictCuts n where
  toFun p := ⟨strictList p, by
    have h := strictList_valid p
    have he : n - 13 + 12 = n - 1 := by omega
    simpa only [he] using h⟩
  invFun := slackPoint
  left_inv p := by
    apply Subtype.ext
    funext i
    change (List.ofFn (fun j : Fin 12 => p.val j + j.val))[i.val] - i.val = p.val i
    rw [List.getElem_ofFn, Nat.add_sub_cancel]
  right_inv cuts := by
    apply Subtype.ext
    change strictList (slackPoint cuts) = cuts.val
    have h (i : Fin 12) : (slackPoint cuts).val i + i.val = cutAt cuts i :=
      Nat.sub_add_cancel (cutAt_lower cuts i)
    unfold strictList
    simp only [h]
    apply List.ext_getElem
    · simp [cuts.property.1]
    · intro j hj hk
      rw [List.getElem_ofFn]
      rfl

/-- Sending each composition to its twelve strict prefix cuts in `[0,n-2]`. -/
def compositionStrictCuts {n : ℕ} (hn : 13 ≤ n) :
    Composition 12 n ≃ StrictCuts n :=
  (compositionEquiv hn).trans (strictEquiv hn)

@[instance_reducible] private noncomputable def cutsFintype {n : ℕ} (hn : 13 ≤ n) :
    Fintype (StrictCuts n) :=
  Fintype.ofEquiv _ (strictEquiv hn)

private def cutRank (cuts : Vertex) : ℕ := cuts.sum - 66

private theorem strictList_sum {L : ℕ} (p : Point 12 L) :
    (strictList p).sum = (∑ i, p.val i) + 66 := by
  simp only [strictList, List.sum_ofFn, Finset.sum_add_distrib]
  congr 1

private theorem gauss_cuts {n : ℕ} (hn : 13 ≤ n) :
    letI := cutsFintype hn
    gauss (n - 1) 12 = ∑ c : StrictCuts n, X ^ cutRank c.val := by
  let := cutsFintype hn
  conv_lhs => rw [show n - 1 = (n - 13) + 12 by omega, gauss_lattice 12 (n - 13)]
  rw [← (strictEquiv hn).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  change X ^ (∑ j : Fin 12, p.val j) = X ^ cutRank (strictList p)
  rw [cutRank, strictList_sum, Nat.add_sub_cancel]

private def below (b : ℕ) (t : ℕ) : Bool := decide (t < b)

private theorem takeWhile_lt {b : ℕ} {l : Vertex} {x : ℕ}
    (hx : x ∈ l.takeWhile (below b)) : x < b := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hy : y < b
    · rw [List.takeWhile_cons_of_pos (by simpa [below] using hy)] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy
      · exact ih hx
    · simp [below, hy] at hx

private theorem dropWhile_ge {b : ℕ} {l : Vertex} (hs : l.Pairwise (· < ·))
    {x : ℕ} (hx : x ∈ l.dropWhile (below b)) : b ≤ x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨ht, hp⟩ := List.pairwise_cons.mp hs
    by_cases hy : y < b
    · rw [List.dropWhile_cons_of_pos (by simpa [below] using hy)] at hx
      exact ih hp hx
    · rw [List.dropWhile_cons_of_neg (by simpa [below] using hy)] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := ht _ hx
        omega

private theorem split_append {b : ℕ} {l r : Vertex}
    (hl : ∀ x ∈ l, x < b) (hr : ∀ x ∈ r, b ≤ x) :
    (l ++ r).takeWhile (below b) = l ∧ (l ++ r).dropWhile (below b) = r := by
  have hl' : ∀ x ∈ l, below b x = true := fun x hx => by simp [below, hl x hx]
  rw [List.takeWhile_append_of_pos hl', List.dropWhile_append_of_pos hl']
  cases r with
  | nil => simp
  | cons r rs =>
    have h : ¬ below b r = true := by
      simp [below, not_lt.mpr (hr r (by simp))]
    rw [List.takeWhile_cons_of_neg h, List.dropWhile_cons_of_neg h, List.append_nil]
    exact ⟨rfl, rfl⟩

private def blockStart (k : ℕ) : ℕ := 12 + 13 * k

private def blockIndex (x : ℕ) : ℕ := (x - 12) / 13

private theorem block_floor {x : ℕ} (hx : 12 ≤ x) :
    blockStart (blockIndex x) ≤ x ∧ x < blockStart (blockIndex x) + 13 := by
  unfold blockIndex blockStart
  omega

private theorem block_index {x k : ℕ}
    (h₁ : blockStart k ≤ x) (h₂ : x < blockStart k + 13) : blockIndex x = k := by
  unfold blockIndex blockStart at *
  omega

private structure Block where
  index : ℕ
  before : Vertex
  localCuts : Vertex
  after : Vertex
  deriving DecidableEq

private def Block.join (b : Block) (v : Vertex) : Vertex :=
  b.before ++ v.map (blockStart b.index + ·) ++ b.after

private def block (c : Vertex) : Block :=
  let rest := c.dropWhile (below 12)
  let k := blockIndex (rest.headD 12)
  let stop := blockStart k + 13
  ⟨k, c.takeWhile (below 12),
    (rest.takeWhile (below stop)).map (· - blockStart k), rest.dropWhile (below stop)⟩

private theorem block_from_join {b : Block} {v : Vertex}
    (hl : ∀ x ∈ b.before, x < 12) (hr : ∀ x ∈ b.after, blockStart b.index + 13 ≤ x)
    (hv : v ≠ []) (hv' : ∀ x ∈ v, x < 13) :
    block (b.join v) = { b with localCuts := v } := by
  have hlow : ∀ x ∈ v.map (blockStart b.index + ·) ++ b.after, 12 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      unfold blockStart
      omega
    · have := hr x hx
      unfold blockStart at this
      omega
  have hfirst := split_append hl hlow
  have hindex : blockIndex ((v.map (blockStart b.index + ·) ++ b.after).headD 12) = b.index := by
    cases v with
    | nil => contradiction
    | cons x xs =>
      change blockIndex (blockStart b.index + x) = b.index
      exact block_index (by omega) (by have := hv' x (by simp); omega)
  have hmid : ∀ x ∈ v.map (blockStart b.index + ·), x < blockStart b.index + 13 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hv' y hy
    omega
  have hsecond := split_append hmid hr
  unfold block Block.join
  simp only [List.append_assoc]
  rw [hfirst.1, hfirst.2, hindex, hsecond.1, hsecond.2]
  simp [List.map_map, Function.comp_def]

private theorem mem_dropWhile' {p : ℕ → Bool} {c : Vertex} {x : ℕ}
    (hx : x ∈ c.dropWhile p) : x ∈ c :=
  (List.dropWhile_sublist p).subset hx

private theorem mem_takeWhile' {p : ℕ → Bool} {c : Vertex} {x : ℕ}
    (hx : x ∈ c.takeWhile p) : x ∈ c :=
  (List.takeWhile_sublist p).subset hx

private theorem block_spec {n : ℕ} (c : StrictCuts n)
    (hn : 26 ≤ n) (hd : 13 ∣ n)
    (hrest : c.val.dropWhile (below 12) ≠ []) :
    let b := block c.val
    b.join b.localCuts = c.val ∧
    (∀ x ∈ b.before, x < 12) ∧
    (∀ x ∈ b.after, blockStart b.index + 13 ≤ x ∧ x < n - 1) ∧
    blockStart b.index + 13 ≤ n - 1 ∧
    1 ≤ b.localCuts.length ∧ b.localCuts.length ≤ 12 ∧ Local b.localCuts.length b.localCuts := by
  let rest := c.val.dropWhile (below 12)
  have hs : rest.Pairwise (· < ·) :=
    c.property.2.1.sublist (List.dropWhile_sublist _)
  obtain ⟨x, tail, he⟩ : ∃ x tail, rest = x :: tail := by
    cases ht : rest with
    | nil => exact False.elim (hrest ht)
    | cons x tail => exact ⟨x, tail, rfl⟩
  have hxmem : x ∈ rest := by simp [he]
  have hxlo : 12 ≤ x := dropWhile_ge c.property.2.1 hxmem
  have hxhi := c.property.2.2 x (mem_dropWhile' hxmem)
  let k := blockIndex x
  let stop := blockStart k + 13
  obtain ⟨hlo, hhi⟩ := block_floor hxlo
  have hall : ∀ y ∈ rest, blockStart k ≤ y := by
    intro y hy
    rw [he] at hy hs
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hlo
    · exact hlo.trans (Nat.le_of_lt ((List.pairwise_cons.mp hs).1 y hy))
  have hstart : (block c.val).index = k := by
    change blockIndex (rest.headD 12) = blockIndex x
    rw [he]
    rfl
  have hmid : (block c.val).localCuts = (rest.takeWhile (below stop)).map (· - blockStart k) := by
    change (rest.takeWhile (below (blockStart (block c.val).index + 13))).map
      (· - blockStart (block c.val).index) = _
    rw [hstart]
  have hafter : (block c.val).after = rest.dropWhile (below stop) := by
    change rest.dropWhile (below (blockStart (block c.val).index + 13)) = _
    rw [hstart]
  have hmap : ((block c.val).localCuts.map (blockStart k + ·)) =
      rest.takeWhile (below stop) := by
    rw [hmid, List.map_map]
    nth_rw 2 [← List.map_id (l := rest.takeWhile (below stop))]
    exact List.map_congr_left (fun y hy => by
      have := hall y (mem_takeWhile' hy)
      simp only [Function.comp_apply, id_eq]
      omega)
  have hfull : stop ≤ n - 1 := by
    obtain ⟨m, hm⟩ := hd
    dsimp [stop, blockStart] at *
    omega
  have hjoin : (block c.val).join (block c.val).localCuts = c.val := by
    unfold Block.join
    rw [hstart, hmap, hafter, List.append_assoc, List.takeWhile_append_dropWhile]
    exact List.takeWhile_append_dropWhile
  refine ⟨hjoin, fun _ => takeWhile_lt, ?_, hstart ▸ hfull, ?_, ?_, ?_⟩
  · rw [hstart, hafter]
    exact fun y hy => ⟨dropWhile_ge hs hy,
      c.property.2.2 y (mem_dropWhile' (mem_dropWhile' hy))⟩
  · rw [hmid, List.length_map, he, List.takeWhile_cons_of_pos]
    · simp
    · exact decide_eq_true hhi
  · have h := congrArg List.length hjoin
    simp only [Block.join, List.length_append, List.length_map, c.property.1] at h
    omega
  · refine ⟨rfl, ?_, ?_⟩
    · rw [hmid, List.pairwise_map]
      apply (hs.sublist (List.takeWhile_sublist _)).imp_of_mem
      intro y z hy _ hyz
      have := hall y (mem_takeWhile' hy)
      omega
    · intro y hy
      rw [hmid] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      have hh : z < stop := takeWhile_lt hz
      dsimp [stop] at hh
      omega

private theorem sum_shift (l : Vertex) (b : ℕ) :
    (l.map (b + ·)).sum = b * l.length + l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]
    omega

private theorem cutSum_lower {n : ℕ} (hn : 13 ≤ n) (c : StrictCuts n) :
    66 ≤ c.val.sum := by
  have h := strictList_sum ((strictEquiv hn).symm c)
  have he := congrArg Subtype.val ((strictEquiv hn).apply_symm_apply c)
  change strictList ((strictEquiv hn).symm c) = c.val at he
  rw [he] at h
  omega

private def HasBlock (c : Vertex) : Prop :=
  c.dropWhile (below 12) ≠ []

private instance {v : Vertex} : Decidable (HasBlock v) :=
  inferInstanceAs (Decidable (v.dropWhile (below 12) ≠ []))

private theorem noBlock_eq {n : ℕ} (c : StrictCuts n) (hc : ¬ HasBlock c.val) :
    c.val = List.range 12 := by
  have hnil : c.val.dropWhile (below 12) = [] := Classical.not_not.mp hc
  have ht : c.val.takeWhile (below 12) = c.val := by
    simpa only [hnil, List.append_nil] using
      (List.takeWhile_append_dropWhile (p := below 12) (l := c.val))
  have hp : c.val.Subperm (List.range 12) :=
    List.subperm_of_subset (c.property.2.1.imp (fun h => Nat.ne_of_lt h)) (fun x hx =>
      List.mem_range.mpr (takeWhile_lt (ht ▸ hx)))
  have hs := List.sublist_of_subperm_of_pairwise hp
    (c.property.2.1.imp (fun h => Nat.le_of_lt h))
    (List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h))
  exact hs.eq_of_length (by rw [c.property.1, List.length_range])

/-- Data held fixed while the local subset varies in the first occupied full block. -/
@[ext] private structure Frame (n : ℕ) where
  index : ℕ
  before : Vertex
  after : Vertex
  count : ℕ
  before_lt : ∀ x ∈ before, x < 12
  after_ge : ∀ x ∈ after, blockStart index + 13 ≤ x
  after_lt : ∀ x ∈ after, x < n - 1
  before_sorted : before.Pairwise (· < ·)
  after_sorted : after.Pairwise (· < ·)
  full : blockStart index + 13 ≤ n - 1
  count_pos : 1 ≤ count
  length_eq : before.length + count + after.length = 12

private theorem Frame.count_le {n : ℕ} (f : Frame n) : f.count ≤ 12 := by
  have := f.length_eq
  omega

private def Frame.block {n : ℕ} (f : Frame n) (u : Vertex) : Block :=
  ⟨f.index, f.before, u, f.after⟩

private def Frame.join {n : ℕ} (f : Frame n) (u : Vertex) : Vertex := (f.block u).join u

private theorem Frame.hasBlock {n : ℕ} (f : Frame n) {u : Vertex} (hu : Local f.count u) :
    HasBlock (f.join u) := by
  have hlt : ∀ x ∈ f.before, below 12 x = true := fun x hx => by simp [below, f.before_lt x hx]
  unfold HasBlock Frame.join Block.join Frame.block
  rw [List.append_assoc, List.dropWhile_append_of_pos hlt]
  cases u with
  | nil =>
    have h := hu.1
    have := f.count_pos
    simp only [List.length_nil] at h
    omega
  | cons x xs =>
    simp only [List.map_cons, List.cons_append]
    rw [List.dropWhile_cons_of_neg]
    · simp
    · intro h
      have hs : blockStart f.index + x < 12 := of_decide_eq_true h
      unfold blockStart at hs
      omega

private theorem frame_block_join {n : ℕ} (f : Frame n) {u : Vertex} (hu : Local f.count u) :
    block (f.join u) = f.block u :=
  block_from_join (b := f.block u) f.before_lt f.after_ge (by
    intro h
    have := hu.1
    have := f.count_pos
    simp [h] at *
    omega) hu.2.2

private def Frame.toCuts {n : ℕ} (f : Frame n) {u : Vertex} (hu : Local f.count u) :
    StrictCuts n := by
  refine ⟨f.join u, ?_, ?_, ?_⟩
  · simpa only [Frame.join, Frame.block, Block.join, List.length_append, List.length_map, hu.1]
      using f.length_eq
  · have hm (x : ℕ) (hx : x ∈ u.map (blockStart f.index + ·)) :
        blockStart f.index ≤ x ∧ x < blockStart f.index + 13 := by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hu.2.2 y hy
      omega
    simp only [Frame.join, Frame.block, Block.join, List.pairwise_append, List.pairwise_map]
    refine ⟨⟨f.before_sorted, hu.2.1.imp (fun h => by omega), ?_⟩, f.after_sorted, ?_⟩
    · intro x hx y hy
      have := f.before_lt x hx
      have hy' := (hm y hy).1
      unfold blockStart at hy'
      omega
    · intro x hx y hy
      have hy' := f.after_ge y hy
      rcases List.mem_append.mp hx with hx | hx
      · have := f.before_lt x hx
        unfold blockStart at hy'
        omega
      · exact (hm x hx).2.trans_le hy'
  · intro x hx
    simp only [Frame.join, Frame.block, Block.join, List.mem_append, List.mem_map] at hx
    have hf := f.full
    rcases hx with (hx | ⟨y, hy, rfl⟩) | hx
    · have := f.before_lt x hx
      unfold blockStart at hf
      omega
    · have := hu.2.2 y hy
      omega
    · exact f.after_lt x hx

private def frameOf {n : ℕ} (hn : 26 ≤ n) (hd : 13 ∣ n) (c : StrictCuts n)
    (hc : HasBlock c.val) : Frame n where
  index := (block c.val).index
  before := (block c.val).before
  after := (block c.val).after
  count := (block c.val).localCuts.length
  before_lt := (block_spec c hn hd hc).2.1
  after_ge x hx := ((block_spec c hn hd hc).2.2.1 x hx).1
  after_lt x hx := ((block_spec c hn hd hc).2.2.1 x hx).2
  before_sorted := c.property.2.1.sublist (List.takeWhile_sublist _)
  after_sorted :=
    (c.property.2.1.sublist (List.dropWhile_sublist _)).sublist (List.dropWhile_sublist _)
  full := (block_spec c hn hd hc).2.2.2.1
  count_pos := (block_spec c hn hd hc).2.2.2.2.1
  length_eq := by
    have h := congrArg List.length (block_spec c hn hd hc).1
    simpa only [Block.join, List.length_append, List.length_map, c.property.1] using h

private def initialCut {n : ℕ} (hn : 13 ≤ n) : StrictCuts n :=
  ⟨List.range 12, List.length_range, List.pairwise_lt_range, fun x hx => by
    have := List.mem_range.mp hx
    omega⟩

private theorem initialCut_noBlock {n : ℕ} (hn : 13 ≤ n) : ¬ HasBlock (initialCut hn).val := by
  change ¬ HasBlock (List.range 12)
  decide +kernel

private abbrev LocalCut (k : ℕ) := {u : Vertex // Local k u}

private def blockEquiv {n : ℕ} (hn : 26 ≤ n) (hd : 13 ∣ n) :
    StrictCuts n ≃ Unit ⊕ (Σ f : Frame n, LocalCut f.count) where
  toFun c := if hc : HasBlock c.val then
    .inr ⟨frameOf hn hd c hc, (block c.val).localCuts, (block_spec c hn hd hc).2.2.2.2.2.2⟩
    else .inl ()
  invFun
    | .inl _ => initialCut (by omega)
    | .inr ⟨f, u⟩ => f.toCuts u.property
  left_inv c := by
    dsimp only
    by_cases hc : HasBlock c.val
    · rw [dite_eq_left hc]
      exact Subtype.ext (block_spec c hn hd hc).1
    · rw [dite_eq_right hc]
      exact Subtype.ext (noBlock_eq c hc).symm
  right_inv := by
    rintro (_ | ⟨f, u⟩)
    · rename_i x
      cases x
      exact dite_eq_right (initialCut_noBlock _)
    · dsimp only
      have hb : HasBlock (f.toCuts u.property).val := f.hasBlock u.property
      rw [dite_eq_left hb]
      apply congrArg Sum.inr
      apply Sigma.ext
      · apply Frame.ext <;>
          simp [frameOf, Frame.toCuts, frame_block_join f u.property, Frame.block, u.property.1]
      · apply (Subtype.heq_iff_coe_eq (fun v => by
          change Local (block (f.join u.val)).localCuts.length v ↔ Local f.count v
          rw [frame_block_join f u.property]
          change Local u.val.length v ↔ Local f.count v
          rw [u.property.1])).mpr
        change (block (f.join u.val)).localCuts = u.val
        rw [frame_block_join f u.property]
        rfl

private abbrev Anchor (n : ℕ) := Σ f : Frame n, Representative f.count

private def Anchor.key {n : ℕ} (a : Anchor n) : Block := a.1.block a.2.val

private theorem anchorKey_injective {n : ℕ} : Function.Injective (Anchor.key (n := n)) := by
  rintro ⟨f, d⟩ ⟨g, e⟩ h
  have hindex := congrArg Block.index h
  have hbefore := congrArg Block.before h
  have hafter := congrArg Block.after h
  have hrep := congrArg Block.localCuts h
  change d.val = e.val at hrep
  have hcount : f.count = g.count := by rw [← d.property.1.1, hrep, e.property.1.1]
  have hframe : f = g := Frame.ext hindex hbefore hafter hcount
  subst g
  exact congrArg (Sigma.mk f) (Subtype.ext hrep)

private def correctionKey (n t : ℕ) : Block :=
  if t + 1 < n / 13 then ⟨t, List.range 11, [12], []⟩
  else if n = 26 then ⟨0, List.range 10, [6, 12], []⟩
  else ⟨0, List.range 10, [12], [n - 3]⟩

private def Marked (n : ℕ) (b : Block) : Prop :=
  b = correctionKey n b.index ∨ b = correctionKey n (n / 13 - 1)

private instance {n : ℕ} {b : Block} : Decidable (Marked n b) := by
  unfold Marked
  infer_instance

private def blockBase (b : Block) (k : ℕ) : ℕ := cutRank (b.join (List.range k))

private theorem blockBase_eq (b : Block) (k : ℕ) :
    blockBase b k = b.before.sum +
      (blockStart b.index * k + (List.range k).sum) + b.after.sum - 66 := by
  simp only [blockBase, Block.join, cutRank, List.sum_append, sum_shift, List.length_range]

private def Anchor.base {n : ℕ} (a : Anchor n) : ℕ :=
  blockBase a.key a.1.count + weight a.2.val


private def cutStatistic (n : ℕ) (c : Vertex) : ℕ :=
  if HasBlock c then
    let b := block c
    let d := representative b.localCuts
    let j := (phase b.localCuts).val
    let base := blockBase b b.localCuts.length + weight d
    if Marked n { b with localCuts := d } then 13 * (base + j)
    else base + j * (n + 1)
  else 0

/-- The exponent computed from twelve shifted prefix cuts, their first full block,
and the Dyck representative and phase of the local cuts. -/
def statistic {n : ℕ} (p : Composition 12 n) : ℕ :=
  if hn : 13 ≤ n then cutStatistic n ((compositionStrictCuts hn) p).val else 0

/-- The generating polynomial over ordered positive thirteen-part compositions. -/
noncomputable def compositionPolynomial (n : ℕ) : ℤ[X] :=
  ∑ p : Composition 12 n, X ^ statistic p

private theorem range_sum_lower (u : Vertex) (hs : u.Pairwise (· < ·)) (a : ℕ)
    (ha : ∀ x ∈ u, a ≤ x) : (List.range u.length).sum + a * u.length ≤ u.sum := by
  induction u generalizing a with
  | nil => simp
  | cons x xs ih =>
    have h := List.pairwise_cons.mp hs
    have hx := ha x (by simp)
    have hy := ih h.2 (a + 1) (fun y hy => by have := h.1 y hy; omega)
    simp only [List.length_cons, List.range_succ, List.sum_append, List.sum_cons, List.sum_nil,
      Nat.add_mul, Nat.one_mul, Nat.mul_succ, Nat.add_zero] at hy ⊢
    omega

private theorem Frame.cutRank_join {n : ℕ} (hn : 13 ≤ n) (f : Frame n)
    {u : Vertex} (hu : Local f.count u) :
    cutRank (f.join u) = blockBase (f.block u) f.count + rawRank u := by
  have hmin : Local f.count (List.range f.count) :=
    ⟨List.length_range, List.pairwise_lt_range, fun x hx =>
      (List.mem_range.mp hx).trans_le (f.count_le.trans (by decide))⟩
  have hbase := cutSum_lower hn (f.toCuts hmin)
  change 66 ≤ (f.join (List.range f.count)).sum at hbase
  have hsum := range_sum_lower u hu.2.1 0 (fun _ _ => Nat.zero_le _)
  simp only [Nat.zero_mul, Nat.add_zero, hu.1] at hsum
  simp only [cutRank, blockBase, rawRank, Frame.join, Frame.block, Block.join,
    List.sum_append, sum_shift, List.length_range, hu.1] at hbase ⊢
  omega

private theorem stat_join {n : ℕ} (f : Frame n) (u : LocalCut f.count) :
    let q := orbitEquiv f.count_pos f.count_le u
    let a : Anchor n := ⟨f, q.1⟩
    cutStatistic n (f.join u.val) =
      if Marked n a.key then 13 * (a.base + q.2.val)
      else a.base + q.2.val * (n + 1) := by
  have hb := f.hasBlock u.property
  unfold cutStatistic
  rw [ite_eq_left hb, frame_block_join f u.property]
  let d := representative u.val
  let j := (phase u.val).val
  have hb' : blockBase (f.block u.val) f.count = blockBase (f.block d) f.count := rfl
  change (if Marked n (f.block d) then
      13 * (blockBase (f.block u.val) u.val.length + weight d + j)
    else blockBase (f.block u.val) u.val.length + weight d + j * (n + 1)) =
    if Marked n (f.block d) then 13 * (blockBase (f.block d) f.count + weight d + j)
    else blockBase (f.block d) f.count + weight d + j * (n + 1)
  rw [u.property.1, hb']

private def correctionAnchor {n : ℕ} (hn : 26 ≤ n) (hd : 13 ∣ n) (t : Fin (n / 13)) :
    Anchor n := by
  have hn' := Nat.dvd_iff_mod_eq_zero.mp hd
  have single : Local 1 [12] ∧ dyck [12] = true := by unfold Local; decide +kernel
  have pair : Local 2 [6, 12] ∧ dyck [6, 12] = true := by unfold Local; decide +kernel
  by_cases ht : t.val + 1 < n / 13
  · refine ⟨⟨t.val, List.range 11, [], 1, ?_, by simp, by simp, List.pairwise_lt_range, by simp,
        ?_, by decide, by decide⟩, ⟨[12], single⟩⟩
    · exact fun x hx => (List.mem_range.mp hx).trans (by decide)
    · unfold blockStart
      omega
  · by_cases he : n = 26
    · subst n
      exact ⟨⟨0, List.range 10, [], 2, by decide, by decide, by decide, List.pairwise_lt_range,
        by decide, by decide, by decide, by decide⟩, ⟨[6, 12], pair⟩⟩
    · refine ⟨⟨0, List.range 10, [n - 3], 1, by decide, ?_, ?_, List.pairwise_lt_range,
        by simp, ?_, by decide, by simp⟩, ⟨[12], single⟩⟩
      · simp only [List.mem_singleton, forall_eq, blockStart]
        omega
      · simp only [List.mem_singleton, forall_eq]
        omega
      · unfold blockStart
        omega

private theorem correction_key {n : ℕ} (hn : 26 ≤ n) (hd : 13 ∣ n) (t : Fin (n / 13)) :
    (correctionAnchor hn hd t).key = correctionKey n t.val := by
  unfold correctionAnchor correctionKey
  split
  · simp only [Anchor.key, Frame.block]
  · split
    · subst n
      rfl
    · rfl

private theorem correction_base {n : ℕ} (hn : 26 ≤ n) (hd : 13 ∣ n) (t : Fin (n / 13)) :
    (correctionAnchor hn hd t).base = 1 + 13 * t.val := by
  have hn' := Nat.dvd_iff_mod_eq_zero.mp hd
  have ht := t.isLt
  have len : (correctionAnchor hn hd t).key.localCuts.length =
      (correctionAnchor hn hd t).1.count := (correctionAnchor hn hd t).2.property.1.1
  change blockBase (correctionAnchor hn hd t).key (correctionAnchor hn hd t).1.count +
    weight (correctionAnchor hn hd t).key.localCuts = _
  rw [← len]
  rw [correction_key]
  rw [blockBase_eq]
  unfold correctionKey
  have h₁ : (List.range 11).sum = 55 := by decide
  have h₂ : (List.range 10).sum = 45 := by decide
  have h₃ : weight [12] = 0 := by decide +kernel
  split
  · change (List.range 11).sum + (blockStart t.val * 1 + (List.range 1).sum) +
      [].sum - 66 + weight [12] = _
    rw [h₁, h₃]
    simp [blockStart]
    omega
  · split
    · have h : t.val = 1 := by omega
      rw [h]
      decide +kernel
    · change (List.range 10).sum + (blockStart 0 * 1 + (List.range 1).sum) +
        [n - 3].sum - 66 + weight [12] = _
      rw [h₂, h₃]
      simp only [blockStart, Nat.mul_zero, Nat.add_zero, Nat.mul_one,
        show (List.range 1).sum = 0 by decide, List.sum_singleton]
      omega

private def RegularOrExtra {n : ℕ} (hn : 26 ≤ n) (hd : 13 ∣ n) :
    Fin (n / 13) ≃ {a : Anchor n // Marked n a.key} where
  toFun t := ⟨correctionAnchor hn hd t, by
    have ht := t.isLt
    rw [Marked, correction_key]
    by_cases h : t.val + 1 < n / 13
    · left
      have hi : (correctionKey n t.val).index = t.val := by rw [correctionKey, ite_eq_left h]
      rw [hi]
    · right
      rw [show t.val = n / 13 - 1 by omega]⟩
  invFun a :=
    ⟨if a.val.key = correctionKey n (n / 13 - 1) then n / 13 - 1 else a.val.key.index, by
      have h := a.val.1.full
      change blockStart a.val.key.index + 13 ≤ n - 1 at h
      unfold blockStart at h
      split <;> omega⟩
  left_inv t := by
    apply Fin.ext
    change (if (correctionAnchor hn hd t).key = correctionKey n (n / 13 - 1)
      then n / 13 - 1 else (correctionAnchor hn hd t).key.index) = t.val
    have ht := t.isLt
    rw [correction_key]
    by_cases h : t.val + 1 < n / 13
    · have hne : correctionKey n t.val ≠ correctionKey n (n / 13 - 1) := by
        intro he
        have hpre := congrArg Block.before he
        rw [correctionKey, ite_eq_left h] at hpre
        rw [correctionKey, ite_eq_right (by omega)] at hpre
        split at hpre <;> exact (by decide : List.range 11 ≠ List.range 10) hpre
      rw [ite_eq_right hne, correctionKey, ite_eq_left h]
    · have ht' : t.val = n / 13 - 1 := by omega
      rw [ite_eq_left (congrArg (correctionKey n) ht'), ht']
  right_inv a := by
    apply Subtype.ext
    apply anchorKey_injective
    rw [correction_key]
    change correctionKey n (if a.val.key = correctionKey n (n / 13 - 1)
      then n / 13 - 1 else a.val.key.index) = a.val.key
    split
    · rename_i h
      exact h.symm
    · rename_i h
      exact (a.property.resolve_right h).symm

@[instance_reducible] private noncomputable def frameFintype {n : ℕ} (hn : 26 ≤ n) (hd : 13 ∣ n)
    [Fintype (StrictCuts n)] : Fintype (Frame n) := by
  let u (f : Frame n) : LocalCut f.count :=
    ⟨List.range f.count, List.length_range, List.pairwise_lt_range, fun x hx =>
      (List.mem_range.mp hx).trans_le (f.count_le.trans (by decide))⟩
  exact Fintype.ofInjective
    (fun f => (blockEquiv hn hd).symm (.inr ⟨f, u f⟩))
    (fun f g h => congrArg Sigma.fst (Sum.inr.inj ((blockEquiv hn hd).symm.injective h)))

private theorem raw_sum {n : ℕ} (hn : 26 ≤ n) (hd : 13 ∣ n)
    [Fintype (StrictCuts n)] [Fintype (Frame n)] :
    letI : ∀ f : Frame n, Fintype (Representative f.count) :=
      fun f => representativeFintype f.count
    (∑ c : StrictCuts n, X ^ cutRank c.val) =
      1 + ∑ a : Anchor n, X ^ a.base * series 13 1 := by
  let : ∀ f : Frame n, Fintype (Representative f.count) := fun f => representativeFintype f.count
  let : ∀ f : Frame n, Fintype (LocalCut f.count) := fun f => localFintype f.count
  rw [← (blockEquiv hn hd).symm.sum_comp (fun c : StrictCuts n => X ^ cutRank c.val)]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  have zeroRank : cutRank (List.range 12) = 0 := by decide
  have left : (∑ x : Unit, (X : ℤ[X]) ^ cutRank
      ((blockEquiv hn hd).symm (.inl x)).val) = 1 := by
    simp [blockEquiv, initialCut, zeroRank]
  rw [left]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  let b := blockBase (f.block []) f.count
  have hbase (u : Vertex) : blockBase (f.block u) f.count = b := rfl
  change (∑ u : LocalCut f.count, (X : ℤ[X]) ^ cutRank (f.join u.val)) =
    ∑ d : Representative f.count, X ^ (blockBase (f.block d.val) f.count + weight d.val) * series 13 1
  simp only [Frame.cutRank_join (by omega : 13 ≤ n) f (Subtype.property _), hbase, pow_add]
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  change X ^ b * rawPolynomial f.count = X ^ b * (dyckPolynomial f.count * series 13 1)
  rw [raw_weight_sum f.count f.count_pos f.count_le,
    dyck_weight_sum f.count f.count_pos f.count_le]

private theorem correction_series {n : ℕ} (hd : 13 ∣ n) (step : ℕ) :
    1 + (∑ t : Fin (n / 13), ∑ j : Fin 13, (X : ℤ[X]) ^ ((1 + 13 * t.val + j.val) * step)) =
      series (n + 1) step := by
  have hn : (n / 13) * 13 = n := Nat.div_mul_cancel hd
  let e : Fin (n / 13) × Fin 13 ≃ Fin n := finProdFinEquiv.trans (finCongr hn)
  have hval (p : Fin (n / 13) × Fin 13) : (e p).val = p.2.val + 13 * p.1.val := rfl
  rw [← Fintype.sum_prod_type (f := fun p : Fin (n / 13) × Fin 13 =>
    (X : ℤ[X]) ^ ((1 + 13 * p.1.val + p.2.val) * step))]
  unfold series
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_mul, pow_zero, Fin.val_succ]
  congr 1
  rw [← e.sum_comp (fun i : Fin n => (X : ℤ[X]) ^ ((i.val + 1) * step))]
  apply Finset.sum_congr rfl
  intro p _
  rw [hval]
  ac_rfl

private theorem transport {n : ℕ} (hn : 26 ≤ n) (hd : 13 ∣ n)
    [Fintype (StrictCuts n)] :
    series 13 1 * (∑ c : StrictCuts n, X ^ cutStatistic n c.val) =
      (∑ c : StrictCuts n, X ^ cutRank c.val) * series 13 (n + 1) := by
  classical
  let := frameFintype hn hd
  let : ∀ f : Frame n, Fintype (Representative f.count) := fun f => representativeFintype f.count
  let : ∀ f : Frame n, Fintype (LocalCut f.count) := fun f => localFintype f.count
  let : Fintype {a : Anchor n // Marked n a.key} := Fintype.ofEquiv _ (RegularOrExtra hn hd)
  let : Fintype {a : Anchor n // ¬ Marked n a.key} := Fintype.ofFinite _
  let W := ∑ a : {a : Anchor n // ¬ Marked n a.key}, (X : ℤ[X]) ^ a.val.base
  have splitAnchors (f : Anchor n → ℤ[X]) :
      (∑ a : Anchor n, f a) = (∑ t : Fin (n / 13), f (correctionAnchor hn hd t)) +
        ∑ a : {a : Anchor n // ¬ Marked n a.key}, f a.val := by
    rw [← (Equiv.sumCompl (fun a : Anchor n => Marked n a.key)).sum_comp f]
    simp only [Fintype.sum_sum_type, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    rw [← (RegularOrExtra hn hd).sum_comp (fun a => f a.val)]
    rfl
  have oldWeights : (∑ c : StrictCuts n, X ^ cutRank c.val) =
      series (n + 1) 1 + W * series 13 1 := by
    rw [raw_sum hn hd, splitAnchors]
    dsimp only [W]
    rw [Finset.sum_mul, ← add_assoc]
    congr 1
    rw [← correction_series hd]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    simp only [series, Finset.mul_sum, correction_base hn hd, Nat.mul_one, ← pow_add]
  let phaseWeight (a : Anchor n) (j : Fin 13) : ℤ[X] :=
    X ^ (if Marked n a.key then 13 * (a.base + j.val) else a.base + j.val * (n + 1))
  have markedWeights :
      1 + (∑ t : Fin (n / 13), ∑ j : Fin 13, phaseWeight (correctionAnchor hn hd t) j) =
        series (n + 1) 13 := by
    rw [← correction_series hd]
    apply congrArg (1 + ·)
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro j _
    have hm := ((RegularOrExtra hn hd) t).property
    change Marked n (correctionAnchor hn hd t).key at hm
    simp only [phaseWeight, ite_eq_left hm, correction_base hn hd, Nat.mul_comm 13]
  have residualWeights :
      (∑ a : {a : Anchor n // ¬ Marked n a.key}, ∑ j : Fin 13, phaseWeight a.val j) =
        W * series 13 (n + 1) := by
    unfold W
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [phaseWeight, ite_eq_right a.property, series, Finset.mul_sum, pow_add]
  have newWeights : (∑ c : StrictCuts n, X ^ cutStatistic n c.val) =
      series (n + 1) 13 + W * series 13 (n + 1) := by
    rw [← (blockEquiv hn hd).symm.sum_comp (fun c : StrictCuts n => X ^ cutStatistic n c.val),
      Fintype.sum_sum_type, Fintype.sum_sigma]
    have left : (∑ x : Unit, (X : ℤ[X]) ^ cutStatistic n
        ((blockEquiv hn hd).symm (.inl x)).val) = 1 := by
      simp [blockEquiv, cutStatistic, initialCut_noBlock]
    rw [left]
    have right (f : Frame n) :
        (∑ u : LocalCut f.count, (X : ℤ[X]) ^ cutStatistic n (f.join u.val)) =
          ∑ d : Representative f.count, ∑ j : Fin 13, phaseWeight ⟨f, d⟩ j := by
      rw [← (orbitEquiv f.count_pos f.count_le).symm.sum_comp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro j _
      let e := orbitEquiv f.count_pos f.count_le
      have h := stat_join f (e.symm (d, j))
      change cutStatistic n (f.join (e.symm (d, j)).val) =
        (let q := e (e.symm (d, j))
         let a : Anchor n := ⟨f, q.1⟩
         if Marked n a.key then 13 * (a.base + q.2.val) else a.base + q.2.val * (n + 1)) at h
      rw [e.apply_symm_apply] at h
      exact congrArg ((X : ℤ[X]) ^ ·) h
    change 1 + (∑ f : Frame n, ∑ u : LocalCut f.count, (X : ℤ[X]) ^
      cutStatistic n (f.join u.val)) = _
    simp only [right]
    rw [← Fintype.sum_sigma', splitAnchors, ← add_assoc, markedWeights, residualWeights]
  have hseries : series 13 1 * series (n + 1) 13 = series (n + 1) 1 * series 13 (n + 1) := by
    have hX : (X : ℤ[X]) ≠ 1 := by simpa only [C_1] using X_ne_C (1 : ℤ)
    apply mul_right_cancel₀ (sub_ne_zero.mpr hX)
    calc
      _ = series (n + 1) 13 * (series 13 1 * (X ^ 1 - 1)) := by rw [pow_one]; ac_rfl
      _ = X ^ ((n + 1) * 13) - 1 := by rw [series_mul_step, Nat.mul_one, series_mul_step]
      _ = series 13 (n + 1) * (series (n + 1) 1 * (X ^ 1 - 1)) := by
        rw [series_mul_step, Nat.mul_one, series_mul_step, Nat.mul_comm (n + 1)]
      _ = _ := by rw [pow_one]; ac_rfl
  rw [oldWeights, newWeights, mul_add, add_mul, hseries]
  congr 1
  ac_rfl

/-- The noncoprime thirteen-part case of Prellberg's direct-statistic problem. -/
theorem composition_identity (n : ℕ) (hn : 26 ≤ n) (hd : 13 ∣ n) :
    (series 13 1 * compositionPolynomial n = gauss (n - 1) 12 * series 13 (n + 1)) ∧
      series 13 1 ≠ 0 := by
  have hmin : 13 ≤ n := by omega
  let := cutsFintype hmin
  refine ⟨?_, ?_⟩
  · have h := transport hn hd
    rw [← gauss_cuts hmin] at h
    rw [← (compositionStrictCuts hmin).sum_comp
      (fun c : StrictCuts n => (X : ℤ[X]) ^ cutStatistic n c.val)] at h
    simpa only [compositionPolynomial, statistic, dite_eq_left hmin] using h
  · intro h
    have he := congrArg (fun p : ℤ[X] => p.eval 1) h
    simp [series, eval_finsetSum] at he

end D5.S3.Combinatorics.Compositions.PrellbergThirteenPart
