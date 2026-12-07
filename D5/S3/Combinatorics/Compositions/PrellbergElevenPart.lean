/- GID: D5/S3/Combinatorics/Compositions/PrellbergElevenPart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergElevenPart
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: []
   utility: none
   digest: Strict cut ribbons realize the eleven-part quotient at multiples of eleven. -/

import D5.S3.Combinatorics.Compositions.PrellbergSevenPart
import D5.S3.Combinatorics.Compositions.PrellbergElevenPartRibbons

/-! Strict cut ribbons for the noncoprime eleven-part case of Prellberg's Problem 2. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergElevenPart

open PrellbergSevenPart (Composition Point compositionEquiv)
open PrellbergFourPart (series series_mul_step)
open CylindricPartition.LiUncuDefs (gauss)
open Polynomial
open scoped BigOperators

open PrellbergElevenPartRibbons (Local localPath localRibbon)

private abbrev Vertex := List ℕ

/-- The ten strictly increasing prefix cuts, shifted to start at zero. -/
def StrictCuts (n : ℕ) :=
  {cuts : List ℕ // cuts.length = 10 ∧ cuts.Pairwise (· < ·) ∧ ∀ t ∈ cuts, t < n - 1}

private def strictList {L : ℕ} (p : Point 10 L) : Vertex :=
  List.ofFn (fun i : Fin 10 => p.val i + i.val)

private theorem strictList_valid {L : ℕ} (p : Point 10 L) :
    (strictList p).length = 10 ∧ (strictList p).Pairwise (· < ·) ∧
      ∀ t ∈ strictList p, t < L + 10 := by
  refine ⟨List.length_ofFn, List.pairwise_iff_getElem.mpr ?_, ?_⟩
  · intro i j hi hj hij
    simp only [strictList, List.getElem_ofFn]
    have hm := p.property.1 (show (⟨i, by simpa [strictList] using hi⟩ : Fin 10) ≤
      ⟨j, by simpa [strictList] using hj⟩ from Nat.le_of_lt hij)
    omega
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    have hm := p.property.2 i
    have hi := i.isLt
    omega

private def cutAt {n : ℕ} (cuts : StrictCuts n) (i : Fin 10) : ℕ :=
  cuts.val[i.val]'(by rw [cuts.property.1]; exact i.isLt)

private theorem cutAt_strict {n : ℕ} (cuts : StrictCuts n) :
    StrictMono (cutAt cuts) := by
  intro i j hij
  exact List.pairwise_iff_get.mp cuts.property.2.1
    (i.cast cuts.property.1.symm) (j.cast cuts.property.1.symm) hij

private theorem cutAt_lower {n : ℕ} (cuts : StrictCuts n) (i : Fin 10) :
    i.val ≤ cutAt cuts i := by
  refine Fin.inductionOn i (Nat.zero_le _) (fun j h => ?_)
  have hs := cutAt_strict cuts (Fin.castSucc_lt_succ (i := j))
  change j.val ≤ cutAt cuts j.castSucc at h
  change j.val + 1 ≤ cutAt cuts j.succ
  omega

private theorem cutAt_upper {n : ℕ} (cuts : StrictCuts n) (i : Fin 10) :
    cutAt cuts i ≤ n - 11 + i.val := by
  refine Fin.reverseInduction ?_ (fun j h => ?_) i
  · have ht : 9 < cuts.val.length := by rw [cuts.property.1]; decide
    have h := cuts.property.2.2 _ (List.getElem_mem ht)
    change cutAt cuts (Fin.last 9) < n - 1 at h
    change cutAt cuts (Fin.last 9) ≤ n - 11 + 9
    omega
  · have hs := cutAt_strict cuts (Fin.castSucc_lt_succ (i := j))
    change cutAt cuts j.succ ≤ n - 11 + (j.val + 1) at h
    change cutAt cuts j.castSucc ≤ n - 11 + j.val
    omega
private def slackPoint {n : ℕ} (cuts : StrictCuts n) : Point 10 (n - 11) :=
  ⟨fun i => cutAt cuts i - i.val, Fin.monotone_iff_le_succ.mpr (fun i => by
    have h := cutAt_strict cuts (Fin.castSucc_lt_succ (i := i))
    change cutAt cuts i.castSucc - i.val ≤ cutAt cuts i.succ - (i.val + 1)
    omega), fun i => by
      change cutAt cuts i - i.val ≤ n - 11
      have h := cutAt_upper cuts i
      omega⟩

private def strictEquiv {n : ℕ} (hn : 11 ≤ n) : Point 10 (n - 11) ≃ StrictCuts n where
  toFun p := ⟨strictList p, by
    have h := strictList_valid p
    have he : n - 11 + 10 = n - 1 := by omega
    simpa only [he] using h⟩
  invFun := slackPoint
  left_inv p := by
    apply Subtype.ext
    funext i
    change (List.ofFn (fun j : Fin 10 => p.val j + j.val))[i.val] - i.val = p.val i
    rw [List.getElem_ofFn, Nat.add_sub_cancel]
  right_inv cuts := by
    apply Subtype.ext
    change strictList (slackPoint cuts) = cuts.val
    have h (i : Fin 10) : (slackPoint cuts).val i + i.val = cutAt cuts i :=
      Nat.sub_add_cancel (cutAt_lower cuts i)
    unfold strictList
    simp only [h]
    apply List.ext_getElem
    · simp [cuts.property.1]
    · intro j hj hk
      rw [List.getElem_ofFn]
      rfl

/-- Sending each composition to its ten strict prefix cuts in `[0,n-2]`. -/
def compositionStrictCuts {n : ℕ} (hn : 11 ≤ n) :
    Composition 10 n ≃ StrictCuts n :=
  (compositionEquiv hn).trans (strictEquiv hn)

@[instance_reducible] private noncomputable def cutsFintype {n : ℕ} (hn : 11 ≤ n) :
    Fintype (StrictCuts n) :=
  Fintype.ofEquiv _ (strictEquiv hn)

private def cutRank (cuts : Vertex) : ℕ := cuts.sum - 45

private theorem strictList_sum {L : ℕ} (p : Point 10 L) :
    (strictList p).sum = (∑ i, p.val i) + 45 := by
  simp only [strictList, List.sum_ofFn, Finset.sum_add_distrib]
  congr 1

private theorem gauss_cuts {n : ℕ} (hn : 11 ≤ n) :
    letI := cutsFintype hn
    gauss (n - 1) 10 = ∑ c : StrictCuts n, X ^ cutRank c.val := by
  let := cutsFintype hn
  let revEquiv : Point 10 (n - 11) ≃ {v : Fin 10 → Fin (n - 11 + 1) // Antitone v} :=
    { toFun := fun p => ⟨fun i => ⟨p.val i.rev, Nat.lt_succ_of_le (p.property.2 _)⟩,
        fun _ _ hij => p.property.1 (Fin.rev_le_rev.mpr hij)⟩
      invFun := fun v => ⟨fun i => (v.val i.rev).val,
        ⟨fun _ _ hij => v.property (Fin.rev_le_rev.mpr hij),
          fun i => Nat.le_of_lt_succ (v.val i.rev).isLt⟩⟩
      left_inv := fun p => Subtype.ext (funext fun i => by simp)
      right_inv := fun v => Subtype.ext (funext fun i => Fin.ext (by simp)) }
  conv_lhs => rw [show n - 1 = (n - 11) + 10 by omega,
    CylindricPartition.LiUncu.gauss_rectangle]
  rw [← revEquiv.sum_comp, ← (strictEquiv hn).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  change X ^ (∑ j : Fin 10, p.val j.rev) = X ^ cutRank (strictList p)
  rw [cutRank, strictList_sum, Nat.add_sub_cancel]
  exact congrArg (fun e : ℕ => (X : ℤ[X]) ^ e) (Equiv.sum_comp Fin.revPerm p.val)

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

private def blockStart (k : ℕ) : ℕ := 10 + 11 * k

private def blockIndex (x : ℕ) : ℕ := (x - 10) / 11

private theorem block_floor {x : ℕ} (hx : 10 ≤ x) :
    blockStart (blockIndex x) ≤ x ∧ x < blockStart (blockIndex x) + 11 := by
  unfold blockIndex blockStart
  omega

private theorem block_index {x k : ℕ}
    (h₁ : blockStart k ≤ x) (h₂ : x < blockStart k + 11) : blockIndex x = k := by
  unfold blockIndex blockStart at *
  omega

private structure Block where
  index : ℕ
  before : Vertex
  localCuts : Vertex
  after : Vertex

private def Block.join (b : Block) (v : Vertex) : Vertex :=
  b.before ++ v.map (blockStart b.index + ·) ++ b.after

private def block (c : Vertex) : Block :=
  let rest := c.dropWhile (below 10)
  let k := blockIndex (rest.headD 10)
  let stop := blockStart k + 11
  ⟨k, c.takeWhile (below 10),
    (rest.takeWhile (below stop)).map (· - blockStart k), rest.dropWhile (below stop)⟩

private theorem block_join {b : Block} {v : Vertex}
    (hl : ∀ x ∈ b.before, x < 10) (hr : ∀ x ∈ b.after, blockStart b.index + 11 ≤ x)
    (hv : v ≠ []) (hv' : ∀ x ∈ v, x < 11) :
    block (b.join v) = { b with localCuts := v } := by
  have hlow : ∀ x ∈ v.map (blockStart b.index + ·) ++ b.after, 10 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      unfold blockStart
      omega
    · have := hr x hx
      unfold blockStart at this
      omega
  have hfirst := split_append hl hlow
  have hindex : blockIndex ((v.map (blockStart b.index + ·) ++ b.after).headD 10) = b.index := by
    cases v with
    | nil => contradiction
    | cons x xs =>
      change blockIndex (blockStart b.index + x) = b.index
      exact block_index (by omega) (by have := hv' x (by simp); omega)
  have hmid : ∀ x ∈ v.map (blockStart b.index + ·), x < blockStart b.index + 11 := by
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
    (hn : 22 ≤ n) (hd : 11 ∣ n)
    (hrest : c.val.dropWhile (below 10) ≠ []) :
    let b := block c.val
    b.join b.localCuts = c.val ∧
    (∀ x ∈ b.before, x < 10) ∧
    (∀ x ∈ b.after, blockStart b.index + 11 ≤ x ∧ x < n - 1) ∧
    blockStart b.index + 11 ≤ n - 1 ∧
    1 ≤ b.localCuts.length ∧ b.localCuts.length ≤ 10 ∧ Local b.localCuts.length b.localCuts := by
  let rest := c.val.dropWhile (below 10)
  have hs : rest.Pairwise (· < ·) :=
    c.property.2.1.sublist (List.dropWhile_sublist _)
  obtain ⟨x, tail, he⟩ : ∃ x tail, rest = x :: tail := by
    cases ht : rest with
    | nil => exact False.elim (hrest ht)
    | cons x tail => exact ⟨x, tail, rfl⟩
  have hxmem : x ∈ rest := by simp [he]
  have hxlo : 10 ≤ x := dropWhile_ge c.property.2.1 hxmem
  have hxhi := c.property.2.2 x (mem_dropWhile' hxmem)
  let k := blockIndex x
  let stop := blockStart k + 11
  obtain ⟨hlo, hhi⟩ := block_floor hxlo
  have hall : ∀ y ∈ rest, blockStart k ≤ y := by
    intro y hy
    rw [he] at hy hs
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hlo
    · exact hlo.trans (Nat.le_of_lt ((List.pairwise_cons.mp hs).1 y hy))
  have hstart : (block c.val).index = k := by
    change blockIndex (rest.headD 10) = blockIndex x
    rw [he]
    rfl
  have hmid : (block c.val).localCuts = (rest.takeWhile (below stop)).map (· - blockStart k) := by
    change (rest.takeWhile (below (blockStart (block c.val).index + 11))).map
      (· - blockStart (block c.val).index) = _
    rw [hstart]
  have hafter : (block c.val).after = rest.dropWhile (below stop) := by
    change rest.dropWhile (below (blockStart (block c.val).index + 11)) = _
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

private def cutPath (c : Vertex) : List Vertex :=
  let b := block c
  (localPath b.localCuts).map b.join

private theorem sum_shift (l : Vertex) (b : ℕ) :
    (l.map (b + ·)).sum = b * l.length + l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]
    omega

private theorem cutSum_lower {n : ℕ} (hn : 11 ≤ n) (c : StrictCuts n) :
    45 ≤ c.val.sum := by
  have h := strictList_sum ((strictEquiv hn).symm c)
  have he := congrArg Subtype.val ((strictEquiv hn).apply_symm_apply c)
  change strictList ((strictEquiv hn).symm c) = c.val at he
  rw [he] at h
  omega

private def HasBlock (c : Vertex) : Prop :=
  c.dropWhile (below 10) ≠ []

private structure CutRibbon (n : ℕ) (c : Vertex) : Prop where
  length_eq : (cutPath c).length = 11
  mem : c ∈ cutPath c
  valid : ∀ v ∈ cutPath c, ∃ w : StrictCuts n, w.val = v
  hasBlock : ∀ v ∈ cutPath c, HasBlock v
  stable : ∀ v ∈ cutPath c, cutPath v = cutPath c
  rank_eq : ∀ (j : ℕ) (hj : j < (cutPath c).length),
    cutRank (cutPath c)[j] = cutRank ((cutPath c).headD []) + j

private theorem cutRibbon {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n) (c : StrictCuts n)
    (hc : HasBlock c.val) : CutRibbon n c.val := by
  let b := block c.val
  obtain ⟨hjoin, hl, hr, hfull, ha, hb, hu⟩ := block_spec c hn hd hc
  let tile := localRibbon ha hb hu
  have hfull' : blockStart b.index + 11 ≤ n - 1 := hfull
  have hvalid (u : Vertex) (hu' : u ∈ localPath b.localCuts) :
      ∃ w : StrictCuts n, w.val = b.join u := by
    have hv := tile.valid u hu'
    have hlen := congrArg List.length hjoin
    have hprefix : b.before.Pairwise (· < ·) :=
      c.property.2.1.sublist (List.takeWhile_sublist _)
    have hsuffix : b.after.Pairwise (· < ·) :=
      (c.property.2.1.sublist (List.dropWhile_sublist _)).sublist (List.dropWhile_sublist _)
    refine ⟨⟨b.join u, ?_, ?_, ?_⟩, rfl⟩
    · simpa only [Block.join, List.length_append, List.length_map, hv.1] using
        (show b.before.length + b.localCuts.length + b.after.length = 10 by
          simpa only [Block.join, List.length_append, List.length_map, c.property.1] using hlen)
    · have hm (x : ℕ) (hx : x ∈ u.map (blockStart b.index + ·)) :
          blockStart b.index ≤ x ∧ x < blockStart b.index + 11 := by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have := hv.2.2 y hy
        omega
      simp only [Block.join, List.pairwise_append, List.pairwise_map]
      refine ⟨⟨hprefix, hv.2.1.imp (fun h => by omega), ?_⟩, hsuffix, ?_⟩
      · intro x hx y hy
        have := hl x hx
        have hy' := (hm y hy).1
        unfold blockStart at hy'
        omega
      · intro x hx y hy
        have hy' := (hr y hy).1
        rcases List.mem_append.mp hx with hx | hx
        · have := hl x hx
          unfold blockStart at hy'
          omega
        · exact (hm x hx).2.trans_le hy'
    · intro x hx
      simp only [Block.join, List.mem_append, List.mem_map] at hx
      rcases hx with (hx | ⟨y, hy, rfl⟩) | hx
      · have := hl x hx
        omega
      · have := hv.2.2 y hy
        omega
      · exact (hr x hx).2
  have hblock (u : Vertex) (hu' : u ∈ localPath b.localCuts) :
      block (b.join u) = { b with localCuts := u } := by
    have hv := tile.valid u hu'
    exact block_join hl (fun x hx => (hr x hx).1)
      (fun h => by
      have hel := hv.1
      rw [h, List.length_nil] at hel
      omega) hv.2.2
  have hnj : ∀ u ∈ localPath b.localCuts, HasBlock (b.join u) := by
    intro u hu'
    have hv := tile.valid u hu'
    have hlt : ∀ x ∈ b.before, below 10 x = true := fun x hx => by simp [below, hl x hx]
    unfold HasBlock Block.join
    rw [List.append_assoc, List.dropWhile_append_of_pos hlt]
    cases u with
    | nil =>
      have hel := hv.1
      simp only [List.length_nil] at hel
      omega
    | cons x xs =>
      simp only [List.map_cons, List.cons_append]
      rw [List.dropWhile_cons_of_neg]
      · simp
      · intro he
        have hlt' : 10 + 11 * b.index + x < 10 := of_decide_eq_true he
        omega
  have hlen : (cutPath c.val).length = 11 := by
    change ((localPath b.localCuts).map b.join).length = 11
    rw [List.length_map]
    exact tile.length_eq
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨_, tile.mem, hjoin⟩
  · intro v hv
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
    exact hvalid u hu'
  · intro v hv
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
    exact hnj u hu'
  · intro v hv
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
    unfold cutPath
    rw [hblock u hu']
    exact congrArg (List.map b.join) (tile.stable u hu')
  · intro j hj
    have hs : j < (localPath b.localCuts).length := by simpa [cutPath, b] using hj
    have hlocal : (localPath b.localCuts).length = 11 := tile.length_eq
    have hz : 0 < (localPath b.localCuts).length := by omega
    have hjm := List.getElem_mem hs
    have hzm := List.getElem_mem hz
    let u := (localPath b.localCuts)[j]
    let u₀ := (localPath b.localCuts)[0]
    have hz' : 0 < (cutPath c.val).length := by omega
    have hhead : (cutPath c.val).headD [] = b.join u₀ := by
      rw [List.headD_eq_getD, ← List.getElem_eq_getD (h := hz') []]
      exact List.getElem_map (l := localPath b.localCuts) (f := b.join) (i := 0)
    have hrank : u.sum = u₀.sum + j := by
      have he : (localPath b.localCuts).headD [] = u₀ := by
        rw [List.headD_eq_getD, ← List.getElem_eq_getD (h := hz) []]
      have h : u.sum = ((localPath b.localCuts).headD []).sum + j := tile.rank_eq j hs
      rwa [he] at h
    have hjget : (cutPath c.val)[j] = b.join u :=
      List.getElem_map (l := localPath b.localCuts) (f := b.join) (i := j)
    obtain ⟨w, hw⟩ := hvalid u₀ hzm
    have hbase := cutSum_lower (by omega : 11 ≤ n) w
    rw [hw] at hbase
    rw [hjget, hhead]
    have hlenj := (tile.valid u hjm).1
    have hlen₀ := (tile.valid u₀ hzm).1
    unfold cutRank Block.join at *
    simp only [List.sum_append, sum_shift, hlenj, hlen₀] at *
    omega

private theorem noBlock_eq {n : ℕ} (c : StrictCuts n) (hc : ¬ HasBlock c.val) :
    c.val = List.range 10 := by
  have hnil : c.val.dropWhile (below 10) = [] := Classical.not_not.mp hc
  have ht : c.val.takeWhile (below 10) = c.val := by
    simpa only [hnil, List.append_nil] using
      (List.takeWhile_append_dropWhile (p := below 10) (l := c.val))
  have hp : c.val.Subperm (List.range 10) :=
    List.subperm_of_subset (c.property.2.1.imp (fun h => Nat.ne_of_lt h)) (fun x hx =>
      List.mem_range.mpr (takeWhile_lt (ht ▸ hx)))
  have hs := List.sublist_of_subperm_of_pairwise hp
    (c.property.2.1.imp (fun h => Nat.le_of_lt h))
    (List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h))
  exact hs.eq_of_length (by rw [c.property.1, List.length_range])

private def axis (x : ℕ) : Vertex := List.range 9 ++ [x]

private theorem axis_valid {n x : ℕ} (hx : 9 ≤ x) (hy : x < n - 1) :
    ∃ c : StrictCuts n, c.val = axis x := by
  refine ⟨⟨axis x, by simp [axis], ?_, ?_⟩, rfl⟩
  · simp only [axis, List.pairwise_append, List.pairwise_singleton, List.mem_singleton, forall_eq]
    exact ⟨List.pairwise_lt_range, trivial, fun y hy =>
      (List.mem_range.mp hy).trans_le hx⟩
  · intro y hy'
    simp only [axis, List.mem_append, List.mem_range, List.mem_singleton] at hy'
    rcases hy' with hy' | rfl
    · omega
    · exact hy

private theorem axis_rank {x : ℕ} (hx : 9 ≤ x) : cutRank (axis x) = x - 9 := by
  have h : (List.range 9).sum = 36 := by decide
  simp only [cutRank, axis, List.sum_append, h, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem axis_path {x : ℕ} (hx : 10 ≤ x) :
    ∀ v ∈ cutPath (axis x), ∃ y, 10 ≤ y ∧ v = axis y := by
  let k := blockIndex x
  let b : Block := ⟨k, List.range 9, [x - blockStart k], []⟩
  obtain ⟨hl, hr⟩ : blockStart k ≤ x ∧ x < blockStart k + 11 := block_floor hx
  have hloc : Local 1 b.localCuts := by
    change Local 1 [x - blockStart k]
    refine ⟨rfl, List.pairwise_singleton _ _, ?_⟩
    intro y hy
    simp only [List.mem_singleton] at hy
    subst y
    omega
  have he : b.join b.localCuts = axis x := by
    simp only [b, Block.join, axis, List.map_cons, List.map_nil, List.append_nil]
    rw [Nat.add_sub_of_le hl]
  have hs : block (axis x) = b := by
    rw [← he]
    exact block_join (fun t ht => (List.mem_range.mp ht).trans_le (by decide))
      (by simp [b]) (by simp [b]) hloc.2.2
  intro v hv
  unfold cutPath at hv
  rw [hs] at hv
  obtain ⟨u, hum, rfl⟩ := List.mem_map.mp hv
  let tile := localRibbon (by decide : 1 ≤ 1) (by decide : 1 ≤ 10) hloc
  have hu := (tile.valid u hum).1
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hu
  exact ⟨blockStart k + z, by unfold blockStart; omega, by simp [Block.join, b, axis]⟩

private def tailSeed (n : ℕ) : Vertex :=
  List.range 8 ++ [10, if n = 22 then 19 else n - 3]

private theorem tailSeed_spec {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n) :
    ∃ c : StrictCuts n, c.val = tailSeed n ∧ HasBlock c.val ∧
      (cutPath c.val).headD [] = c.val ∧ cutRank c.val = n - 10 := by
  let z := if n = 22 then 19 else n - 3
  have hz : 10 < z ∧ z < n - 1 := by
    dsimp [z]
    split <;> omega
  have hzmem : ∀ x ∈ [10, z], x = 10 ∨ x = z := by
    intro x hx
    simpa using hx
  let c : StrictCuts n := ⟨tailSeed n, by simp [tailSeed], by
    change (List.range 8 ++ [10, z]).Pairwise (· < ·)
    refine List.pairwise_append.mpr ⟨List.pairwise_lt_range, by simpa using hz.1, ?_⟩
    intro x hx y hy
    have hx' := List.mem_range.mp hx
    rcases hzmem y hy with rfl | rfl <;> omega, by
    intro x hx
    change x ∈ List.range 8 ++ [10, z] at hx
    rcases List.mem_append.mp hx with hx | hx
    · have := List.mem_range.mp hx
      omega
    · rcases hzmem x hx with rfl | rfl <;> omega⟩
  have hsplit : (tailSeed n).dropWhile (below 10) = [10, z] :=
    (split_append (l := List.range 8) (r := [10, z])
      (fun t ht => (List.mem_range.mp ht).trans_le (by decide))
      (by intro t ht; rcases hzmem t ht with rfl | rfl <;> omega)).2
  refine ⟨c, rfl, ?_, ?_, ?_⟩
  · change (tailSeed n).dropWhile (below 10) ≠ []
    rw [hsplit]
    simp
  · change (cutPath (tailSeed n)).headD [] = tailSeed n
    by_cases he : n = 22
    · subst n
      decide +kernel
    · have h33 : 33 ≤ n := by obtain ⟨m, hm⟩ := hd; omega
      have hz' : z = n - 3 := ite_eq_right he
      let b : Block := ⟨0, List.range 8, [0], [z]⟩
      have hb : b.join [0] = tailSeed n := by
        simp [b, Block.join, blockStart, tailSeed, z]
      have hb' : block (tailSeed n) = b := by
        rw [← hb]
        exact block_join (by intro t ht; exact (List.mem_range.mp ht).trans_le (by decide))
          (by change ∀ t ∈ [z], (21 : ℕ) ≤ t
              intro t ht
              simp only [List.mem_singleton] at ht
              omega) (by decide) (by decide)
      unfold cutPath
      rw [hb']
      change (List.map b.join (localPath [0])).headD [] = _
      rw [show (List.map b.join (localPath [0])).headD [] = b.join [0] by rfl, hb]
  · have hs : (List.range 8).sum = 28 := by decide
    change cutRank (List.range 8 ++ [10, z]) = n - 10
    simp only [cutRank, List.sum_append, hs, List.sum_cons, List.sum_nil, Nat.add_zero]
    dsimp [z]
    split <;> omega

private def vertexAt (path : List Vertex) (j : ℕ) : Vertex := path.getD j []

private theorem vertexAt_get (path : List Vertex) {j : ℕ} (hj : j < path.length) :
    vertexAt path j = path[j] :=
  (List.getElem_eq_getD (h := hj) []).symm

private theorem vertexAt_zero {path : List Vertex} :
    vertexAt path 0 = path.headD [] :=
  List.headD_eq_getD.symm

private def correctionPoint (n j : ℕ) : Vertex :=
  if j ≤ n - 11 then axis (j + 9)
  else vertexAt (cutPath (tailSeed n)) (j - (n - 10))

private def Correction (n : ℕ) (c : Vertex) : Prop :=
  c = correctionPoint n (cutRank c)

private instance {n : ℕ} {c : Vertex} : Decidable (Correction n c) :=
  inferInstanceAs (Decidable (c = correctionPoint n (cutRank c)))

private theorem correction_spec {n j : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n) (hj : j < n + 1) :
    (∃ c : StrictCuts n, c.val = correctionPoint n j) ∧ cutRank (correctionPoint n j) = j := by
  by_cases h : j ≤ n - 11
  · rw [correctionPoint, ite_eq_left h]
    exact ⟨axis_valid (by omega) (by omega), by rw [axis_rank (by omega)]; omega⟩
  · obtain ⟨c, hc, hblock, hhead, hr⟩ := tailSeed_spec hn hd
    have ht := cutRibbon hn hd c hblock
    have hp : j - (n - 10) < (cutPath c.val).length := by rw [ht.length_eq]; omega
    rw [correctionPoint, ite_eq_right h, ← hc, vertexAt_get _ hp]
    exact ⟨ht.valid _ (List.getElem_mem hp), by rw [ht.rank_eq _ hp, hhead, hr]; omega⟩

private theorem correction_marked {n j : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n) (hj : j < n + 1) :
    Correction n (correctionPoint n j) := by
  unfold Correction
  rw [(correction_spec hn hd hj).2]

private theorem origin_marked {n : ℕ} (c : StrictCuts n) (hc : ¬ HasBlock c.val) :
    Correction n c.val := by
  have he := noBlock_eq c hc
  rw [he]
  change List.range 10 = correctionPoint n 0
  rw [correctionPoint, ite_eq_left (Nat.zero_le _)]
  rfl

private theorem pathAt {n : ℕ} {c : Vertex} (h : CutRibbon n c) (j : Fin 11) :
    vertexAt (cutPath c) j.val ∈ cutPath c ∧
      cutRank (vertexAt (cutPath c) j.val) = cutRank ((cutPath c).headD []) + j.val := by
  have hj : j.val < (cutPath c).length := by rw [h.length_eq]; exact j.isLt
  rw [vertexAt_get _ hj]
  exact ⟨List.getElem_mem hj, h.rank_eq _ hj⟩

private theorem correction_index {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n) {c : StrictCuts n}
    (hm : Correction n c.val) : cutRank c.val < n + 1 := by
  by_contra! hl
  obtain ⟨tail, he, hb, _, _⟩ := tailSeed_spec hn hd
  have ht := cutRibbon hn hd tail hb
  have hs : (cutPath (tailSeed n)).length ≤ cutRank c.val - (n - 10) := by
    rw [← he, ht.length_eq]
    omega
  have he' : c.val = correctionPoint n (cutRank c.val) := hm
  rw [correctionPoint, ite_eq_right (by omega), vertexAt, List.getD_eq_getElem?_getD,
    List.getD_getElem?, dite_eq_right (not_lt.mpr hs)] at he'
  have := c.property.1
  rw [he', List.length_nil] at this
  omega

private theorem correction_closed {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n) {c : StrictCuts n}
    (hb : HasBlock c.val) (hm : Correction n c.val) :
    ∀ v ∈ cutPath c.val, Correction n v := by
  let j := cutRank c.val
  have hj : j < n + 1 := correction_index hn hd hm
  have he : c.val = correctionPoint n j := hm
  by_cases hl : j ≤ n - 11
  · rw [correctionPoint, ite_eq_left hl] at he
    have hx : 10 ≤ j + 9 := by
      by_contra! hh
      have hz : j = 0 := by omega
      rw [hz] at he
      exact hb (by rw [he]; decide +kernel)
    intro v hv
    have hvr := (cutRibbon hn hd c hb).valid v hv
    rw [he] at hv
    obtain ⟨x, hx', rfl⟩ := axis_path hx v hv
    obtain ⟨w, hw⟩ := hvr
    have hmem : x ∈ w.val := by rw [hw]; simp [axis]
    have hbound := w.property.2.2 x hmem
    change axis x = correctionPoint n (cutRank (axis x))
    rw [axis_rank (by omega), correctionPoint, ite_eq_left (by omega),
      Nat.sub_add_cancel (by omega)]
  · obtain ⟨tail, hs, htb, _, _⟩ := tailSeed_spec hn hd
    have ht := cutRibbon hn hd tail htb
    have hi : j - (n - 10) < (cutPath tail.val).length := by
      rw [ht.length_eq]
      omega
    rw [correctionPoint, ite_eq_right hl, ← hs, vertexAt_get _ hi] at he
    have hr := ht.stable _ (List.getElem_mem hi)
    intro v hv
    rw [he, hr] at hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hk' : n - 10 + k < n + 1 := by rw [ht.length_eq] at hk; omega
    have hc : correctionPoint n (n - 10 + k) = (cutPath tail.val)[k] := by
      rw [correctionPoint, ite_eq_right (by omega), Nat.add_sub_cancel_left, ← hs,
        vertexAt_get _ hk]
    rw [← hc]
    exact correction_marked hn hd hk'

private def Anchor (n : ℕ) :=
  {a : StrictCuts n // HasBlock a.val ∧ (cutPath a.val).headD [] = a.val ∧ ¬ Correction n a.val}

private theorem residual_block {n : ℕ} (c : StrictCuts n) (hc : ¬ Correction n c.val) :
    HasBlock c.val :=
  Classical.byContradiction (fun h => hc (origin_marked c h))

private theorem residual_closed {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n)
    (c : StrictCuts n) (hc : ¬ Correction n c.val) {v : Vertex} (hv : v ∈ cutPath c.val) :
    ¬ Correction n v := by
  intro hm
  have ht := cutRibbon hn hd c (residual_block c hc)
  obtain ⟨w, hw⟩ := ht.valid v hv
  have hb : HasBlock w.val := hw ▸ ht.hasBlock v hv
  have hmarked : Correction n w.val := hw ▸ hm
  have he : cutPath w.val = cutPath c.val := hw ▸ ht.stable v hv
  exact hc (correction_closed hn hd hb hmarked c.val (he ▸ ht.mem))

private def partitionVertex (n : ℕ) : Fin (n + 1) ⊕ (Anchor n × Fin 11) → Vertex
  | .inl j => correctionPoint n j.val
  | .inr (a, j) => vertexAt (cutPath a.val.val) j.val

private theorem partition_bijective {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n) :
    ∀ c : StrictCuts n, ∃! i, partitionVertex n i = c.val := by
  intro c
  have residual (a : Anchor n) (j : Fin 11) :
      let v := partitionVertex n (.inr (a, j))
      cutPath v = cutPath a.val.val ∧ cutRank v = cutRank a.val.val + j.val ∧ ¬ Correction n v := by
    change _ ∧ _ ∧ _
    have ht := cutRibbon hn hd a.val a.property.1
    obtain ⟨hm, hr⟩ := pathAt ht j
    exact ⟨ht.stable _ hm, a.property.2.1 ▸ hr, residual_closed hn hd a.val a.property.2.2 hm⟩
  by_cases hc : Correction n c.val
  · let j : Fin (n + 1) := ⟨cutRank c.val, correction_index hn hd hc⟩
    refine ⟨.inl j, hc.symm, ?_⟩
    rintro (k | ⟨a, k⟩) he
    · apply congrArg Sum.inl
      apply Fin.ext
      have hr := (correction_spec hn hd k.isLt).2
      change correctionPoint n k.val = c.val at he
      rw [he] at hr
      exact hr.symm
    · exact False.elim ((residual a k).2.2 (he ▸ hc))
  · have hb := residual_block c hc
    have ht := cutRibbon hn hd c hb
    have hmem : (cutPath c.val).headD [] ∈ cutPath c.val := by
      have hz : 0 < (cutPath c.val).length := by rw [ht.length_eq]; decide
      rw [← vertexAt_zero, vertexAt_get _ hz]
      exact List.getElem_mem hz
    obtain ⟨w, hw⟩ := ht.valid _ hmem
    have he : cutPath w.val = cutPath c.val := hw ▸ ht.stable _ hmem
    let a : Anchor n := ⟨w, hw ▸ ht.hasBlock _ hmem, by rw [he, hw],
      hw ▸ residual_closed hn hd c hc hmem⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ht.mem
    let ik : Fin 11 := ⟨k, ht.length_eq ▸ hk⟩
    have he' : partitionVertex n (.inr (a, ik)) = c.val := by
      change vertexAt (cutPath w.val) k = c.val
      rw [he, vertexAt_get _ hk, hget]
    refine ⟨.inr (a, ik), he', ?_⟩
    rintro (j | ⟨b, j⟩) hj
    · exact False.elim (hc (hj ▸ correction_marked hn hd j.isLt))
    · obtain ⟨hs, hr, _⟩ := residual b j
      rw [hj] at hs hr
      have hab : b = a := by
        apply Subtype.ext
        apply Subtype.ext
        change b.val.val = w.val
        rw [← b.property.2.1, ← hs, hw]
      subst b
      have hr' := (residual a ik).2.1
      rw [he'] at hr'
      have hj' : j = ik := Fin.ext (by omega)
      rw [hj']

private theorem partitionVertex_valid {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n)
    (i : Fin (n + 1) ⊕ (Anchor n × Fin 11)) :
    ∃ c : StrictCuts n, c.val = partitionVertex n i := by
  rcases i with j | ⟨a, j⟩
  · exact (correction_spec hn hd j.isLt).1
  · have ht := cutRibbon hn hd a.val a.property.1
    exact ht.valid _ (pathAt ht j).1

/-- Every strict cut tuple is either the correction vertex of its rank or the unique
vertex at a phase of a residual ribbon. -/
noncomputable def partitionEquiv {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n) :
    Fin (n + 1) ⊕ (Anchor n × Fin 11) ≃ StrictCuts n := by
  let f := fun i => (partitionVertex_valid hn hd i).choose
  have hf (i) : (f i).val = partitionVertex n i := (partitionVertex_valid hn hd i).choose_spec
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨z, _, hu⟩ := partition_bijective hn hd (f x)
    exact (hu x (hf x).symm).trans (hu y ((hf y).symm.trans (congrArg Subtype.val h.symm))).symm
  · intro c
    obtain ⟨i, hi, _⟩ := partition_bijective hn hd c
    exact ⟨i, Subtype.ext ((hf i).trans hi)⟩

private theorem partitionEquiv_val {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n)
    (i : Fin (n + 1) ⊕ (Anchor n × Fin 11)) :
    (partitionEquiv hn hd i).val = partitionVertex n i := by
  exact (partitionVertex_valid hn hd i).choose_spec

private def cutStatistic (n : ℕ) (c : Vertex) : ℕ :=
  let r := cutRank c
  if Correction n c then 11 * r
  else
    let a := cutRank ((cutPath c).headD [])
    a + (r - a) * (n + 1)

/-- The exponent is computed from the ten cuts and the selected local ribbon. -/
def statistic {n : ℕ} (p : Composition 10 n) : ℕ :=
  if hn : 11 ≤ n then cutStatistic n ((compositionStrictCuts hn) p).val else 0

private theorem left_weight {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n) (j : Fin (n + 1)) :
    cutRank (partitionVertex n (.inl j)) = j.val ∧
      cutStatistic n (partitionVertex n (.inl j)) = j.val * 11 := by
  have hr := (correction_spec hn hd j.isLt).2
  have hm := correction_marked hn hd j.isLt
  exact ⟨hr, by simp only [partitionVertex, cutStatistic, ite_eq_left hm, hr, Nat.mul_comm]⟩

private theorem right_weight {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n) (a : Anchor n) (j : Fin 11) :
    cutRank (partitionVertex n (.inr (a, j))) = cutRank a.val.val + j.val ∧
      cutStatistic n (partitionVertex n (.inr (a, j))) =
        cutRank a.val.val + j.val * (n + 1) := by
  have ht := cutRibbon hn hd a.val a.property.1
  obtain ⟨hm, hr⟩ := pathAt ht j
  have hs := ht.stable _ hm
  have hc := residual_closed hn hd a.val a.property.2.2 hm
  rw [a.property.2.1] at hr
  exact ⟨hr, by
    simp only [partitionVertex, cutStatistic, ite_eq_right hc, hs, a.property.2.1, hr,
      Nat.add_sub_cancel_left]⟩

/-- The generating polynomial of the statistic over the original ordered carrier. -/
noncomputable def compositionPolynomial (n : ℕ) : ℤ[X] :=
  ∑ p : Composition 10 n, X ^ statistic p

private theorem rank_transport {n : ℕ} (hn : 22 ≤ n) (hd : 11 ∣ n) :
    letI := cutsFintype (by omega : 11 ≤ n)
    series 11 1 * (∑ c : StrictCuts n, X ^ cutStatistic n c.val) =
      (∑ c : StrictCuts n, X ^ cutRank c.val) * series 11 (n + 1) := by
  let := cutsFintype (by omega : 11 ≤ n)
  let : Fintype (Anchor n) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let sumPartition (f : Vertex → ℤ[X]) :
      (∑ c : StrictCuts n, f c.val) =
        (∑ j : Fin (n + 1), f (partitionVertex n (.inl j))) +
          ∑ a : Anchor n, ∑ j : Fin 11, f (partitionVertex n (.inr (a, j))) := by
    rw [← (partitionEquiv hn hd).sum_comp (fun c => f c.val)]
    simp only [partitionEquiv_val, Fintype.sum_sum_type, Fintype.sum_prod_type]
  let W := ∑ a : Anchor n, (X : ℤ[X]) ^ cutRank a.val.val
  have oldWeights :
      (∑ c : StrictCuts n, (X : ℤ[X]) ^ cutRank c.val) =
        series (n + 1) 1 + W * series 11 1 := by
    rw [sumPartition (fun c => X ^ cutRank c)]
    dsimp only [W]
    rw [Finset.sum_mul]
    simp only [series, Finset.mul_sum, Nat.mul_one, pow_add,
      (left_weight hn hd _).1, (right_weight hn hd _ _).1]
  have newWeights :
      (∑ c : StrictCuts n, (X : ℤ[X]) ^ cutStatistic n c.val) =
        series (n + 1) 11 + W * series 11 (n + 1) := by
    rw [sumPartition (fun c => X ^ cutStatistic n c)]
    dsimp only [W]
    rw [Finset.sum_mul]
    simp only [series, Finset.mul_sum, pow_add,
      (left_weight hn hd _).2, (right_weight hn hd _ _).2]
  have hseries : series 11 1 * series (n + 1) 11 = series (n + 1) 1 * series 11 (n + 1) := by
    have hX : (X : ℤ[X]) ≠ 1 := by simpa only [C_1] using X_ne_C (1 : ℤ)
    apply mul_right_cancel₀ (sub_ne_zero.mpr hX)
    calc
      _ = series (n + 1) 11 * (series 11 1 * (X ^ 1 - 1)) := by rw [pow_one]; ac_rfl
      _ = X ^ ((n + 1) * 11) - 1 := by rw [series_mul_step, Nat.mul_one, series_mul_step]
      _ = series 11 (n + 1) * (series (n + 1) 1 * (X ^ 1 - 1)) := by
        rw [series_mul_step, Nat.mul_one, series_mul_step, Nat.mul_comm (n + 1)]
      _ = _ := by rw [pow_one]; ac_rfl
  rw [oldWeights, newWeights, mul_add, add_mul, hseries]
  congr 1
  ac_rfl

/-- Prellberg's Problem 2 for every total at least 22 divisible by eleven, with
ordered positive eleven-part compositions and a nonzero denominator in `ℤ[X]`. -/
theorem composition_identity (n : ℕ) (hn : 22 ≤ n) (hd : 11 ∣ n) :
    (series 11 1 * compositionPolynomial n = gauss (n - 1) 10 * series 11 (n + 1)) ∧
      series 11 1 ≠ 0 := by
  have hmin : 11 ≤ n := by omega
  let := cutsFintype hmin
  refine ⟨?_, ?_⟩
  · have h := rank_transport hn hd
    rw [← gauss_cuts hmin] at h
    rw [← (compositionStrictCuts hmin).sum_comp
      (fun c : StrictCuts n => (X : ℤ[X]) ^ cutStatistic n c.val)] at h
    simpa only [compositionPolynomial, statistic, dite_eq_left hmin] using h
  · intro h
    have he := congrArg (fun p : ℤ[X] => p.eval 1) h
    simp [series, eval_finsetSum] at he

end D5.S3.Combinatorics.Compositions.PrellbergElevenPart
