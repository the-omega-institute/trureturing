/- GID: D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathBlocks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/kang2026avoiding]
   utility: none
   digest: Block cursors turn strictly positive words into legal simple H-paths and recover them. -/

import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.MarkedRotations
import Mathlib.Algebra.BigOperators.Fin

/-! Block cursors turn strictly positive words into legal simple H-paths and recover them. -/

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathBlock

/-- UD denotes (1+x, 1-y), and south denotes (0, -1-c). -/
inductive Step where
  | north
  | south (c : ℕ)
  | ud (x y : ℕ)
  deriving DecidableEq

def Step.delta : Step → ℤ
  | .north => 1
  | .south c => -1 - c
  | .ud x y => -(x : ℤ) - y

def Step.isUD : Step → Bool
  | .ud _ _ => true
  | _ => false

/-- The Boolean records whether the next move may be vertical. -/
inductive Separated : Bool → List Step → Prop where
  | nil : Separated a []
  | ud : Separated true p → Separated a (.ud x y :: p)
  | north : Separated false p → Separated true (.north :: p)
  | south : Separated false p → Separated true (.south c :: p)

def height (p : List Step) : ℤ := (p.map Step.delta).sum
def udCount (p : List Step) : ℕ := (p.filter Step.isUD).length
def verticalCount (p : List Step) : ℕ := (p.filter (fun s => !s.isUD)).length

/-- Every vertex, including the starting one, meets the lower height bound. -/
def Walk (lo : ℤ) (h : ℤ) : List Step → Prop
  | [] => lo ≤ h
  | s :: p => lo ≤ h ∧ Walk lo (h + s.delta) p

def verticalSteps : Vertical → List Step
  | .absent => []
  | .north => [.north]
  | .south c => [.south c]

def expandBlock (b : Block) : List Step :=
  verticalSteps b.vertical ++ [.ud b.x b.y]

def expand : List Block → List Step := List.flatMap expandBlock

def stamp (v : Vertical) : List Block → List Block
  | [] => []
  | b :: w => { b with vertical := v } :: w

def pack : List Step → List Block
  | [] => []
  | .ud x y :: p => ⟨.absent, x, y⟩ :: pack p
  | .north :: p => stamp .north (pack p)
  | .south c :: p => stamp (.south c) (pack p)

@[simp] theorem expand_append (u v : List Block) :
    expand (u ++ v) = expand u ++ expand v := List.flatMap_append

@[simp] theorem expand_cons (b : Block) (w : List Block) :
    expand (b :: w) = expandBlock b ++ expand w := rfl

@[simp] theorem pack_expand (w : List Block) : pack (expand w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rcases b with ⟨v,x,y⟩
    cases v with
    | absent => exact congrArg (List.cons ⟨.absent,x,y⟩) ih
    | north => exact congrArg (List.cons ⟨.north,x,y⟩) ih
    | south c => exact congrArg (List.cons ⟨.south c,x,y⟩) ih

private theorem expand_separated (w : List Block) : Separated true (expand w) := by
  induction w with
  | nil => exact .nil
  | cons b w ih =>
    rcases b with ⟨v,x,y⟩
    cases v
    · exact .ud ih
    · exact .north (.ud ih)
    · exact .south (.ud ih)

private theorem pack_false_head {p : List Step} (hp : Separated false p) (x y : ℕ) :
    ∃ a b w, pack (p ++ [.ud x y]) = ⟨.absent, a, b⟩ :: w := by
  cases hp with
  | nil => exact ⟨x,y,[],rfl⟩
  | ud => exact ⟨_,_,_,rfl⟩

private theorem expand_pack_cap {a : Bool} {p : List Step} (hp : Separated a p) (x y : ℕ) :
    expand (pack (p ++ [.ud x y])) = p ++ [.ud x y] := by
  induction hp with
  | nil => rfl
  | ud _ ih =>
    simp [pack, expandBlock, verticalSteps, ih]
  | north hp ih =>
    obtain ⟨u,v,w,e⟩ := pack_false_head hp x y
    rw [e] at ih
    simpa [pack, e, stamp, expandBlock, verticalSteps] using congrArg (List.cons Step.north) ih
  | @south p c hp ih =>
    obtain ⟨u,v,w,e⟩ := pack_false_head hp x y
    rw [e] at ih
    simpa [pack, e, stamp, expandBlock, verticalSteps] using congrArg (List.cons (Step.south c)) ih

theorem separated_append_left {a : Bool} {p q : List Step}
    (hp : Separated a (p ++ q)) : Separated a p := by
  induction p generalizing a with
  | nil => exact .nil
  | cons s p ih =>
    cases s <;> cases hp
    · exact .north (ih ‹_›)
    · exact .south (ih ‹_›)
    · exact .ud (ih ‹_›)

@[simp] theorem height_append (p q : List Step) :
    height (p ++ q) = height p + height q := by
  simp [height, List.sum_append]

@[simp] theorem udCount_append (p q : List Step) :
    udCount (p ++ q) = udCount p + udCount q := by simp [udCount]

@[simp] theorem verticalCount_append (p q : List Step) :
    verticalCount (p ++ q) = verticalCount p + verticalCount q := by simp [verticalCount]

theorem count_split (p : List Step) : udCount p + verticalCount p = p.length := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    cases s <;> simp only [udCount, verticalCount, List.filter_cons, Step.isUD,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, List.length_cons] at * <;> omega

@[simp] theorem height_expand (w : List Block) :
    height (expand w) = (w.map Block.increment).sum := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rcases b with ⟨v,x,y⟩
    cases v <;> rw [expand_cons, height_append, ih] <;>
      simp [expandBlock, verticalSteps, height, Step.delta, Block.increment, Vertical.increment] <;> ring

@[simp] theorem udCount_expand (w : List Block) :
    udCount (expand w) = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rcases b with ⟨v,x,y⟩
    cases v <;> rw [expand_cons, udCount_append, ih] <;>
      simp [expandBlock, verticalSteps, udCount, List.filter_cons, Step.isUD, Nat.add_comm]

@[simp] theorem verticalCount_expand (w : List Block) :
    verticalCount (expand w) = (w.map (fun b => b.vertical.used)).sum := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rcases b with ⟨v,x,y⟩
    cases v <;> rw [expand_cons, verticalCount_append, ih] <;>
      simp [expandBlock, verticalSteps, verticalCount, Step.isUD, Vertical.used]

theorem walk_append (lo h : ℤ) (p q : List Step) :
    Walk lo h (p ++ q) ↔ Walk lo h p ∧ Walk lo (h + height p) q := by
  induction p generalizing h with
  | nil =>
    simp [height, Walk]
    cases q with
    | nil => simp [Walk]
    | cons _ _ => simp only [Walk]; tauto
  | cons s p ih =>
    simp only [List.cons_append, Walk, ih]
    simp only [height, List.map_cons, List.sum_cons, ← add_assoc, and_assoc]

private theorem walk_shift (lo h d : ℤ) (p : List Step) :
    Walk (lo+d) (h+d) p ↔ Walk lo h p := by
  induction p generalizing h with
  | nil => simp [Walk]
  | cons s p ih =>
    simp only [Walk, add_le_add_iff_right]
    rw [add_right_comm h d, ih]

/-- The prefix condition starts after the first block. -/
def BlockWalk (lo h : ℤ) : List Block → Prop
  | [] => True
  | b :: w => lo ≤ h + b.increment ∧ BlockWalk lo (h+b.increment) w

private theorem walk_expand (lo h : ℤ) (w : List Block) :
    Walk lo h (expand w) ↔ lo ≤ h ∧ BlockWalk lo h w := by
  induction w generalizing h with
  | nil => simp [expand, Walk, BlockWalk]
  | cons b w ih =>
    rcases b with ⟨v,x,y⟩
    cases v <;> simp only [expand_cons, expandBlock, verticalSteps, List.nil_append,
      List.cons_append, Walk, Step.delta, ih, BlockWalk, Block.increment, Vertical.increment]
    all_goals simp only [zero_add, sub_eq_add_neg, add_assoc]
    all_goals
      constructor
      · rintro ⟨h₀, _, hrest⟩
        exact ⟨h₀, hrest⟩
      · rintro ⟨h₀, hrest⟩
        exact ⟨h₀, by have := hrest.1; omega, hrest⟩

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathBlock

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathBlock

def firstBlock : Block := ⟨.north, 0, 0⟩
def blockHeight (w : List Block) : ℤ := (w.map Block.increment).sum
def blockVerticals (w : List Block) : ℕ := (w.map (fun b => b.vertical.used)).sum
def lastBlock (w : List Block) : Block := w.getLast?.getD ⟨.absent, 0, 0⟩

def encodeWord (x : ℕ) (p : List Step) : List Block :=
  firstBlock :: pack (p ++ [.ud x 0])

def decodeWord (w : List Block) : List Step := (expand w.tail).dropLast

private theorem expand_encode (x : ℕ) {p : List Step} (hs : Separated true p) :
    expand (encodeWord x p) = .north :: .ud 0 0 :: (p ++ [.ud x 0]) := by
  change [.north, .ud 0 0] ++ expand (pack (p ++ [.ud x 0])) = _
  rw [expand_pack_cap hs]
  rfl

private theorem positive_head {b : Block} {w : List Block} (hw : BlockWalk 1 0 (b :: w)) :
    b = firstBlock := by
  have h := hw.1
  rcases b with ⟨v,x,y⟩
  cases v <;> simp [Block.increment, Vertical.increment] at h
  · omega
  · have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst x
    subst y
    rfl
  · omega

private theorem positive_first (w : List Block) :
    BlockWalk 1 0 (firstBlock :: w) ↔ Walk 1 1 (expand w) := by
  rw [walk_expand]
  simp [BlockWalk, firstBlock, Block.increment, Vertical.increment]

private theorem walk_cap (p : List Step) (x y : ℕ) :
    Walk 1 1 (p ++ [.ud x y]) ↔
      Walk 0 0 p ∧ (x : ℤ) + y ≤ height p := by
  rw [walk_append, ← walk_shift 0 0 1 p]
  simp only [zero_add, Walk, Step.delta]
  constructor
  · rintro ⟨hp, -, hh⟩
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hh⟩
    exact ⟨hp, by omega, by omega⟩

private theorem expand_last (w : List Block) (hn : w ≠ []) :
    expand w = (expand w).dropLast ++ [.ud (lastBlock w).x (lastBlock w).y] := by
  have h := List.dropLast_append_getLast hn
  conv_lhs => rw [← h, expand_append]
  have hlast : lastBlock w = w.getLast hn := by
    simp [lastBlock, List.getLast?_eq_some_getLast, hn]
  rw [hlast]
  have he : expand w = (expand w.dropLast ++ verticalSteps (w.getLast hn).vertical) ++
      [.ud (w.getLast hn).x (w.getLast hn).y] := by
    conv_lhs => rw [← h, expand_append]
    simp [expand, expandBlock]
  rw [he, List.dropLast_concat]
  simp [expand, expandBlock]

private theorem last_encode (x : ℕ) {p : List Step} (hs : Separated true p) :
    (lastBlock (encodeWord x p)).x = x ∧ (lastBlock (encodeWord x p)).y = 0 := by
  have h := expand_last (encodeWord x p) (by simp [encodeWord])
  rw [expand_encode x hs] at h
  change ((Step.north :: Step.ud 0 0 :: p) ++ [Step.ud x 0]) =
    (((Step.north :: Step.ud 0 0 :: p) ++ [Step.ud x 0]).dropLast) ++
      [.ud (lastBlock (encodeWord x p)).x (lastBlock (encodeWord x p)).y] at h
  rw [List.dropLast_concat] at h
  have he := List.append_cancel_left h
  exact Step.ud.inj (List.cons.inj he.symm).1

private theorem decode_encode_word (x : ℕ) {p : List Step} (hs : Separated true p) :
    decodeWord (encodeWord x p) = p := by
  have h := expand_pack_cap hs x 0
  change (expand (pack (p ++ [.ud x 0]))).dropLast = p
  rw [h, List.dropLast_concat]

structure PathOK (u v : ℕ) (rank : Option ℕ) (p : List Step) : Prop where
  separated : Separated true p
  walk : Walk 0 0 p
  ud : udCount p = u
  vertical : verticalCount p = v
  finalHeight : ∀ t ∈ rank, height p = t

abbrev Paths (u v : ℕ) (rank : Option ℕ) := {p : List Step // PathOK u v rank p}

structure WordOK (u v : ℕ) (rank : Option ℕ) (w : List Block) : Prop where
  positive : BlockWalk 1 0 w
  length : w.length = u + 2
  vertical : blockVerticals w = v + 1
  lastY : (lastBlock w).y = 0
  finish : match rank with
    | some t => (lastBlock w).x = 0 ∧ blockHeight w = (t : ℤ) + 1
    | none => blockHeight w = 1

abbrev Words (u v : ℕ) (rank : Option ℕ) := {w : List Block // WordOK u v rank w}

def cap (rank : Option ℕ) (p : List Step) : ℕ :=
  if rank.isSome then 0 else (height p).toNat

private theorem walk_height {lo h : ℤ} {p : List Step} (hp : Walk lo h p) :
    lo ≤ h + height p := by
  have h' := (walk_append lo h p []).mp (by simpa using hp)
  exact h'.2

private theorem encode_ok {u v : ℕ} {rank : Option ℕ} {p : List Step} (hp : PathOK u v rank p) :
    WordOK u v rank (encodeWord (cap rank p) p) := by
  have hh := walk_height hp.walk
  let x := cap rank p
  have hx : (x : ℤ) ≤ height p := by
    cases rank with
    | none => simp [x, cap, Int.toNat_of_nonneg (by omega : 0 ≤ height p)]
    | some _ => simpa [x, cap] using hh
  have he := expand_encode x hp.separated
  have hlast := last_encode x hp.separated
  have hblock : blockHeight (encodeWord x p) = 1 + height p - x := by
    change (List.map Block.increment _).sum = _
    rw [← height_expand, he]
    simp [height, Step.delta, List.sum_append]
    ring
  refine ⟨(positive_first _).2 ?_, ?_, ?_, hlast.2, ?_⟩
  · rw [expand_pack_cap hp.separated]
    exact (walk_cap p x 0).2 ⟨hp.walk, by simpa using hx⟩
  · rw [← udCount_expand, he]
    simp [udCount, List.filter_cons, Step.isUD] at *
    have := hp.ud
    simp [udCount] at this
    omega
  · change (List.map (fun b : Block => b.vertical.used) _).sum = _
    rw [← verticalCount_expand, he]
    have hv := hp.vertical
    simp [verticalCount, Step.isUD] at hv ⊢
    omega
  · cases rank with
    | none =>
      change blockHeight (encodeWord x p) = 1
      rw [hblock]
      simp [x, cap, Int.toNat_of_nonneg (by omega : 0 ≤ height p)]
    | some t =>
      have ht := hp.finalHeight t (by simp)
      change (lastBlock (encodeWord x p)).x = 0 ∧ blockHeight (encodeWord x p) = _
      rw [hlast.1, hblock, ht]
      simp [x, cap, add_comm]

private theorem lastBlock_cons {w : List Block} (hw : w ≠ []) (b : Block) :
    lastBlock (b :: w) = lastBlock w := by
  cases w with
  | nil => contradiction
  | cons c w => rfl

private theorem decode_ok {u v : ℕ} {rank : Option ℕ} {w : List Block} (hw : WordOK u v rank w) :
    PathOK u v rank (decodeWord w) ∧
      encodeWord (cap rank (decodeWord w)) (decodeWord w) = w := by
  cases w with
  | nil => have := hw.length; simp at this
  | cons b w =>
    have hb := positive_head hw.positive
    subst b
    have hn : w ≠ [] := by
      intro e
      have := hw.length
      rw [e] at this
      simp at this
    let p := decodeWord (firstBlock :: w)
    let x := (lastBlock (firstBlock :: w)).x
    have he : expand w = p ++ [.ud x 0] := by
      have h := expand_last w hn
      rw [← lastBlock_cons hn firstBlock, hw.lastY] at h
      exact h
    have hs : Separated true p := by
      have h := expand_separated w
      rw [he] at h
      exact separated_append_left h
    have hp := (positive_first w).1 hw.positive
    rw [he, walk_cap] at hp
    have hheight : blockHeight (firstBlock :: w) = 1 + height p - x := by
      change (List.map Block.increment _).sum = _
      rw [← height_expand, expand_cons, he]
      simp [expandBlock, firstBlock, verticalSteps, height, Step.delta, List.sum_append]
      ring
    have hu : udCount p = u := by
      have h := udCount_expand w
      rw [he, udCount_append] at h
      change udCount p + 1 = w.length at h
      have hl := hw.length
      simp only [List.length_cons] at hl
      omega
    have hv : verticalCount p = v := by
      have h := hw.vertical
      change (List.map (fun b : Block => b.vertical.used) _).sum = _ at h
      rw [← verticalCount_expand, expand_cons, he, verticalCount_append,
        verticalCount_append] at h
      change 1 + (verticalCount p + 0) = v + 1 at h
      omega
    have hf := hw.finish
    have hfinish : cap rank p = x ∧ ∀ t ∈ rank, height p = t := by
      cases rank with
      | none =>
        change blockHeight (firstBlock :: w) = 1 at hf
        rw [hheight] at hf
        have hpx : height p = x := by omega
        simp [cap, hpx]
      | some t =>
        change x = 0 ∧ blockHeight (firstBlock :: w) = (t : ℤ) + 1 at hf
        have hx := hf.1
        rw [hheight, hx] at hf
        refine ⟨by simpa [cap] using hx.symm, ?_⟩
        intro s hm
        have e : t = s := by simpa using hm
        omega
    refine ⟨⟨hs, hp.1, hu, hv, hfinish.2⟩, ?_⟩
    change encodeWord (cap rank p) p = _
    rw [hfinish.1]
    unfold encodeWord
    rw [← he, pack_expand]

/-- The source starts at the origin. Its step list has u UD steps and v vertical steps.
The artificial initial UD makes u+1 UD steps before the north and terminal UD are added. -/
def pathWordEquiv (u v : ℕ) (rank : Option ℕ) : Paths u v rank ≃ Words u v rank where
  toFun p := ⟨encodeWord (cap rank p.val) p.val, encode_ok p.property⟩
  invFun w := ⟨decodeWord w.val, (decode_ok w.property).1⟩
  left_inv p := Subtype.ext (decode_encode_word _ p.property.separated)
  right_inv w := Subtype.ext (decode_ok w.property).2

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathBlock

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathBlock

open Finset BigOperators

private theorem blockWalk_prefix (lo h : ℤ) (w : List Block) :
    BlockWalk lo h w ↔ ∀ q, 0 < q → q ≤ w.length →
      lo ≤ h + blockHeight (w.take q) := by
  induction w generalizing h with
  | nil =>
    simp only [BlockWalk, true_iff, List.length_nil]
    intro q hq hle
    omega
  | cons b w ih =>
    rw [BlockWalk, ih]
    constructor
    · rintro ⟨hb, hw⟩ (q | q) hq hle
      · omega
      · cases q with
        | zero => simpa [blockHeight] using hb
        | succ q =>
          have hh := hw (q+1) (by omega) (by simp at hle; omega)
          simpa [List.take_succ_cons, blockHeight, add_assoc] using hh
    · intro hw
      refine ⟨?_, ?_⟩
      · simpa [blockHeight] using hw 1 (by omega) (by simp)
      · intro q hq hle
        simpa [List.take_succ_cons, blockHeight, add_assoc] using
          hw (q+1) (by omega) (by simp [hle])

theorem positive_indexed {N : ℕ} (b : Fin N → Block) :
    BlockWalk 1 0 (List.ofFn b) ↔
      ∀ q, 0 < q → q ≤ N →
        0 < ∑ i with i.val < q, (b i).increment := by
  rw [blockWalk_prefix]
  simp only [List.length_ofFn, blockHeight, zero_add, List.map_take,
    List.map_ofFn, List.sum_take_ofFn, Function.comp_apply]
  exact forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ => by omega

/-- Finite words with fixed number of blocks and occupied vertical slots. -/
def IndexedOK (N K : ℕ) (rank : Option ℕ) (b : Fin (N+1) → Block) : Prop :=
    (∀ q, 0 < q → q ≤ N+1 → 0 < ∑ i with i.val < q, (b i).increment) ∧
    (∑ i, (b i).vertical.used) = K ∧ (b (Fin.last N)).y = 0 ∧
      match rank with
      | some t => (b (Fin.last N)).x = 0 ∧ (∑ i, (b i).increment) = (t : ℤ)+1
      | none => (∑ i, (b i).increment) = 1

abbrev IndexedWords (N K : ℕ) (rank : Option ℕ) :=
  {b : Fin (N+1) → Block // IndexedOK N K rank b}

private theorem lastBlock_ofFn {N : ℕ} (b : Fin (N+1) → Block) :
    lastBlock (List.ofFn b) = b (Fin.last N) := by
  unfold lastBlock
  rw [List.getLast?_eq_getElem?, List.length_ofFn, Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem (by simp)]
  rw [List.getElem_ofFn]
  rfl

private theorem wordOK_ofFn (u v : ℕ) (rank : Option ℕ) (b : Fin (u+1+1) → Block) :
    WordOK u v rank (List.ofFn b) ↔ IndexedOK (u+1) (v+1) rank b := by
  unfold IndexedOK
  constructor
  · intro h
    refine ⟨(positive_indexed b).1 h.positive, ?_, ?_, ?_⟩
    · simpa only [blockVerticals, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h.vertical
    · simpa only [lastBlock_ofFn] using h.lastY
    · cases rank <;> simpa only [blockHeight, List.map_ofFn, List.sum_ofFn, Function.comp_apply, lastBlock_ofFn] using h.finish
  · rintro ⟨hp,hv,hy,hf⟩
    refine ⟨(positive_indexed b).2 hp, List.length_ofFn, ?_, ?_, ?_⟩
    · simpa only [blockVerticals, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hv
    · simpa only [lastBlock_ofFn] using hy
    · cases rank <;> simpa only [blockHeight, List.map_ofFn, List.sum_ofFn, Function.comp_apply, lastBlock_ofFn] using hf

private def indexedOfList {N : ℕ} (w : List Block) (hw : w.length = N) : Fin N → Block :=
  fun i => w.get (Fin.cast hw.symm i)

private theorem ofFn_indexedOfList {N : ℕ} (w : List Block) (hw : w.length = N) :
    List.ofFn (indexedOfList w hw) = w := by
  calc
    _ = List.ofFn w.get := (List.ofFn_congr hw.symm (indexedOfList w hw))
    _ = w := List.ofFn_get w

def indexedWordEquiv (u v : ℕ) (rank : Option ℕ) :
    IndexedWords (u+1) (v+1) rank ≃ Words u v rank where
  toFun b := ⟨List.ofFn b.val, (wordOK_ofFn u v rank b.val).2 b.property⟩
  invFun w := ⟨indexedOfList w.val w.property.length, (wordOK_ofFn u v rank _).1
    ((ofFn_indexedOfList w.val w.property.length).symm ▸ w.property)⟩
  left_inv b := by
    apply Subtype.ext
    apply List.ofFn_injective
    exact ofFn_indexedOfList (List.ofFn b.val) (List.length_ofFn)
  right_inv w := Subtype.ext (ofFn_indexedOfList w.val w.property.length)

/-- Before the prepended steps, the H-path has m-1 UD moves and n-m vertical moves. -/
def ranked (n m t : ℕ) (hm : 0 < m) (_hmn : m ≤ n) :
    Paths (m-1) (n-m) (some t) ≃ IndexedWords m (n-m+1) (some t) := by
  have e : m-1+1 = m := by omega
  simpa only [e] using (pathWordEquiv (m-1) (n-m) (some t)).trans
    (indexedWordEquiv (m-1) (n-m) (some t)).symm

def unranked (n m : ℕ) (hm : 0 < m) (_hmn : m ≤ n) :
    Paths (m-1) (n-m) none ≃ IndexedWords m (n-m+1) none := by
  have e : m-1+1 = m := by omega
  simpa only [e] using (pathWordEquiv (m-1) (n-m) none).trans
    (indexedWordEquiv (m-1) (n-m) none).symm

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathBlock

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathBlock

def DPaths (u v : ℕ) (rank : Option ℕ) :=
  {p : Paths (u+1) v rank // p.val.head? ≠ some .north}

private theorem udCount_cons (x y : ℕ) (p : List Step) :
    udCount (.ud x y :: p) = 1 + udCount p := by
  change udCount ([.ud x y] ++ p) = _
  rw [udCount_append]
  rfl

private theorem verticalCount_cons (x y : ℕ) (p : List Step) :
    verticalCount (.ud x y :: p) = verticalCount p := by
  change verticalCount ([.ud x y] ++ p) = _
  rw [verticalCount_append]
  simp [verticalCount, Step.isUD]

/-- Prepend the height-zero UD-step (1,1) of Theorem 2.2. -/
def prependEquiv (u v : ℕ) (rank : Option ℕ) : Paths u v rank ≃ DPaths u v rank where
  toFun p := ⟨⟨.ud 0 0 :: p.val, by
    refine ⟨.ud p.property.separated, ?_, ?_, ?_, ?_⟩
    · simpa [Walk, Step.delta] using p.property.walk
    · rw [udCount_cons, p.property.ud, Nat.add_comm]
    · rw [verticalCount_cons, p.property.vertical]
    · simpa [height, Step.delta] using p.property.finalHeight⟩, by simp⟩
  invFun d := ⟨d.val.val.tail, by
    rcases d with ⟨⟨p,hp⟩,hn⟩
    cases p with
    | nil => have e := hp.ud; simp [udCount] at e
    | cons s p =>
      cases s with
      | north => exact (hn rfl).elim
      | south c =>
        have h := hp.walk.2
        cases p <;> simp [Walk, Step.delta] at h <;> omega
      | ud x y =>
        have h := hp.walk.2
        have hx : x = 0 ∧ y = 0 := by
          cases p <;> simp [Walk, Step.delta] at h <;> omega
        obtain ⟨rfl,rfl⟩ := hx
        have h' := hp.ud
        rw [udCount_cons] at h'
        change PathOK u v rank p
        refine ⟨?_, ?_, by omega, ?_, ?_⟩
        · cases hp.separated
          assumption
        · simpa [Step.delta] using hp.walk.2
        · simpa only [verticalCount_cons] using hp.vertical
        · simpa [height, Step.delta] using hp.finalHeight⟩
  left_inv _ := rfl
  right_inv d := by
    apply Subtype.ext
    apply Subtype.ext
    rcases d with ⟨⟨p,hp⟩,hn⟩
    change Step.ud 0 0 :: p.tail = p
    cases p with
    | nil => have e := hp.ud; simp [udCount] at e
    | cons s p =>
      have hh := hp.walk.2
      cases s with
      | north => exact (hn rfl).elim
      | south c => cases p <;> simp [Walk, Step.delta] at hh <;> omega
      | ud x y =>
        have hx : x = 0 ∧ y = 0 := by
          cases p <;> simp [Walk, Step.delta] at hh <;> omega
        obtain ⟨rfl,rfl⟩ := hx
        rfl

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathBlock

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathBlock

open Finset BigOperators

/-- The finite prefix convention coincides with the cycle lemma's modulo readout. -/
private theorem prefix_sum_mod {N q : ℕ} (b : Fin N → Block) (hN : 0 < N) (hq : q ≤ N) :
    (∑ i with i.val < q, (b i).increment) =
      ∑ i ∈ range q, (b ⟨i % N, Nat.mod_lt i hN⟩).increment := by
  rw [sum_filter, sum_fin_eq_sum_range]
  let f (i : ℕ) := if h : i < N then if i < q then (b ⟨i,h⟩).increment else 0 else 0
  symm
  change _ = ∑ i ∈ range N, f i
  calc
    _ = ∑ i ∈ range q, f i := by
      apply sum_congr rfl
      intro i hi
      have h : i < q := mem_range.mp hi
      have hn : i < N := lt_of_lt_of_le h hq
      simp [f, h, hn, Nat.mod_eq_of_lt hn]
    _ = _ := by
      apply sum_subset (range_mono hq)
      intro i _ hi
      have hh : ¬i < q := fun h => hi (mem_range.mpr h)
      simp [f, hh]

theorem positive_cycle_prefix {N : ℕ} (b : Fin N → Block) (hN : 0 < N) :
    BlockWalk 1 0 (List.ofFn b) ↔ ∀ k ∈ range N,
      0 < ∑ i ∈ range (k+1), (b ⟨i % N, Nat.mod_lt i hN⟩).increment := by
  rw [positive_indexed]
  constructor
  · intro h k hk
    have hb : k+1 ≤ N := mem_range.mp hk
    rw [← prefix_sum_mod b hN hb]
    exact h (k+1) (by omega) hb
  · intro h q hq hb
    rw [prefix_sum_mod b hN hb]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact h k (mem_range.mpr hb)

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathBlock
