/- GID: D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/TreeEquivalence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/InversionSequences/TreeEquivalence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Growth steps give an explicit equivalence between 110 avoiders and Callan trees. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees
import D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.Promotion

/-! Growth steps give an explicit equivalence between 110 avoiders and Callan trees. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110

/-- Read a sequence from the left, successively undoing its left-growth steps. -/
def encodeOps : (xs : List Nat) → List Op
  | [] => []
  | _ :: ys => promotionOp (low ys) :: encodeOps (collapse ys)
termination_by xs => xs.length
decreasing_by simp [collapse]

/-- Recover the sequence by applying the left-growth steps in reverse order. -/
def decodeOps (k : Nat) : List Op → List Nat
  | [] => []
  | a :: as => 0 :: restore (decodeOps (k + a.degree - 1) as) (promotionMask k a)

private theorem next_nat {k : Nat} {a : Op} (hf : Fits (k : Int) a) :
    next (k : Int) a = ((k + a.degree - 1 : Nat) : Int) := by
  have hs := hf.1
  have hka : a.slot ≤ k := by exact_mod_cast hf.2.1
  simp [next, Int.ofNat_sub (by omega : 1 ≤ k + a.degree)]

theorem encode_next (ys : List Nat) :
    next (( (0 :: ys).count 0 : Nat) : Int) (promotionOp (low ys)) =
      (((collapse ys).count 0 : Nat) : Int) := by
  have h := low_count_sum ys
  rw [low_count_zero, low_length] at h
  simp only [next, promotionOp, List.count_cons_self]
  omega

theorem encodeOps_spec (xs : List Nat) (hx : Valid xs) :
    Legal ⟨xs.count 0, encodeOps xs⟩ ∧ (encodeOps xs).length = xs.length := by
  cases hxs : xs with
  | nil => simp [encodeOps, Legal, Trace, width]
  | cons a ys =>
    rw [hxs] at hx
    obtain ⟨rfl, hv, hm⟩ := valid_cons_iff.mp hx
    obtain ⟨⟨ht, hw⟩, hl⟩ := encodeOps_spec (collapse ys) hv
    have hf := promotionOp_fits (low ys) (fun _ hb => low_mem hb) hm
    have hf' : Fits (((0 :: ys).count 0 : Nat) : Int) (promotionOp (low ys)) := by
      simpa [low_count_zero] using hf
    rw [encodeOps]
    refine ⟨⟨⟨hf', ?_⟩, ?_⟩, ?_⟩
    · rw [encode_next]
      exact ht
    · change width (next (((0 :: ys).count 0 : Nat) : Int)
        (promotionOp (low ys))) (encodeOps (collapse ys)) = 0
      rw [encode_next]
      exact hw
    · simpa [collapse] using hl
termination_by xs.length
decreasing_by simp [collapse, hxs]

private theorem decodeOps_spec (k : Nat) (as : List Op)
    (ht : Trace (k : Int) as) (hw : width (k : Int) as = 0) :
    Valid (decodeOps k as) ∧ (decodeOps k as).count 0 = k ∧
      (decodeOps k as).length = as.length := by
  induction as generalizing k with
  | nil =>
    have hk : (k : Int) = 0 := hw
    have : k = 0 := by omega
    subst k
    refine ⟨⟨trivial, ?_⟩, rfl, rfl⟩
    intro _ _ _ hs
    simp [decodeOps] at hs
  | cons a as ih =>
    have hf := ht.1
    have ht := ht.2
    change width (next (k : Int) a) as = 0 at hw
    rw [next_nat hf] at ht hw
    obtain ⟨hv, hc, hl⟩ := ih _ ht hw
    have hm := low_restore ((promotionMask_length hf).trans hc.symm)
      (promotionMask_le_one k a)
    refine ⟨restore_valid hv hf hc, ?_, ?_⟩
    · rw [decodeOps, List.count_cons_self, ← low_count_zero, hm]
      exact promotionMask_count_zero hf
    · rw [decodeOps, List.length_cons, restore_length, hl, List.length_cons]

def toStream {n : Nat} (x : Sequences n) : Streams n :=
  ⟨⟨x.1.count 0, encodeOps x.1⟩, (encodeOps_spec x.1 x.2.1).1,
    (encodeOps_spec x.1 x.2.1).2.trans x.2.2⟩

def fromStream {n : Nat} (x : Streams n) : Sequences n :=
  let h := decodeOps_spec x.1.root x.1.ops x.2.1.1 x.2.1.2
  ⟨decodeOps x.1.root x.1.ops, h.1, h.2.2.trans x.2.2⟩

private theorem decode_encode (xs : List Nat) (hx : Valid xs) :
    decodeOps (xs.count 0) (encodeOps xs) = xs := by
  cases hxs : xs with
  | nil => rw [encodeOps]; rfl
  | cons a ys =>
    rw [hxs] at hx
    obtain ⟨rfl, hv, hm⟩ := valid_cons_iff.mp hx
    have hf := promotionOp_fits (low ys) (fun _ hb => low_mem hb) hm
    have hf' : Fits (((0 :: ys).count 0 : Nat) : Int) (promotionOp (low ys)) := by
      simpa [low_count_zero] using hf
    have hn := next_nat hf'
    rw [encode_next] at hn
    have hk : (0 :: ys).count 0 + (promotionOp (low ys)).degree - 1 =
        (collapse ys).count 0 := by omega
    rw [encodeOps, decodeOps, hk, decode_encode (collapse ys) hv]
    rw [List.count_cons_self, ← low_count_zero ys, mask_promotionOp (fun _ hb => low_mem hb) hm,
      restore_collapse_low]
termination_by xs.length
decreasing_by simp [collapse, hxs]

private theorem encode_decode (k : Nat) (as : List Op)
    (ht : Trace (k : Int) as) (hw : width (k : Int) as = 0) :
    encodeOps (decodeOps k as) = as := by
  induction as generalizing k with
  | nil => rw [decodeOps, encodeOps]
  | cons a as ih =>
    have hf := ht.1
    have ht := ht.2
    change width (next (k : Int) a) as = 0 at hw
    rw [next_nat hf] at ht hw
    have hc := (decodeOps_spec _ as ht hw).2.1
    have hb := promotionMask_le_one k a
    have hm := low_restore ((promotionMask_length hf).trans hc.symm) hb
    rw [decodeOps, encodeOps, collapse_restore hb, hm, promotionOp_mask hf, ih _ ht hw]

/-- The left-growth sequence/stream bijection in both directions. -/
def streamEquiv (n : Nat) : Sequences n ≃ Streams n where
  toFun := toStream
  invFun := fromStream
  left_inv x := Subtype.ext (decode_encode x.1 x.2.1)
  right_inv x := Subtype.ext (by
    obtain ⟨⟨k, as⟩, ⟨⟨ht, hw⟩, _⟩⟩ := x
    change (⟨(decodeOps k as).count 0, encodeOps (decodeOps k as)⟩ : Word) = ⟨k, as⟩
    rw [(decodeOps_spec k as ht hw).2.1, encode_decode k as ht hw])

/-- The resulting bijection with independently defined ordered increasing trees. -/
def treeEquiv (n : Nat) : Sequences n ≃ Trees n :=
  (streamEquiv n).trans (streamTreeEquiv n)

theorem treeEquiv_root_degree {n : Nat} (x : Sequences n) :
    ((treeEquiv n x).1.children).length = x.1.count 0 :=
  streamToTree_root_degree (toStream x)

end D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110
