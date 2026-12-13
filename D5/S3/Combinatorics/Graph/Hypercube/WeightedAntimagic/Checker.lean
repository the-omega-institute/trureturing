/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Checker
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk000.checked; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk000.checked
   digest: A full suffix mask supplies a separating labeling for each suffix of a prefix. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Orbit
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Rows

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal

open CubeBitset

namespace ZeroGroup

private abbrev Prefix := Fin 5 → Residue

private def weights (p : Prefix) (a b c : Residue) (v : Vertex) : Residue :=
  if h : v.val < 5 then p ⟨v.val, h⟩ else if v = 5 then a else if v = 6 then b else c

private def sumAt (xs : List Nat) (v : Vertex) : Residue :=
  Fin.ofNat 13 (fastSum (rowLabel xs) v)

private def shiftedPrefix (p : Prefix) (xs : List Nat) : List Residue :=
  [p 0 + sumAt xs 0, p 1 + sumAt xs 1, p 2 + sumAt xs 2,
    p 3 + sumAt xs 3, p 4 + sumAt xs 4]

private def clear (n : Nat) (v : Residue) : Nat :=
  n &&& (full 13 ^^^ (2 ^ v.val))

private theorem test_clear (n : Nat) (v y : Residue) :
    (clear n v).testBit y.val = true ↔ n.testBit y.val = true ∧ y ≠ v := by
  simp only [clear, Nat.testBit_and, Nat.testBit_xor, full, Nat.testBit_two_pow_sub_one,
    decide_eq_true y.isLt, Nat.testBit_two_pow, Bool.and_eq_true, Bool.true_xor,
    Bool.not_eq_true', decide_eq_false_iff_not]
  simp only [ne_eq, Fin.ext_iff, eq_comm (a := v.val)]

private theorem eq_sub13 (y u shift : Residue) : y = u - shift ↔ y + shift = u := by
  simp only [Fin.ext_iff, Fin.val_add, Fin.val_sub]
  omega

private def available (occupied : List Residue) (shift : Residue) : Nat :=
  occupied.foldr (fun u mask => clear mask (u - shift)) (full 13)

private theorem test_available (occupied : List Residue) (shift y : Residue) :
    (available occupied shift).testBit y.val = true ↔ y + shift ∉ occupied := by
  induction occupied with
  | nil =>
    change (full 13).testBit y.val = true ↔ _
    simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true y.isLt,
      List.not_mem_nil, not_false_eq_true]
  | cons u us ih =>
    change (clear (available us shift) (u - shift)).testBit y.val = true ↔ _
    simp only [test_clear, ih, List.mem_cons, not_or, ne_eq, eq_sub13, and_comm]

private def tailMask (occupied : List Residue) (s6 s7 : Residue) : Nat :=
  let mask := available occupied s7
  union (List.finRange 13) fun x =>
    let translated := (x + s6) - s7
    if mask.testBit translated.val then block 13 x.val (clear mask translated) else 0

private theorem test_tailMask {occupied : List Residue} {s6 s7 x y : Residue}
    (h : (tailMask occupied s6 s7).testBit (13 * x.val + y.val) = true) :
    x + s6 ∉ occupied ∧ y + s7 ∉ occupied ∧ x + s6 ≠ y + s7 := by
  obtain ⟨z, _, hz⟩ := test_union.mp h
  dsimp only at hz
  split at hz
  next hp =>
    obtain ⟨hval, hclear⟩ := (test_block y.isLt).mp hz
    have he : z = x := Fin.ext hval
    subst z
    rw [test_clear, test_available] at hclear
    rw [test_available, show x + s6 - s7 + s7 = x + s6 from (eq_sub13 _ _ _).1 rfl] at hp
    refine ⟨hp, hclear.1, ?_⟩
    intro he
    exact hclear.2 ((eq_sub13 _ _ _).2 he.symm)
  next => simp at hz

/-- One bit per suffix, with a 169-bit block for each value at vertex 5. -/
private def rowGroupMask (p : Prefix) (xs : List Nat) : Nat :=
  let front := shiftedPrefix p xs
  if decide front.Nodup then
    let s5 := sumAt xs 5
    let s6 := sumAt xs 6
    let s7 := sumAt xs 7
    union (List.finRange 13) fun a =>
      let shifted5 := a + s5
      if front.contains shifted5 then 0
      else block 169 a.val (tailMask (shifted5 :: front) s6 s7)
  else 0

private def suffixIndex (a b c : Residue) : Nat :=
  169 * a.val + (13 * b.val + c.val)

private theorem sep_of_tail {p : Prefix} {xs : List Nat} {a b c : Residue}
    (hp : (shiftedPrefix p xs).Nodup)
    (ha : a + sumAt xs 5 ∉ shiftedPrefix p xs)
    (hb : b + sumAt xs 6 ∉ (a + sumAt xs 5) :: shiftedPrefix p xs)
    (hc : c + sumAt xs 7 ∉ (a + sumAt xs 5) :: shiftedPrefix p xs)
    (hbc : b + sumAt xs 6 ≠ c + sumAt xs 7) :
    sepCheck (weights p a b c) xs = true := by
  apply decide_eq_true
  change (shiftedPrefix p xs ++ [a + sumAt xs 5, b + sumAt xs 6, c + sumAt xs 7]).Nodup
  rw [List.nodup_append]
  simp only [List.mem_cons, not_or] at hb hc
  refine ⟨hp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨Ne.symm hb.1, Ne.symm hc.1⟩, hbc⟩
  · intro u hu z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact fun he => ha (he ▸ hu)
    · exact fun he => hb.2 (he ▸ hu)
    · exact fun he => hc.2 (he ▸ hu)

private theorem rowGroupMask_sound {p : Prefix} {xs : List Nat} {a b c : Residue}
    (h : (rowGroupMask p xs).testBit (suffixIndex a b c) = true) :
    sepCheck (weights p a b c) xs = true := by
  unfold rowGroupMask at h
  dsimp only at h
  split at h
  next hp =>
    obtain ⟨d, _, hd⟩ := test_union.mp h
    split at hd
    next => simp at hd
    next ha =>
      have ho : 13 * b.val + c.val < 169 := by omega
      obtain ⟨hda, ht⟩ := (test_block ho).mp hd
      have he : d = a := Fin.ext hda
      subst d
      have hh := test_tailMask ht
      exact sep_of_tail (of_decide_eq_true hp) (by simpa using ha) hh.1 hh.2.1 hh.2.2
  next => simp at h

private def groupMask (p : Prefix) : Nat :=
  scan (full 2197) (rowGroupMask p) rows 0

private theorem group_witness {p : Prefix} (h : groupMask p = full 2197) (a b c : Residue) :
    ∃ xs ∈ rows, sepCheck (weights p a b c) xs = true := by
  have hi : suffixIndex a b c < 2197 := by
    unfold suffixIndex
    omega
  obtain ⟨xs, hx, hb⟩ := witness_of_full h hi
  exact ⟨xs, hx, rowGroupMask_sound hb⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem zero_group_checked : groupMask (fun _ => 0) = full 2197 := by decide +kernel

private theorem certifiedZeroGroup (r : Vertex → Residue)
    (hz : ∀ v : Vertex, v.val < 5 → r v = 0) :
    ∃ xs ∈ rows, sepCheck r xs = true := by
  have he : weights (fun _ => 0) (r 5) (r 6) (r 7) = r := by
    funext v
    fin_cases v <;> simp (disch := decide) [weights, hz]
  rw [← he]
  exact group_witness zero_group_checked (r 5) (r 6) (r 7)

end ZeroGroup

private def sumAt (xs : List Nat) (v : Vertex) : Residue :=
  Fin.ofNat 13 (fastSum (rowLabel xs) v)

private def reorderedPrefix (p : OrbitPrefix) (xs : List Nat) : List Residue :=
  [0 + sumAt xs 0, p.at1 + sumAt xs 1, p.at2 + sumAt xs 2,
    p.at4 + sumAt xs 4, p.at7 + sumAt xs 7]

private def clear (n : Nat) (v : Residue) : Nat :=
  n &&& (full 13 ^^^ (2 ^ v.val))

private theorem test_clear (n : Nat) (v y : Residue) :
    (clear n v).testBit y.val = true ↔ n.testBit y.val = true ∧ y ≠ v := by
  simp only [clear, Nat.testBit_and, Nat.testBit_xor, full, Nat.testBit_two_pow_sub_one,
    decide_eq_true y.isLt, Nat.testBit_two_pow, Bool.and_eq_true, Bool.true_xor,
    Bool.not_eq_true', decide_eq_false_iff_not]
  simp only [ne_eq, Fin.ext_iff, eq_comm (a := v.val)]

private theorem eq_sub13 (y u shift : Residue) : y = u - shift ↔ y + shift = u := by
  simp only [Fin.ext_iff, Fin.val_add, Fin.val_sub]
  omega

private def available (occupied : List Residue) (shift : Residue) : Nat :=
  occupied.foldr (fun u mask => clear mask (u - shift)) (full 13)

private theorem test_available (occupied : List Residue) (shift y : Residue) :
    (available occupied shift).testBit y.val = true ↔ y + shift ∉ occupied := by
  induction occupied with
  | nil =>
    change (full 13).testBit y.val = true ↔ _
    simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true y.isLt,
      List.not_mem_nil, not_false_eq_true]
  | cons u us ih =>
    change (clear (available us shift) (u - shift)).testBit y.val = true ↔ _
    simp only [test_clear, ih, List.mem_cons, not_or, ne_eq, eq_sub13, and_comm]

private def tailMask (occupied : List Residue) (s6 s7 : Residue) : Nat :=
  let mask := available occupied s7
  union (List.finRange 13) fun x =>
    let translated := (x + s6) - s7
    if mask.testBit translated.val then block 13 x.val (clear mask translated) else 0

private theorem test_tailMask {occupied : List Residue} {s6 s7 x y : Residue}
    (h : (tailMask occupied s6 s7).testBit (13 * x.val + y.val) = true) :
    x + s6 ∉ occupied ∧ y + s7 ∉ occupied ∧ x + s6 ≠ y + s7 := by
  obtain ⟨z, _, hz⟩ := test_union.mp h
  dsimp only at hz
  split at hz
  next hp =>
    obtain ⟨hval, hclear⟩ := (test_block y.isLt).mp hz
    have he : z = x := Fin.ext hval
    subst z
    rw [test_clear, test_available] at hclear
    rw [test_available, show x + s6 - s7 + s7 = x + s6 from (eq_sub13 _ _ _).1 rfl] at hp
    refine ⟨hp, hclear.1, ?_⟩
    intro he
    exact hclear.2 ((eq_sub13 _ _ _).2 he.symm)
  next => simp at hz

private def reuseOldGroup (p : OrbitPrefix) : Bool :=
  decide (p.at1 = 0 ∧ p.at2 = 0 ∧ p.at4 = 0)

private def initialMask (p : OrbitPrefix) : Nat :=
  if reuseOldGroup p then full 169 else 0

private def reorderedRowMask (p : OrbitPrefix) (xs : List Nat) : Nat :=
  let front := reorderedPrefix p xs
  if decide front.Nodup then
    let s3 := sumAt xs 3
    let s5 := sumAt xs 5
    let s6 := sumAt xs 6
    union (List.finRange 13) fun a =>
      let shifted3 := a + s3
      if (reuseOldGroup p && a == 0) || front.contains shifted3 then 0
      else block 169 a.val (tailMask (shifted3 :: front) s5 s6)
  else 0

private theorem sep_of_reordered_tail {p : OrbitPrefix} {xs : List Nat} {a b c : Residue}
    (hp : (reorderedPrefix p xs).Nodup)
    (ha : a + sumAt xs 3 ∉ reorderedPrefix p xs)
    (hb : b + sumAt xs 5 ∉ (a + sumAt xs 3) :: reorderedPrefix p xs)
    (hc : c + sumAt xs 6 ∉ (a + sumAt xs 3) :: reorderedPrefix p xs)
    (hbc : b + sumAt xs 5 ≠ c + sumAt xs 6) :
    sepCheck (orbitWeights p a b c) xs = true := by
  apply decide_eq_true
  have hperm : (List.finRange 8).Perm ([0, 1, 2, 4, 7, 3, 5, 6] : List Vertex) := by decide
  rw [(hperm.map (shifted (orbitWeights p a b c) xs)).nodup_iff]
  change (reorderedPrefix p xs ++ [a + sumAt xs 3, b + sumAt xs 5, c + sumAt xs 6]).Nodup
  rw [List.nodup_append]
  simp only [List.mem_cons, not_or] at hb hc
  refine ⟨hp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨Ne.symm hb.1, Ne.symm hc.1⟩, hbc⟩
  · intro u hu z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact fun he => ha (he ▸ hu)
    · exact fun he => hb.2 (he ▸ hu)
    · exact fun he => hc.2 (he ▸ hu)

private theorem reorderedRowMask_sound {p : OrbitPrefix} {xs : List Nat} {a b c : Residue}
    (h : (reorderedRowMask p xs).testBit (ZeroGroup.suffixIndex a b c) = true) :
    sepCheck (orbitWeights p a b c) xs = true := by
  unfold reorderedRowMask at h
  dsimp only at h
  split at h
  next hp =>
    obtain ⟨d, _, hd⟩ := test_union.mp h
    split at hd
    next => simp at hd
    next ha =>
      have ho : 13 * b.val + c.val < 169 := by omega
      obtain ⟨hda, ht⟩ := (test_block ho).mp hd
      have he : d = a := Fin.ext hda
      subst d
      have hn : a + sumAt xs 3 ∉ reorderedPrefix p xs := by
        intro hm
        exact ha (by simp [hm])
      have hh := test_tailMask ht
      exact sep_of_reordered_tail (of_decide_eq_true hp) hn hh.1 hh.2.1 hh.2.2
  next => simp at h

private def selectedRows (indices : List Nat) : List (List Nat) :=
  indices.filterMap fun i => rows[i]?

private theorem selectedRows_mem {indices : List Nat} {xs : List Nat}
    (h : xs ∈ selectedRows indices) : xs ∈ rows := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? hi

def reorderedGroupMask (p : OrbitPrefix) (indices : List Nat) : Nat :=
  scan (full 2197) (reorderedRowMask p) (selectedRows indices) (initialMask p)

private theorem solves_from_old {p : OrbitPrefix} {a b c : Residue}
    (h : (initialMask p).testBit (ZeroGroup.suffixIndex a b c) = true) :
    Solves (orbitWeights p a b c) := by
  unfold initialMask at h
  split at h
  next hp =>
    have hz : p.at1 = 0 ∧ p.at2 = 0 ∧ p.at4 = 0 := of_decide_eq_true hp
    have hi : ZeroGroup.suffixIndex a b c < 169 := by
      simpa only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using h
    have ha : a = 0 := Fin.ext (by unfold ZeroGroup.suffixIndex at hi; omega)
    obtain ⟨xs, hm, hs⟩ := ZeroGroup.certifiedZeroGroup (orbitWeights p a b c) (by
      intro v hv
      fin_cases v <;>
        first
        | exact hz.1
        | exact hz.2.1
        | exact hz.2.2
        | exact ha
        | rfl
        | exact False.elim (of_decide_eq_false rfl hv))
    exact ⟨rowLabel xs, valid_of_mem_rows hm, fun _ => surj_of_mem_rows hm,
      sepCheck_sound _ _ hs⟩
  next => simp at h

theorem solves_of_reordered_full {p : OrbitPrefix} {indices : List Nat}
    (checked : reorderedGroupMask p indices = full 2197)
    (a b c : Residue) : Solves (orbitWeights p a b c) := by
  have hi : ZeroGroup.suffixIndex a b c < 2197 := by unfold ZeroGroup.suffixIndex; omega
  have hb : (reorderedGroupMask p indices).testBit (ZeroGroup.suffixIndex a b c) = true := by
    rw [checked]
    simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  rcases test_scan hb with hold | ⟨xs, hm, hs⟩
  · exact solves_from_old hold
  · have hrow := selectedRows_mem hm
    exact ⟨rowLabel xs, valid_of_mem_rows hrow, fun _ => surj_of_mem_rows hrow,
      sepCheck_sound _ _ (reorderedRowMask_sound hs)⟩

def GroupsChecked (ps : List OrbitPrefix) : Prop :=
  ∀ p ∈ ps, ∀ a b c, Solves (orbitWeights p a b c)

theorem groups_append {ps qs : List OrbitPrefix} (hp : GroupsChecked ps) (hq : GroupsChecked qs) :
    GroupsChecked (ps ++ qs) := by
  intro p h
  exact (List.mem_append.mp h).elim (hp p) (hq p)

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal
