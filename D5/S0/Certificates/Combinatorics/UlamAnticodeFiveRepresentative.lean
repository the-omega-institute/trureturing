/- GID: D5/S0/Certificates/Combinatorics/UlamAnticodeFiveRepresentative
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/UlamAnticodeFiveRepresentative
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: Admissibility, orbit separation, and semantic coverage of the three five-symbol extremal representatives. -/

module

public import D5.S0.Certificates.Combinatorics.UlamAnticodeFiveCertificate
public import D5.S0.Certificates.Combinatorics.UlamAnticodeFiveClassification
public import D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-!
The representative check gives eighteen members in each family, pairwise
Ulam distance at most two, and a member outside each cylinder and radius-one
ball. The separation check and the covered leaves use decimal codes for the
same action by common value relabelling and simultaneous position reversal.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S0.Certificates.Combinatorics.UlamAnticodeFiveRepresentative

open UlamAnticodeFive (relabel)
open UlamAnticodeFiveCertificate
open UlamAnticodeFiveClassification

private theorem representative_checks :
    checkRepresentatives = true ∧ checkSeparation = true := by
  have h := accepted_eq_true
  simp only [accepted, Bool.and_eq_true] at h
  exact h.2.2.2

private theorem rep_rank_mem_iff (e : Vertex ≃ Permutation)
    (hWord : ∀ v : Vertex, word (e v) = vertexWord v) (i : Fin 3) (v : Vertex) :
    v ∈ repVertices i ↔ e v ∈ representative i := by
  simp only [repVertices, List.mem_filter, vertices, List.mem_finRange, true_and,
    representative, Finset.mem_filter, Finset.mem_univ, List.contains_iff_mem, hWord]

set_option maxRecDepth 10000 in
private theorem anchor_codes :
    (((vertexWord 0).sublistsLen 3).map code).toFinset = cylinderCodes.toFinset := by
  decide +kernel

/-- Each certified representative has size eighteen and escapes both kinds of container. -/
theorem representative_witness :
    WordBinding → ∀ i : Fin 3, Admissible (representative i) ∧ (representative i).card = 18 := by
  rintro ⟨e, hWord⟩ i
  have hCheck := representative_checks.1
  rw [checkRepresentatives] at hCheck
  have hRow := List.all_eq_true.mp hCheck i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRow
  have hSize : (repVertices i).toFinset.card = 18 := hRow.1.1
  have hZero : (0 : Vertex) ∈ (repVertices i).toFinset := hRow.1.2
  have hImage : (repVertices i).toFinset.map e.toEmbedding = representative i := by
    apply Finset.ext
    intro p
    obtain ⟨v, rfl⟩ := e.surjective p
    change e.toEmbedding v ∈ (repVertices i).toFinset.map e.toEmbedding ↔
      e v ∈ representative i
    rw [Finset.mem_map', List.mem_toFinset]
    exact rep_rank_mem_iff e hWord i v
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨u, rfl⟩ := e.surjective p
    obtain ⟨v, rfl⟩ := e.surjective q
    have huv : u ≠ v := fun h => hpq (congrArg (fun r => e r) h)
    have hU := List.all_eq_true.mp hRow.2.1 u ((rep_rank_mem_iff e hWord i u).2 hp)
    have hV := List.all_eq_true.mp hU v ((rep_rank_mem_iff e hWord i v).2 hq)
    have hShared : shared 3 (vertexWord u) (vertexWord v) = true := by
      simpa [edge, huv] using hV
    rw [hWord u, hWord v]
    exact (shared_iff _ _ _).1 hShared
  · intro t hLength hCommon
    -- A triple shared by the family occurs at rank zero.
    have hAtZero : t ∈ (vertexWord 0).sublistsLen 3 := by
      apply List.mem_sublistsLen.mpr
      refine ⟨?_, hLength⟩
      rw [← hWord 0]
      exact hCommon (e 0) ((rep_rank_mem_iff e hWord i 0).1 (List.mem_toFinset.mp hZero))
    have hCode : code t ∈ cylinderCodes := by
      apply List.mem_toFinset.mp
      rw [← anchor_codes]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, hAtZero, rfl⟩)
    let C : Finset Vertex :=
      Finset.univ.filter fun v =>
        ((vertexWord v).sublistsLen 3).any (fun s => code s == code t) = true
    have hC : C ∈ cylinders := by
      rw [cylinders, List.mem_map]
      exact ⟨code t, hCode, rfl⟩
    apply (of_decide_eq_true (List.all_eq_true.mp hRow.2.2.1 C hC) :
      ¬ (repVertices i).toFinset ⊆ C)
    intro v hv
    have hSub : t.Sublist (vertexWord v) := by
      rw [← hWord v]
      exact hCommon (e v) ((rep_rank_mem_iff e hWord i v).1 (List.mem_toFinset.mp hv))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, List.any_eq_true.mpr
      ⟨t, List.mem_sublistsLen.mpr ⟨hSub, hLength⟩, by simp⟩⟩
  · intro c hBall
    obtain ⟨center, rfl⟩ := e.surjective c
    have hCenter := List.all_eq_true.mp hRow.2.2.2 center
      (show center ∈ vertices from List.mem_finRange center)
    have hAll : (repVertices i).all
        (fun v => shared 4 (vertexWord v) (vertexWord center)) = true := by
      apply List.all_eq_true.mpr
      intro v hv
      apply (shared_iff _ _ _).2
      rw [← hWord v, ← hWord center]
      exact hBall (e v) ((rep_rank_mem_iff e hWord i v).1 hv)
    have hNotAll : (!((repVertices i).all
        (fun v => shared 4 (vertexWord v) (vertexWord center)))) = true := hCenter
    rw [hAll] at hNotAll
    exact Bool.false_ne_true hNotAll
  · rw [← hImage, Finset.card_map]
    exact hSize

private theorem word_slots (p : Permutation) :
    word p = [p 0, p 1, p 2, p 3, p 4] :=
  rfl

private theorem decimal_div (n : Nat) (x : Symbol) :
    (10 * n + x.val + 1) / 10 = n := by
  have hDigit : x.val + 1 < 10 :=
    (Nat.succ_lt_succ x.isLt).trans (by decide : 6 < 10)
  rw [Nat.add_assoc, Nat.mul_add_div (m := 10) (by decide),
    Nat.div_eq_of_lt hDigit, Nat.add_zero]

private theorem decimal_mod (n : Nat) (x : Symbol) :
    (10 * n + x.val + 1) % 10 - 1 = x.val := by
  have hDigit : x.val + 1 < 10 :=
    (Nat.succ_lt_succ x.isLt).trans (by decide : 6 < 10)
  rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hDigit, Nat.add_sub_cancel]

/-- Exponents four through zero read the five positions in order. Subtracting
one from each digit recovers the zero-based slot in the label permutation. -/
private theorem decimal_slots (p : Permutation) :
    ([4, 3, 2, 1, 0] : List Nat).map (fun j => code (word p) / 10 ^ j % 10 - 1) =
      [(p 0).val, (p 1).val, (p 2).val, (p 3).val, (p 4).val] := by
  let digit (n : Nat) (x : Symbol) := 10 * n + x.val + 1
  let n := digit (digit (digit (digit (digit 0 (p 0)) (p 1)) (p 2)) (p 3)) (p 4)
  have hCode : code (word p) = n := rfl
  rw [hCode]
  calc
    _ = [(n / 10 / 10 / 10 / 10) % 10 - 1, (n / 10 / 10 / 10) % 10 - 1,
        (n / 10 / 10) % 10 - 1, (n / 10) % 10 - 1, n % 10 - 1] := by
      simp only [List.map_cons, List.map_nil, Nat.pow_succ, Nat.pow_zero,
        Nat.div_div_eq_div_mul, Nat.div_one]
    _ = _ := by simp only [n, digit, decimal_div, decimal_mod]

private theorem word_label_slot (labels : Permutation) (x : Symbol) :
    (word labels)[x.val]?.getD 0 = labels x := by
  rewrite [word, List.getElem?_ofFn, dite_eq_left x.isLt]
  rfl

private theorem word_trans (p q : Permutation) :
    word (p.trans q) = (word p).map q := by
  rewrite [word_slots (p.trans q), word_slots p]
  rfl

private theorem word_reverse (p : Permutation) :
    word (Fin.revPerm.trans p) = (word p).reverse := by
  rewrite [word_slots (Fin.revPerm.trans p), word_slots p]
  rfl

private theorem map_fusion {α β γ : Type} (xs : List α) (f : α → β) (g : β → γ) :
    xs.map (fun x => g (f x)) = (xs.map f).map g :=
  (List.map_map (l := xs) (f := f) (g := g)).symm

private theorem representative_code_injective : Function.Injective (fun p => code (word p)) := by
  intro p q hpq
  have hDigits := congrArg
    (fun n : Nat => ([4, 3, 2, 1, 0] : List Nat).map (fun j => n / 10 ^ j % 10 - 1)) hpq
  change
    ([4, 3, 2, 1, 0] : List Nat).map (fun j => code (word p) / 10 ^ j % 10 - 1) =
    ([4, 3, 2, 1, 0] : List Nat).map (fun j => code (word q) / 10 ^ j % 10 - 1) at hDigits
  rw [decimal_slots p, decimal_slots q] at hDigits
  have hValues : (word p).map Fin.val = (word q).map Fin.val := by
    rw [word_slots p, word_slots q]
    exact hDigits
  have hWords : word p = word q := Fin.val_injective.list_map hValues
  exact wordEmbedding.injective (show wordEmbedding p = wordEmbedding q from hWords)

private theorem acted_entry (e : Vertex ≃ Permutation)
    (hWord : ∀ v : Vertex, word (e v) = vertexWord v)
    (p : Permutation) (labels : Vertex) (rev : Bool) :
    (let xs := ([4, 3, 2, 1, 0] : List Nat).map fun j =>
       (vertexWord labels)[code (word p) / 10 ^ j % 10 - 1]?.getD 0
     code (if rev then xs.reverse else xs)) =
      code (word ((if rev then Fin.revPerm.trans p else p).trans (e labels))) := by
  have hLabels :
      ([4, 3, 2, 1, 0] : List Nat).map (fun j =>
        (vertexWord labels)[code (word p) / 10 ^ j % 10 - 1]?.getD 0) =
      (word p).map (e labels) := by
    calc
      _ = (([4, 3, 2, 1, 0] : List Nat).map (fun j =>
          code (word p) / 10 ^ j % 10 - 1)).map
            (fun position => (vertexWord labels)[position]?.getD 0) := by
        exact map_fusion
          ([4, 3, 2, 1, 0] : List Nat)
          (fun j => code (word p) / 10 ^ j % 10 - 1)
          (fun position => (vertexWord labels)[position]?.getD 0)
      _ = _ := by
        rw [decimal_slots p, ← hWord labels, word_slots p]
        simp only [List.map_cons, List.map_nil, word_label_slot]
  dsimp only
  rw [hLabels]
  -- With reversal, position k is sent to 4 - k before p and the value relabelling.
  cases rev
  · simpa only [ite_eq_right Bool.false_ne_true] using
      congrArg code (word_trans p (e labels)).symm
  · change code (((word p).map (e labels)).reverse) =
      code (word ((Fin.revPerm.trans p).trans (e labels)))
    calc
      _ = code (((word p).reverse).map (e labels)) := by rw [List.map_reverse]
      _ = _ := by rw [word_trans (Fin.revPerm.trans p) (e labels), word_reverse p]

private theorem rep_code_mem (i : Fin 3) (p : Permutation) :
    p ∈ representative i ↔ code (word p) ∈ repCodes i := by
  simp only [representative, Finset.mem_filter, Finset.mem_univ, true_and,
    List.contains_iff_mem]

private theorem rep_codes_exact (i : Fin 3) (hSize : (representative i).card = 18) :
    (representative i).image (fun p => code (word p)) = (repCodes i).toFinset := by
  have hLengths : (List.finRange 3).all (fun j => decide ((repCodes j).length = 18)) = true := by
    decide +kernel
  have hLength := of_decide_eq_true (List.all_eq_true.mp hLengths i (List.mem_finRange i))
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    exact List.mem_toFinset.mpr ((rep_code_mem i p).1 hp)
  · rw [Finset.card_image_of_injective _ representative_code_injective, hSize]
    simpa only [hLength] using (List.toFinset_card_le (l := repCodes i))

private theorem acted_codes_eq_image (e : Vertex ≃ Permutation)
    (hWord : ∀ v : Vertex, word (e v) = vertexWord v)
    (i : Fin 3) (labels : Vertex) (rev : Bool) (hSize : (representative i).card = 18) :
    (actedCodes i labels rev).toFinset =
      (image (e labels) rev (representative i)).image (fun p => code (word p)) := by
  apply Finset.ext
  intro n
  simp only [actedCodes, List.mem_toFinset, List.mem_map, image, Finset.image_image,
    Finset.mem_image, Function.comp_def]
  constructor
  · rintro ⟨m, hm, hn⟩
    have hRealized : m ∈ (representative i).image (fun p => code (word p)) := by
      rw [rep_codes_exact i hSize, List.mem_toFinset]
      exact hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hRealized
    exact ⟨p, hp, (acted_entry e hWord p labels rev).symm.trans hn⟩
  · rintro ⟨p, hp, hn⟩
    exact ⟨code (word p), (rep_code_mem i p).1 hp,
      (acted_entry e hWord p labels rev).trans hn⟩

private theorem target_membership_iff_action (e : Vertex ≃ Permutation)
    (hWord : ∀ v : Vertex, word (e v) = vertexWord v)
    (i : Fin 3) (labels : Vertex) (rev : Bool) (hSize : (representative i).card = 18)
    (v : Vertex) :
    (actedCodes i labels rev).contains (code (vertexWord v)) = true ↔
      e v ∈ image (e labels) rev (representative i) := by
  have hCodeMem :
      (actedCodes i labels rev).contains (code (vertexWord v)) = true ↔
        code (vertexWord v) ∈ (actedCodes i labels rev).toFinset := by
    simp only [List.contains_iff_mem, List.mem_toFinset]
  rw [hCodeMem, acted_codes_eq_image e hWord i labels rev hSize, ← hWord v, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, hpv⟩
    have hEq : p = e v := representative_code_injective hpv
    exact hEq ▸ hp
  · intro hv
    exact ⟨e v, hv, rfl⟩

/-- The checked representatives at distinct ordered indices have distinct orbits. -/
theorem representative_separation :
    WordBinding → UlamAnticodeFiveOrbitAction.RepresentativeSeparation := by
  intro hBinding i j hij labels rev hEq
  obtain ⟨e, hWord⟩ := hBinding
  obtain ⟨rank, rfl⟩ := e.surjective labels
  have hCheck := representative_checks.2
  rw [checkSeparation] at hCheck
  have hRow := List.all_eq_true.mp hCheck i (List.mem_finRange i)
  have hPair := List.all_eq_true.mp hRow j (List.mem_finRange j)
  rw [ite_eq_left hij] at hPair
  have hRank := List.all_eq_true.mp hPair rank
    (show rank ∈ vertices from List.mem_finRange rank)
  have hRev : rev ∈ [false, true] := by cases rev <;> simp
  have hNe := of_decide_eq_true (List.all_eq_true.mp hRank rev hRev)
  have hCardI := (representative_witness ⟨e, hWord⟩ i).2
  have hCardJ := (representative_witness ⟨e, hWord⟩ j).2
  apply hNe
  calc
    (actedCodes i rank rev).toFinset =
        (image (e rank) rev (representative i)).image (fun p => code (word p)) :=
      acted_codes_eq_image e hWord i rank rev hCardI
    _ = (representative j).image (fun p => code (word p)) := by rw [hEq]
    _ = (repCodes j).toFinset := rep_codes_exact j hCardJ

/-- A family whose anchored ranks reach a covered leaf belongs to the recorded orbit. -/
theorem target_orbit_bridge : WordBinding → UlamAnticodeFiveOrbitAction.TargetOrbitBridge := by
  intro hBinding F labels hTarget
  obtain ⟨e, hWord⟩ := hBinding
  rw [targets, List.mem_map] at hTarget
  obtain ⟨⟨i, rank, rev⟩, _hAction, hLeaf⟩ := hTarget
  change (Finset.univ.filter fun v : Vertex =>
      (actedCodes i rank rev).contains (code (vertexWord v)) = true) =
        anchoredRankFamily ((F.map wordEmbedding).map (relabel labels)) at hLeaf
  have hSize := (representative_witness ⟨e, hWord⟩ i).2
  have hAnchorImage : image labels false F = image (e rank) rev (representative i) := by
    apply Finset.ext
    intro p
    obtain ⟨v, rfl⟩ := e.surjective p
    have hRank : v ∈ anchoredRankFamily ((F.map wordEmbedding).map (relabel labels)) ↔
        e v ∈ image labels false F := by
      rw [mem_anchoredRankFamily, ← UlamAnticodeFiveOrbitAction.wordFamily_relabel, ← hWord v]
      change wordEmbedding (e v) ∈ (image labels false F).map wordEmbedding ↔
        e v ∈ image labels false F
      exact Finset.mem_map' wordEmbedding
    rw [← hRank, ← hLeaf]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      target_membership_iff_action e hWord i rank rev hSize v
  have hRelabel : SameOrbit F (image labels false F) := ⟨labels, false, rfl⟩
  have hRepresentative : SameOrbit (representative i) (image labels false F) :=
    ⟨e rank, rev, hAnchorImage.symm⟩
  exact ⟨i, UlamAnticodeFiveOrbitAction.sameOrbit_trans hRelabel
    (UlamAnticodeFiveOrbitAction.sameOrbit_symm hRepresentative)⟩

end D5.S0.Certificates.Combinatorics.UlamAnticodeFiveRepresentative
