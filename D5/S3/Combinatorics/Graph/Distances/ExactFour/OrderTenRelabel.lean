/- GID: D5/S3/Combinatorics/Graph/Distances/ExactFour/OrderTenRelabel
   generality: G
   mirror-B: none(waiver:covered-by-exact-four-result-blueprint)
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/ExactFour/Certificates.orderTen_deletion; instance=D5/S3/Combinatorics/Graph/Distances/ExactFour/Certificates.orderTen_deletion
   digest: A basis-first labeling identifies a graph of order ten with its checked extension. -/

module

public import D5.S3.Combinatorics.Graph.Distances.ExactFour.OrderTenChecker
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour

private theorem exists_sorted_equiv {X : Type*} [Fintype X] {n : ℕ}
    (hcard : Fintype.card X = n) (key : X ↪ ℕ) :
    ∃ e : Fin n ≃ X, StrictMono (fun i => key (e i)) := by
  let U : Finset X := Finset.univ
  let M := U.map key
  have hM : M.card = n := by
    rw [Finset.card_map, Finset.card_univ, hcard]
  let eU : X ≃ U :=
    { toFun := fun x => ⟨x, Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eMap : X ≃ M := eU.trans (U.equivMap key)
  let eM := M.orderIsoOfFin hM
  let e := eM.toEquiv.trans eMap.symm
  have hkey (i : Fin n) : key (e i) = (eM i).val :=
    congrArg Subtype.val (eMap.apply_symm_apply (eM i))
  refine ⟨e, fun i j hij => ?_⟩
  change key (e i) < key (e j)
  rw [hkey i, hkey j]
  exact eM.toOrderEmbedding.strictMono hij

/-- The outside mask array read by `checkExtension` from a sorted triple. -/
def outsideTripleRows (triple : Mask 7 × Mask 7 × Mask 7) (i : Fin 3) : Mask 7 :=
  if i.val = 0 then triple.1 else if i.val = 1 then triple.2.1 else triple.2.2

private theorem outsideTripleRows_of_rows (B : Fin 3 → Mask 7) :
    outsideTripleRows (B 0, B 1, B 2) = B := by
  funext i
  fin_cases i <;> rfl

private theorem deletionOK_of_checkExtension {A : Fin 7 → Mask 7}
    {triple : Mask 7 × Mask 7 × Mask 7} (h : checkExtension A triple = true) (code : Fin 8) :
    deletionOK (fullRows A (outsideTripleRows triple)
      (rowsOfCode (t := 3) (BitVec.ofNat 3 code.val))) = true := by
  change ((List.range 8).all fun c => deletionOK (fullRows A (outsideTripleRows triple)
    (rowsOfCode (t := 3) (BitVec.ofNat 3 c)))) = true at h
  exact List.all_eq_true.mp h code.val (List.mem_range.mpr code.isLt)

section Graph

variable {V : Type*} [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V}

private def partitionLabels (eS : Fin 7 ≃ S) (eO : Fin 3 ≃ {x : V // x ∉ S}) :
    Fin 10 ≃ V :=
  (finSumFinEquiv (m := 7) (n := 3)).symm.trans
    ((Equiv.sumCongr eS eO).trans (Equiv.sumCompl (· ∈ S)))

@[simp] private theorem partitionLabels_basis
    (eS : Fin 7 ≃ S) (eO : Fin 3 ≃ {x : V // x ∉ S}) (i : Fin 7) :
    partitionLabels eS eO (Fin.castAdd 3 i) = (eS i).val := by
  simp only [partitionLabels, Equiv.trans_apply]
  rw [finSumFinEquiv_symm_apply_castAdd (n := 3) i]
  rfl

@[simp] private theorem partitionLabels_outside
    (eS : Fin 7 ≃ S) (eO : Fin 3 ≃ {x : V // x ∉ S}) (i : Fin 3) :
    partitionLabels eS eO (Fin.natAdd 7 i) = (eO i).val := by
  simp only [partitionLabels, Equiv.trans_apply]
  rw [finSumFinEquiv_symm_apply_natAdd (m := 7) i]
  rfl

private def outsideGraphRows (eO : Fin 3 ≃ {x : V // x ∉ S}) (i : Fin 3) : Mask 3 :=
  encode fun j => decide (H.Adj (eO j).val (eO i).val)

private theorem fullRows_eq_fullGraphRows
    (eS : Fin 7 ≃ S) (eO : Fin 3 ≃ {x : V // x ∉ S}) :
    fullRows (basisRows H eS) (fun j => neighborMask H eS (eO j).val)
      (outsideGraphRows H eO) = fullGraphRows H (partitionLabels eS eO) := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  suffices hbit : ∀ j : Fin 10,
      (fullRows (basisRows H eS) (fun l => neighborMask H eS (eO l).val)
        (outsideGraphRows H eO) i).getLsbD j =
        (fullGraphRows H (partitionLabels eS eO) i).getLsbD j by
    exact hbit ⟨k, hk⟩
  induction i using Fin.addCases (m := 7) (n := 3) with
  | left i =>
    intro j
    induction j using Fin.addCases (m := 7) (n := 3) with
    | left j =>
      simp only [fullGraphRows, encode_bit, partitionLabels_basis]
      simp only [fullRows, Fin.val_castAdd, dite_eq_left i.isLt]
      rw [BitVec.getLsbD_append, ite_eq_left j.isLt]
      exact neighborMask_bit H eS (eS i).val j
    | right j =>
      simp only [fullGraphRows, encode_bit, partitionLabels_basis, partitionLabels_outside]
      have hj : ¬ 7 + j.val < 7 := by omega
      simp only [fullRows, Fin.val_castAdd, Fin.val_natAdd, dite_eq_left i.isLt]
      rw [BitVec.getLsbD_append, ite_eq_right hj, Nat.add_sub_cancel_left, encode_bit, neighborMask_bit]
      exact decide_eq_decide.mpr ⟨H.adj_symm, H.adj_symm⟩
  | right i =>
    have hi : ¬ 7 + i.val < 7 := by omega
    intro j
    induction j using Fin.addCases (m := 7) (n := 3) with
    | left j =>
      simp only [fullGraphRows, encode_bit, partitionLabels_basis, partitionLabels_outside]
      simp only [fullRows, Fin.val_castAdd, Fin.val_natAdd, dite_eq_right hi, Nat.add_sub_cancel_left]
      rw [BitVec.getLsbD_append, ite_eq_left j.isLt]
      exact neighborMask_bit H eS (eO i).val j
    | right j =>
      simp only [fullGraphRows, encode_bit, partitionLabels_outside]
      have hj : ¬ 7 + j.val < 7 := by omega
      simp only [fullRows, Fin.val_natAdd, dite_eq_right hi, Nat.add_sub_cancel_left]
      rw [BitVec.getLsbD_append, ite_eq_right hj, Nat.add_sub_cancel_left]
      exact encode_bit _ j

variable [Fintype V]

/-- Every order-ten graph with a size-seven generator is represented by a basis
code, a sorted admissible outside triple, and an outside-edge code. The labelled
row array reconstructed from those inputs is the graph's full row array. -/
theorem orderTen_representation (eS : Fin 7 ≃ S) (hcard : Fintype.card V = 10)
    (hS : Generator H 4 S) :
    ∃ (e : Fin 10 ≃ V) (basisCode : Fin (2 ^ edgeCount 7))
      (triple : Mask 7 × Mask 7 × Mask 7) (outsideCode : Fin 8),
      (∀ i : Fin 7, e (Fin.castAdd 3 i) = (eS i).val) ∧
      (∀ j : Fin 3, e (Fin.natAdd 7 j) ∉ S) ∧
      (∀ i j : Fin 3, i < j →
        neighborMask H eS (e (Fin.natAdd 7 i)) < neighborMask H eS (e (Fin.natAdd 7 j))) ∧
      rowsOfCode (t := 7) (BitVec.ofNat 21 basisCode.val) = basisRows H eS ∧
      basisCompatible (basisRows H eS) ∧
      triple ∈ outsideTriples (basisRows H eS) ∧
      (∀ j : Fin 3, outsideTripleRows triple j = neighborMask H eS (e (Fin.natAdd 7 j))) ∧
      fullRows (rowsOfCode (t := 7) (BitVec.ofNat 21 basisCode.val)) (outsideTripleRows triple)
        (rowsOfCode (t := 3) (BitVec.ofNat 3 outsideCode.val)) = fullGraphRows H e := by
  have hScard : S.card = 7 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr eS, Fintype.card_fin]
  have hOcard : Fintype.card {x : V // x ∉ S} = 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, hScard]
  let key : {x : V // x ∉ S} ↪ ℕ :=
    ⟨fun x => (neighborMask H eS x.val).toNat,
      fun _ _ h => outsideMask_injective H eS hS (BitVec.eq_of_toNat_eq h)⟩
  obtain ⟨eO, hsorted⟩ := exists_sorted_equiv hOcard key
  let B (j : Fin 3) := neighborMask H eS (eO j).val
  obtain ⟨hbb, hbo, hoo⟩ := (generator_iff_masks H eS).mp hS
  have hsep {i j : Fin 3} (hij : i < j) : separated (B i) (B j) :=
    hoo _ _ (eO i).property (eO j).property (fun h => hij.ne (eO.injective (Subtype.ext h)))
  have htriple : (B 0, B 1, B 2) ∈ outsideTriples (basisRows H eS) := by
    apply (mem_outsideTriples _ _ _ _).mpr
    exact ⟨hbo _ (eO 0).property, hbo _ (eO 1).property, hbo _ (eO 2).property,
      BitVec.lt_def.mpr (hsorted (by decide : (0 : Fin 3) < 1)),
      BitVec.lt_def.mpr (hsorted (by decide : (1 : Fin 3) < 2)),
      hsep (by decide : (0 : Fin 3) < 1), hsep (by decide : (0 : Fin 3) < 2),
      hsep (by decide : (1 : Fin 3) < 2)⟩
  obtain ⟨basisCode, hbasisCode⟩ := rowsOfCode_covers (basisRows H eS)
    (basisRows_loopless H eS) (basisRows_symmetric H eS)
  obtain ⟨outsideCode, houtsideCode⟩ := rowsOfCode_covers (outsideGraphRows H eO)
    (fun i => by rw [outsideGraphRows, encode_bit]; simp)
    (fun i j => by
      simp only [outsideGraphRows, encode_bit, decide_eq_decide]
      exact ⟨H.adj_symm, H.adj_symm⟩)
  refine ⟨partitionLabels eS eO, ⟨basisCode.toNat, basisCode.isLt⟩,
    (B 0, B 1, B 2), ⟨outsideCode.toNat, outsideCode.isLt⟩,
    partitionLabels_basis eS eO, fun j => ?_, ?_, ?_, hbb, htriple, ?_, ?_⟩
  · simpa using (eO j).property
  · intro i j hij
    simp only [partitionLabels_outside]
    exact BitVec.lt_def.mpr (hsorted hij)
  · change rowsOfCode (BitVec.ofNat (edgeCount 7) basisCode.toNat) = _
    simpa using hbasisCode
  · intro j
    rw [outsideTripleRows_of_rows, partitionLabels_outside]
  · change fullRows (rowsOfCode (BitVec.ofNat (edgeCount 7) basisCode.toNat)) _
      (rowsOfCode (BitVec.ofNat (edgeCount 3) outsideCode.toNat)) = _
    rw [outsideTripleRows_of_rows,
      show BitVec.ofNat (edgeCount 7) basisCode.toNat = basisCode by simp,
      show BitVec.ofNat (edgeCount 3) outsideCode.toNat = outsideCode by simp,
      hbasisCode, houtsideCode]
    exact fullRows_eq_fullGraphRows H eS eO

end Graph

/-- A successful full-range check gives a safe join deletion for a seven-element generator at order ten. -/
theorem orderTen_deletion_of_check
    (hten : checkOrderTenRange 0 (2 ^ edgeCount 7) = true)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : Fintype.card V = 10) (hf : Generator (joinOne H) 4 Finset.univ)
    {S : Finset V} (hScard : S.card = 7) (hS : Generator H 4 S) :
    ∃ v : Option V, Generator (joinOne H) 4 (Finset.univ.erase v) := by
  let eS := (S.equivFinOfCardEq hScard).symm
  obtain ⟨e, basisCode, triple, outsideCode, _, _, _, hA, hvalid, htriple, _, hrows⟩ :=
    orderTen_representation H eS hcard hS
  have hext := checkOrderTenRange_sound hten (Nat.zero_le basisCode.val)
    (by simpa only [Nat.zero_add] using basisCode.isLt) hA hvalid htriple
  have hcheck := deletionOK_of_checkExtension hext outsideCode
  rw [hA] at hrows
  rw [hrows] at hcheck
  exact deletionOK_sound H e hf hcheck

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour
