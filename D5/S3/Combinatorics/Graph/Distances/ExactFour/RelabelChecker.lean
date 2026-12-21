/- GID: D5/S3/Combinatorics/Graph/Distances/ExactFour/RelabelChecker
   generality: G
   mirror-B: none(waiver:covered-by-exact-four-result-blueprint)
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/ExactFour/BasisCoverage.transfer_representatives; instance=D5/S3/Combinatorics/Graph/Distances/ExactFour/BasisCoverage.transfer_representatives
   digest: Checked permutation witnesses extend coverage of the strict upper-triangle codes by one vertex. -/

module

public import D5.S3.Combinatorics.Graph.Distances.ExactFour.OrderTenChecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Option

/-! # Vertex augmentation certificates for basis codes

Checked permutation witnesses extend coverage of the strict upper-triangle codes by one vertex.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour
namespace Census

def bit (code k : Nat) : Bool := decide (code / 2 ^ k % 2 = 1)

theorem bit_eq (code k : Nat) : bit code k = code.testBit k :=
  Nat.testBit_eq_decide_div_mod_eq.symm

/-- Read an edge directly from the packed strict upper triangle. -/
def edge (code i j : Nat) : Bool :=
  if i < j then bit code (edgeCount j + i)
  else if j < i then bit code (edgeCount i + j)
  else false

def codedRows (n code : Nat) : Fin n → Mask n :=
  rowsOfCode (BitVec.ofNat (edgeCount n) code)

theorem edge_symm (code i j : Nat) : edge code i j = edge code j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [edge, h, not_lt_of_ge h.le]
  · rfl
  · simp [edge, h, not_lt_of_ge h.le]

theorem codedRows_bit {n code : Nat} (hc : code < 2 ^ edgeCount n) (i j : Fin n) :
    (codedRows n code i).getLsbD j = edge code i j := by
  simp only [codedRows, rowsOfCode_bit, edge, Fin.lt_def, bit_eq]
  rw [show BitVec.ofNat (edgeCount n) code = BitVec.ofNatLT code hc by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt hc]]
  simp [BitVec.getLsbD_ofNatLT]

/-- The new labels map to old labels. -/
def Relabels (n old new : Nat) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i j : Fin n, edge new i j = edge old (p i) (p j)

def digit (word i : Nat) : Nat := word / 8 ^ i % 8

/-- Verify the supplied permutation and all its edge bits. -/
def checkRelabel (n old new word : Nat) : Bool :=
  (List.range n).all fun i =>
    digit word i < n &&
    (List.range n).all fun j =>
      if i < j then
        digit word i != digit word j && edge new i j == edge old (digit word i) (digit word j)
      else true

theorem checkRelabel_sound {n old new word : Nat}
    (h : checkRelabel n old new word = true) : Relabels n old new := by
  have each (i : Fin n) := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at each
  let f (i : Fin n) : Fin n := ⟨digit word i, (each i).1⟩
  have ordered (i j : Fin n) (hij : i < j) :
      digit word i ≠ digit word j ∧ edge new i j = edge old (f i) (f j) := by
    have hpair := List.all_eq_true.mp (each i).2 j.val (List.mem_range.mpr j.isLt)
    simp only [ite_eq_left (show i.val < j.val from hij), Bool.and_eq_true,
      bne_iff_ne, beq_iff_eq] at hpair
    exact hpair
  have inj : Function.Injective f := by
    intro i j h_eq
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact ((ordered i j hlt).1 (congrArg Fin.val h_eq)).elim
    · exact he
    · exact ((ordered j i hgt).1 (congrArg Fin.val h_eq.symm)).elim
  let p : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  refine ⟨p, ?_⟩
  intro i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (ordered i j hlt).2
  · simp [edge]
  · rw [edge_symm new i, edge_symm old (p i)]
    exact (ordered j i hgt).2

private theorem edgeCount_mono : Monotone edgeCount :=
  monotone_nat_of_le_succ fun n => Nat.le_add_right (edgeCount n) n

private theorem index_lt {n i j : Nat} (hij : i < j) (hj : j < n) :
    edgeCount j + i < edgeCount n :=
  (Nat.add_lt_add_left hij _).trans_le (edgeCount_mono (Nat.succ_le_of_lt hj))

def extensionCode (n low high : Nat) : Nat := 2 ^ edgeCount n * high + low

private theorem edge_extension_old {n low high : Nat} (hlow : low < 2 ^ edgeCount n)
    (i j : Fin n) :
    edge (extensionCode n low high) i j = edge low i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · have hij : i.val < j.val := h
    simp only [edge, hij, ↓reduceIte, bit_eq, extensionCode,
      Nat.testBit_two_pow_mul_add high hlow, index_lt hij j.isLt]
  · simp [edge]
  · rw [edge_symm _ i, edge_symm low i]
    have hji : j.val < i.val := h
    simp only [edge, hji, ↓reduceIte, bit_eq, extensionCode,
      Nat.testBit_two_pow_mul_add high hlow, index_lt hji i.isLt]

private theorem edge_extension_last {n low high : Nat} (hlow : low < 2 ^ edgeCount n)
    (i : Fin n) : edge (extensionCode n low high) i n = bit high i := by
  simp only [edge, i.isLt, ↓reduceIte, bit_eq, extensionCode,
    Nat.testBit_two_pow_mul_add high hlow]
  rw [ite_eq_right (by omega : ¬edgeCount n + i.val < edgeCount n)]
  simp

private theorem edge_old_of_mod {n : Nat} (code : Nat) (i j : Fin n) :
    edge (code % 2 ^ edgeCount n) i j = edge code i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · have hij : i.val < j.val := h
    simp [edge, hij, bit_eq, Nat.testBit_mod_two_pow, index_lt hij j.isLt]
  · simp [edge]
  · rw [edge_symm _ i, edge_symm code i]
    have hji : j.val < i.val := h
    simp [edge, hji, bit_eq, Nat.testBit_mod_two_pow, index_lt hji i.isLt]

private def fixLast {n : Nat} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  let e := finSuccEquiv' (Fin.last n)
  (e.trans (Equiv.optionCongr p)).trans e.symm

@[simp] private theorem fixLast_last {n : Nat} (p : Equiv.Perm (Fin n)) :
    fixLast p (Fin.last n) = Fin.last n := by
  simp [fixLast]

@[simp] private theorem fixLast_cast {n : Nat} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    fixLast p i.castSucc = (p i).castSucc := by
  have h (j : Fin n) : (Fin.last n).succAbove j = j.castSucc := by simp
  change (finSuccEquiv' (Fin.last n)).symm
    (Option.map p (finSuccEquiv' (Fin.last n) i.castSucc)) = _
  rw [finSuccEquiv'_below (show i.castSucc < Fin.last n from i.isLt)]
  change (finSuccEquiv' (Fin.last n)).symm (some (p i)) = _
  rw [finSuccEquiv'_symm_some, h]

/-- Extending a representative over every incident mask covers the next order. -/
theorem relabel_extension {n code low : Nat} (hlow : low < 2 ^ edgeCount n)
    (h : Relabels n (code % 2 ^ edgeCount n) low) :
    ∃ high < 2 ^ n, Relabels (n + 1) code (extensionCode n low high) := by
  obtain ⟨p, hp⟩ := h
  let high : Mask n := encode fun i => edge code (p i) n
  have hb (i : Fin n) : bit high.toNat i = edge code (p i) n := by
    rw [bit_eq]
    change high.getLsbD i = _
    exact encode_bit _ i
  refine ⟨high.toNat, high.isLt, fixLast p, ?_⟩
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp [edge]
  · rename_i j
    simp only [fixLast_last, fixLast_cast, Fin.val_last, Fin.val_castSucc]
    rw [edge_symm _ n, edge_symm code n, edge_extension_last hlow, hb]
  · rename_i i
    simp only [fixLast_last, fixLast_cast, Fin.val_last, Fin.val_castSucc]
    rw [edge_extension_last hlow, hb]
  · rename_i i j
    simp only [fixLast_cast, Fin.val_castSucc]
    rw [edge_extension_old hlow, hp, edge_old_of_mod]

theorem Relabels.trans {n a b c : Nat} (hab : Relabels n a b) (hbc : Relabels n b c) :
    Relabels n a c := by
  obtain ⟨p, hp⟩ := hab
  obtain ⟨q, hq⟩ := hbc
  exact ⟨q.trans p, fun i j => (hq i j).trans (hp (q i) (q j))⟩

def Covers (n : Nat) (codes : List Nat) : Prop :=
  ∀ c < 2 ^ edgeCount n, ∃ d ∈ codes, d < 2 ^ edgeCount n ∧ Relabels n c d

theorem covers_one : Covers 1 [0] := by
  intro c hc
  have hc0 : c = 0 := by change c < 1 at hc; omega
  subst c
  exact ⟨0, by simp, by decide, Equiv.refl _, fun _ _ => rfl⟩

/-- The Boolean search needs only the forward implication of tree membership. -/
inductive CodeTree where
  | empty
  | node (code : Nat) (less more : CodeTree)

def CodeTree.codes : CodeTree → List Nat
  | .empty => []
  | .node code less more => code :: (less.codes ++ more.codes)

def CodeTree.contains : CodeTree → Nat → Bool
  | .empty, _ => false
  | .node code less more, x =>
    if x = code then true else if x < code then less.contains x else more.contains x

theorem CodeTree.mem_of_contains {t : CodeTree} {x : Nat} (h : t.contains x = true) :
    x ∈ t.codes := by
  induction t with
  | empty => contradiction
  | node code less more ihl ihm =>
    simp only [CodeTree.contains] at h
    simp only [CodeTree.codes, List.mem_cons, List.mem_append]
    split at h
    · exact Or.inl (by assumption)
    · split at h
      · exact Or.inr (Or.inl (ihl h))
      · exact Or.inr (Or.inr (ihm h))

def checkGroup (n : Nat) (targets : CodeTree) (low : Nat)
    (ws : List (Nat × Nat)) : Bool :=
  ws.length == 2 ^ n &&
  ws.zipIdx.all (fun ((target, word), high) =>
    target < 2 ^ edgeCount (n + 1) && targets.contains target &&
    checkRelabel (n + 1) (extensionCode n low high) target word)

theorem checkGroup_sound {n low high : Nat} {targets : CodeTree} {ws : List (Nat × Nat)}
    (h : checkGroup n targets low ws = true) (hh : high < 2 ^ n) :
    ∃ target ∈ targets.codes, target < 2 ^ edgeCount (n + 1) ∧
      Relabels (n + 1) (extensionCode n low high) target := by
  simp only [checkGroup, Bool.and_eq_true, beq_iff_eq] at h
  have hi : high < ws.length := h.1 ▸ hh
  have hmem : (ws[high], high) ∈ ws.zipIdx := by
    simp [List.mk_mem_zipIdx_iff_getElem?, hi]
  have hw := List.all_eq_true.mp h.2 _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  exact ⟨ws[high].1, CodeTree.mem_of_contains hw.1.2, hw.1.1, checkRelabel_sound hw.2⟩

/-- A checked witness table covers every augmentation of its supplied start codes. -/
theorem checkGroupBlock_sound {n low high : Nat} {targets : CodeTree} {starts : List Nat}
    (witnesses : List (Nat × List (Nat × Nat)))
    (hstarts : witnesses.map Prod.fst = starts)
    (hcheck : witnesses.all (fun entry => checkGroup n targets entry.1 entry.2) = true)
    (hm : low ∈ starts) (hh : high < 2 ^ n) :
    ∃ target ∈ targets.codes, target < 2 ^ edgeCount (n + 1) ∧
      Relabels (n + 1) (extensionCode n low high) target := by
  rw [← hstarts] at hm
  obtain ⟨⟨code, ws⟩, hw, hcode⟩ := List.mem_map.mp hm
  change code = low at hcode
  subst code
  exact checkGroup_sound (List.all_eq_true.mp hcheck (low, ws) hw) hh

theorem covers_succ {n : Nat} {codes : List Nat} {targets : CodeTree}
    (base : Covers n codes)
    (step : ∀ low ∈ codes, ∀ high < 2 ^ n, ∃ target ∈ targets.codes,
      target < 2 ^ edgeCount (n + 1) ∧ Relabels (n + 1) (extensionCode n low high) target) :
    Covers (n + 1) targets.codes := by
  intro code _
  have hpos : 0 < 2 ^ edgeCount n := Nat.two_pow_pos _
  obtain ⟨low, hmem, hlo, hq⟩ := base _ (Nat.mod_lt code hpos)
  obtain ⟨high, hhi, hr⟩ := relabel_extension hlo hq
  obtain ⟨target, hm, ht, hp⟩ := step low hmem high hhi
  exact ⟨target, hm, ht, hr.trans hp⟩

end Census
end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour
