/- GID: D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Boolean cell reconstruction, fixed-field rewrite permissions, and exact two-step target counts. -/

import Init.Data.BitVec.Lemmas
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Init.Data.List.MinMaxOn
import Init.Data.List.FinRange
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Reconstruction of second-order Boolean cells

The phase is supplied as a permutation of the six-bit control.
The local force uses four fixed two-input modes for each coordinate.
The two-frame state supplies the old current frame to a synchronous
field reconstruction after the forward update.
-/

set_option autoImplicit false

namespace FixedCellReconstruction

abbrev Frame := BitVec 3
abbrev Control := BitVec 6
abbrev Cell := Frame × Frame × Control

def past (h : Cell) : Frame := h.1
def current (h : Cell) : Frame := h.2.1
def control (h : Cell) : Control := h.2.2

def bits (x y z : Bool) : Frame :=
  (BitVec.ofBool z ++ BitVec.ofBool y) ++ BitVec.ofBool x

def gate (n : Frame) (axis : Nat) (m : BitVec 2) : Bool :=
  let a := n.getLsbD ((axis + 1) % 3)
  let b := n.getLsbD ((axis + 2) % 3)
  if m = 0 then false else if m = 1 then true else if m = 2 then a else !(a && b)

def force (n : Frame) (u : Control) : Frame :=
  bits (gate n 0 (u.extractLsb' 0 2)) (gate n 1 (u.extractLsb' 2 2))
    (gate n 2 (u.extractLsb' 4 2))

def cellStep (phase : Control ≃ Control) (e : Frame) (δ : Control) (h : Cell) : Cell :=
  (current h, (past h ^^^ force (current h) (control h)) ^^^ e, phase (control h ^^^ δ))

def cellUndo (phase : Control ≃ Control) (e : Frame) (δ : Control) (h : Cell) : Cell :=
  let u := phase.symm (control h) ^^^ δ
  ((current h ^^^ force (past h) u) ^^^ e, past h, u)

private theorem xor_twice {w : Nat} (a b : BitVec w) : (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem xor_twice_pair {w : Nat} (a b c : BitVec w) :
    ((((a ^^^ b) ^^^ c) ^^^ b) ^^^ c) = a := by
  rw [BitVec.xor_assoc (a ^^^ b) c b, BitVec.xor_comm c b, ← BitVec.xor_assoc,
    xor_twice, xor_twice]

/-- A known field and rewrite give two-sided reconstruction of all three slots. -/
theorem cell_roundtrip (phase : Control ≃ Control) (e : Frame) (δ : Control) (h : Cell) :
    let forward := cellStep phase e δ
    cellUndo phase e δ (forward h) = h ∧
    forward (cellUndo phase e δ h) = h := by
  dsimp only
  rcases h with ⟨p,n,u⟩
  constructor <;>
    simp only [cellUndo, cellStep, current, control, past, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, xor_twice, xor_twice_pair]

private theorem archive_step (phase : Control ≃ Control) (e : Frame) (δ : Control)
    (h : Cell) : past (cellStep phase e δ h) = current h := rfl

abbrev World (ι : Type) := ι → Cell

/-- A synchronous field depends only on the old current frame at each site. -/
def worldStep {ι : Type} (phase : Control ≃ Control)
    (mix : (ι → Frame) → ι → Frame) (δ : ι → Control) (w : World ι) : World ι :=
  fun i => cellStep phase (mix (fun j => current (w j)) i) (δ i) (w i)

def worldUndo {ι : Type} (phase : Control ≃ Control)
    (mix : (ι → Frame) → ι → Frame) (δ : ι → Control) (w : World ι) : World ι :=
  fun i => cellUndo phase (mix (fun j => past (w j)) i) (δ i) (w i)

/-- The stored old currents recover the entire field in the inverse direction. -/
theorem world_roundtrip {ι : Type} (phase : Control ≃ Control)
    (mix : (ι → Frame) → ι → Frame) (δ : ι → Control) (w : World ι) :
    let forward := worldStep phase mix δ
    worldUndo phase mix δ (forward w) = w ∧
    forward (worldUndo phase mix δ w) = w := by
  dsimp only
  constructor
  · funext i
    exact (cell_roundtrip phase (mix (fun j => current (w j)) i) (δ i) (w i)).1
  · have hc : (fun j => current (worldUndo phase mix δ w j)) =
        (fun j => past (w j)) := rfl
    funext i
    unfold worldStep
    rw [hc]
    exact (cell_roundtrip phase (mix (fun j => past (w j)) i) (δ i) (w i)).2

/-- The child stores the rewrite for the parent after two local child steps. -/
def childStep (phase : Control ≃ Control) (e : Frame) (s : Cell × Cell) : Cell × Cell :=
  let c := cellStep phase (current s.1) 0 (cellStep phase (current s.1) 0 s.2)
  (cellStep phase e (control c ^^^ 42) s.1, c)

def childUndo (phase : Control ≃ Control) (e : Frame) (s : Cell × Cell) : Cell × Cell :=
  (cellUndo phase e (control s.2 ^^^ 42) s.1,
    cellUndo phase (past s.1) 0 (cellUndo phase (past s.1) 0 s.2))

/-- Both directions restore the two cells using only the new parent and child states. -/
theorem child_roundtrip (phase : Control ≃ Control) (e : Frame) (s : Cell × Cell) :
    let forward := childStep phase e
    childUndo phase e (forward s) = s ∧
    forward (childUndo phase e s) = s := by
  dsimp only
  rcases s with ⟨m,c⟩
  constructor
  · simp only [childUndo, childStep, archive_step, (cell_roundtrip _ _ _ _).1]
  · have hc : current (cellUndo phase e (control c ^^^ 42) m) = past m := rfl
    simp only [childUndo, childStep, hc, (cell_roundtrip _ _ _ _).2]


private def rewriteToControl (phase : Control ≃ Control) (e : Frame) (h : Cell) :
    Control ≃ Control where
  toFun δ := control (cellStep phase e δ h)
  invFun u := control h ^^^ phase.symm u
  left_inv δ := by
    change control h ^^^ phase.symm (phase (control h ^^^ δ)) = δ
    rw [Equiv.symm_apply_apply, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  right_inv u := by
    change phase (control h ^^^ (control h ^^^ phase.symm u)) = u
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, Equiv.apply_symm_apply]

/-- With a fixed field, every control is reachable while both public frames are fixed. -/
theorem permission_exact (phase : Control ≃ Control) (e : Frame) (h s : Cell) :
    let forward := cellStep phase e
    (∃ δ : Control, forward δ h = s) ↔
      past s = current h ∧ current s = current (forward 0 h) := by
  constructor
  · rintro ⟨δ, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hp, hn⟩
    let r := rewriteToControl phase e h
    refine ⟨r.symm (control s), Prod.ext hp.symm (Prod.ext hn.symm ?_)⟩
    exact r.apply_symm_apply (control s)

private def historySlots (p : Frame) : {s : Cell // past s = p} ≃ Frame × Control where
  toFun s := (current s.val, control s.val)
  invFun q := ⟨(p, q.1, q.2), rfl⟩
  left_inv s := Subtype.ext (Prod.ext s.property.symm rfl)
  right_inv _ := rfl

private def controlSlots (p n : Frame) :
    {s : Cell // past s = p ∧ current s = n} ≃ Control where
  toFun s := control s.val
  invFun u := ⟨(p, n, u), ⟨rfl, rfl⟩⟩
  left_inv s := Subtype.ext (Prod.ext s.property.1.symm (Prod.ext s.property.2.symm rfl))
  right_inv _ := rfl

private def snapshotSlots (n : Frame) : {s : Cell // current s = n} ≃ Frame × Control where
  toFun s := (past s.val, control s.val)
  invFun q := ⟨(q.1, n, q.2), rfl⟩
  left_inv s := Subtype.ext (Prod.ext rfl (Prod.ext s.property.symm rfl))
  right_inv _ := rfl

private theorem bitVec_card (w : Nat) : Nat.card (BitVec w) = 2 ^ w :=
  (Nat.card_congr ((BitVec.equivFin : BitVec w ≃+* Fin (2 ^ w)).toEquiv)).trans (Nat.card_fin _)

/-- Fixing the archive leaves 512 candidates. Fixing the field as well leaves 64 rewrites. -/
theorem permission_counts (phase : Control ≃ Control) (e : Frame) (h : Cell) :
    let forward := cellStep phase e
    Nat.card Cell = 4096 ∧
      Nat.card {s : Cell // past s = current h} = 512 ∧
      Nat.card {s : Cell // ∃ δ : Control, forward δ h = s} = 64 ∧
      Nat.card {s : Cell // current s = current h} = 512 := by
  dsimp only
  let feasible := (Equiv.subtypeEquivRight (permission_exact phase e h)).trans
    (controlSlots (current h) (current (cellStep phase e 0 h)))
  rw [Nat.card_congr (historySlots _), Nat.card_congr feasible, Nat.card_congr (snapshotSlots _)]
  change Nat.card (Frame × Frame × Control) = _ ∧ _
  simp only [Nat.card_prod, bitVec_card]
  decide

/-- When each cell has its own independently commanded rewrite, the fiber count factors. -/
theorem independent_permission_counts
    (K : Nat) (phase : Control ≃ Control)
    (mix : (Fin K → Frame) → Fin K → Frame) (h : World (Fin K)) :
    let forward := worldStep phase mix
    Nat.card {s : World (Fin K) //
      ∃ δ : Fin K → Control, forward δ h = s} = 64 ^ K := by
  classical
  dsimp only
  let forward := worldStep phase mix
  let field := mix (fun j => current (h j))
  let P (i : Fin K) (s : Cell) := ∃ δ : Control, cellStep phase (field i) δ (h i) = s
  let e₁ : {s : World (Fin K) //
      ∃ δ : Fin K → Control, forward δ h = s} ≃
      {s : World (Fin K) // ∀ i, P i (s i)} :=
    Equiv.subtypeEquivRight fun s => by
      constructor
      · rintro ⟨δ, eq⟩ i
        exact ⟨δ i, congrFun eq i⟩
      · intro hs
        exact ⟨fun i => (hs i).choose, funext fun i => (hs i).choose_spec⟩
  let e₂ : (∀ i, {s : Cell // P i s}) ≃ (Fin K → Control) :=
    Equiv.piCongrRight fun i => (Equiv.subtypeEquivRight (permission_exact phase (field i) (h i))).trans
      (controlSlots (current (h i)) (current (cellStep phase (field i) 0 (h i))))
  rw [Nat.card_congr (e₁.trans (Equiv.subtypePiEquivPi.trans e₂)), Nat.card_fun,
    bitVec_card, Nat.card_fin]
  rfl

private def modePacking (m : Fin 3 → BitVec 2) : Control := (m 2 ++ m 1) ++ m 0

private def modeAt (u : Control) (axis : Fin 3) : BitVec 2 :=
  u.extractLsb' (2 * axis.val) 2

local instance bitVecFintype (w : Nat) : Fintype (BitVec w) :=
  Fintype.ofEquiv (Fin (2 ^ w)) (BitVec.equivFin : BitVec w ≃+* Fin (2 ^ w)).symm.toEquiv

private def modeEquiv : Control ≃ (Fin 3 → BitVec 2) where
  toFun := modeAt
  invFun := modePacking
  left_inv := by
    intro u
    dsimp [modePacking, modeAt]
    rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 4 = 2 + 2),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 2 = 0 + 2)]
    simp
  right_inv m := by
    funext axis
    fin_cases axis
    · exact BitVec.extractLsb'_append_eq_right
    · change (((m 2 ++ m 1) ++ m 0).extractLsb' 2 2) = m 1
      rw [BitVec.extractLsb'_append_eq_of_le (by decide : 2 ≤ 2)]
      exact BitVec.extractLsb'_append_eq_right
    · change (((m 2 ++ m 1) ++ m 0).extractLsb' 4 2) = m 2
      rw [BitVec.extractLsb'_append_eq_of_le (by decide : 2 ≤ 4)]
      exact BitVec.extractLsb'_append_eq_left

private theorem force_getLsb (n : Frame) (u : Control) (axis : Fin 3) :
    (force n u).getLsbD axis.val = gate n axis.val (modeAt u axis) := by
  fin_cases axis <;>
    simp only [force, bits, modeAt, BitVec.getLsbD_append, BitVec.getLsbD_ofBool] <;> rfl

private theorem force_gatewise (n q : Frame) (u : Control) :
    force n u = q ↔ ∀ axis : Fin 3, gate n axis.val (modeAt u axis) = q.getLsbD axis.val := by
  constructor
  · intro h axis
    rw [← force_getLsb, h]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [force_getLsb n u ⟨i, hi⟩]
    exact h ⟨i, hi⟩

private def gateModeCount (n : Frame) (axis : Fin 3) (b : Bool) : Nat :=
  1 + (if n.getLsbD ((axis.val + 1) % 3) = b then 1 else 0) +
    (if !(n.getLsbD ((axis.val + 1) % 3) && n.getLsbD ((axis.val + 2) % 3)) = b then 1 else 0)

private theorem gate_fiber_card : ∀ (n : Frame) (axis : Fin 3) (b : Bool),
    Fintype.card {m : BitVec 2 // gate n axis.val m = b} = gateModeCount n axis b := by
  decide +kernel

private theorem nextStepGateCondition
    (phase : Control ≃ Control) (first second : Frame) (h : Cell) (q : Frame) (δ : Control) :
    current (cellStep phase second 0 (cellStep phase first δ h)) = q ↔
      force (current (cellStep phase first 0 h)) (rewriteToControl phase first h δ) =
        current h ^^^ (q ^^^ second) := by
  let f := force (current (cellStep phase first 0 h)) (rewriteToControl phase first h δ)
  change (current h ^^^ f) ^^^ second = q ↔ f = current h ^^^ (q ^^^ second)
  constructor
  · intro hq
    rw [← hq, xor_twice, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · intro hf
    rw [hf, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, xor_twice]

private theorem force_fiber_card (n f : Frame) :
    Nat.card {u : Control // force n u = f} =
      ∏ axis : Fin 3, gateModeCount n axis (f.getLsbD axis.val) := by
  let e₂ : {u : Control // force n u = f} ≃
      {m : Fin 3 → BitVec 2 // ∀ axis : Fin 3, gate n axis.val (m axis) = f.getLsbD axis.val} :=
    Equiv.subtypeEquiv modeEquiv (force_gatewise n f)
  let e₃ : {m : Fin 3 → BitVec 2 // ∀ axis : Fin 3,
      gate n axis.val (m axis) = f.getLsbD axis.val} ≃
      (∀ axis : Fin 3, {m : BitVec 2 // gate n axis.val m = f.getLsbD axis.val}) :=
    Equiv.subtypePiEquivPi (β := fun _ : Fin 3 => BitVec 2)
      (p := fun axis m => gate n axis.val m = f.getLsbD axis.val)
  rw [Nat.card_congr (e₂.trans e₃), Nat.card_eq_fintype_card, Fintype.card_pi]
  exact Finset.prod_congr rfl (fun axis _ => gate_fiber_card n axis (f.getLsbD axis.val))

/-- For fixed fields, next-frame multiplicity is the product of the three matching mode counts. -/
theorem nextTarget_fiber_card (phase : Control ≃ Control)
    (first second : Frame) (h : Cell) (q : Frame) :
    let step := cellStep phase
    let n := current (step first 0 h)
    let f := current h ^^^ (q ^^^ second)
    Nat.card {δ : Control // current (step second 0 (step first δ h)) = q} =
      ∏ axis : Fin 3,
        (1 + (if n.getLsbD ((axis.val + 1) % 3) = f.getLsbD axis.val then 1 else 0) +
          (if !(n.getLsbD ((axis.val + 1) % 3) && n.getLsbD ((axis.val + 2) % 3)) =
            f.getLsbD axis.val then 1 else 0)) := by
  let n := current (cellStep phase first 0 h)
  let f := current h ^^^ (q ^^^ second)
  let controls := {δ : Control // current (cellStep phase second 0 (cellStep phase first δ h)) = q}
  let e₁ : controls ≃ {u : Control // force n u = f} :=
    Equiv.subtypeEquiv (rewriteToControl phase first h) (nextStepGateCondition phase first second h q)
  change Nat.card controls = ∏ axis : Fin 3, gateModeCount n axis (f.getLsbD axis.val)
  exact (Nat.card_congr e₁).trans (force_fiber_card n f)


private def intentCandidates (phase : Control ≃ Control) (first second : Frame)
    (h : Cell) (q : Frame) : List Control :=
  ((List.finRange 64).map (BitVec.ofFin (w := 6))).filter fun δ =>
      current (cellStep phase second 0 (cellStep phase first δ h)) == q

private theorem mem_intentCandidates (phase : Control ≃ Control) (first second : Frame)
    (h : Cell) (q : Frame) (δ : Control) :
    δ ∈ intentCandidates phase first second h q ↔
      current (cellStep phase second 0 (cellStep phase first δ h)) = q := by
  simp [intentCandidates]

/-- One unit of Hamming cost outweighs every six-bit code, so the minimum of this
key chooses the smallest code in case of an equal Hamming cost. -/
private def intentKey (δ : Control) : Nat := 64 * δ.cpop.toNat + δ.toNat

/-- Enumerate the actual two-tick feasible commands, minimizing flip count and
breaking ties in favor of the smaller unsigned command code. -/
def compileIntent (phase : Control ≃ Control) (first second : Frame)
    (h : Cell) (q : Frame) : Option Control :=
  (intentCandidates phase first second h q).minOn? intentKey

private theorem compileIntent_correct (phase : Control ≃ Control) (first second : Frame)
    (h : Cell) (q : Frame) (δ : Control)
    (hcompile : compileIntent phase first second h q = some δ) :
    current (cellStep phase second 0 (cellStep phase first δ h)) = q ∧
      ∀ v : Control, current (cellStep phase second 0 (cellStep phase first v h)) = q →
        δ.cpop.toNat ≤ v.cpop.toNat ∧
          (δ.cpop.toNat = v.cpop.toNat → δ.toNat ≤ v.toNat) := by
  unfold compileIntent at hcompile
  refine ⟨(mem_intentCandidates phase first second h q δ).mp (List.minOn?_mem hcompile), ?_⟩
  intro v hv
  have hmem := (mem_intentCandidates phase first second h q v).mpr hv
  have hmin := List.apply_get_minOn?_le_of_mem (f := intentKey) hmem
  simp only [hcompile, Option.get_some] at hmin
  have huBound : δ.toNat < 64 := δ.isLt
  have hvBound : v.toNat < 64 := v.isLt
  unfold intentKey at hmin
  omega

/-- Every two-tick target is feasible when the first and second fields are fixed.
The returned command realizes it at minimum Hamming cost, with smallest-code ties. -/
theorem compileIntent_spec (phase : Control ≃ Control) (first second : Frame)
    (h : Cell) (q : Frame) :
    ∃ δ : Control, compileIntent phase first second h q = some δ ∧
      current (cellStep phase second 0 (cellStep phase first δ h)) = q ∧
      ∀ v : Control, current (cellStep phase second 0 (cellStep phase first v h)) = q →
        δ.cpop.toNat ≤ v.cpop.toNat ∧
          (δ.cpop.toNat = v.cpop.toNat → δ.toNat ≤ v.toNat) := by
  have hpos : 0 < Nat.card {v : Control // current (cellStep phase second 0
      (cellStep phase first v h)) = q} := by
    rw [nextTarget_fiber_card]
    exact Finset.prod_pos fun axis _ => by omega
  have reachable : ∃ v : Control, current (cellStep phase second 0 (cellStep phase first v h)) = q := by
    by_contra noTarget
    let : IsEmpty {v : Control // current (cellStep phase second 0 (cellStep phase first v h)) = q} :=
      ⟨fun v => noTarget ⟨v.val, v.property⟩⟩
    exact (Nat.ne_of_gt hpos) Nat.card_of_isEmpty
  obtain ⟨v, hv⟩ := reachable
  have hs : (compileIntent phase first second h q).isSome :=
    List.isSome_minOn?_of_mem ((mem_intentCandidates phase first second h q v).mpr hv)
  obtain ⟨δ, he⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨δ, he, compileIntent_correct phase first second h q δ he⟩

end FixedCellReconstruction
