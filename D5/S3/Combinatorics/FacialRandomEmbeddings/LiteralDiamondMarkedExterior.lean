/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondMarkedExterior
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondMarkedExterior
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Original signed diamond raw center marks depend on the exact three-state exterior signature. -/

import D5.S3.Combinatorics.FacialRandomEmbeddings.PortObservableContraction
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDiamondConnectorTransfer

namespace DiamondExterior
open Relation VisibleClosure PortBlock DiamondDirectedJoin DiamondLiteralPartition
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

abbrev Port := Fin 4 ⊕ Fin 4
def lo (i : Fin 2) : Fin 4 := ⟨i.val, by omega⟩
def hi (i : Fin 2) : Fin 4 := ⟨i.val+2, by omega⟩
def forward (i : Fin 2) : Port ⊕ Port := .inl (.inr (hi i))
def forwardTo (i : Fin 2) : Port ⊕ Port := .inr (.inl (lo i))
def backward (i : Fin 2) : Port ⊕ Port := .inr (.inr (lo i))
def backwardTo (i : Fin 2) : Port ⊕ Port := .inl (.inl (hi i))
def seam (x y : Port ⊕ Port) : Prop :=
  ∃ i : Fin 2, (x = forward i ∧ y = forwardTo i) ∨ (x = backward i ∧ y = backwardTo i)

def outerPort (p : Port) : Port ⊕ Port :=
  match p with
  | .inl i => if i.val < 2 then .inl (.inl i) else .inr (.inl i)
  | .inr i => if i.val < 2 then .inl (.inr i) else .inr (.inr i)

def statePin (k : Kind) : Port → Fin 4 := Sum.elim id (ret k)
@[reducible] def state (k : Kind) : Block Port := ⟨Fin 4, fun _ _ => False, statePin k⟩
def tilePin (w : Fin 64) : Port → Fin 24 :=
  Sum.elim
    (fun i => D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction.DiamondDirected.cornerChart
      (port (twistNormalized w i)))
    (fun i => port (twistNormalized w i))
def tile (w : Fin 64) : Block Port := ⟨Fin 24, arrow (mask w), tilePin w⟩

private theorem falseClosure (x y : Fin 4) :
    EqvGen (fun _ _ : Fin 4 => False) x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | rel _ _ p => exact p.elim
    | refl _ => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  · rintro rfl
    exact .refl _
theorem stateSig (k : Kind) (x y : Port) :
    sig (state k) x y ↔ statePin k x = statePin k y := falseClosure .. 

private theorem retInv (k : Kind) (i : Fin 4) : ret k (ret k i) = i :=
  (show ∀ (k : Kind) (i : Fin 4), ret k (ret k i) = i from by decide) k i

private theorem normInj (w : Fin 64) (i j : Fin 4) :
    twistNormalized w i = twistNormalized w j → i = j :=
  (show ∀ (w : Fin 64) (i j : Fin 4),
    twistNormalized w i = twistNormalized w j → i = j from by decide) w i j

private theorem tileAttach (w : Fin 64) (x : Port) :
    EqvGen (arrow (mask w)) (tilePin w (.inl (statePin (returnType w) x))) (tilePin w x) := by
  cases x with
  | inl i => exact .refl _
  | inr i =>
    apply (normalized_return w (ret (returnType w) i) i).mpr
    exact (retInv _ _).symm

/-- Exact normalized physical port fibers, including entry–entry and exit–exit. -/
theorem physicalTileSig (w : Fin 64) : sig (tile w) = sig (state (returnType w)) := by
  funext x y
  apply propext
  rw [stateSig]
  change EqvGen (arrow (mask w)) (tilePin w x) (tilePin w y) ↔ _
  constructor
  · intro p
    have h := EqvGen.trans _ _ _ (tileAttach w x)
      (EqvGen.trans _ _ _ p (EqvGen.symm _ _ (tileAttach w y)))
    apply normInj w
    apply distinct_path_entries (mask w)
    exact (open_same_component _ _ _).mp h
  · intro h
    have hy := tileAttach w y
    rw [← h] at hy
    exact .trans _ _ _ (.symm _ _ (tileAttach w x)) hy

def enc : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv

private theorem wireEnc (a b : Kind) (x y : Fin 4 ⊕ Fin 4) :
    (∃ u v, seam u v ∧ x = Sum.map (statePin a) (statePin b) u ∧
                         y = Sum.map (statePin a) (statePin b) v) ↔ edge a b (enc x) (enc y) := by
  have h : (∃ u v, seam u v ∧ x = Sum.map (statePin a) (statePin b) u ∧
                    y = Sum.map (statePin a) (statePin b) v) ↔
    ∃ i : Fin 2,
      (x = Sum.map (statePin a) (statePin b) (forward i) ∧
       y = Sum.map (statePin a) (statePin b) (forwardTo i)) ∨
      (x = Sum.map (statePin a) (statePin b) (backward i) ∧
       y = Sum.map (statePin a) (statePin b) (backwardTo i)) := by
    constructor
    · rintro ⟨u,v,⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩,xx,yy⟩
      · exact ⟨i,Or.inl ⟨xx,yy⟩⟩
      · exact ⟨i,Or.inr ⟨xx,yy⟩⟩
    · rintro ⟨i,⟨xx,yy⟩ | ⟨xx,yy⟩⟩
      · exact ⟨_,_,⟨i,Or.inl ⟨rfl,rfl⟩⟩,xx,yy⟩
      · exact ⟨_,_,⟨i,Or.inr ⟨rfl,rfl⟩⟩,xx,yy⟩
  rw [h]
  clear h
  revert a b x y
  decide

private theorem stateEdge (a b : Kind) (x y : Fin 4 ⊕ Fin 4) :
    (join (state a) (state b) seam outerPort).step x y ↔ edge a b (enc x) (enc y) := by
  change (sumRel (fun _ _ : Fin 4 => False) (fun _ _ : Fin 4 => False) x y ∨ _) ↔ _
  have hf : ¬ sumRel (fun _ _ : Fin 4 => False) (fun _ _ : Fin 4 => False) x y := by
    cases x <;> cases y <;> exact id
  rw [or_iff_right hf]
  exact wireEnc _ _ _ _

private theorem stateClosure (a b : Kind) (x y : Fin 4 ⊕ Fin 4) :
    EqvGen (join (state a) (state b) seam outerPort).step x y ↔
    EqvGen (edge a b) (enc x) (enc y) := by
  constructor
  · exact mapClosure enc (fun i j e => .rel _ _ ((stateEdge _ _ _ _).mp e))
  · intro h
    have lift (i j : Fin 8) (e : edge a b i j) :
        EqvGen (join (state a) (state b) seam outerPort).step (enc.symm i) (enc.symm j) := by
      apply EqvGen.rel
      apply (stateEdge _ _ _ _).mpr
      simpa only [Equiv.apply_symm_apply] using e
    simpa only [Equiv.symm_apply_apply] using mapClosure enc.symm lift h

/-- The frozen directed join realizes the serial composition of all port-pair
observations, not only a count of connector cycles. -/
theorem actualPortJoin (a b : Kind) :
    sig (join (state a) (state b) seam outerPort) = sig (state (joinKind a b)) := by
  funext x y
  apply propext
  rw [stateSig]
  change EqvGen (join (state a) (state b) seam outerPort).step
      (Sum.map (statePin a) (statePin b) (outerPort x))
      (Sum.map (statePin a) (statePin b) (outerPort y)) ↔ _
  rw [stateClosure, DirectedColorClass.exact_classes (joinCertificate a b)]
  have h : ∀ (a b : Kind) (x y : Port),
      root (row a b) (enc (Sum.map (statePin a) (statePin b) (outerPort x))) =
      root (row a b) (enc (Sum.map (statePin a) (statePin b) (outerPort y))) ↔
      statePin (joinKind a b) x = statePin (joinKind a b) y := by decide
  exact ⟨fun e => (h _ _ _ _).mp (congrArg Subtype.val e),
    fun e => Subtype.ext ((h _ _ _ _).mpr e)⟩

def rawWord : List (Fin 64) → Block Port
  | [] => state 0
  | w::xs => join (tile w) (rawWord xs) seam outerPort

/-- All physical open words, with no maximum length and each tile retaining its
original 24 raw flags, have the same exterior signature as the three-state fold. -/
theorem actualWordSig (xs : List (Fin 64)) :
    sig (rawWord xs) = sig (state (xs.foldr (fun w k => joinKind (returnType w) k) 0)) := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    simp only [rawWord,List.foldr_cons]
    exact (joinCongr (physicalTileSig w) ih seam outerPort).trans (actualPortJoin _ _)

theorem rawCenterExterior {V W : Type*} (r : V → V → Prop)
    (attachCenter : W → V) (ports : W → Port) (xs : List (Fin 64)) (x y : V) :
    EqvGen (network r (rawWord xs).step attachCenter ((rawWord xs).pin ∘ ports)) (.inl x) (.inl y) ↔
    let B := state (xs.foldr (fun w k => joinKind (returnType w) k) 0)
    EqvGen (network r B.step attachCenter (B.pin ∘ ports)) (.inl x) (.inl y) := by
  dsimp only
  apply substitute
  intro i j
  exact Iff.of_eq (congrFun (congrFun (actualWordSig xs) (ports i)) (ports j))

#print axioms physicalTileSig
#print axioms actualPortJoin
#print axioms actualWordSig
#print axioms rawCenterExterior
end DiamondExterior


namespace DiamondExterior
open Relation VisibleClosure PortBlock DiamondDirectedJoin DiamondLiteralPartition
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction.DiamondDirected

def coreKind (xs : List (Fin 64)) : Kind :=
  xs.foldr (fun w k => joinKind (returnType w) k) 0

theorem coreKind_count (xs : List (Fin 64)) :
    coreKind xs = encoded (caps (xs.map returnType)) (swaps (xs.map returnType)) := by
  have h : coreKind xs = (foldConnector (xs.map returnType)).1 := by
    induction xs with
    | nil => rfl
    | cons w xs ih =>
      change joinKind (returnType w) (coreKind xs) =
        joinKind (returnType w) (foldConnector (xs.map returnType)).1
      rw [ih]
  rw [h, all_lengths]
  rfl

def rawConsWord (w : Fin 64) : List (Fin 64) → Block Port
  | [] => tile w
  | z::zs => join (tile w) (rawConsWord z zs) seam outerPort

/-- A nonempty physical exterior, with no inserted identity tile. -/
theorem actualNonemptySig (w : Fin 64) (xs : List (Fin 64)) :
    sig (rawConsWord w xs) = sig (state (coreKind (w :: xs))) := by
  induction xs generalizing w with
  | nil =>
    change sig (tile w) = sig (state (joinKind (returnType w) 0))
    have h : ∀ k : Kind, joinKind k 0 = k := by decide
    rw [h,physicalTileSig]
  | cons z zs ih =>
    change sig (join (tile w) (rawConsWord z zs) seam outerPort) =
      sig (state (joinKind (returnType w) (coreKind (z :: zs))))
    exact (joinCongr (physicalTileSig w) (ih z) seam outerPort).trans (actualPortJoin _ _)

def across (p : Port) : Port :=
  let a : Fin 4 → Fin 4 := ![2,3,0,1]
  match p with
  | .inl i => .inr (a i)
  | .inr i => .inl (a i)

/-- Close both normalized directed seams. Cables oriented into or out of the center
have the same effect on the equality closure; their endpoints are literal. -/
def sealCenter (center : Fin 64) (ext : Block Port) :
    Fin 24 ⊕ ext.Node → Fin 24 ⊕ ext.Node → Prop :=
  network (arrow (mask center)) ext.step (tilePin center ∘ across) ext.pin

/-- Physical raw-center equality is preserved simultaneously for every two flags
under arbitrary-length compression of the nonempty exterior. -/
theorem sealNonemptyExact (center w : Fin 64) (ws : List (Fin 64)) (x y : Fin 24) :
    EqvGen (sealCenter center (rawConsWord w ws)) (.inl x) (.inl y) ↔
    EqvGen (sealCenter center (state (coreKind (w :: ws)))) (.inl x) (.inl y) := by
  unfold sealCenter
  apply substitute
  intro a b
  exact Iff.of_eq (congrFun (congrFun (actualNonemptySig w ws) a) b)

/-- The center charts use the protected original raw owned endpoints,
not the exit labels renormalized by the adjacent band's twist. -/
def markA (i : Fin 6) : Fin 24 := coordinates (corner (origin i))
def markB (i : Fin 6) : Fin 24 := coordinates (mate i)

def isTwisted (w : Fin 64) : Bool := decide (32 ≤ w.val)

private theorem leftPinChart : ∀ (w : Fin 64) (i : Fin 2),
    tilePin w (.inl (lo i)) = coordinates (corner (leftPort i)) ∧
    tilePin w (.inr (lo i)) = coordinates (leftPort i) := by decide

private theorem rightPinChart : ∀ (w : Fin 64) (i : Fin 2),
    tilePin w (.inl (hi i)) =
      coordinates (corner (rightPort (D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction.DiamondDirected.seam (isTwisted w) i))) ∧
    tilePin w (.inr (hi i)) =
      coordinates (rightPort (D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction.DiamondDirected.seam (isTwisted w) i)) := by decide

/-- Normalized forward cable equals the physical wire with the original right-lane
index, at every successor and twist state. -/
theorem forwardRawWire {J : Type} (next : J ≃ J) (w : J → Fin 64) (j : J) (i : Fin 2) :
    let lane := D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction.DiamondDirected.seam (isTwisted (w j)) i
    wireStart (j, .inr lane) = ⟨j, tilePin (w j) (.inr (hi i))⟩ ∧
    wireEnd next (isTwisted ∘ w) (j, .inr lane) =
      ⟨next j, tilePin (w (next j)) (.inl (lo i))⟩ := by
  dsimp only
  have h := (rightPinChart (w j) i).2
  have g := (leftPinChart (w (next j)) i).1
  constructor
  · simp only [wireStart, h]
  · have inv : ∀ b : Bool, ∀ i : Fin 2,
      D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction.DiamondDirected.seam b (D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction.DiamondDirected.seam b i) = i := by decide
    simp only [wireEnd, Function.comp_apply, inv, g]

/-- Normalized backward cable is the literal opposite-direction raw wire. -/
theorem backwardRawWire {J : Type} (next : J ≃ J) (w : J → Fin 64) (j : J) (i : Fin 2) :
    wireStart (next j, .inl i) = ⟨next j, tilePin (w (next j)) (.inr (lo i))⟩ ∧
    wireEnd next (isTwisted ∘ w) (next j, .inl i) =
      ⟨j, tilePin (w j) (.inl (hi i))⟩ := by
  have h := (rightPinChart (w j) i).1
  have g := (leftPinChart (w (next j)) i).2
  simp only [wireStart, wireEnd, Function.comp_apply, Equiv.symm_apply_apply, h, g, and_self]

theorem ownedMarksExact (center w : Fin 64) (ws : List (Fin 64)) (i : Fin 6) :
    EqvGen (sealCenter center (rawConsWord w ws)) (.inl (markA i)) (.inl (markB i)) ↔
    EqvGen (sealCenter center (state (coreKind (w :: ws)))) (.inl (markA i)) (.inl (markB i)) :=
  sealNonemptyExact center w ws _ _

#print axioms forwardRawWire
#print axioms backwardRawWire
#print axioms coreKind_count
#print axioms sealNonemptyExact
#print axioms ownedMarksExact
end DiamondExterior
