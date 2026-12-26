/- GID: D5/S3/Quantum/Algebra/AffineWalsh/EightCellAffineTransport
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/EightCellAffineTransport
   mirror-E: none(waiver:exact-affine-action-transport)
   anchors: []
   utility: none
   digest: The original eight-cell affine action in axis-major coordinates, including neighboring shear, exchange and conjugation. -/

import D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder
import D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

namespace D5.S3.Quantum.Algebra.AffineWalsh

namespace EightCellCoupling

open FiniteAffine (Affine eval)
open CoupledLaneGenerators (evaluate diagonalMaps)
open scoped D5.S3.Quantum.Algebra.AffineWalsh

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩


abbrev State := Fin 8 → Cell
abbrev Lanes := Fin 24 → Scalar
private abbrev Split := Scalar × Scalar × (Fin 22 → Scalar)

/-- Axis-major order makes lanes 0 and 1 the same axis of two neighboring cells. -/
def laneIndex : Fin 8 × Fin 3 ≃ Fin 24 :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

theorem laneIndex_value (c : Fin 8) (j : Fin 3) :
    (laneIndex (c,j)).val = c.val + 8 * j.val := rfl

private def cellAxes : Cell ≃ (Fin 3 → Fin 4) :=
  (Equiv.prodCongr (Equiv.refl (Fin 4)) (finTwoArrowEquiv (Fin 4)).symm).trans
    (Fin.consEquiv (fun _ : Fin 3 => Fin 4))

/-- Apply the chapter's scalar encoding to each axis of each of the eight cells. -/
def coordinates : State ≃ Lanes :=
  (Equiv.arrowCongr (Equiv.refl _)
    (cellAxes.trans (Equiv.arrowCongr (Equiv.refl _) fieldDigit))).trans <|
      (Equiv.curry (Fin 8) (Fin 3) Scalar).symm.trans <|
        Equiv.arrowCongr laneIndex (Equiv.refl _)

private def split : Lanes ≃ Split :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans <|
    (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin 22) Scalar).trans <|
      (Equiv.prodCongr (finTwoArrowEquiv Scalar) (Equiv.refl _)).trans <|
        Equiv.prodAssoc Scalar Scalar (Fin 22 → Scalar)

private def transport {α β : Type} (e : α ≃ β) : Function.End α ≃* Function.End β where
  toEquiv := e.conj
  map_mul' := e.conj_comp

/-- The original eightfold action evaluates the original affine arrow separately at each cell. -/
def action : (Fin 8 → Affine) →* Function.End State where
  toFun f x i := eval (f i) (x i)
  map_one' := by
    funext x i
    exact FiniteAffine.eval_identity (x i)
  map_mul' g f := by
    funext x i
    exact FiniteAffine.eval_comp (g i) (f i) (x i)

def base : Submonoid (Function.End State) := MonoidHom.mrange action

theorem action_transport (f : Fin 8 → Affine) (x : State) (i : Fin 24) :
    coordinates (action f x) i =
      chapterAffineCoordinates (f (laneIndex.symm i).1) (laneIndex.symm i).2 (coordinates x i) :=
  (affineCoordinates_eval (f (laneIndex.symm i).1) (x (laneIndex.symm i).1)
    (laneIndex.symm i).2).symm

private def diagonal (a b : Lanes) : Function.End Lanes := fun x i => a i * x i + b i

private theorem diagonal_exact :
    transport coordinates '' (base : Set (Function.End State)) =
      Set.range (fun p : Lanes × Lanes => diagonal p.1 p.2) := by
  ext q
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    let f' (i : Fin 24) := chapterAffineCoordinates (f (laneIndex.symm i).1) (laneIndex.symm i).2
    refine ⟨(fun i => (f' i).linear 1, fun i => f' i 0), ?_⟩
    funext x i
    change (f' i).linear 1 * x i + f' i 0 = coordinates (action f (coordinates.symm x)) i
    rw [action_transport, coordinates.apply_symm_apply]
    have hlin : (f' i).linear (x i) = (f' i).linear 1 * x i := by
      simpa [smul_eq_mul, mul_comm] using (f' i).linear.map_smul (x i) (1 : Scalar)
    calc
      _ = (f' i).linear (x i) + f' i 0 := by rw [hlin]
      _ = f' i (x i) := (congrFun (f' i).decomp (x i)).symm
  · rintro ⟨⟨a,b⟩, rfl⟩
    let f (c : Fin 8) := chapterAffineCoordinates.symm
      (fun i => (AffineMap.toConstProdLinearMap (k := Scalar) (V1 := Scalar)
        (V2 := Scalar) Scalar).symm
          (b (laneIndex (c,i)), LinearMap.mulLeft Scalar (a (laneIndex (c,i)))))
    refine ⟨action f, ⟨f, rfl⟩, ?_⟩
    funext x i
    change coordinates (action f (coordinates.symm x)) i = a i * x i + b i
    rw [action_transport, coordinates.apply_symm_apply]
    simp only [f, MulEquiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    rfl

private theorem split_diagonal (a b : Lanes) :
    transport split (diagonal a b) =
      evaluate ⟨(split a).1, 0, (split b).1, (split a).2.1, (split b).2.1,
        (split a).2.2, (split b).2.2⟩ := by
  funext x
  have hx := split.apply_symm_apply x
  rw [← hx]
  change split (diagonal a b (split.symm (split (split.symm x)))) = _
  simp only [Equiv.symm_apply_apply, evaluate, zero_mul, add_zero]
  rfl

private theorem split_diagonal_exact :
    transport split '' Set.range (fun p : Lanes × Lanes => diagonal p.1 p.2) =
      (diagonalMaps : Set (Function.End Split)) := by
  ext q
  constructor
  · rintro ⟨_, ⟨⟨a,b⟩, rfl⟩, rfl⟩
    exact ⟨_, rfl, (split_diagonal a b).symm⟩
  · rintro ⟨⟨a,c,b,d,e,g,h⟩, hc, rfl⟩
    change c = 0 at hc
    subst c
    let x : Split := (a,d,g)
    let y : Split := (b,e,h)
    exact ⟨_, ⟨(split.symm x, split.symm y), rfl⟩, by
      rw [split_diagonal, split.apply_symm_apply, split.apply_symm_apply]⟩

private def intoSplit : Function.End State ≃* Function.End Split :=
  (transport coordinates).trans (transport split)

private theorem diagonal_split_exact :
    intoSplit '' (base : Set (Function.End State)) = (diagonalMaps : Set (Function.End Split)) := by
  change (fun x => transport split (transport coordinates x)) '' _ = _
  rw [← Set.image_image (transport split) (transport coordinates) (base : Set (Function.End State)), diagonal_exact, split_diagonal_exact]

/-- On the original carrier, the first lane receives the second lane's unmodified value. -/
def neighboringShear : Function.End State := intoSplit.symm CoupledLaneGenerators.shear

private theorem neighboringShear_split_apply (x : State) :
    split (coordinates (neighboringShear x)) =
      CoupledLaneGenerators.shear (split (coordinates x)) := by
  have h := congrFun (intoSplit.apply_symm_apply
    (CoupledLaneGenerators.shear : Function.End Split)) (split (coordinates x))
  change split (coordinates (neighboringShear
      (coordinates.symm (split.symm (split (coordinates x)))))) = _ at h
  rwa [split.symm_apply_apply, coordinates.symm_apply_apply] at h

theorem neighboringShear_lanes (x : State) :
    coordinates (neighboringShear x) 0 = coordinates x 0 + coordinates x 1 ∧
    ∀ i : Fin 24, i ≠ 0 → coordinates (neighboringShear x) i = coordinates x i := by
  have hs := neighboringShear_split_apply x
  refine ⟨congrArg Prod.fst hs, ?_⟩
  intro i hi
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 22 ≃ Fin 24).surjective i
  rcases i with i | i
  · fin_cases i
    · exact (hi rfl).elim
    · exact congrArg (fun y : Split => y.2.1) hs
  · exact congrArg (fun y : Split => y.2.2 i) hs

def shearClosure : Submonoid (Function.End State) :=
  Submonoid.closure (insert neighboringShear (base : Set (Function.End State)))

/-- The neighboring shear genuinely enlarges the original action on its own carrier. -/
theorem base_lt_shearClosure : base < shearClosure := by
  have baseIncluded : base ≤ shearClosure := fun _ h =>
    Submonoid.subset_closure (Set.mem_insert_of_mem _ h)
  refine lt_of_le_of_ne baseIncluded ?_
  intro same
  have shearIncluded : neighboringShear ∈ shearClosure :=
    Submonoid.subset_closure (Set.mem_insert _ _)
  obtain ⟨f, hf⟩ := show neighboringShear ∈ base from same ▸ shearIncluded
  let x : State := fun _ => (0, 0, 0)
  let y : State := fun c => if c = 1 then (1, 0, 0) else (0, 0, 0)
  have firstLane : laneIndex.symm (0 : Fin 24) = (0, 0) := by
    apply laneIndex.injective
    rw [laneIndex.apply_symm_apply]
    apply Fin.ext
    rw [laneIndex_value]
    rfl
  have secondLane : laneIndex.symm (1 : Fin 24) = (1, 0) := by
    apply laneIndex.injective
    rw [laneIndex.apply_symm_apply]
    apply Fin.ext
    rw [laneIndex_value]
    rfl
  have firstAgrees : coordinates x 0 = coordinates y 0 := by
    change fieldDigit (cellAxes (x (laneIndex.symm 0).1) (laneIndex.symm 0).2) =
      fieldDigit (cellAxes (y (laneIndex.symm 0).1) (laneIndex.symm 0).2)
    rw [firstLane]
    rfl
  have secondDiffers : coordinates x 1 ≠ coordinates y 1 := by
    change fieldDigit (cellAxes (x (laneIndex.symm 1).1) (laneIndex.symm 1).2) ≠
      fieldDigit (cellAxes (y (laneIndex.symm 1).1) (laneIndex.symm 1).2)
    rw [secondLane]
    change fieldDigit 0 ≠ fieldDigit 1
    exact fun h => Fin.zero_ne_one (fieldDigit.injective h)
  have ax := action_transport f x 0
  have ay := action_transport f y 0
  rw [show action f = neighboringShear from hf, (neighboringShear_lanes x).1] at ax
  rw [show action f = neighboringShear from hf, (neighboringShear_lanes y).1] at ay
  have sumsEqual := ax.trans ((congrArg _ firstAgrees).trans ay.symm)
  rw [firstAgrees] at sumsEqual
  exact secondDiffers (add_left_cancel sumsEqual)

/-- Conjugating the original diagonal action gives a coupled monoid of unchanged cardinality. -/
def conjugatedAction : Submonoid (Function.End State) :=
  (CoupledLaneGenerators.shearConjugate (ι := Fin 22) (K := Scalar)).map
    intoSplit.symm.toMonoidHom

private def stateSplit : State ≃ Split := coordinates.trans split

private def neighboringShearEquiv : State ≃ State :=
  (stateSplit.trans CoupledLaneGenerators.shearEquiv).trans stateSplit.symm

private theorem conjugate_transport (f : Function.End State) :
    neighboringShearEquiv.conj f =
      intoSplit.symm ((CoupledLaneGenerators.shearEquiv : Split ≃ Split).conj (intoSplit f)) := by
  funext x
  rfl

/-- The coupled monoid of unchanged size is exactly conjugation of the original action. -/
theorem conjugatedAction_eq_original_conjugate :
    conjugatedAction = base.map (transport neighboringShearEquiv).toMonoidHom := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hsplit : ∃ d ∈ diagonalMaps, (CoupledLaneGenerators.shearEquiv : Split ≃ Split).conj d = f := hf
    obtain ⟨d, hd, rfl⟩ := hsplit
    obtain ⟨h, hh, rfl⟩ := diagonal_split_exact.symm ▸ hd
    exact ⟨h, hh, conjugate_transport h⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨(CoupledLaneGenerators.shearEquiv : Split ≃ Split).conj (intoSplit h), ?_, ?_⟩
    · have hd : intoSplit h ∈ (diagonalMaps : Set (Function.End Split)) :=
        diagonal_split_exact ▸ ⟨h, hh, rfl⟩
      exact ⟨intoSplit h, hd, rfl⟩
    · exact (conjugate_transport h).symm

/-- Exchange the first axes of cells zero and one on the original state space. -/
def neighboringExchange : Function.End State := fun x =>
  coordinates.symm (coordinates x ∘ Equiv.swap (0 : Fin 24) 1)

/-- Adjoining the original neighboring exchange gives the coordinate model's exchange closure. -/
theorem exchangeClosure_transport :
    (Submonoid.closure (insert neighboringExchange (base : Set (Function.End State)))).map
      intoSplit.toMonoidHom =
    Submonoid.closure (insert (CoupledLaneGenerators.exchange : Function.End Split) diagonalMaps) := by
  have exchange_transport : intoSplit neighboringExchange = CoupledLaneGenerators.exchange := by
    funext x
    change split (coordinates (neighboringExchange (coordinates.symm (split.symm x)))) = _
    rw [neighboringExchange, coordinates.apply_symm_apply, coordinates.apply_symm_apply]
    apply split.symm.injective
    rw [split.symm_apply_apply]
    funext i
    obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 22 ≃ Fin 24).surjective i
    rcases i with i | i
    · fin_cases i
      · change split.symm x (Equiv.swap (0 : Fin 24) 1 0) = x.2.1
        rw [Equiv.swap_apply_left]
        rfl
      · change split.symm x (Equiv.swap (0 : Fin 24) 1 1) = x.1
        rw [Equiv.swap_apply_right]
        rfl
    · have h0 : finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 22) ≠ 0 := by
        intro h
        have h' := Fin.val_eq_of_eq h
        rw [finSumFinEquiv_apply_right] at h'
        change 2 + i.val = 0 at h'
        omega
      have h1 : finSumFinEquiv (Sum.inr i : Fin 2 ⊕ Fin 22) ≠ 1 := by
        intro h
        have h' := Fin.val_eq_of_eq h
        rw [finSumFinEquiv_apply_right] at h'
        change 2 + i.val = 1 at h'
        omega
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 h1]
      simp [split, CoupledLaneGenerators.exchange]
  rw [MonoidHom.map_mclosure, Set.image_insert_eq]
  change Submonoid.closure (insert (intoSplit neighboringExchange)
    (intoSplit '' (base : Set (Function.End State)))) = _
  rw [exchange_transport, diagonal_split_exact]

end EightCellCoupling
end D5.S3.Quantum.Algebra.AffineWalsh
