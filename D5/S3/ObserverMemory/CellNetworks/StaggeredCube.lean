/- GID: D5/S3/ObserverMemory/CellNetworks/StaggeredCube
   generality: I
   mirror-B: D5/B/S3/ObserverMemory/CellNetworks/StaggeredCube
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/ObserverMemory/CellNetworks/StaggeredCube.claim; result=D5/S3/ObserverMemory/CellNetworks/StaggeredCube.result; claim=D5/S3/ObserverMemory/CellNetworks/StaggeredCube.claim
   digest: A network of eight cells whose axes turn in place, but not all by the same rotation. -/

import D5.S3.ObserverMemory.CellNetworks.DirectionCouplings

/-!
# A cube whose axes turn in place, but not uniformly

Eight cells sit on the corners of a cube. Neighbours in the direction `x` read each other through
the exchange of the axes `0` and `1`, in the direction `y` through the exchange of `1` and `2`, and
in the direction `z` through the cyclic shift of the axes. All closed walks of the cube are even, so
its axes can be turned in place. The cells with even `i_x + i_y` turn one way and the others turn
the other way; no rotation can be applied to all cells at once. Together with the translations of
the cube these are all symmetries, and exactly one of them moves a given axis of a given cell to a
given axis of a given cell.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Equiv

namespace D5.S3.ObserverMemory.CellNetworks.StaggeredCube

open Symmetries HiddenRotations DirectionCouplings
open Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms

/-- The cells of the cube: the product of three cycles of length `2`. -/
abbrev Cube : Type := Torus fun _ : Fin 3 => 2

/-- The couplings of the three directions: two transpositions of the axes and the cyclic shift. -/
def cubeCoupling : Fin 3 → Perm (ZMod 3) := ![swap 0 1, swap 1 2, rotation 1]

/-- The network on the cube with these couplings. -/
noncomputable abbrev cubeNetwork : Network 3 Cube := directionNetwork (fun _ => 2) cubeCoupling

/-- The relabelling that moves the cell `i` to `i + a` and turns its axes by `b` if `i_x + i_y` is
even and by `-b` if it is odd. -/
def cubeSymmetry (a : Cube) (b : ZMod 3) : Relabelling 3 Cube :=
  ⟨Equiv.addRight a, fun i => rotation (((-1 : ℤˣ) ^ ((i 0).val + (i 1).val)) • b)⟩

private lemma sign_eq (i : Cube) :
    directionSign cubeCoupling i = (-1) ^ ((i 0).val + (i 1).val) := by
  have h : Perm.sign (cubeCoupling 0) = -1 ∧ Perm.sign (cubeCoupling 1) = -1 ∧
      Perm.sign (cubeCoupling 2) = 1 := by decide +kernel
  rw [directionSign, Fin.prod_univ_three, h.1, h.2.1, h.2.2, one_pow, mul_one, pow_add]

private lemma compatible_iff : ∀ (P : Perm (Fin 3)) (δ : ZMod 3),
    (∀ e, (Perm.sign (cubeCoupling e) = 1 → cubeCoupling (P e) = cubeCoupling e) ∧
      (Perm.sign (cubeCoupling e) = -1 → cubeCoupling (P e) = rotation δ * cubeCoupling e)) ↔
        P = 1 ∧ δ = 0 := by
  decide +kernel

/-- **The symmetries of this network** are exactly the relabellings that combine a translation of
the cube by `a` with the staggered rotation of the axes by `b`. -/
theorem mem_cubeNetwork_symmetries_iff (g : Relabelling 3 Cube) :
    g ∈ cubeNetwork.symmetries ↔ ∃ a b, g = cubeSymmetry a b := by
  have hL : ∀ e : Fin 3, (fun _ : Fin 3 => 2) e ≠ 1 := fun _ => (by decide : 2 ≠ 1)
  have hcell : ∀ (h : ∀ e : Fin 3, (fun _ : Fin 3 => 2) ((1 : Perm (Fin 3)) e) =
      (fun _ : Fin 3 => 2) e) (ε : Fin 3 → ℤˣ) (a : Cube),
        affine 1 h ε a = Equiv.addRight a := by
    intro h ε a
    refine (Equiv.coe_inj.1 ((eq_affine_iff 1 h ε a _).2 ⟨zero_add a, fun x e => ?_⟩)).symm
    have h1 : ε e • unit (fun _ : Fin 3 => 2) e = unit (fun _ : Fin 3 => 2) e := by
      rcases Int.units_eq_one_or (ε e) with h | h
      · rw [h, one_smul]
      · rw [h, Units.neg_smul, one_smul]
        exact funext fun f => ZMod.neg_eq_self_mod_two _
    rw [Perm.one_apply, h1]
    exact add_right_comm _ _ _
  rw [mem_symmetries_iff_affine hL fun _ _ _ h => absurd h (by decide : 2 ≠ 4)]
  constructor
  · rintro ⟨P, δ, hP, ε, a, b, _, hc, ha⟩
    obtain ⟨rfl, rfl⟩ := (compatible_iff P δ).1 fun e => ⟨hP.even e, hP.odd e⟩
    refine ⟨a, b, Relabelling.ext (hc.trans (hcell _ _ _)) (funext fun i => ?_)⟩
    rw [ha, sign_eq, mul_zero, zero_add]
    rfl
  · rintro ⟨a, b, rfl⟩
    have h := (compatible_iff 1 0).2 ⟨rfl, rfl⟩
    refine ⟨1, 0, ⟨fun _ => rfl, fun e => (h e).1, fun e => (h e).2⟩, fun _ => 1, a, b,
      Or.inr fun _ _ => (by decide : Even 2), (hcell _ _ _).symm, fun i => ?_⟩
    rw [sign_eq, mul_zero, zero_add]
    rfl

/-- **No axis of any cell is special.** For any two cells `i`, `j` and any two axes `k`, `l`, there
is exactly one symmetry that moves the cell `i` to the cell `j` and the axis `k` of the cell `i` to
the axis `l` of the cell `j`. There are eight cells with three axes each, so the network has `24`
symmetries. -/
theorem existsUnique_cubeNetwork_symmetry (i j : Cube) (k l : ZMod 3) :
    ∃! g : Relabelling 3 Cube, g ∈ cubeNetwork.symmetries ∧ g.cells i = j ∧ g.axes i k = l := by
  have sq : ∀ (θ : ℤˣ) (b : ZMod 3), θ • θ • b = b := fun θ b => by
    rw [smul_smul, Int.units_mul_self, one_smul]
  refine ⟨cubeSymmetry (j - i) (((-1 : ℤˣ) ^ ((i 0).val + (i 1).val)) • (l - k)),
    ⟨(mem_cubeNetwork_symmetries_iff _).2 ⟨_, _, rfl⟩, add_sub_cancel _ _, ?_⟩, ?_⟩
  · change k + _ • _ • (l - k) = l
    rw [sq, add_sub_cancel]
  · rintro g ⟨hg, h1, h2⟩
    obtain ⟨a, b, rfl⟩ := (mem_cubeNetwork_symmetries_iff _).1 hg
    replace h1 : i + a = j := h1
    replace h2 : k + ((-1 : ℤˣ) ^ ((i 0).val + (i 1).val)) • b = l := h2
    rw [← h1, ← h2, add_sub_cancel_left, add_sub_cancel_left, sq]

/-- The statement that a connected network whose axes can be turned in place has a symmetry that
turns the axes of all cells by the same rotation, other than the identity. -/
def claim : Prop :=
  ∀ (V : Type) (N : Network 3 V), N.graph.Connected →
    (∃ g ∈ N.symmetries, g.cells = 1 ∧ g ≠ 1) →
      ∃ b : ZMod 3, b ≠ 0 ∧ (⟨1, fun _ => rotation b⟩ : Relabelling 3 V) ∈ N.symmetries

/-- **A rotation of all axes at once need not be a symmetry,** although the axes can be turned in
place: on the cube above the axes turn in place, but two of the couplings are transpositions. -/
theorem result : ¬ claim := by
  intro h
  have ne : (cubeSymmetry 0 1) ≠ 1 := fun h1 => by
    have h2 : (0 : ZMod 3) + ((-1 : ℤˣ) ^ (0 + 0)) • (1 : ZMod 3) = 0 :=
      congrArg (fun g => g.axes 0 0) h1
    exact absurd h2 (by decide)
  obtain ⟨b, hb, hg⟩ := h Cube cubeNetwork
    (SimpleGraph.Connected.mk fun x y => (reachable_iff x y).2 (Set.toFinite _))
    ⟨cubeSymmetry 0 1, (mem_cubeNetwork_symmetries_iff _).2 ⟨0, 1, rfl⟩, Equiv.addRight_zero, ne⟩
  have step := label_step (L := fun _ : Fin 3 => 2) cubeCoupling 0 (e := 0) (by decide)
  have adj : cubeNetwork.graph.Adj 0 (0 + unit _ 0) := by
    change (torusGraph _).Adj _ _
    rw [torusGraph, SimpleGraph.addCayley_adj']
    exact ⟨fun h0 => absurd (congrFun h0 0 : (0 : ZMod 2) = 1) (by decide), _, ⟨0, rfl⟩,
      Or.inl rfl⟩
  have h1 := (uniform_rotation_mem_symmetries_iff cubeNetwork hb).1 hg _ _ adj
  rw [step.1] at h1
  exact absurd h1 (by decide +kernel)

end D5.S3.ObserverMemory.CellNetworks.StaggeredCube
