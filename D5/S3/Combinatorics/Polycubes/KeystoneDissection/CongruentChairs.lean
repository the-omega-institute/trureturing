/- GID: D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dissections into rotated and translated chairs are tilings by lattice chairs. -/

/-
admission_basis: escape-witness
cube, solid, IsDissection, IsChairDissection: definitions.  Consumers: the statements of this module
  and of CongruentScales.
exists_eq_solid_of_isDissection: content.  escape_witness: the unit cubes of the pieces satisfy the
  hypotheses of the theorem on unit cubes in arbitrary position.
exists_notMem_solid_of_halfBounded: bind-only, an unbounded coordinate of a line.  Consumers:
  CongruentScales.
bijOn_image_solid: content.  escape_witness: an isometric copy of the unit chair made of lattice
  cubes is a unit chair.  Its form as an equivalence is used by CongruentScales.
-/

module

public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitCubes
public import Mathlib.Tactic
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitCubes

/-!
# Chairs in arbitrary position are lattice chairs

* `exists_eq_solid_of_isDissection`: if a union of closed lattice cubes contains no straight line,
  then the pieces of every dissection into isometric copies of polycubes are unions of lattice
  cubes.
* `bijOn_image_solid`: the dissections of such a region into congruent copies of the closed unit
  chair are exactly the tilings of its set of cells by unit chairs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set
open scoped Pointwise

namespace D5.S3.Combinatorics.Polycubes.KeystoneDissection

variable {d : ℕ}

/-! ### Pieces in arbitrary position -/

section Position

open MeasureTheory Metric
open scoped RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The closed unit cube `x + [0,1]^d` of a cell `x`. -/
def cube (x : Cell d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∀ i, (x i : ℝ) ≤ p i ∧ p i ≤ x i + 1}

/-- The union of the closed unit cubes of a set of cells. -/
def solid (X : Set (Cell d)) : Set (EuclideanSpace ℝ (Fin d)) := ⋃ x ∈ X, cube x

/-- A dissection of `R`: the pieces fill `R` and have pairwise disjoint interiors. -/
structure IsDissection (𝒟 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (R : Set (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- different pieces have disjoint interiors -/
  interiors : 𝒟.Pairwise fun S T => Disjoint (interior S) (interior T)
  /-- the pieces fill `R` exactly -/
  cover : ⋃₀ 𝒟 = R

/-- A dissection of `R` into chairs in arbitrary position: every piece is the image of the closed
unit chair under an isometry of the space (a rotation or reflection followed by a real
translation). -/
structure IsChairDissection (𝒟 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (R : Set (EuclideanSpace ℝ (Fin d))) : Prop extends IsDissection 𝒟 R where
  /-- every piece is congruent to the closed unit chair -/
  congruent : ∀ T ∈ 𝒟, ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
    T = φ '' solid (notched (1 : Cell d))

private theorem cube_eq_axisCube (x : Cell d) : cube x = axisCube fun i => (x i : ℝ) := rfl

private theorem countable_range_int : (range ((↑) : ℤ → ℝ)).Countable := countable_range _

/-- A point without integer coordinates lies in the cube of its floor only. -/
private theorem eq_floor_of_mem_cube {x : Cell d} {p : 𝔼} (hp : p ∈ cube x)
    (hZ : ¬ ∃ j, p j ∈ range ((↑) : ℤ → ℝ)) : x = fun i => ⌊p i⌋ := by
  funext i
  refine (Int.floor_eq_iff.2 ⟨(hp i).1, lt_of_le_of_ne (hp i).2 fun h => hZ ⟨i, x i + 1, ?_⟩⟩).symm
  push_cast
  exact h.symm

private theorem interior_cube_nonempty (x : Cell d) : (interior (cube x)).Nonempty := by
  rw [cube_eq_axisCube, axisCube_eq_frameCube]
  exact interior_frameCube_nonempty _ _

private theorem cube_subset_solid {X : Set (Cell d)} {x : Cell d} : cube x ⊆ solid X ↔ x ∈ X := by
  constructor
  · intro h
    obtain ⟨p, hp, hpN⟩ := exists_generic (coord_null countable_range_int) isOpen_interior
      (interior_cube_nonempty x)
    have hpx := interior_subset hp
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (h hpx)
    rwa [eq_floor_of_mem_cube hpx hpN, ← eq_floor_of_mem_cube hpy hpN]
  · exact fun h => subset_biUnion_of_mem h

/-- The union of the closed unit cubes determines the set of cells. -/
private theorem solid_injective : Function.Injective (solid (d := d)) := fun X Y h => by
  ext x
  rw [← cube_subset_solid, h, cube_subset_solid]

/-- The closed region of a union of sets of cells is the union of their closed regions. -/
private theorem solid_sUnion (S : Set (Set (Cell d))) : solid (⋃₀ S) = ⋃₀ (solid '' S) := by
  ext p
  simp only [solid, mem_iUnion, mem_sUnion, mem_image, exists_prop]
  constructor
  · rintro ⟨x, ⟨T, hT, hx⟩, hp⟩
    exact ⟨_, ⟨T, hT, rfl⟩, mem_iUnion₂.2 ⟨x, hx, hp⟩⟩
  · rintro ⟨_, ⟨T, hT, rfl⟩, hp⟩
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    exact ⟨x, ⟨T, hT, hx⟩, hp⟩

/-- Two closed regions have disjoint interiors if and only if the sets of cells are disjoint. -/
private theorem disjoint_interior_solid {X Y : Set (Cell d)} :
    Disjoint (interior (solid X)) (interior (solid Y)) ↔ Disjoint X Y := by
  constructor
  · intro h
    refine Set.disjoint_left.2 fun x hx hy => ?_
    obtain ⟨p, hp⟩ := interior_cube_nonempty x
    exact Set.disjoint_left.1 h (interior_mono (cube_subset_solid.2 hx) hp)
      (interior_mono (cube_subset_solid.2 hy) hp)
  · intro h
    rw [Set.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨p, ⟨hpX, hpY⟩, hpN⟩ := exists_generic (coord_null countable_range_int)
      (isOpen_interior.inter isOpen_interior) hne
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (interior_subset hpX)
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (interior_subset hpY)
    rw [eq_floor_of_mem_cube hpx hpN, ← eq_floor_of_mem_cube hpy hpN] at hx
    exact Set.disjoint_left.1 h hx hy

private theorem disjoint_interior_cube {x y : Cell d} (h : x ≠ y) :
    Disjoint (interior (cube x)) (interior (cube y)) := by
  have := disjoint_interior_solid.2 (Set.disjoint_singleton.2 h)
  simpa [solid] using this

/-- A boundary point of a union of lattice cubes has an integer coordinate. -/
private theorem solid_frontier {X : Set (Cell d)} {p : 𝔼} (hp : p ∈ solid X)
    (hc : p ∈ closure (solid X)ᶜ) : ∃ i, ∃ z : ℤ, p i = z := by
  by_contra hcon
  have hN : ¬ ∃ j, p j ∈ range ((↑) : ℤ → ℝ) := fun ⟨j, z, hz⟩ => hcon ⟨j, z, hz.symm⟩
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
  have h1 : p ∉ interior (cube x) := notMem_interior_of_closure_compl (cube_subset_solid.2 hx) hc
  rw [cube_eq_axisCube, axisCube_eq_frameCube] at h1
  obtain ⟨i, h2 | h2⟩ := exists_face hpx h1
  · exact hN ⟨i, x i, h2.symm⟩
  · refine hN ⟨i, x i + 1, ?_⟩
    push_cast
    exact h2.symm

private theorem image_cube (φ : 𝔼 ≃ᵢ 𝔼) (x : Cell d) :
    φ '' cube x = frameCube (frame φ) fun i => x i + frame φ (φ 0) i := image_axisCube φ _

/-- The cubes of the pieces of a dissection into copies of unions of lattice cubes. -/
private theorem split_cubes {𝒟 : Set (Set 𝔼)}
    (hdis : 𝒟.Pairwise fun S T => Disjoint (interior S) (interior T)) {φ : Set 𝔼 → (𝔼 ≃ᵢ 𝔼)}
    {P : Set 𝔼 → Set (Cell d)} (hP : ∀ T ∈ 𝒟, T = φ T '' solid (P T)) :
    let 𝒞 : Set (Set 𝔼) := {C | ∃ T ∈ 𝒟, ∃ x ∈ P T, C = φ T '' cube x}
    (∀ C ∈ 𝒞, ∃ A t, C = frameCube A t) ∧
      (𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) ∧ ⋃₀ 𝒞 = ⋃₀ 𝒟 := by
  intro 𝒞
  have hT : ∀ T ∈ 𝒟, ∀ x ∈ P T, φ T '' cube x ⊆ T := by
    intro T hT x hx
    conv_rhs => rw [hP T hT]
    exact image_mono (cube_subset_solid.2 hx)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨T, -, x, -, rfl⟩
    exact ⟨_, _, image_cube _ _⟩
  · rintro _ ⟨T, hT1, x, hx, rfl⟩ _ ⟨T', hT', x', hx', rfl⟩ hne
    by_cases h : T = T'
    · subst h
      have hxx : x ≠ x' := by rintro rfl; exact hne rfl
      have h1 := fun y : Cell d => ((φ T).toHomeomorph.image_interior (cube y)).symm
      simp only [IsometryEquiv.coe_toHomeomorph] at h1
      rw [h1, h1]
      exact (disjoint_image_iff (φ T).injective).2 (disjoint_interior_cube hxx)
    · exact (hdis hT1 hT' h).mono (interior_mono (hT T hT1 x hx)) (interior_mono (hT T' hT' x' hx'))
  · ext p
    constructor
    · rintro ⟨_, ⟨T, hT1, x, hx, rfl⟩, hp⟩
      exact ⟨T, hT1, hT T hT1 x hx hp⟩
    · rintro ⟨T, hT1, hp⟩
      rw [hP T hT1] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨x, hx, hq⟩ := mem_iUnion₂.1 hq
      exact ⟨_, ⟨T, hT1, x, hx, rfl⟩, mem_image_of_mem _ hq⟩

/-- Unit cubes that fill a union of lattice cubes without lines are lattice cubes, and their frames
are signed permutations. -/
private theorem lattice_cube {𝒞 : Set (Set 𝔼)} (h𝒞 : ∀ C ∈ 𝒞, ∃ A t, C = frameCube A t)
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) {X : Set (Cell d)}
    (hcov : ⋃₀ 𝒞 = solid X) (hline : ∀ p v : 𝔼, v ≠ 0 → ∃ s : ℝ, p + s • v ∉ solid X)
    {A : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {t : Fin d → ℝ} (hA : frameCube A t ∈ 𝒞) :
    (∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool), ∀ p i,
      A p i = if ε i then -p (σ i) else p (σ i)) ∧ ∃ x : Cell d, frameCube A t = cube x := by
  have hsig : ∀ A t, frameCube A t ∈ 𝒞 → ∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool), ∀ p i,
      A p i = if ε i then -p (σ i) else p (σ i) := fun A t hA =>
    signed_perm (axes_aligned h𝒞 hdis hcov hline countable_range_int (fun p hp hc => by
      obtain ⟨i, z, hz⟩ := solid_frontier hp hc
      exact ⟨i, z, hz.symm⟩) hA)
  refine ⟨hsig A t hA, ?_⟩
  obtain ⟨σ, ε, hσ⟩ := hsig A t hA
  have h1 := frameCube_eq_axisCube (t := t) hσ
  rw [h1] at hA ⊢
  have h2 := offsets_integral (fun C hC => by
    obtain ⟨A, t, rfl⟩ := h𝒞 C hC
    obtain ⟨σ, ε, hσ⟩ := hsig A t hC
    exact ⟨_, frameCube_eq_axisCube hσ⟩) hdis hcov hline (fun p hp hc => solid_frontier hp hc) hA
  choose x hx using h2
  refine ⟨x, ?_⟩
  rw [cube_eq_axisCube]
  exact congrArg axisCube (funext hx)

/-- **Copies of polycubes are aligned.** Let `R` be a union of closed lattice cubes that contains no
complete straight line. In every dissection of `R` into isometric copies of unions of lattice cubes
(in particular of polycubes) every piece is a union of lattice cubes. -/
theorem exists_eq_solid_of_isDissection {X : Set (Cell d)}
    (hX : ∀ p v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ s : ℝ, p + s • v ∉ solid X)
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h : IsDissection 𝒟 (solid X))
    (hpoly : ∀ T ∈ 𝒟, ∃ (φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
      (P : Set (Cell d)), T = φ '' solid P) :
    ∀ T ∈ 𝒟, ∃ P : Set (Cell d), T = solid P := by
  have h1 : ∀ T : Set 𝔼, ∃ (φ : 𝔼 ≃ᵢ 𝔼) (P : Set (Cell d)), T ∈ 𝒟 → T = φ '' solid P := by
    intro T
    by_cases hT : T ∈ 𝒟
    · obtain ⟨φ, P, h⟩ := hpoly T hT; exact ⟨φ, P, fun _ => h⟩
    · exact ⟨IsometryEquiv.refl _, ∅, fun h => absurd h hT⟩
  choose φ P hP using h1
  obtain ⟨h2, h3, h4⟩ := split_cubes h.interiors hP
  intro T hT
  refine ⟨{y | ∃ x ∈ P T, φ T '' cube x = cube y}, ?_⟩
  ext p
  constructor
  · intro hp
    rw [hP T hT] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨x, hx, hq⟩ := mem_iUnion₂.1 hq
    obtain ⟨-, y, hy⟩ := lattice_cube h2 h3 (h4.trans h.cover) hX
      (A := frame (φ T)) (t := fun i => x i + frame (φ T) (φ T 0) i)
      ⟨T, hT, x, hx, (image_cube _ _).symm⟩
    rw [← image_cube] at hy
    exact mem_iUnion₂.2 ⟨y, ⟨x, hx, hy⟩, hy ▸ mem_image_of_mem _ hq⟩
  · intro hp
    obtain ⟨y, ⟨x, hx, hy⟩, hp⟩ := mem_iUnion₂.1 hp
    rw [← hy] at hp
    rw [hP T hT]
    exact image_mono (cube_subset_solid.2 hx) hp

end Position

section Transfer

open MeasureTheory Metric
open scoped RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The symmetry `mirror s v` of the lattice extends to an isometry of the space. -/
private noncomputable def mirrorIso (s : Fin d → Bool) (v : Cell d) : 𝔼 ≃ᵢ 𝔼 :=
  IsometryEquiv.mk'
    (fun p => WithLp.toLp 2 fun i => if s i then (v i : ℝ) + 1 - p i else p i + v i)
    (fun p => WithLp.toLp 2 fun i => if s i then (v i : ℝ) + 1 - p i else p i - v i)
    (fun p => by
      ext i
      dsimp only
      split_ifs <;> ring)
    (Isometry.of_dist_eq fun p q => by
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      split_ifs
      · rw [dist_sub_left]
      · rw [dist_add_right])

private theorem mirrorIso_apply (s : Fin d → Bool) (v : Cell d) (p : 𝔼) (i : Fin d) :
    mirrorIso s v p i = if s i then (v i : ℝ) + 1 - p i else p i + v i := rfl

private theorem mirrorIso_image_cube (s : Fin d → Bool) (v x : Cell d) :
    mirrorIso s v '' cube x = cube (mirror s v x) := by
  have h : ∀ p, mirrorIso s v p ∈ cube (mirror s v x) ↔ p ∈ cube x := by
    intro p
    refine forall_congr' fun i => ?_
    rw [mirrorIso_apply]
    simp only [mirror, Equiv.coe_fn_mk]
    split_ifs <;> push_cast <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  ext p
  obtain ⟨p, rfl⟩ := (mirrorIso s v).surjective p
  rw [(mirrorIso s v).injective.mem_set_image, h]

/-- The isometry `mirrorIso s v` acts on closed regions as `mirror s v` acts on sets of cells. -/
private theorem mirrorIso_image_solid (s : Fin d → Bool) (v : Cell d) (X : Set (Cell d)) :
    mirrorIso s v '' solid X = solid (mirror s v '' X) := by
  simp only [solid, image_iUnion, mirrorIso_image_cube, biUnion_image]

/-- A signed coordinate permutation followed by a lattice translation maps the unit chair to a
unit chair. -/
private theorem isChair_signed_image (τ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (y : Cell d) :
    IsChair ((fun (x : Cell d) j => if ε j then y j - x (τ j) else y j + x (τ j)) ''
      notched (1 : Cell d)) := by
  rw [notched_one]
  let ψ : Cell d → Cell d := fun x j => if ε j then y j - x (τ j) else y j + x (τ j)
  have hinj : Function.Injective ψ := by
    intro x x' h
    funext i
    have := congrFun h (τ.symm i)
    simp only [ψ, Equiv.apply_symm_apply] at this
    split_ifs at this <;> omega
  have hsurj : Function.Surjective ψ := by
    intro z
    refine ⟨fun i => if ε (τ.symm i) then y (τ.symm i) - z (τ.symm i)
      else z (τ.symm i) - y (τ.symm i), ?_⟩
    funext j
    simp only [ψ, Equiv.symm_apply_apply]
    split_ifs <;> ring
  have hbox : ∀ x, ψ x ∈ box (fun j => if ε j then y j - 1 else y j) ↔ x ∈ box (0 : Cell d) := by
    intro x
    constructor
    · intro h i
      have := h (τ.symm i)
      simp only [ψ, Equiv.apply_symm_apply] at this
      simp only [Pi.zero_apply]
      split_ifs at this <;> omega
    · intro h j
      have := h (τ j)
      simp only [Pi.zero_apply] at this
      simp only [ψ]
      split_ifs <;> omega
  refine isChair_iff.2 ⟨_, ψ 1, (hbox 1).2 fun i => Or.inr rfl, ?_⟩
  ext z
  obtain ⟨x, rfl⟩ := hsurj z
  rw [show (fun (x : Cell d) j => if ε j then y j - x (τ j) else y j + x (τ j)) = ψ from rfl,
    hinj.mem_set_image]
  simp only [chair, mem_ofPred_eq, hbox, hinj.ne_iff]

/-- An isometric copy of the closed unit chair with signed frame and one lattice cube is a unit
chair. -/
private theorem exists_chair_of_cube {φ : 𝔼 ≃ᵢ 𝔼} {σ : Equiv.Perm (Fin d)} {ε : Fin d → Bool}
    (hσ : ∀ p i, frame φ p i = if ε i then -p (σ i) else p (σ i)) {x₀ y₀ : Cell d}
    (h : φ '' cube x₀ = cube y₀) :
    ∃ t, IsChair t ∧ φ '' solid (notched (1 : Cell d)) = solid t := by
  -- `y` is the image of the cell `0`
  let y : Cell d := fun j => if ε (σ.symm j) then y₀ j + x₀ (σ.symm j) else y₀ j - x₀ (σ.symm j)
  have hcube : ∀ x : Cell d, φ '' cube x =
      cube fun j => if ε (σ.symm j) then y j - x (σ.symm j) else y j + x (σ.symm j) := by
    intro x
    rw [image_cube, frameCube_eq_axisCube hσ, cube_eq_axisCube] at h ⊢
    have h1 := axisCube_injective h
    refine congrArg axisCube (funext fun j => ?_)
    have h2 := congrFun h1 j
    simp only [y] at h2 ⊢
    split_ifs at h2 ⊢ <;> push_cast <;> linarith
  refine ⟨_, isChair_signed_image σ.symm (fun j => ε (σ.symm j)) y, ?_⟩
  simp only [solid, image_iUnion, hcube, biUnion_image]

private theorem solid_empty : solid (∅ : Set (Cell d)) = ∅ := by simp [solid]

private theorem isChairDissection_pieces {X : Set (Cell d)}
    (hX : ∀ p v : 𝔼, v ≠ 0 → ∃ s : ℝ, p + s • v ∉ solid X)
    {𝒟 : Set (Set 𝔼)} (h : IsChairDissection 𝒟 (solid X)) :
    ∀ T ∈ 𝒟, ∃ t, IsChair t ∧ T = solid t := by
  have h1 : ∀ T : Set 𝔼, ∃ φ : 𝔼 ≃ᵢ 𝔼, T ∈ 𝒟 → T = φ '' solid (notched (1 : Cell d)) := by
    intro T
    by_cases hT : T ∈ 𝒟
    · obtain ⟨φ, h⟩ := h.congruent T hT; exact ⟨φ, fun _ => h⟩
    · exact ⟨IsometryEquiv.refl _, fun h => absurd h hT⟩
  choose φ hφ using h1
  obtain ⟨h2, h3, h4⟩ := split_cubes (P := fun _ => notched (1 : Cell d)) h.interiors hφ
  intro T hT
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨notched 1, isChair_notched one_mem_block, ?_⟩
    have h0 : notched (1 : Cell 0) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hx.2 (Subsingleton.elim _ _)
    rw [hφ T hT, h0, solid_empty, image_empty]
  · have h0 : (0 : Cell d) ∈ notched (1 : Cell d) :=
      ⟨fun i => Or.inl rfl, fun h => by simpa using congrFun h ⟨0, hd⟩⟩
    obtain ⟨⟨σ, ε, hσ⟩, y, hy⟩ := lattice_cube h2 h3 (h4.trans h.cover) hX
      (A := frame (φ T)) (t := fun i => (0 : Cell d) i + frame (φ T) (φ T 0) i)
      ⟨T, hT, 0, h0, (image_cube _ _).symm⟩
    rw [← image_cube] at hy
    obtain ⟨t, ht, h5⟩ := exists_chair_of_cube hσ hy
    exact ⟨t, ht, (hφ T hT).trans h5⟩

/-- Pieces in arbitrary position are lattice chairs. Let `X` be a set of cells whose closed
region contains no complete straight line. The dissections of this region into congruent copies of
the closed unit chair, with rotations, reflections and real translations allowed, are exactly the
tilings of `X` by unit chairs. -/
private theorem isChairDissection_solid_iff {X : Set (Cell d)}
    (hX : ∀ p v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ s : ℝ, p + s • v ∉ solid X)
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    IsChairDissection 𝒟 (solid X) ↔ ∃ τ, IsTiling τ X ∧ 𝒟 = solid '' τ := by
  constructor
  · intro h
    have hp := isChairDissection_pieces hX h
    have him : 𝒟 = solid '' {t | IsChair t ∧ solid t ∈ 𝒟} := by
      ext T
      constructor
      · intro hT
        obtain ⟨t, ht, rfl⟩ := hp T hT
        exact ⟨t, ⟨ht, hT⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ht.2
    refine ⟨{t | IsChair t ∧ solid t ∈ 𝒟}, ⟨fun t ht => ht.1, ?_, ?_⟩, him⟩
    · intro t ht t' ht' hne
      exact disjoint_interior_solid.1 (h.interiors ht.2 ht'.2 (solid_injective.ne hne))
    · apply solid_injective
      rw [solid_sUnion, ← him, h.cover]
  · rintro ⟨τ, h, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ hne
      exact disjoint_interior_solid.2 (h.disjoint ht ht' fun e => hne (by rw [e]))
    · rw [← solid_sUnion, h.cover]
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, v, h1⟩ := exists_mirror_eq (h.chair t ht)
      exact ⟨mirrorIso s v, by rw [mirrorIso_image_solid, h1]⟩

/-- A region that is bounded on one side in every coordinate direction contains no line. -/
theorem exists_notMem_solid_of_halfBounded {X : Set (Cell d)}
    (hX : ∀ i, BddBelow ((fun z : Cell d => z i) '' X) ∨ BddAbove ((fun z : Cell d => z i) '' X))
    (p v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) : ∃ s : ℝ, p + s • v ∉ solid X := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (by ext i; exact h i)
  have hval : ∀ r : ℝ, (p + ((r - p i) / v i) • v) i = r := by
    intro r
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi]
    ring
  rcases hX i with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine ⟨((c - 1 : ℝ) - p i) / v i, fun h => ?_⟩
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 h
    have h1 := (hp i).1
    rw [hval] at h1
    have h2 : (c : ℝ) ≤ x i := by exact_mod_cast hc (mem_image_of_mem _ hx)
    linarith
  · refine ⟨((c + 2 : ℝ) - p i) / v i, fun h => ?_⟩
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 h
    have h1 := (hp i).2
    rw [hval] at h1
    have h2 : (x i : ℝ) ≤ c := by exact_mod_cast hc (mem_image_of_mem _ hx)
    linarith

/-- **Pieces in arbitrary position are lattice chairs.** Let `X` be a set of cells whose closed
region contains no complete straight line. The tilings of `X` by unit chairs correspond bijectively
to the dissections of the closed region of `X` into congruent copies of the closed unit chair, with
rotations, reflections and real translations allowed. -/
theorem bijOn_image_solid {X : Set (Cell d)}
    (hX : ∀ p v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ s : ℝ, p + s • v ∉ solid X) :
    BijOn (image solid) {τ | IsTiling τ X} {𝒟 | IsChairDissection 𝒟 (solid X)} := by
  refine ⟨fun τ h => (isChairDissection_solid_iff hX).2 ⟨τ, h, rfl⟩,
    (image_injective.2 solid_injective).injOn, fun 𝒟 h => ?_⟩
  obtain ⟨τ, h1, rfl⟩ := (isChairDissection_solid_iff hX).1 h
  exact ⟨τ, h1, rfl⟩

end Transfer

end D5.S3.Combinatorics.Polycubes.KeystoneDissection
