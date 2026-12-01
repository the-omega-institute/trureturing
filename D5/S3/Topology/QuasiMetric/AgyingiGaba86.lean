/- GID: D5/S3/Topology/QuasiMetric/AgyingiGaba86
   generality: I
   mirror-B: D5/B/S3/Topology/QuasiMetric/AgyingiGaba86
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Topology/QuasiMetric/AgyingiGaba86.Converse; result=D5/S3/Topology/QuasiMetric/AgyingiGaba86.problem8_6_converse_false; claim=D5/S3/Topology/QuasiMetric/AgyingiGaba86.Converse
   digest: Coordinate swap refutes the fixed-set admissibility converse. -/

import D5.S3.Topology.QuasiMetric.AgyingiGaba82
import Mathlib.Logic.Equiv.Fin.Basic

/-! The converse in Agyingi–Gaba, arXiv:2611.32417v1, Problem 8.6. -/

noncomputable section

universe u v w

namespace D5.S3.Topology.QuasiMetric.AgyingiGaba86

private def BoundedT0 {X : Type u} (dist : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ dist x y) ∧
  (∀ x, dist x x = 0) ∧
  (∀ x y z, dist x z ≤ dist x y + dist y z) ∧
  (∀ x y, dist x y = 0 → dist y x = 0 → x = y) ∧
  ∃ bound : ℝ, ∀ x y, dist x y ≤ bound

private def DoubleBall {X : Type u} (dist : X → X → ℝ) (c : X) (r s : ℝ) : Set X :=
  {z | dist c z ≤ r ∧ dist z c ≤ s}

private def QHyperconvex {X : Type u} (dist : X → X → ℝ) : Prop :=
  ∀ (J : Type v) (c : J → X) (r s : J → ℝ),
    (∀ j, 0 ≤ r j) → (∀ j, 0 ≤ s j) → (∀ j k, dist (c j) (c k) ≤ r j + s k) →
    ∃ z : X, ∀ j, z ∈ DoubleBall dist (c j) (r j) (s j)

private def QAdmissible {X : Type u} (dist : X → X → ℝ) (S : Set X) : Prop :=
  ∃ (J : Type w) (c : J → X) (r s : J → ℝ),
    (∀ j, 0 ≤ r j) ∧ (∀ j, 0 ≤ s j) ∧ S = ⋂ j, DoubleBall dist (c j) (r j) (s j)

private def CompleteAmbientSublattice {X : Type u} [CompleteLattice X] (S : Set X) : Prop :=
  ∀ A : Set X, A ⊆ S → sSup A ∈ S ∧ sInf A ∈ S

private def Fixed {X : Type u} (f : X → X) : Set X := {x | f x = x}

def Converse : Prop :=
  ∀ (X : Type u) [CompleteLattice X] (dist : X → X → ℝ),
    BoundedT0 dist → (∀ x y, dist x y = 0 ↔ x ≤ y) → QHyperconvex.{u, v} dist →
    ∀ f : X → X, (∀ x y, dist (f x) (f y) ≤ dist x y) →
      CompleteAmbientSublattice (Fixed f) → QAdmissible.{u, w} dist (Fixed f)

open D5.S3.Topology.QuasiMetric.AgyingiGaba82 (UnitI Index Cube d problem8_2)

local instance : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

private abbrev Square := UnitI × UnitI

private abbrev Two := Index (2 : Ordinal.{0})

private def coordinates : Two ≃ Fin 2 := by
  have h : Ordinal.type ((· < ·) : Fin 2 → Fin 2 → Prop) = (2 : Ordinal.{0}) :=
    Ordinal.type_fin 2
  change Index (2 : Ordinal.{0}) ≃ Fin 2
  rw [← h]
  exact (Ordinal.enum ((· < ·) : Fin 2 → Fin 2 → Prop)).toEquiv

private def encode : Square ≃ Cube Two :=
  (finTwoArrowEquiv UnitI).symm.trans (Equiv.arrowCongr coordinates.symm (Equiv.refl _))

private def intervalDist (a b : UnitI) : ℝ := max ((a : ℝ) - (b : ℝ)) 0

private def squareDist (x y : Square) : ℝ :=
  max (intervalDist x.1 y.1) (intervalDist x.2 y.2)

private theorem encode_at (x : Square) (i : Fin 2) :
    encode x (coordinates.symm i) = ![x.1, x.2] i := by
  change (finTwoArrowEquiv UnitI).symm x (coordinates (coordinates.symm i)) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The imported supremum metric is exactly the paper's two-coordinate maximum. -/
private theorem squareDist_eq_cube (x y : Square) : squareDist x y = d (encode x) (encode y) := by
  let a := intervalDist x.1 y.1
  let b := intervalDist x.2 y.2
  let f := fun i : Two => intervalDist (encode x i) (encode y i)
  have h₀ : f (coordinates.symm 0) = a := by simp [f, a, encode_at]
  have h₁ : f (coordinates.symm 1) = b := by simp [f, b, encode_at]
  have hvalues : ∀ i, f i ≤ max a b := by
    apply (coordinates.symm.surjective.forall (p := fun i => f i ≤ max a b)).mpr
    exact Fin.forall_fin_two.mpr ⟨h₀.le.trans (le_max_left _ _), h₁.le.trans (le_max_right _ _)⟩
  have upper : ∀ t ∈ insert 0 (Set.range f), t ≤ max a b := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · obtain ⟨i, rfl⟩ := ht
      exact hvalues i
  change max a b = sSup (insert 0 (Set.range f))
  apply le_antisymm
  · rw [max_le_iff, ← h₀, ← h₁]
    exact ⟨le_csSup ⟨_, upper⟩ (Set.mem_insert_of_mem _ (Set.mem_range_self _)),
      le_csSup ⟨_, upper⟩ (Set.mem_insert_of_mem _ (Set.mem_range_self _))⟩
  · exact csSup_le ⟨0, Set.mem_insert _ _⟩ upper

private theorem encode_le_iff (x y : Square) : encode x ≤ encode y ↔ x ≤ y := by
  change (∀ i, encode x i ≤ encode y i) ↔ x.1 ≤ y.1 ∧ x.2 ≤ y.2
  rw [coordinates.symm.surjective.forall (p := fun i => encode x i ≤ encode y i)]
  simp [Fin.forall_fin_two, encode_at]

private theorem squareBoundedT0 : BoundedT0 squareDist := by
  rcases problem8_2.{0, 0} 2 with ⟨bounds, refl, triangle, sep, _⟩
  refine ⟨?_, ?_, ?_, ?_, 1, ?_⟩
  · intro x y
    exact (squareDist_eq_cube x y).symm ▸ (bounds (encode x) (encode y)).1
  · intro x
    rw [squareDist_eq_cube]
    exact refl (encode x)
  · intro x y z
    simpa only [squareDist_eq_cube] using triangle (encode x) (encode y) (encode z)
  · intro x y hxy hyx
    apply encode.injective
    exact sep _ _ ((squareDist_eq_cube x y) ▸ hxy) ((squareDist_eq_cube y x) ▸ hyx)
  · intro x y
    rw [squareDist_eq_cube]
    exact (bounds (encode x) (encode y)).2.1

private theorem squareSpecialization (x y : Square) : squareDist x y = 0 ↔ x ≤ y := by
  rw [squareDist_eq_cube, ((problem8_2.{0, 0} 2).1 (encode x) (encode y)).2.2]
  exact encode_le_iff x y

private theorem squareQHyperconvex : QHyperconvex.{0, v} squareDist := by
  intro J c r s hr hs h
  have hcube j k : d (encode (c j)) (encode (c k)) ≤ r j + s k := by
    simpa only [← squareDist_eq_cube] using h j k
  obtain ⟨z, hz⟩ := (problem8_2.{0, v} 2).2.2.2.2.1 J (encode ∘ c) r s hr hs hcube
  refine ⟨encode.symm z, fun j => ?_⟩
  simpa only [DoubleBall, Set.mem_ofPred_eq, squareDist_eq_cube, Equiv.apply_symm_apply,
    Function.comp_apply] using hz j

private theorem swapIsometry (x y : Square) : squareDist x.swap y.swap = squareDist x y :=
  max_comm _ _

private def Diagonal : Set Square := {x | x.1 = x.2}

private theorem fixedSwap : Fixed (Prod.swap : Square → Square) = Diagonal := by
  ext x
  change x.swap = x ↔ x.1 = x.2
  exact ⟨fun h => (congrArg Prod.fst h).symm, fun h => Prod.ext h.symm h⟩

private theorem diagonalComplete : CompleteAmbientSublattice Diagonal := by
  intro A hA
  have projections : Prod.fst '' A = Prod.snd '' A := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hA hx : x.1 = x.2).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hA hx : x.1 = x.2)⟩
  constructor
  · change (sSup A).1 = (sSup A).2
    rw [Prod.fst_sSup, Prod.snd_sSup, projections]
  · change (sInf A).1 = (sInf A).2
    rw [Prod.fst_sInf, Prod.snd_sInf, projections]

private theorem doubleBall_eq_univ_of_corners (c : Square) (r s : ℝ)
    (hbot : ⊥ ∈ DoubleBall squareDist c r s)
    (htop : ⊤ ∈ DoubleBall squareDist c r s) :
    DoubleBall squareDist c r s = Set.univ := by
  ext z
  have hb := (squareSpecialization ⊥ z).2 bot_le
  have ht := (squareSpecialization z ⊤).2 le_top
  have triangle := squareBoundedT0.2.2.1
  refine ⟨fun _ => Set.mem_univ _, fun _ => ⟨?_, ?_⟩⟩
  · calc
      squareDist c z ≤ squareDist c ⊥ + squareDist ⊥ z := triangle _ _ _
      _ = squareDist c ⊥ := by rw [hb, add_zero]
      _ ≤ r := hbot.1
  · calc
      squareDist z c ≤ squareDist z ⊤ + squareDist ⊤ c := triangle _ _ _
      _ = squareDist ⊤ c := by rw [ht, zero_add]
      _ ≤ s := htop.2

private def offDiagonal : Square := ((⊥ : UnitI), (⊤ : UnitI))

private theorem offDiagonal_not_mem : offDiagonal ∉ Diagonal := by
  intro h
  exact zero_ne_one (congrArg (fun x : UnitI => (x : ℝ)) (show (⊥ : UnitI) = ⊤ from h))

private theorem diagonalNotAdmissible : ¬ QAdmissible.{0, w} squareDist Diagonal := by
  rintro ⟨J, c, r, s, _, _, hEq⟩
  have hbot : (⊥ : Square) ∈ Diagonal := rfl
  have htop : (⊤ : Square) ∈ Diagonal := rfl
  rw [hEq, Set.mem_iInter] at hbot htop
  apply offDiagonal_not_mem
  rw [hEq, Set.mem_iInter]
  intro j
  rw [doubleBall_eq_univ_of_corners _ _ _ (hbot j) (htop j)]
  exact Set.mem_univ _

/-- The literal negation at every carrier and indexing universe. -/
theorem problem8_6_converse_false : ¬ Converse.{u, v, w} := by
  intro converse
  let dist : ULift.{u} Square → ULift.{u} Square → ℝ :=
    fun x y => squareDist x.down y.down
  let swap : ULift.{u} Square → ULift.{u} Square := fun x => ⟨x.down.swap⟩
  have boundedT0 : BoundedT0 dist := by
    rcases squareBoundedT0 with ⟨nonneg, refl, triangle, sep, bound, hb⟩
    exact ⟨fun x y => nonneg x.down y.down, fun x => refl x.down,
      fun x y z => triangle x.down y.down z.down,
      fun x y hxy hyx => ULift.down_injective (sep x.down y.down hxy hyx),
      bound, fun x y => hb x.down y.down⟩
  have specialization (x y : ULift.{u} Square) : dist x y = 0 ↔ x ≤ y :=
    squareSpecialization x.down y.down
  have hyperconvex : QHyperconvex.{u, v} dist := by
    intro J c r s hr hs h
    obtain ⟨z, hz⟩ := squareQHyperconvex J (fun j => (c j).down) r s hr hs h
    exact ⟨⟨z⟩, hz⟩
  have fixed_iff (x : ULift.{u} Square) : x ∈ Fixed swap ↔ x.down ∈ Diagonal := by
    rw [← fixedSwap]
    exact ⟨congrArg ULift.down, fun h => ULift.down_injective h⟩
  have complete : CompleteAmbientSublattice (Fixed swap) := by
    intro A hA
    have h := diagonalComplete (ULift.up ⁻¹' A)
      (fun x hx => (fixed_iff (ULift.up x)).mp (hA hx))
    exact ⟨(fixed_iff _).mpr (ULift.down_sSup A ▸ h.1),
      (fixed_iff _).mpr (ULift.down_sInf A ▸ h.2)⟩
  have admissible := converse (ULift.{u} Square) dist boundedT0 specialization hyperconvex
    swap (fun x y => (swapIsometry x.down y.down).le) complete
  obtain ⟨J, c, r, s, hr, hs, hEq⟩ := admissible
  apply diagonalNotAdmissible.{w}
  refine ⟨J, fun j => (c j).down, r, s, hr, hs, ?_⟩
  ext z
  rw [← fixed_iff (ULift.up z), hEq, Set.mem_iInter, Set.mem_iInter]
  rfl

end D5.S3.Topology.QuasiMetric.AgyingiGaba86
