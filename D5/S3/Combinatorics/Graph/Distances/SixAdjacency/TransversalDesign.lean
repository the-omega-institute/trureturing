/- GID: D5/S3/Combinatorics/Graph/Distances/SixAdjacency/TransversalDesign
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/SixAdjacency/TransversalDesign
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A four-group transversal design. -/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A four-group transversal design -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.SixAdjacency.Packing

variable {R : Type*} [CommRing R]

def coord (p : R × R) (i : Fin 4) : R :=
  ![p.1, p.2, p.1 + p.2, p.1 + 2 * p.2] i

private theorem coord_injective_lt {u : R} (hu : 2 * u = 1)
    {i j : Fin 4} (hij : i < j) {p q : R × R}
    (hi : coord p i = coord q i) (hj : coord p j = coord q j) : p = q := by
  apply Prod.ext
  all_goals
    fin_cases i <;> fin_cases j <;> try exact (by decide : ¬ _ < _) hij |>.elim
    all_goals simp [coord] at hi hj ⊢
    all_goals first | assumption | linear_combination hi | linear_combination hj |
      linear_combination hi - hj | linear_combination hj - hi |
      linear_combination 2 * hi - hj | linear_combination hj - 2 * hi |
      linear_combination u * (hj - hi) - (p.2 - q.2) * hu

private theorem coord_surjective_lt {u : R} (hu : 2 * u = 1)
    {i j : Fin 4} (hij : i < j) (x y : R) : ∃ p : R × R, coord p i = x ∧ coord p j = y := by
  fin_cases i <;> fin_cases j <;> try exact (by decide : ¬ _ < _) hij |>.elim
  · exact ⟨(x, y), rfl, rfl⟩
  · refine ⟨(x, y - x), rfl, ?_⟩
    simp [coord]
  · refine ⟨(x, u * (y - x)), rfl, ?_⟩
    change x + 2 * (u * (y - x)) = y
    rw [← mul_assoc, hu, one_mul]
    ring
  · refine ⟨(y - x, x), rfl, ?_⟩
    simp [coord]
  · refine ⟨(y - 2 * x, x), rfl, ?_⟩
    simp [coord]
  · refine ⟨(2 * x - y, y - x), ?_, ?_⟩ <;> simp [coord] <;> ring

variable [DecidableEq R]

def block (p : R × R) : Finset (Fin 4 × R) :=
  Finset.univ.image (fun i => (i, coord p i))

private theorem mem_block_iff (p : R × R) (z : Fin 4 × R) :
    z ∈ block p ↔ coord p z.1 = z.2 := by
  rcases z with ⟨i, x⟩
  simp [block]

theorem card_block (p : R × R) : (block p).card = 4 := by
  rw [block, Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
  simp

theorem block_one_per_group (p : R × R) {x y : Fin 4 × R}
    (hx : x ∈ block p) (hy : y ∈ block p) (h : x.1 = y.1) : x = y := by
  apply Prod.ext h
  rw [← (mem_block_iff p x).mp hx, ← (mem_block_iff p y).mp hy, h]

theorem cross_pair_unique {u : R} (hu : 2 * u = 1) (x y : Fin 4 × R)
    (h : x.1 ≠ y.1) : ∃! p : R × R, x ∈ block p ∧ y ∈ block p := by
  simp only [mem_block_iff]
  rcases lt_or_gt_of_ne h with hlt | hlt
  · obtain ⟨p, hp, hq⟩ := coord_surjective_lt hu hlt x.2 y.2
    exact ⟨p, ⟨hp, hq⟩, fun q e =>
      coord_injective_lt hu hlt (e.1.trans hp.symm) (e.2.trans hq.symm)⟩
  · obtain ⟨p, hp, hq⟩ := coord_surjective_lt hu hlt y.2 x.2
    exact ⟨p, ⟨hq, hp⟩, fun q e =>
      coord_injective_lt hu hlt (e.2.trans hp.symm) (e.1.trans hq.symm)⟩

theorem block_eq_of_shared_pair {u : R} (hu : 2 * u = 1) {p q : R × R} {x y : Fin 4 × R}
    (hxy : x ≠ y) (hxp : x ∈ block p) (hyp : y ∈ block p)
    (hxq : x ∈ block q) (hyq : y ∈ block q) : p = q := by
  obtain ⟨r, _, hr⟩ := cross_pair_unique hu x y (fun e => hxy (block_one_per_group p hxp hyp e))
  exact (hr p ⟨hxp, hyp⟩).trans (hr q ⟨hxq, hyq⟩).symm

theorem two_mul_inv_zmod {m : ℕ} (hm : Odd m) : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := by
  apply ZMod.mul_inv_of_unit
  rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
  exact Nat.coprime_two_left.mpr hm

end D5.S3.Combinatorics.Graph.Distances.SixAdjacency.Packing
