/- GID: D5/S3/Combinatorics/Graph/SeymourSharpness/Attainment
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SeymourSharpness/Attainment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every positive uniform deficit and natural root distance are exactly attained. -/

module

public import OmegaMath.Combinatorics.Graph.SeymourSharpness.Neighborhoods
public import Mathlib.Data.Finset.Max

/-!
# Exact attainment of the deficit-weighted hereditary radius

Level i has c*(n+1-i) vertices, for 0 <= i <= n. All edges go
from one level to the next. Every nonsink has deficit exactly c;
the sinks are precisely the good vertices. A greatest-level member of
any induced subset is an internal sink. Walk length equals level gain.
This is an elementary sharpness construction, with no novelty claim.
-/

@[expose] public section
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment

open Omega.Combinatorics.Graph.SeymourSharpness

private abbrev Vertex (c n : ℕ) := (i : Fin (n + 1)) × Fin (c * (n + 1 - i.val))

private def edge {c n : ℕ} (x y : Vertex c n) : Prop := y.1.val = x.1.val + 1

private theorem level_card (c n t : ℕ) :
    Nat.card {y : Vertex c n // y.1.val = t} = c * (n + 1 - t) := by
  classical
  by_cases ht : t < n + 1
  · let j : Fin (n + 1) := ⟨t, ht⟩
    have he : ∀ y : Vertex c n, y.1.val = t ↔ y.1 = j := by
      intro y
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight he),
      Nat.card_congr (Equiv.sigmaSubtype j)]
    simp [j]
  · haveI : IsEmpty {y : Vertex c n // y.1.val = t} := by
      refine ⟨fun y => ?_⟩
      have hy := y.1.1.isLt
      rw [y.2] at hy
      exact ht hy
    rw [Nat.card_of_isEmpty]
    have : n + 1 - t = 0 := by omega
    simp [this]

private theorem second_iff {c n : ℕ} (hc : 0 < c) (x z : Vertex c n) :
    ExactSecond edge x z ↔ z.1.val = x.1.val + 2 := by
  constructor
  · rintro ⟨_, _, y, hxy, hyz⟩
    change y.1.val = x.1.val + 1 at hxy
    change z.1.val = y.1.val + 1 at hyz
    omega
  · intro hz
    have hi : x.1.val + 1 < n + 1 := by have := z.1.isLt; omega
    have hp : 0 < c * (n + 1 - (x.1.val + 1)) := Nat.mul_pos hc (by omega)
    let y : Vertex c n := ⟨⟨x.1.val + 1, hi⟩, ⟨0, hp⟩⟩
    refine ⟨?_, ?_, y, rfl, ?_⟩
    · intro h
      have := congrArg (fun a : Vertex c n => a.1.val) h
      omega
    · change ¬ z.1.val = x.1.val + 1
      omega
    · change z.1.val = x.1.val + 1 + 1
      omega

private theorem degrees {c n : ℕ} (hc : 0 < c) (x : Vertex c n) :
    outDegree edge x = c * (n - x.1.val) ∧
    secondDegree edge x = c * (n - (x.1.val + 1)) := by
  constructor
  · change Nat.card {y : Vertex c n // y.1.val = x.1.val + 1} = _
    rw [level_card]
    congr 1
    omega
  · unfold secondDegree
    rw [Nat.card_congr (Equiv.subtypeEquivRight (second_iff hc x)), level_card]
    congr 1
    omega

private theorem good_iff {c n : ℕ} (hc : 0 < c) (x : Vertex c n) :
    Good edge x ↔ x.1.val = n := by
  have hd := degrees hc x
  have hx := x.1.isLt
  unfold Good
  rw [hd.1, hd.2]
  by_cases h : x.1.val = n
  · simp [h]
  · have he : n - x.1.val = (n - (x.1.val + 1)) + 1 := by omega
    rw [he, Nat.mul_add, Nat.mul_one]
    omega

private theorem walk_level {c n k : ℕ} {x y : Vertex c n}
    (h : Walk edge k x y) : y.1.val = x.1.val + k := by
  induction h with
  | nil x => simp
  | @cons k x y z hxy hyz ih =>
    change y.1.val = x.1.val + 1 at hxy
    omega

private theorem walk_exists {c n : ℕ} (hc : 0 < c) (k : ℕ) (x : Vertex c n)
    (hk : x.1.val + k ≤ n) :
    ∃ y : Vertex c n, Walk edge k x y := by
  induction k generalizing x with
  | zero => exact ⟨x, Walk.nil x⟩
  | succ k ih =>
    have hi : x.1.val + 1 < n + 1 := by omega
    have hp : 0 < c * (n + 1 - (x.1.val + 1)) := Nat.mul_pos hc (by omega)
    let y : Vertex c n := ⟨⟨x.1.val + 1, hi⟩, ⟨0, hp⟩⟩
    obtain ⟨z, hz⟩ := ih y (by dsimp [y]; omega)
    exact ⟨z, Walk.cons (show edge x y from rfl) hz⟩

/-- One actual finite oriented graph attains every positive uniform deficit
and every natural distance, with hereditary internally computed goodness. -/
theorem exists_attainment (c n : ℕ) (hc : 0 < c) :
    ∃ (N : ℕ), 0 < N ∧ ∃ (R : Fin N → Fin N → Prop) (v : Fin N),
      (∀ ⦃x y⦄, R x y → ¬ R y x) ∧
      (∀ S : Set (Fin N), S.Nonempty →
        ∃ x : S, Good (fun a b : S => R a.1 b.1) x) ∧
      (∀ x, ¬ Good R x → secondDegree R x + c = outDegree R x) ∧
      outDegree R v = c * n ∧
      (∃ w, Good R w ∧ Walk R n v w) ∧
      (∀ w, Good R w → ∀ k, Walk R k v w → n ≤ k) := by
  classical
  let V := Vertex c n
  let root : V := ⟨⟨0, by omega⟩, ⟨0, Nat.mul_pos hc (by omega)⟩⟩
  let N := Fintype.card V
  let e : V ≃ Fin N := Fintype.equivFin V
  let R : Fin N → Fin N → Prop := fun x y => edge (e.symm x) (e.symm y)
  have hd (x : Fin N) : outDegree R x = outDegree edge (e.symm x) :=
    Nat.card_congr (e.symm.subtypeEquiv (fun _ => Iff.rfl))
  have he (x z : Fin N) : ExactSecond R x z ↔ ExactSecond edge (e.symm x) (e.symm z) := by
    constructor
    · rintro ⟨hne, hnadj, y, hxy, hyz⟩
      exact ⟨fun h => hne (e.symm.injective h), hnadj, e.symm y, hxy, hyz⟩
    · rintro ⟨hne, hnadj, y, hxy, hyz⟩
      refine ⟨fun h => hne (congrArg e.symm h), hnadj, e y, ?_, ?_⟩
      · simpa only [R, e.symm_apply_apply] using hxy
      · simpa only [R, e.symm_apply_apply] using hyz
  have hs (x : Fin N) : secondDegree R x = secondDegree edge (e.symm x) :=
    Nat.card_congr (e.symm.subtypeEquiv (he x))
  have hg (x : Fin N) : Good R x ↔ (e.symm x).1.val = n := by
    unfold Good
    rw [hd, hs]
    exact good_iff hc _
  have hn : 0 < N := by
    letI : Nonempty V := ⟨root⟩
    exact Fintype.card_pos
  refine ⟨N, hn, R, e root, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hyx
    change (e.symm y).1.val = (e.symm x).1.val + 1 at hxy
    change (e.symm x).1.val = (e.symm y).1.val + 1 at hyx
    omega
  · intro S hS
    letI : Nonempty S := hS.to_subtype
    obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset S)
      (fun z : S => (e.symm z.1).1.val) (by simp)
    haveI : IsEmpty {y : S // R x.1 y.1} := by
      refine ⟨fun y => ?_⟩
      have hm := hx y.1 (Finset.mem_univ _)
      have hy := y.2
      change (e.symm y.1.1).1.val = (e.symm x.1).1.val + 1 at hy
      omega
    refine ⟨x, ?_⟩
    change Nat.card {y : S // R x.1 y.1} ≤ _
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  · intro x hx
    have hb : (e.symm x).1.val ≠ n := fun h => hx ((hg x).mpr h)
    have ht := (e.symm x).1.isLt
    rw [hd, hs, (degrees hc _).1, (degrees hc _).2]
    have hsub : n - (e.symm x).1.val = (n - ((e.symm x).1.val + 1)) + 1 := by omega
    rw [hsub, Nat.mul_add, Nat.mul_one]
  · rw [hd]
    simp only [e.symm_apply_apply]
    simpa [root] using (degrees hc root).1
  · obtain ⟨w, hw⟩ := walk_exists hc n root (by simp [root])
    refine ⟨e w, (hg _).mpr ?_, ?_⟩
    · simpa [root] using walk_level hw
    · have hm := walk_map e (S := R) (fun _ _ h => by
        simpa only [R, e.symm_apply_apply] using h) hw
      exact hm
  · intro w hw k hwalk
    have hl := walk_level (walk_map e.symm (fun _ _ h => h) hwalk)
    have hgood := (hg w).mp hw
    simp only [e.symm_apply_apply] at hl
    change (e.symm w).1.val = root.1.val + k at hl
    dsimp [root] at hl
    omega

end D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment
