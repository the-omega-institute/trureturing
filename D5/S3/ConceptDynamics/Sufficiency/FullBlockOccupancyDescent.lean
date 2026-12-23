/- GID: D5/S3/ConceptDynamics/Sufficiency/FullBlockOccupancyDescent
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/FullBlockOccupancyDescent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Descended linear rows avoid the target or copy one block while fixing it. -/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Pi

/-! Exact descent through the Boolean test of equality to a fixed nonzero block.
The all-ones target specializes this readout to universal octant occupancy. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Sufficiency.FullBlockOccupancyDescent

local notation "Block[" m "]" => (Fin m → ZMod 2)
variable {I : Type*} {m : ℕ}

/-- The full-occupancy bit of each block relative to the target vector. -/
def targetOccupancy (a : Block[m]) (x : I → Block[m]) : I → Bool :=
  fun i => decide (x i = a)

private theorem targetOccupancy_true_iff (a : Block[m]) (x : I → Block[m]) (i : I) :
    targetOccupancy a x i = true ↔ x i = a := by
  simp [targetOccupancy]

private theorem targetOccupancy_congr {a : Block[m]} {x y : I → Block[m]}
    (h : ∀ i, x i = a ↔ y i = a) : targetOccupancy a x = targetOccupancy a y := by
  funext i
  by_cases hx : x i = a
  · simp [targetOccupancy, hx, (h i).1 hx]
  · simp [targetOccupancy, hx, mt (h i).2 hx]

private theorem avoid_target_twice (hm : 2 ≤ m) (a d : Block[m]) :
    ∃ v : Block[m], v ≠ a ∧ v + d ≠ a := by
  let p : Fin m := ⟨0, by omega⟩
  let q : Fin m := ⟨1, by omega⟩
  have hpq : q ≠ p := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  let v : Block[m] := fun r => if r = p then a r + 1 else a r - d r + 1
  have hp : v p = a p + 1 := by simp [v]
  have hq : (v + d) q = a q + 1 := by
    change v q + d q = a q + 1
    rw [show v q = a q - d q + 1 by simp [v, hpq]]
    rw [add_right_comm, sub_add_cancel]
  refine ⟨v, ?_, ?_⟩
  · intro h
    have he : a p + 1 = a p := hp.symm.trans (congrFun h p)
    exact one_ne_zero (add_left_cancel (he.trans (add_zero _).symm))
  · intro h
    have he : a q + 1 = a q := hq.symm.trans (congrFun h q)
    exact one_ne_zero (add_left_cancel (he.trans (add_zero _).symm))

/-- Reaching the target on a fiber with a non-full input forces that block's
linear restriction to vanish. -/
private theorem restriction_zero_at_nonfull [DecidableEq I] (hm : 2 ≤ m)
    (a : Block[m]) (R : (I → Block[m]) →ₗ[ZMod 2] Block[m])
    (fiber : ∀ {x y}, targetOccupancy a x = targetOccupancy a y → R x = a → R y = a)
    (x : I → Block[m]) (hx : R x = a) (i : I) (hi : x i ≠ a) :
    R.comp (LinearMap.single (ZMod 2) (fun _ : I => Block[m]) i) = 0 := by
  apply LinearMap.ext
  intro d
  change R (Pi.single i d) = 0
  obtain ⟨v, hv, hvd⟩ := avoid_target_twice hm a d
  let y : I → Block[m] := Function.update x i v
  let z : I → Block[m] := y + Pi.single i d
  have hy : targetOccupancy a x = targetOccupancy a y := by
    apply targetOccupancy_congr
    intro j
    by_cases hj : j = i
    · subst j
      simp [y, hi, hv]
    · simp [y, Function.update_of_ne hj]
  have hz : targetOccupancy a x = targetOccupancy a z := by
    apply targetOccupancy_congr
    intro j
    by_cases hj : j = i
    · subst j
      simp [z, y, hi, hvd]
    · simp [z, y, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have hRy := fiber hy hx
  have hRz := fiber hz hx
  change R (y + Pi.single i d) = a at hRz
  rw [map_add, hRy] at hRz
  exact add_left_cancel (hRz.trans (add_zero a).symm)

/-- A linear endomorphism descends through testing equality to a fixed nonzero
block exactly when each row avoids that target or is an invertible copy of one
input block fixing the target. The all-ones vector gives universal occupancy. -/
theorem descends_iff_avoids_target_or_invertible_copy [Finite I]
    (hm : 2 ≤ m) (a : Block[m]) (ha : a ≠ 0)
    (T : (I → Block[m]) →ₗ[ZMod 2] (I → Block[m])) :
    (∃ g : (I → Bool) → (I → Bool), targetOccupancy a ∘ T = g ∘ targetOccupancy a) ↔
      ∀ j, (∀ x, T x j ≠ a) ∨
        ∃ (i : I) (L : Block[m] ≃ₗ[ZMod 2] Block[m]), L a = a ∧ ∀ x, T x j = L (x i) := by
  classical
  rw [← Function.factorsThrough_iff]
  constructor
  · intro h j
    let R : (I → Block[m]) →ₗ[ZMod 2] Block[m] := (LinearMap.proj j).comp T
    let A (i : I) := R.comp (LinearMap.single (ZMod 2) (fun _ : I => Block[m]) i)
    have fiber {x y : I → Block[m]} (hxy : targetOccupancy a x = targetOccupancy a y)
        (hx : R x = a) : R y = a := by
      have heq : targetOccupancy a (T x) j = targetOccupancy a (T y) j := congrFun (h hxy) j
      exact (targetOccupancy_true_iff a (T y) j).1
        (heq.symm.trans ((targetOccupancy_true_iff a (T x) j).2 hx))
    by_cases havoid : ∀ x, R x ≠ a
    · exact Or.inl havoid
    · push Not at havoid
      obtain ⟨x, hx⟩ := havoid
      have hfull {y : I → Block[m]} (hy : R y = a) {i : I} (hi : A i ≠ 0) : y i = a := by
        by_contra hne
        exact hi (restriction_zero_at_nonfull hm a R fiber y hy i hne)
      have hbij (i : I) (hi : A i ≠ 0) : Function.Bijective (A i) := by
        have hkernel (d : Block[m]) (hd : A i d = 0) : d = 0 := by
          let y := x + Pi.single i d
          have hy : R y = a := by
            change R (x + Pi.single i d) = a
            rw [map_add, hx, show R (Pi.single i d) = 0 from hd, add_zero]
          have hcoord := hfull hy hi
          change x i + (Pi.single i d : I → Block[m]) i = a at hcoord
          rw [Pi.single_eq_same, hfull hx hi] at hcoord
          exact add_left_cancel (hcoord.trans (add_zero a).symm)
        have hinj : Function.Injective (A i) := by
          intro u v huv
          exact sub_eq_zero.mp (hkernel (u - v) (by rw [map_sub, huv, sub_self]))
        exact ⟨hinj, Finite.surjective_of_injective hinj⟩
      have hactive : ∃ i, A i ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hzero : R = 0 := by
          apply LinearMap.pi_ext
          intro i d
          change A i d = 0
          rw [hnone i, LinearMap.zero_apply]
        exact ha (by simpa [hzero] using hx.symm)
      obtain ⟨i, hi⟩ := hactive
      have hother (k : I) (hik : i ≠ k) : A k = 0 := by
        by_contra hk
        obtain ⟨e, he⟩ := (hbij k hk).2 (-(A i a))
        let y := x + Pi.single i a + Pi.single k e
        have hy : R y = a := by
          change R (x + Pi.single i a + Pi.single k e) = a
          rw [map_add, map_add, hx, show R (Pi.single i a) = A i a from rfl,
            show R (Pi.single k e) = A k e from rfl, he, add_assoc, add_neg_cancel, add_zero]
        have hcoord := hfull hy hi
        change x i + (Pi.single i a : I → Block[m]) i +
          (Pi.single k e : I → Block[m]) i = a at hcoord
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hik, add_zero, hfull hx hi] at hcoord
        exact ha (add_left_cancel (hcoord.trans (add_zero a).symm))
      let L := LinearEquiv.ofBijective (A i) (hbij i hi)
      have hrow : R = L.toLinearMap.comp (LinearMap.proj i) := by
        apply LinearMap.pi_ext
        intro k d
        change A k d = L ((Pi.single k d : I → Block[m]) i)
        by_cases hik : i = k
        · subst k
          rw [Pi.single_eq_same]
          rfl
        · rw [hother k hik, Pi.single_eq_of_ne hik, LinearMap.zero_apply, map_zero]
      have hrow_apply (z : I → Block[m]) : T z j = L (z i) := LinearMap.congr_fun hrow z
      have hfix : L a = a := by
        calc
          L a = L (x i) := congrArg L (hfull hx hi).symm
          _ = T x j := (hrow_apply x).symm
          _ = a := hx
      exact Or.inr ⟨i, L, hfix, hrow_apply⟩
  · intro h x y hxy
    apply targetOccupancy_congr
    intro j
    rcases h j with hz | ⟨i, L, hfix, hL⟩
    · simp [hz]
    · have hsource : x i = a ↔ y i = a := by
        rw [← targetOccupancy_true_iff a x i, ← targetOccupancy_true_iff a y i, hxy]
      have eq_target (z : I → Block[m]) : L (z i) = a ↔ z i = a := by
        constructor
        · intro hz
          exact L.injective (hz.trans hfix.symm)
        · rintro hz
          rw [hz, hfix]
      rw [hL x, hL y, eq_target x, eq_target y]
      exact hsource

#print axioms descends_iff_avoids_target_or_invertible_copy

end D5.S3.ConceptDynamics.Sufficiency.FullBlockOccupancyDescent
