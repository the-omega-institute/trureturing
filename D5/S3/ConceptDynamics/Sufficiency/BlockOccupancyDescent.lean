/- GID: D5/S3/ConceptDynamics/Sufficiency/BlockOccupancyDescent
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/BlockOccupancyDescent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Linear descent through block occupancy permits only zero rows and invertible copies. -/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Pi

/-! A linear row acting on binary blocks can respect the occupied-or-empty
readout only if it vanishes or reads one block through a linear equivalence. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Sufficiency.BlockOccupancyDescent

local notation "Block[" m "]" => (Fin m → ZMod 2)

variable {I : Type*} {m : ℕ}

/-- An occupied block has at least one nonzero coordinate. -/
def occupancy (x : I → Block[m]) : I → Bool := fun i => decide (x i ≠ 0)

private theorem occupancy_false_iff (x : I → Block[m]) (i : I) :
    occupancy x i = false ↔ x i = 0 := by
  simp [occupancy]

private theorem occupancy_congr {x y : I → Block[m]}
    (h : ∀ i, x i = 0 ↔ y i = 0) : occupancy x = occupancy y := by
  funext i
  by_cases hx : x i = 0
  · simp [occupancy, hx, (h i).1 hx]
  · simp [occupancy, hx, mt (h i).2 hx]

private theorem restriction_zero_or_bijective [DecidableEq I]
    (row : (I → Block[m]) →ₗ[ZMod 2] Block[m])
    (fiber : ∀ {x y}, occupancy x = occupancy y → (row x = 0 ↔ row y = 0))
    (i : I) :
    let restriction := row.comp (LinearMap.single (ZMod 2) (fun _ : I => Block[m]) i)
    restriction = 0 ∨ Function.Bijective restriction := by
  intro restriction
  by_cases hzero : restriction = 0
  · exact Or.inl hzero
  · right
    have hkernel : ∀ u, restriction u = 0 → u = 0 := by
      intro u hu
      by_contra hne
      apply hzero
      apply LinearMap.ext
      intro v
      funext coordinate
      change row (Pi.single i v) coordinate = 0
      by_cases hv : v = 0
      · simp [hv]
      · have same : occupancy (Pi.single i u) = occupancy (Pi.single i v) := by
          apply occupancy_congr
          intro j
          by_cases hji : j = i
          · subst j
            simp [hne, hv]
          · simp [Pi.single_eq_of_ne hji]
        have hrow := (fiber same).1 hu
        simp [hrow]
    have hinj : Function.Injective restriction := by
      intro u v huv
      exact sub_eq_zero.mp (hkernel (u - v) (by rw [map_sub, huv, sub_self]))
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩

private theorem nonzero_blocks (hm : 2 ≤ m) :
    ∃ a b : Block[m], a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  let p : Fin m := ⟨0, by omega⟩
  let q : Fin m := ⟨1, by omega⟩
  have hpq : p ≠ q := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  refine ⟨Pi.single p 1, Pi.single q 1, ?_, ?_, ?_⟩
  · intro h
    simpa using congrFun h p
  · intro h
    simpa using congrFun h q
  · intro h
    simpa [Pi.single_eq_of_ne hpq] using congrFun h p

/-- Two surjective restrictions let one occupancy fiber contain both a cancellation
and a nonzero output in the same row. -/
private theorem two_surjective_restrictions [DecidableEq I] (hm : 2 ≤ m)
    (row : (I → Block[m]) →ₗ[ZMod 2] Block[m]) {i k : I} (hik : i ≠ k)
    (hi : Function.Surjective fun u => row (Pi.single i u))
    (hk : Function.Surjective fun v => row (Pi.single k v)) :
    ∃ x y, occupancy x = occupancy y ∧ row x = 0 ∧ row y ≠ 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := nonzero_blocks hm
  obtain ⟨u, hu⟩ := hi a
  obtain ⟨v, hv⟩ := hk (-a)
  obtain ⟨w, hw⟩ := hk (-b)
  change row (Pi.single i u) = a at hu
  change row (Pi.single k v) = -a at hv
  change row (Pi.single k w) = -b at hw
  have hu_ne : u ≠ 0 := by rintro rfl; exact ha (by simpa using hu.symm)
  have hv_ne : v ≠ 0 := by rintro rfl; exact ha (by simpa using hv.symm)
  have hw_ne : w ≠ 0 := by rintro rfl; exact hb (by simpa using hw.symm)
  refine ⟨Pi.single i u + Pi.single k v, Pi.single i u + Pi.single k w, ?_, ?_, ?_⟩
  · apply occupancy_congr
    intro j
    by_cases hji : j = i
    · subst j
      simp [Pi.single_eq_of_ne hik]
    by_cases hjk : j = k
    · subst j
      simp [Pi.single_eq_of_ne hik.symm, hv_ne, hw_ne]
    · simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hjk]
  · rw [map_add, hu, hv, add_neg_cancel]
  · rw [map_add, hu, hw, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr hab

/-- A linear update descends through the existential occupancy readout precisely
when each output row vanishes or applies an invertible map to a single input block. -/
theorem descends_iff_zero_or_invertible_copy [Finite I] (hm : 2 ≤ m)
    (T : (I → Block[m]) →ₗ[ZMod 2] (I → Block[m])) :
    (∃ g : (I → Bool) → (I → Bool), occupancy ∘ T = g ∘ occupancy) ↔
      ∀ j, (∀ x, T x j = 0) ∨
        ∃ (i : I) (L : Block[m] ≃ₗ[ZMod 2] Block[m]), ∀ x, T x j = L (x i) := by
  classical
  rw [← Function.factorsThrough_iff]
  constructor
  · intro h j
    let row : (I → Block[m]) →ₗ[ZMod 2] Block[m] := (LinearMap.proj j).comp T
    let restriction (i : I) := row.comp (LinearMap.single (ZMod 2) (fun _ : I => Block[m]) i)
    have hfiber {x y : I → Block[m]} (hxy : occupancy x = occupancy y) :
        row x = 0 ↔ row y = 0 := by
      change T x j = 0 ↔ T y j = 0
      rw [← occupancy_false_iff (T x) j, ← occupancy_false_iff (T y) j]
      have heq : occupancy (T x) j = occupancy (T y) j := congrFun (h hxy) j
      rw [heq]
    have hrestriction (i : I) : restriction i = 0 ∨ Function.Bijective (restriction i) :=
      restriction_zero_or_bijective row hfiber i
    by_cases hactive : ∃ i, Function.Bijective (restriction i)
    · obtain ⟨i, hi⟩ := hactive
      let L := LinearEquiv.ofBijective (restriction i) hi
      have hother (k : I) (hik : i ≠ k) : restriction k = 0 := by
        rcases hrestriction k with hk | hk
        · exact hk
        obtain ⟨x, y, hxy, hx, hy⟩ := two_surjective_restrictions hm row hik hi.2 hk.2
        exact (hy ((hfiber hxy).1 hx)).elim
      have hrow : row = L.toLinearMap.comp (LinearMap.proj i) := by
        apply LinearMap.pi_ext
        intro k u
        change restriction k u = L ((Pi.single k u : I → Block[m]) i)
        by_cases hik : i = k
        · subst k
          rw [Pi.single_eq_same]
          rfl
        · rw [hother k hik, Pi.single_eq_of_ne hik, LinearMap.zero_apply, map_zero]
      exact Or.inr ⟨i, L, fun x => LinearMap.congr_fun hrow x⟩
    · have hrow : row = 0 := by
        apply LinearMap.pi_ext
        intro k u
        have hk := (hrestriction k).resolve_right (fun hb => hactive ⟨k, hb⟩)
        change restriction k u = 0
        rw [hk, LinearMap.zero_apply]
      exact Or.inl fun x => LinearMap.congr_fun hrow x
  · intro h x y hxy
    apply occupancy_congr
    intro j
    rcases h j with hz | ⟨i, L, hL⟩
    · simp [hz]
    · rw [hL x, hL y, L.map_eq_zero_iff, L.map_eq_zero_iff,
        ← occupancy_false_iff x i, ← occupancy_false_iff y i, hxy]

#print axioms descends_iff_zero_or_invertible_copy

end D5.S3.ConceptDynamics.Sufficiency.BlockOccupancyDescent
