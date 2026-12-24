/- GID: D5/S3/Quantum/Algebra/AffineWalsh/CouplingCongruence
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/CouplingCongruence
   mirror-E: none(waiver:finite-transformation-congruence)
   anchors: []
   utility: none
   digest: Cardinality modulo three for supermonoids of coordinatewise affine maps. -/

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Algebra.AffineWalsh

/-- A single order-three left-scaling orbit determines the residue. -/
private theorem card_mod_three_of_left_scaling {ι K : Type*} [Field K]
    (S : Set (Function.End (ι → K))) [Fintype S]
    {u : K} (hu : u ^ 3 = 1) (hne : u ≠ 1)
    (hzero : (fun _ _ => 0) ∈ S)
    (hscale : ∀ f ∈ S, (fun x i => u * f x i) ∈ S) :
    Fintype.card S ≡ 1 [MOD 3] := by
  classical
  let act : Function.End S := fun f => ⟨fun x i => u * f.val x i, hscale f f.property⟩
  have hact : act ^ (3 ^ 1 : ℕ) = 1 := by
    rw [pow_one]
    funext f
    apply Subtype.ext
    funext x i
    change u * (u * (u * f.val x i)) = f.val x i
    calc
      _ = u ^ 3 * f.val x i := by ring
      _ = _ := by rw [hu, one_mul]
  let zero : S := ⟨fun _ _ => 0, hzero⟩
  have hz : act zero = zero := by
    apply Subtype.ext
    funext x i
    exact mul_zero u
  have hfixed (f : S) (hf : act f = f) : f = zero := by
    apply Subtype.ext
    funext x i
    have h : u * f.val x i = f.val x i := congrArg (fun g : S => g.val x i) hf
    have hz' : (u - 1) * f.val x i = 0 := by rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr hne)
  let : Unique act.fixedPoints :=
    ⟨⟨⟨zero, hz⟩⟩, fun g => Subtype.ext (hfixed g g.property)⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc := Equiv.Perm.card_fixedPoints_modEq (f := act) (p := 3) (n := 1) hact
  have hcard : Fintype.card act.fixedPoints = 1 := Fintype.card_unique
  rwa [hcard] at hc



/-- On the same state carrier, including all coordinatewise affine maps forces a
finite transformation supermonoid to have cardinality one modulo three. -/
theorem card_mod_three_of_affine_supermonoid {ι K : Type*} [Field K] [Fintype K]
    (hK : Fintype.card K = 4) (S : Submonoid (Function.End (ι → K))) [Fintype S]
    (hAffine : ∀ a b : ι → K, (fun x i => a i * x i + b i) ∈ S) :
    Fintype.card S ≡ 1 [MOD 3] := by
  classical
  have hc : Fintype.card Kˣ = 3 := by rw [Fintype.card_units, hK]
  have hnt : Nontrivial Kˣ := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hc]; decide)
  obtain ⟨u, hu⟩ := exists_ne (1 : Kˣ)
  have hp : u ^ 3 = 1 := by rw [← hc, pow_card_eq_one]
  refine card_mod_three_of_left_scaling (S : Set (Function.End (ι → K)))
    (u := (u : K)) ?_ ?_ ?_ ?_
  · simpa using congrArg (fun v : Kˣ => (v : K)) hp
  · intro hz
    exact hu (Units.ext (by simpa using hz))
  · change (fun (_ : ι → K) (_ : ι) => (0 : K)) ∈ S
    simpa using hAffine (fun _ => 0) (fun _ => 0)
  · intro f hf
    have hm : (fun x i => (u : K) * x i) ∈ S := by
      simpa using hAffine (fun _ => (u : K)) (fun _ => 0)
    exact S.mul_mem hm hf


end D5.S3.Quantum.Algebra.AffineWalsh
