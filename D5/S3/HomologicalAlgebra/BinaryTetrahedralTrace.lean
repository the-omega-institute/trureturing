/- GID: D5/S3/HomologicalAlgebra/BinaryTetrahedralTrace
   generality: I
   mirror-B: D5/B/S3/HomologicalAlgebra/BinaryTetrahedralTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.GroupTheory.SemidirectProduct]
   utility: kind=checker; basis=terminal=gid:D5/S3/HomologicalAlgebra/BinaryTetrahedralTrace.phase_counts_and_traces; instance=D5/S3/HomologicalAlgebra/BinaryTetrahedralTrace.traceCountCandidate
   digest: Signed pants and transport counts in the binary tetrahedral group. -/

import D5.S3.HomologicalAlgebra.BarnesWallQ8CohomologyDetector
import Mathlib.GroupTheory.SemidirectProduct

/-!
The based genus-two pants and time-transport equations for the rotation
and squared seam twists admit a finite state sum in the binary
tetrahedral group. The phase is computed from the lifted seam parity.
The topological identification of these equations and this parity is
the input from the mapping-torus calculation in issue 1196.
-/

set_option autoImplicit false

namespace D5.S3.HomologicalAlgebra.BinaryTetrahedralTrace

open BarnesWallQ8CohomologyDetector (Q8 i j k quotientCoordinates)

abbrev C3 := Multiplicative (ZMod 3)

private def rotate : Q8 → Q8
  | .a r => match r.val with
    | 0 => 1
    | 1 => j
    | 2 => .a 2
    | _ => .xa 2
  | .xa r => match r.val with
    | 0 => k
    | 1 => .a 3
    | 2 => .xa 1
    | _ => i

private theorem rotate_three : ∀ q : Q8, rotate (rotate (rotate q)) = q := by
  decide +kernel

/-- The automorphism that cycles the oriented quaternion generators. -/
def rotation : MulAut Q8 where
  toFun := rotate
  invFun q := rotate (rotate q)
  left_inv := rotate_three
  right_inv := rotate_three
  map_mul' := by
    exact (by decide +kernel : ∀ a b : Q8, rotate (a * b) = rotate a * rotate b)

private def rotationAt (c : C3) : MulAut Q8 :=
  match c.toAdd.val with
  | 0 => 1
  | 1 => rotation
  | _ => rotation * rotation

/-- The order-three action on the quaternion group. -/
def action : C3 →* MulAut Q8 where
  toFun := rotationAt
  map_one' := rfl
  map_mul' c d := by
    apply MulEquiv.ext
    exact (by
      decide +kernel : ∀ c d : C3, ∀ q : Q8,
        rotationAt (c * d) q = (rotationAt c * rotationAt d) q) c d

/-- The binary tetrahedral group, with the quaternion coordinates from the detector. -/
abbrev G := Q8 ⋊[action] C3

instance : Fintype G := Fintype.ofEquiv (Q8 × C3) SemidirectProduct.equivProd.symm

private def conj {H : Type*} [Group H] (u g : H) : H := u * g * u⁻¹

/-- Holonomies after putting the tree edge at the identity. -/
structure Holonomies (H : Type*) where
  g₀ : H
  g₁ : H
  g₂ : H
  h₁ : H
  h₂ : H
  u : H
  v : H

/-- The two pants products and the six cyclic time-transport equations. -/
def Holonomies.Satisfies {H : Type*} [Group H] (a : Holonomies H) : Prop :=
  a.g₀ * a.g₁ * a.g₂ = 1 ∧
  a.g₀ * conj a.h₁⁻¹ a.g₁ * conj a.h₂⁻¹ a.g₂ = 1 ∧
  a.g₁ = conj a.u a.g₀ ∧ a.g₂ = conj a.u a.g₁ ∧ a.g₀ = conj a.u a.g₂ ∧
  a.g₁ ^ 2 * a.h₁ = a.u * a.v⁻¹ ∧
  a.g₂ ^ 2 * a.h₂ = a.u * a.h₁ * a.v⁻¹ ∧
  a.g₀ ^ 2 = a.u * a.h₂ * a.v⁻¹

abbrev Triple (H : Type*) := H × H × H

/-- The reduced equations on the initial seam and the two time values. -/
def CubeEquations {H : Type*} [Group H] (x : Triple H) : Prop :=
  let (g, u, v) := x
  (g * u) ^ 3 = u ^ 3 ∧ (g * v) ^ 3 = v ^ 3 ∧
    v ^ 3 = (g ^ 6)⁻¹ * u ^ 3

/-- Successively transport the initial seam and the tree edge. -/
def reconstruct {H : Type*} [Group H] (x : Triple H) : Holonomies H :=
  let (g, u, v) := x
  let g₁ := conj u g
  let g₂ := conj u g₁
  let h₁ := (g₁ ^ 2)⁻¹ * (u * v⁻¹)
  let h₂ := (g₂ ^ 2)⁻¹ * (u * h₁ * v⁻¹)
  ⟨g, g₁, g₂, h₁, h₂, u, v⟩

private theorem reconstruct_eq {H : Type*} [Group H] (a : Holonomies H)
    (ha : a.Satisfies) : reconstruct (a.g₀, a.u, a.v) = a := by
  rcases a with ⟨g, g₁, g₂, h₁, h₂, u, v⟩
  simp only [Holonomies.Satisfies] at ha
  rcases ha with ⟨_, _, g₁eq, g₂eq, _, h₁eq, h₂eq, _⟩
  subst g₁
  subst g₂
  have e₁ := congrArg ((conj u g ^ 2)⁻¹ * ·) h₁eq
  rw [inv_mul_cancel_left] at e₁
  subst h₁
  have e₂ := congrArg ((conj u (conj u g) ^ 2)⁻¹ * ·) h₂eq
  rw [inv_mul_cancel_left] at e₂
  subst h₂
  rfl

private theorem pants_identity {H : Type*} [Group H] (g u : H) :
    g * conj u g * conj u (conj u g) = (g * u) ^ 3 * (u ^ 3)⁻¹ := by
  simp only [conj, pow_succ, pow_zero, one_mul]
  group

private theorem reconstructed_satisfies {H : Type*} [Group H] (x : Triple H) :
    (reconstruct x).Satisfies ↔ CubeEquations x := by
  rcases x with ⟨g, u, v⟩
  let g₁ := conj u g
  let g₂ := conj u g₁
  let h₁ := (g₁ ^ 2)⁻¹ * (u * v⁻¹)
  let h₂ := (g₂ ^ 2)⁻¹ * (u * h₁ * v⁻¹)
  have back₁ : conj h₁⁻¹ g₁ = conj v g := by
    simp only [h₁, g₁, conj, pow_succ, pow_zero, one_mul]
    group
  have back₂ : conj h₂⁻¹ g₂ = conj v (conj v g) := by
    simp only [h₂, h₁, g₂, g₁, conj, pow_succ, pow_zero, one_mul]
    group
    rw [zpow_two]
  have closePath : u * h₂ * v⁻¹ = (conj u g₂ ^ 4)⁻¹ * (u ^ 3 * (v ^ 3)⁻¹) := by
    simp only [h₂, h₁, g₂, g₁, conj, pow_succ, pow_zero, one_mul]
    group
  have closeSeam (h : (g * u) ^ 3 = u ^ 3) : conj u g₂ = g := by
    calc
      conj u g₂ = u ^ 3 * (g * u) * (u ^ 3)⁻¹ * u⁻¹ := by
        simp only [g₂, g₁, conj, pow_succ, pow_zero, one_mul]
        group
      _ = (g * u) ^ 3 * (g * u) * ((g * u) ^ 3)⁻¹ * u⁻¹ := by rw [h]
      _ = g := by
        simp only [pow_succ, pow_zero, one_mul]
        group
  change (g * g₁ * g₂ = 1 ∧ g * conj h₁⁻¹ g₁ * conj h₂⁻¹ g₂ = 1 ∧
    g₁ = conj u g ∧ g₂ = conj u g₁ ∧ g = conj u g₂ ∧
    g₁ ^ 2 * h₁ = u * v⁻¹ ∧ g₂ ^ 2 * h₂ = u * h₁ * v⁻¹ ∧
    g ^ 2 = u * h₂ * v⁻¹) ↔ _
  rw [back₁, back₂, closePath]
  rw [show g * g₁ * g₂ = (g * u) ^ 3 * (u ^ 3)⁻¹ from pants_identity g u,
    pants_identity g v]
  simp only [mul_inv_eq_one]
  constructor
  · rintro ⟨hu, hv, _, _, seam, _, _, path⟩
    refine ⟨hu, hv, ?_⟩
    rw [← seam] at path
    have he := congrArg (fun k => (g ^ 4 * k)⁻¹ * u ^ 3) path
    calc
      v ^ 3 = (g ^ 4 * ((g ^ 4)⁻¹ * (u ^ 3 * (v ^ 3)⁻¹)))⁻¹ * u ^ 3 := by group
      _ = (g ^ 4 * g ^ 2)⁻¹ * u ^ 3 := he.symm
      _ = (g ^ 6)⁻¹ * u ^ 3 := by group
  · rintro ⟨hu, hv, path⟩
    have seam := closeSeam hu
    refine ⟨hu, hv, rfl, rfl, seam.symm, mul_inv_cancel_left _ _,
      mul_inv_cancel_left _ _, ?_⟩
    rw [seam, path]
    group

/-- Based solutions correspond bijectively to the triples satisfying the cube equations. -/
def basedSolutionsEquiv (H : Type*) [Group H] :
    {a : Holonomies H // a.Satisfies} ≃ {x : Triple H // CubeEquations x} where
  toFun a := ⟨(a.val.g₀, a.val.u, a.val.v),
    (reconstructed_satisfies _).mp ((reconstruct_eq a.val a.property).symm ▸ a.property)⟩
  invFun x := ⟨reconstruct x.val, (reconstructed_satisfies _).mpr x.property⟩
  left_inv a := Subtype.ext (reconstruct_eq a.val a.property)
  right_inv x := by rcases x with ⟨⟨g, u, v⟩, _⟩; rfl

/-- The seam is in the quaternion subgroup and off its center. -/
def NoncentralQuaternion (a : G) : Prop :=
  a.right = 1 ∧ a.left ∉ Subgroup.center Q8

instance (a : G) : Decidable (NoncentralQuaternion a) := inferInstanceAs (Decidable (_ ∧ _))

private def xy (q : Q8) : ZMod 2 :=
  let xy := (quotientCoordinates q).toAdd
  xy.1 * xy.2

private def seamParity (quaternionFibre : Bool) (a : G) : ZMod 2 :=
  if quaternionFibre then xy a.left
  else if a.right = 1 then xy a.left + xy (rotation a.left) + xy (rotation (rotation a.left))
  else xy (a ^ 3).left

/-- The finite seam parity in the odd covers, including the threefold time cover. -/
def Holonomies.parity (a : Holonomies G) : ZMod 2 :=
  let quaternionFibre := decide (a.g₀.right = 1 ∧ a.g₁.right = 1 ∧ a.g₂.right = 1 ∧
    a.h₁.right = 1 ∧ a.h₂.right = 1)
  seamParity quaternionFibre a.g₀ + seamParity quaternionFibre a.g₁ +
    seamParity quaternionFibre a.g₂

instance (x : Triple G) : Decidable (CubeEquations x) := by
  rcases x with ⟨g, u, v⟩
  unfold CubeEquations
  infer_instance

/-- The based assignments of a prescribed finite phase, enumerated by their three free values. -/
def phaseCount (negative : Bool) : ℕ :=
  (Finset.univ.filter fun x : Triple G =>
    CubeEquations x ∧ decide (NoncentralQuaternion x.1) = negative).card

/-- The ordinary and signed state sums, with the based gauge normalization. -/
def normalizedTraces : ℚ × ℚ :=
  let pos := (phaseCount false : ℚ)
  let neg := (phaseCount true : ℚ)
  let order := (Fintype.card G : ℚ)
  ((pos + neg) / order, (pos - neg) / order)

/-- The subgroup generated by the first two seam holonomies and the front time. -/
def generatedBySeamsAndTime (a : Holonomies G) : Subgroup G :=
  Subgroup.closure {a.g₀, a.g₁, a.u}

private theorem seam_parity : ∀ (g u : G) (quaternionFibre : Bool),
    (g * u) ^ 3 = u ^ 3 → (quaternionFibre = true → g.right = 1) →
    (seamParity quaternionFibre g + seamParity quaternionFibre (conj u g) +
      seamParity quaternionFibre (conj u (conj u g)) = 1 ↔ NoncentralQuaternion g) := by
  decide +kernel

private theorem phase_reconstructed (x : Triple G) (hx : CubeEquations x) :
    (reconstruct x).parity = 1 ↔ NoncentralQuaternion x.1 := by
  rcases x with ⟨g, u, v⟩
  unfold Holonomies.parity
  apply seam_parity g u _ hx.1
  intro h
  exact (of_decide_eq_true h).1

private theorem generation_words : ∀ g u : G, NoncentralQuaternion g → u.right ≠ 1 →
    ∀ a : G, ∃ p : Fin 4 × Fin 2 × Fin 3,
      g ^ p.1.val * conj u g ^ p.2.1.val * u ^ p.2.2.val = a := by
  decide +kernel

private theorem negative_time : ∀ g u : G, NoncentralQuaternion g →
    (g * u) ^ 3 = u ^ 3 → u.right ≠ 1 := by
  decide +kernel

/-- Exactly the noncentral quaternion seams give the negative sign. The first
two seams and the front time already generate the whole gauge group in that case. -/
theorem phase_and_generation (a : Holonomies G) (ha : a.Satisfies) :
    (a.parity = 1 ↔ NoncentralQuaternion a.g₀) ∧
    (NoncentralQuaternion a.g₀ → generatedBySeamsAndTime a = ⊤) := by
  let x := basedSolutionsEquiv G ⟨a, ha⟩
  have hphase := phase_reconstructed x.val x.property
  change (reconstruct (a.g₀, a.u, a.v)).parity = 1 ↔ NoncentralQuaternion a.g₀ at hphase
  rw [reconstruct_eq a ha] at hphase
  refine ⟨hphase, fun hg => top_unique fun b _ => ?_⟩
  have hu := negative_time a.g₀ a.u hg x.property.1
  obtain ⟨⟨r, s, t⟩, hb⟩ := generation_words a.g₀ a.u hg hu b
  rw [← hb, ← ha.2.2.1]
  have hg₀ : a.g₀ ∈ generatedBySeamsAndTime a := Subgroup.subset_closure (by simp)
  have hg₁ : a.g₁ ∈ generatedBySeamsAndTime a := Subgroup.subset_closure (by simp)
  have hu₀ : a.u ∈ generatedBySeamsAndTime a := Subgroup.subset_closure (by simp)
  exact mul_mem (mul_mem (pow_mem hg₀ _) (pow_mem hg₁ _)) (pow_mem hu₀ _)

/-- A proposed positive and negative population for the finite trace checker. -/
def traceCountCandidate : ℕ × ℕ := (456, 192)

private def traceCountCheck (counts : ℕ × ℕ) : Bool :=
  decide (phaseCount false = counts.1 ∧ phaseCount true = counts.2)

private theorem count_values : phaseCount false = 456 ∧ phaseCount true = 192 := by
  have checked : traceCountCheck traceCountCandidate = true := by decide +kernel
  exact of_decide_eq_true checked

private theorem traces_values : normalizedTraces = (27, 11) := by
  have order : Fintype.card G = 24 := by decide +kernel
  norm_num [normalizedTraces, count_values.1, count_values.2, order]

/-- The based solution counts of the original equations, by lifted seam parity,
and the corresponding normalized ordinary and signed finite state sums. -/
theorem phase_counts_and_traces (negative : Bool) :
    Nat.card {a : Holonomies G // a.Satisfies ∧ decide (a.parity = 1) = negative} =
      phaseCount negative ∧
    phaseCount negative = (if negative then 192 else 456) ∧
    normalizedTraces = (27, 11) := by
  let e := (basedSolutionsEquiv G).subtypeEquiv
    (p := fun a => decide (a.val.parity = 1) = negative)
    (q := fun x => decide (NoncentralQuaternion x.val.1) = negative)
    (fun a => by
      change decide (a.val.parity = 1) = negative ↔
        decide (NoncentralQuaternion a.val.g₀) = negative
      have phase := (phase_and_generation a.val a.property).1
      by_cases h : a.val.parity = 1
      · simp [h, phase.mp h]
      · have hn : ¬ NoncentralQuaternion a.val.g₀ := fun hn => h (phase.mpr hn)
        simp [h, hn])
  let e₁ := (Equiv.subtypeSubtypeEquivSubtypeInter Holonomies.Satisfies
    (fun a : Holonomies G => decide (a.parity = 1) = negative)).symm
  let e₂ := Equiv.subtypeSubtypeEquivSubtypeInter CubeEquations
    (fun x : Triple G => decide (NoncentralQuaternion x.1) = negative)
  refine ⟨?_, ?_, traces_values⟩
  · rw [Nat.card_congr (e₁.trans (e.trans e₂)), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    rfl
  · cases negative
    · exact count_values.1
    · exact count_values.2

end D5.S3.HomologicalAlgebra.BinaryTetrahedralTrace
