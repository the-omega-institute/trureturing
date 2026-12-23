/- GID: D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExplicitHosts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Geometry/OrderPolytopeCopies/ExplicitHosts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit real hosts from triangle prefixes and exact-size extensions. -/

import D5.S3.Combinatorics.Geometry.OrderPolytopeCopies.Homothets
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Explicit real hosts from triangle prefixes and exact-size extensions. -/

namespace MouOrderPolytope
open scoped Pointwise

def planarTriangle : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 0)}

/-- The first seven translations in increasing degree and then first coordinate. -/
def trianglePrefix (m : ℕ) : Finset (ℤ × ℤ) :=
  ([(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (2, 0), (0, 3)].take m).toFinset

def planarCount (m : ℕ) : ℕ :=
  ([0, 3, 5, 6, 8, 9, 10, 12] : List ℕ)[m]?.getD 0

def threshold (m : ℕ) : ℕ :=
  ([0, 27, 45, 54, 72, 81, 90, 99] : List ℕ)[m]?.getD 0

/-- The inverse of the pairwise shear, restricted to the integer lattice. -/
def unshearInt (z : ℤ × ℤ) : Plane := ((z.1 : ℝ), (z.1 : ℝ) + (z.2 : ℝ))

private theorem unshearInt_add (u v : ℤ × ℤ) :
    unshearInt (u + v) = unshearInt u + unshearInt v := by
  apply Prod.ext
  · simp [unshearInt]
  · simp [unshearInt]
    ring

private theorem unshearInt_injective : Function.Injective unshearInt := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (u.1 : ℝ) = (v.1 : ℝ) at h₁
  change (u.1 : ℝ) + (u.2 : ℝ) = (v.1 : ℝ) + (v.2 : ℝ) at h₂
  rw [h₁] at h₂
  exact Prod.ext (Int.cast_inj.mp h₁) (Int.cast_inj.mp (add_left_cancel h₂))

def unshearIntEmb : (ℤ × ℤ) ↪ Plane := ⟨unshearInt, unshearInt_injective⟩

noncomputable def realTriangle : Finset Plane := Finset.univ.map chainVertex

private theorem planarTriangle_map : planarTriangle.map unshearIntEmb = realTriangle := by
  classical
  ext x
  rw [Finset.mem_map, realTriangle, Finset.mem_map]
  have h₀ : unshearIntEmb (0, 0) = chainVertex 0 := by
    change unshearInt (0, 0) = (0, 0)
    norm_num [unshearInt]
  have h₁ : unshearIntEmb (0, 1) = chainVertex 1 := by
    change unshearInt (0, 1) = (0, 1)
    norm_num [unshearInt]
  have h₂ : unshearIntEmb (1, 0) = chainVertex 2 := by
    change unshearInt (1, 0) = (1, 1)
    norm_num [unshearInt]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : z = (0, 0) ∨ z = (0, 1) ∨ z = (1, 0) := by
      simpa only [planarTriangle, Finset.mem_insert, Finset.mem_singleton] using hz
    rcases hz' with rfl | rfl | rfl
    · exact ⟨0, Finset.mem_univ _, h₀.symm⟩
    · exact ⟨1, Finset.mem_univ _, h₁.symm⟩
    · exact ⟨2, Finset.mem_univ _, h₂.symm⟩
  · rintro ⟨i, _, rfl⟩
    fin_cases i
    · exact ⟨(0, 0), by decide, h₀⟩
    · exact ⟨(0, 1), by decide, h₁⟩
    · exact ⟨(1, 0), by decide, h₂⟩

private theorem exists_planar_preimage (i : Fin 3) :
    ∃ z ∈ planarTriangle, unshearInt z = chainVertex i := by
  have hi : chainVertex i ∈ realTriangle := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [← planarTriangle_map, Finset.mem_map] at hi
  exact hi

noncomputable def witnessHost (m : ℕ) : Finset Space :=
  ((trianglePrefix m + planarTriangle).map unshearIntEmb).product
    (realTriangle.product realTriangle)

private noncomputable def witnessParam (z : ℤ × ℤ) : Homothet :=
  unitHomothet (unshearInt z, 0, 0)

private theorem witnessParam_injective : Function.Injective witnessParam := by
  intro z w h
  exact unshearInt_injective (congrArg (fun p : Homothet => p.shift.1) h)

noncomputable def witnessParams (m : ℕ) : Finset Homothet :=
  (trianglePrefix m).map ⟨witnessParam, witnessParam_injective⟩

private theorem witnessParams_fit (m : ℕ) (p : Homothet) (hp : p ∈ witnessParams m) :
    p.copy ⊆ witnessHost m := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hp
  intro x hx
  obtain ⟨⟨i, j, k⟩, rfl⟩ := mem_copy.mp hx
  obtain ⟨u, hu, he⟩ := exists_planar_preimage i
  change (unitHomothet (unshearInt z, 0, 0)).point (vertex (i, j, k)) ∈ witnessHost m
  rw [point_unitHomothet, witnessHost]
  change (unshearInt z + chainVertex i, 0 + chainVertex j, 0 + chainVertex k) ∈ _
  apply Finset.mem_product.mpr
  refine ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · refine Finset.mem_map.mpr ⟨z + u, Finset.mem_add.mpr ⟨z, hz, u, hu, rfl⟩, ?_⟩
    change unshearInt (z + u) = _
    rw [unshearInt_add, he]
  · change 0 + chainVertex j ∈ realTriangle
    rw [zero_add]
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  · change 0 + chainVertex k ∈ realTriangle
    rw [zero_add]
    exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩

private theorem witness_cards {m : ℕ} (hm : m ≤ 6) :
    (witnessParams m).card = m ∧ (witnessHost m).card = threshold m := by
  have prefixCertificate (i : Fin 8) :
      (trianglePrefix i).card = i ∧ (trianglePrefix i + planarTriangle).card = planarCount i := by
    fin_cases i <;> decide
  have thresholdCertificate (i : Fin 7) : threshold i = 9 * planarCount i := by
    fin_cases i <;> decide
  have h := prefixCertificate ⟨m, by omega⟩
  have h' := thresholdCertificate ⟨m, by omega⟩
  change (trianglePrefix m).card = m ∧ (trianglePrefix m + planarTriangle).card = planarCount m at h
  change threshold m = 9 * planarCount m at h'
  simp [witnessParams, witnessHost, Finset.card_product, realTriangle, h.1, h.2, h', Nat.mul_comm]

/-- An exact-size real host containing at least the indicated number of distinct copies. -/
theorem exists_host_of_threshold {m N : ℕ} (hm : m ≤ 6) (hN : threshold m ≤ N) :
    ∃ S : Finset Space, S.card = N ∧ ∃ A : Finset Homothet,
      A.card = m ∧ ∀ p ∈ A, p.copy ⊆ S := by
  have h := witness_cards hm
  obtain ⟨S, hS, hcard⟩ :=
    Infinite.exists_superset_card_eq (witnessHost m) N (h.2 ▸ hN)
  exact ⟨S, hcard, witnessParams m, h.1,
    fun p hp => (witnessParams_fit m p hp).trans hS⟩

end MouOrderPolytope
