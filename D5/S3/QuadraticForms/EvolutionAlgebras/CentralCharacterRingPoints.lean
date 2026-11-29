/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: The central-character construction realizes the finite group over point rings. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRealization
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedConstantPoints
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Ring points of the central-character construction

If the field contains a primitive root of the required order, the weighted paired
product of the quotient subdivision realizes the finite constant group.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRingPoints

open scoped BigOperators
open Polynomial CentralCharacterRealization
open WeightedPairedConstantPoints (Partition assemble_mul assemble_map mapPartitionHom)
open D5.S3.FiniteGroups.CayleyDigraph
open PairedDigraphEvolutionAlgebra (Coordinates)
open PairedDigraphRingPoints (Aut)

variable {H K S I : Type*} [Group H] [Fintype H] [Field K] [CommRing S] [Fintype I]
variable (C : Subgroup H) (hC : C ≤ Subgroup.center H) {m : ℕ}
variable (χ : C ≃* rootsOfUnity (m - 1) K)

/-- The central-character product with weights transported to the point ring. -/
def pointProduct (φ : K →+* S) :
    MultilinearMap S (fun _ : Fin m => Coordinates S (Vertices C)) (Coordinates S (Vertices C)) :=
  letI : C.Normal := Subgroup.normal_of_le_center hC
  letI := Fintype.ofFinite (Vertices C)
  WeightedPairedDigraphEvolutionAlgebra.product (fun v u => φ (weights C χ v u)) m

/-- Over every point ring, the automorphisms of the central-character product
are the complete idempotent partitions indexed by the prescribed group. -/
def pointsEquiv (φ : K →+* S) (hm : 2 ≤ m)
    (r : I → rootsOfUnity (m - 1) K) (hr : Function.Injective r)
    (hsplit : X ^ (m - 1) - 1 = ∏ t, (X - Polynomial.C (r t).val.val)) :
    WeightedPairedConstantPoints.Partition H S ≃ Aut (pointProduct C hC χ φ) := by
  letI : C.Normal := Subgroup.normal_of_le_center hC
  letI := Fintype.ofFinite (Vertices C)
  let G := action C χ hC
  have hw : WeightedPairedDigraphRingPoints.UnitWeights Subdivision.adj (weights C χ) := by
    intro v u
    refine ⟨fun h => ((weights_support C χ v u).mpr h).isUnit, fun h => ?_⟩
    exact not_ne_iff.mp (fun he => h ((weights_support C χ v u).mp he))
  choose d hd hphase using fun t => action_scalar C χ hC (r t)
  exact WeightedPairedConstantPoints.pointsEquiv φ G hm Subdivision.adj_irrefl hw
    (.core 1) (fun v => (Subdivision.stronglyConnected (.core 1) v).to_reflTransGen)
    (action_perm_surjective C χ hC) (faithful C χ hC)
    (fun t => (r t).val.val) (rootsOfUnity.coe_injective.comp hr) hsplit d hd
    (fun t v => congrArg (fun z : rootsOfUnity (m - 1) K => z.val.val) (hphase t v))

private theorem power_factorization {n : ℕ} (hn : 0 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    X ^ n - 1 = ∏ i : Fin n, (X - Polynomial.C (ζ ^ (i : ℕ))) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let e : Fin n ↪ K := ⟨fun i => ζ ^ (i : ℕ),
    fun i j h => Fin.ext (hζ.pow_inj i.isLt j.isLt h)⟩
  have he : nthRootsFinset n (1 : K) = Finset.univ.map e := by
    ext z
    rw [Polynomial.mem_nthRootsFinset hn, Finset.mem_map]
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨i, _, rfl⟩
      change (ζ ^ (i : ℕ)) ^ n = 1
      rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [Polynomial.X_pow_sub_one_eq_prod hn hζ, he, Finset.prod_map]
  rfl

/-- If the base field contains a primitive scalar root, the lifted group realizes
the finite constant group on every point ring, with multiplication given by convolution. -/
def pointsMulEquiv (φ : K →+* S) (hm : 2 ≤ m) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (m - 1)) :
    Partition H S ≃* Aut (pointProduct C hC χ φ) := by
  letI : C.Normal := Subgroup.normal_of_le_center hC
  letI : Fintype (Vertices C) := Fintype.ofFinite _
  have hn : 0 < m - 1 := by omega
  letI : NeZero (m - 1) := ⟨hn.ne'⟩
  let r (i : Fin (m - 1)) : rootsOfUnity (m - 1) K :=
    rootsOfUnity.mkOfPowEq (ζ ^ (i : ℕ)) (by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  have hr : Function.Injective r := by
    intro i j h
    have he := congrArg (fun z : rootsOfUnity (m - 1) K => z.val.val) h
    change ζ ^ (i : ℕ) = ζ ^ (j : ℕ) at he
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt he)
  have hsplit : X ^ (m - 1) - 1 = ∏ i, (X - Polynomial.C (r i).val.val) :=
    power_factorization hn hζ
  refine { toEquiv := pointsEquiv C hC χ φ hm r hr hsplit, map_mul' := ?_ }
  intro q p
  exact assemble_mul φ (action C χ hC) (show 0 < m by omega) q p

/-- The multiplicative equivalence commutes with base change on coordinates. -/
theorem pointsMulEquiv_natural {T : Type*} [CommRing T] (f : S →+* T) (φ : K →+* S)
    (hm : 2 ≤ m) {ζ : K} (hζ : IsPrimitiveRoot ζ (m - 1))
    (q : Partition H S) (x : Coordinates S (Vertices C)) (i : Vertices C ⊕ Vertices C) :
    f ((pointsMulEquiv C hC χ φ hm hζ q).val x i) =
      (pointsMulEquiv C hC χ (f.comp φ) hm hζ (mapPartitionHom f q)).val (f ∘ x) i := by
  let : C.Normal := Subgroup.normal_of_le_center hC
  let : Fintype (Vertices C) := Fintype.ofFinite _
  exact assemble_map f φ (action C χ hC) (show 0 < m by omega) q x i

end D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRingPoints
