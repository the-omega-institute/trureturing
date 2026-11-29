/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: The central-character construction realizes the finite group over point rings. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRealization
import D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedConstantPoints
import Mathlib.LinearAlgebra.Multilinear.Basis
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
open WeightedPairedConstantPoints (Partition assemble assemble_apply assemble_matrix
  assemble_mul assemble_map mapPartition mapPartitionHom)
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

section Universality

open ConstantSchemeNecessity (HasConstantPoints extendProduct constant_points_necessary)
open WeightedPairedDigraphEvolutionAlgebra (actionLinear actionAut_injective)
open WeightedPairedDigraphRingPoints (product_map automorphismMatrix mapParameters actionLinear_map)

private theorem map_basisVector {R : Type*} [CommRing R] (φ : K →+* R)
    {ι : Type*} [DecidableEq ι] (j : ι) :
    (φ ∘ (Pi.single j 1 : ι → K)) = (Pi.single j 1 : ι → R) := by
  funext i
  by_cases h : i = j <;> simp [Function.comp_apply, h]

variable {n : ℕ}

private theorem extendProduct_eq_pointProduct
    (χ : C ≃* rootsOfUnity (n + 1 - 1) K)
    {R : Type*} [CommRing R] [Algebra K R]
    [Fintype (Vertices C ⊕ Vertices C)] [DecidableEq (Vertices C ⊕ Vertices C)] :
    extendProduct (CentralCharacterRealization.product C hC χ) R =
      pointProduct C hC χ (algebraMap K R) := by
  let : C.Normal := Subgroup.normal_of_le_center hC
  let : Fintype (Vertices C) := Fintype.ofFinite _
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun R (Vertices C ⊕ Vertices C))
  intro t
  simp only [Pi.basisFun_apply]
  have hcoeff : extendProduct (CentralCharacterRealization.product C hC χ) R
      (fun k => Pi.single (t k) 1) =
      fun i => algebraMap K R (CentralCharacterRealization.product C hC χ
        (fun k => Pi.single (t k) 1) i) := by
    simp only [extendProduct, sum_apply, MultilinearMap.compLinearMap_apply,
      LinearMap.proj_apply, MultilinearMap.mkPiRing_apply]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hst
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (Pi.single_eq_of_ne hk 1), zero_smul]
    · simp
  rw [hcoeff]
  funext i
  have ht : (fun k i => algebraMap K R ((Pi.single (t k) 1 : _ → K) i)) =
      (fun k => (Pi.single (t k) 1 : _ → R)) :=
    funext fun k => map_basisVector (algebraMap K R) (t k)
  simpa only [CentralCharacterRealization.product, pointProduct, ht] using
    product_map (w := weights C χ) (algebraMap K R) (fun k => Pi.single (t k) 1) i

universe u v

/-- In arity `n + 1`, a nonzero finite coordinate product realizes the finite
constant group exactly when the field has a primitive `n`th root and the
group has a central cyclic subgroup of order `n`. -/
theorem constant_points_iff {K : Type u} [Field K] {H : Type v} [Group H] [Fintype H]
    {n : ℕ} (hn : n ≠ 0) :
    (∃ (ι : Type v) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
      (μ : MultilinearMap K (fun _ : Fin (n + 1) => ι → K) (ι → K))
      (ρ : H →* Aut μ), Function.Injective ρ ∧ HasConstantPoints μ ρ) ↔
    (∃ ζ : K, IsPrimitiveRoot ζ n ∧
      ∃ C : Subgroup H, C ≤ Subgroup.center H ∧ IsCyclic C ∧ Nat.card C = n) := by
  classical
  constructor
  · rintro ⟨ι, instFinite, instDecidable, instNonempty, μ, ρ, hfaithful, hconst⟩
    exact (constant_points_necessary hn ρ hfaithful hconst).2.2
  · rintro ⟨ζ, hζ, C, hC, hcyclic, hcard⟩
    let : NeZero n := ⟨hn⟩
    let : IsCyclic C := hcyclic
    let : C.Normal := Subgroup.normal_of_le_center hC
    let : Fintype (Vertices C) := Fintype.ofFinite _
    let χ₀ : C ≃* rootsOfUnity n K :=
      mulEquivOfCyclicCardEq (hcard.trans hζ.card_rootsOfUnity.symm)
    let χ : C ≃* rootsOfUnity (n + 1 - 1) K :=
      χ₀
    have hm : 2 ≤ n + 1 := by omega
    have hm₀ : 0 < n + 1 := Nat.succ_pos n
    let G := action C χ hC
    let μ := CentralCharacterRealization.product C hC χ
    let ρ : H →* Aut μ := G.actionHom hm₀
    refine ⟨Vertices C ⊕ Vertices C, inferInstance, inferInstance,
      ⟨.inl (.core 1)⟩, μ, ρ, (actionAut_injective hm₀).comp (faithful C χ hC), ?_⟩
    intro R _ _
    let φ := algebraMap K R
    let e := pointsMulEquiv C hC χ φ hm hζ
    have hμ : extendProduct μ R = pointProduct C hC χ φ :=
      extendProduct_eq_pointProduct C hC χ
    rw [hμ]
    refine ⟨e.toEquiv, fun q i j => ?_⟩
    change automorphismMatrix (assemble φ G hm₀ q.val q.property) i j = _
    rw [assemble_matrix, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro g _
    apply congrArg (q.val g * ·)
    let s : Partition H K :=
      ⟨fun k => (Pi.single k 1 : H → K) g,
        (CompleteOrthogonalIdempotents.single (fun _ : H => K)).map
          (Pi.evalRingHom (fun _ : H => K) g)⟩
    have h := pointsMulEquiv_natural C hC χ φ (RingHom.id K) hm hζ s
      (Pi.single j 1) i
    change φ ((assemble (RingHom.id K) G hm₀ s.val s.property).val (Pi.single j 1) i) =
      (assemble (φ.comp (RingHom.id K)) G hm₀
        (mapPartition φ s).val (mapPartition φ s).property).val (φ ∘ Pi.single j 1) i at h
    rw [map_basisVector, assemble_apply, assemble_apply] at h
    have hid := actionLinear_map (RingHom.id K) (G.parameters g) (Pi.single j 1) i
    rw [map_basisVector] at hid
    change actionLinear (G.parameters g) (Pi.single j 1) i =
      actionLinear (mapParameters (RingHom.id K) (G.parameters g)) (Pi.single j 1) i at hid
    change actionLinear (mapParameters φ (G.parameters g)) (Pi.single j 1) i =
      φ (actionLinear (G.parameters g) (Pi.single j 1) i)
    have hcomp := congrArg (fun ψ : K →+* R =>
      actionLinear (mapParameters ψ (G.parameters g)) (Pi.single j 1) i) (RingHom.comp_id φ)
    refine hcomp.symm.trans ?_
    rw [hid]
    simpa [s, mapPartition, Function.comp_apply, Pi.single_apply, apply_ite φ, ite_mul] using h.symm

end Universality

end D5.S3.QuadraticForms.EvolutionAlgebras.CentralCharacterRingPoints
