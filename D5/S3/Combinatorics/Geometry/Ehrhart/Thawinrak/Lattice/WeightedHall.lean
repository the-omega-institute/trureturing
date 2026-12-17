/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Lattice/WeightedHall
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Weighted Hall for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Poset.EhrhartZeta.MatrixDuality
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Finset.Powerset

/-! Thawinrak, arXiv:2612.13314v1, Lemma 2.5 (13).
Weighted Hall vectors are counted using labeled copies and transposed Hall demands. -/

set_option autoImplicit false

open Finset
open MatrixEhrhartZeta

namespace ThawinrakLatticeCount

variable {L R : Type*} [Fintype L] [Fintype R]

abbrev Copies (y : L → ℕ) := Σ i : L, Fin (y i)

def cloneRel (r : L → R → Prop) (y : L → ℕ) (c : Copies y) (j : R) : Prop :=
  r c.1 j

/-- Right Hall demands with a nonnegative integer capacity at each left label. -/
def WeightedHall (r : L → R → Prop) (y : L → ℕ) :=
  {x : R → ℕ // ∀ S : Finset R, ∑ j ∈ S, x j ≤ ∑ i ∈ neighbors r S, y i}

omit [Fintype R] in
private theorem clone_neighbors (r : L → R → Prop) (y : L → ℕ) (S : Finset R) :
    neighbors (cloneRel r y) S = (neighbors r S).sigma (fun _ => univ) := by
  classical
  ext c
  simp [cloneRel]

def weightedHallEquivClones (r : L → R → Prop) (y : L → ℕ) :
    WeightedHall r y ≃ HallDemands (cloneRel r y) := by
  classical
  apply Equiv.subtypeEquivRight
  intro x
  show (∀ S, ∑ j ∈ S, x j ≤ ∑ i ∈ neighbors r S, y i) ↔
    ∀ S, ∑ j ∈ S, x j ≤ (neighbors (cloneRel r y) S).card
  simp only [clone_neighbors, card_sigma, card_univ, Fintype.card_fin]

private noncomputable def hallTranspose (r : L → R → Prop) :
    HallDemands r ≃ HallDemands (fun j i => r i j) := by
  have h : (fun (j : Option R) (i : Option L) => withUniversalVertices r i j) =
      withUniversalVertices (fun j i => r i j) := by
    funext j i
    cases j <;> cases i <;> rfl
  refine (hallDemandsEquivStrict r).trans
    ((MatrixTransportation.strictHallEquivTranspose (withUniversalVertices r) none none).trans ?_)
  rw [h]
  exact (hallDemandsEquivStrict (fun j i => r i j)).symm

def aggregate (y : L → ℕ) (b : Copies y → ℕ) (i : L) : ℕ :=
  ∑ k, b ⟨i, k⟩

omit [Fintype L] in
/-- A demand vector on the copies satisfies Hall exactly when the sums within each
label satisfy Hall on the original graph. Empty copy groups are allowed. -/
theorem cloneHall_iff_aggregateHall (r : L → R → Prop) (y : L → ℕ)
    (b : Copies y → ℕ) :
    (∀ U : Finset (Copies y), ∑ c ∈ U, b c ≤
      (neighbors (fun j c => cloneRel r y c j) U).card) ↔
    (∀ A : Finset L, ∑ i ∈ A, aggregate y b i ≤ (neighbors (fun j i => r i j) A).card) := by
  classical
  have hsum (A : Finset L) : ∑ c ∈ A.sigma (fun _ => univ), b c =
      ∑ i ∈ A, aggregate y b i := Finset.sum_sigma _ _ _
  constructor
  · intro h A
    rw [← hsum]
    apply (h _).trans (card_le_card ?_)
    intro j hj
    obtain ⟨c, hc, hrel⟩ := (mem_neighbors ..).mp hj
    exact (mem_neighbors ..).mpr ⟨c.1, (mem_sigma.mp hc).1, hrel⟩
  · intro h U
    let A := U.image Sigma.fst
    have hU : U ⊆ A.sigma (fun _ => univ) := fun c hc =>
      mem_sigma.mpr ⟨mem_image_of_mem _ hc, mem_univ _⟩
    have hn : neighbors (fun j c => cloneRel r y c j) U =
        neighbors (fun j i => r i j) A := by
      ext j
      simp only [mem_neighbors, A, mem_image, cloneRel]
      constructor
      · rintro ⟨c, hc, hj⟩
        exact ⟨c.1, ⟨c, hc, rfl⟩, hj⟩
      · rintro ⟨_, ⟨c, hc, rfl⟩, hj⟩
        exact ⟨c, hc, hj⟩
    rw [hn]
    calc
      (∑ c ∈ U, b c) ≤ ∑ c ∈ A.sigma (fun _ => univ), b c :=
        sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => Nat.zero_le _)
      _ = ∑ i ∈ A, aggregate y b i := hsum A
      _ ≤ _ := h A

private abbrev Composition (slots total : ℕ) :=
  {b : Fin slots → ℕ // ∑ k, b k = total}

private def fiberEquivComposition (y : L → ℕ) (a : L → ℕ) :
    {b : Copies y → ℕ // aggregate y b = a} ≃ ∀ i, Composition (y i) (a i) :=
  ((Equiv.piCurry (fun (_ : L) _ => ℕ)).subtypeEquiv
    (fun _ => funext_iff)).trans Equiv.subtypePiEquivPi

/-- The left Hall index set has finite cardinality, also when either side is empty. -/
@[instance_reducible] noncomputable def fintypeHallDemands (r : L → R → Prop) : Fintype (HallDemands r) := by
  classical
  refine Fintype.ofInjective (fun x (j : R) => (⟨x.1 j, ?_⟩ : Fin (Fintype.card L + 1))) ?_
  · exact Nat.lt_succ_of_le
      ((by simpa using x.2 {j} : x.1 j ≤ (neighbors r {j}).card).trans (card_le_univ _))
  · intro x y h
    exact Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j))

/-- Transpose after cloning the capacities and then take the independent
weak-composition fibers over the original left labels. -/
noncomputable def weightedHallEquivCompositions (r : L → R → Prop) (y : L → ℕ) :
    WeightedHall r y ≃ Σ a : HallDemands (fun j i => r i j), ∀ i, Composition (y i) (a.1 i) := by
  let e := Equiv.sigmaSubtypeFiberEquivSubtype
    (p := fun b => ∀ U, ∑ c ∈ U, b c ≤ (neighbors (fun j c => cloneRel r y c j) U).card)
    (q := fun a => ∀ A, ∑ i ∈ A, a i ≤ (neighbors (fun j i => r i j) A).card)
    (aggregate y) (cloneHall_iff_aggregateHall r y)
  exact (weightedHallEquivClones r y).trans <| (hallTranspose (cloneRel r y)).trans <|
    e.symm.trans <| Equiv.sigmaCongrRight (fun a => fiberEquivComposition y a.1)

/-- Equation (13) at the weighted Hall stage. -/
theorem weightedHall_card (r : L → R → Prop) (y : L → ℕ) :
    letI := fintypeHallDemands (fun j i => r i j)
    Nat.card (WeightedHall r y) =
      ∑ a : HallDemands (fun j i => r i j), ∏ i, Nat.multichoose (y i) (a.1 i) := by
  let := fintypeHallDemands (fun j i => r i j)
  let (slots total : ℕ) : Finite (Composition slots total) :=
    Finite.of_equiv _ (Sym.equivNatSumOfFintype (Fin slots) total)
  rw [Nat.card_congr (weightedHallEquivCompositions r y), Nat.card_sigma]
  simp only [Nat.card_pi, ← Nat.card_congr (Sym.equivNatSumOfFintype (Fin _) _),
    Sym.natCard_sym_eq_multichoose, Nat.card_fin]

end ThawinrakLatticeCount
