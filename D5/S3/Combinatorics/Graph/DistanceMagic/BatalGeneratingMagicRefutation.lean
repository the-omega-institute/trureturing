/- GID: D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.AdjMatrix]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation.claim; result=D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation.result; claim=D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation.claim
   digest: A twelve-vertex distance magic graph refutes Batal's Conjecture 4.4. -/

/-
admission_basis: open-problem-resolution (#22800, Refuted)
Direct frozen dependencies: none (pinned Mathlib only).
-/

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

/-! Refutation of Batal's Conjecture 4.4 using an order-twelve graph and binary adjacency. -/

open scoped BigOperators Matrix

namespace Trureturing.OpenProblems.BatalDistanceMagic

/-- Section 1: a bijection onto {1,...,|V|} with constant integer open-neighborhood sums. -/
private def IsOrdinaryDistanceMagic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ ℓ : V ≃ {k : ℕ // 1 ≤ k ∧ k ≤ Fintype.card V},
    ∃ c : ℤ, ∀ v : V, ∑ u ∈ G.neighborFinset v, ((ℓ u).val : ℤ) = c

/-- Section 1: an unrestricted map whose open-neighborhood sums have a common group value. -/
private def IsGammaMagicMap {V Γ : Type*} [Fintype V] [AddCommGroup Γ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Γ) : Prop :=
  ∃ γ : Γ, ∀ v : V, ∑ u ∈ G.neighborFinset v, f u = γ

/-- Definition 1.1 requires the labels to generate the whole additive group. -/
private def IsGenerating {V Γ : Type*} [AddCommGroup Γ] (f : V → Γ) : Prop :=
  AddSubgroup.closure (Set.range f) = ⊤

/-- Conjecture 4.4, with all graph, group, finiteness and cardinality quantifiers explicit. -/
def claim : Prop :=
  ∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    IsOrdinaryDistanceMagic G →
      ∀ (Γ : Type) (_ : AddCommGroup Γ) (_ : Fintype Γ),
        Fintype.card Γ = Fintype.card V →
          ∃ f : V → Γ, IsGammaMagicMap G f ∧ IsGenerating f

private abbrev Vertex := Fin 12
private abbrev Bit := ZMod 2
private abbrev Labels := ZMod 2 × ZMod 2 × ZMod 3

/-- Each row has vertex 1 in its low bit. -/
private def adjacencyRows : Vertex → ℕ :=
  ![0x136, 0x509, 0x491, 0x292, 0x42d, 0x851, 0x4a0, 0x44c, 0xa03, 0x908, 0x0d6, 0x320]

private def adjacent (v w : Vertex) : Bool :=
  (adjacencyRows v).testBit w.val

private def graph : SimpleGraph Vertex where
  Adj v w := adjacent v w = true
  symm := ⟨by
    have checked : ∀ v w : Vertex, adjacent v w = adjacent w v := by decide +kernel
    intro v w h
    exact (checked v w).symm.trans h⟩
  loopless := ⟨by decide +kernel⟩

private instance : DecidableRel graph.Adj :=
  fun v w => inferInstanceAs (Decidable (adjacent v w = true))

private def ordinaryLabel (v : Vertex) : ℕ := v.val + 1

private def ordinaryLabelEquiv :
    Vertex ≃ {k : ℕ // 1 ≤ k ∧ k ≤ Fintype.card Vertex} where
  toFun v := ⟨ordinaryLabel v, Nat.succ_le_succ (Nat.zero_le v.val),
    (Fintype.card_fin 12).symm ▸ v.isLt⟩
  invFun k := ⟨k.val - 1, by
    have hlo : 1 ≤ k.val := k.property.1
    have hhi : k.val ≤ 12 := k.property.2
    omega⟩
  left_inv v := Fin.ext (Nat.add_sub_cancel _ _)
  right_inv k := Subtype.ext (Nat.sub_add_cancel k.property.1)

private theorem ordinary_magic (v : Vertex) :
    (∑ w ∈ graph.neighborFinset v, ordinaryLabel w) = 25 := by
  have checked : ∀ v : Vertex,
      (∑ w ∈ Finset.univ.filter (graph.Adj v), ordinaryLabel w) = 25 := by decide +kernel
  rw [SimpleGraph.neighborFinset_eq_filter]
  exact checked v

private def adjacency : Matrix Vertex Vertex Bit := graph.adjMatrix Bit

private def inverseRows : Vertex → ℕ :=
  ![0x30e, 0xcdd, 0x53b, 0xb57, 0xcce, 0xf84, 0xc1a, 0xd32, 0xaad, 0xd29, 0x2f6, 0x3fa]

private def leftInverse : Matrix Vertex Vertex Bit :=
  Matrix.of fun v w => if (inverseRows v).testBit w.val then 1 else 0

private theorem inverse_mul_adjacency : leftInverse * adjacency = 1 := by
  have checked : ∀ v w : Vertex,
      (leftInverse * adjacency) v w = (if v = w then (1 : Bit) else 0) := by
    decide +kernel
  simp only [← Matrix.one_apply] at checked
  exact Matrix.ext checked

private def parity (v : Vertex) : Bit := ordinaryLabel v

private theorem adjacency_parity : adjacency *ᵥ parity = fun _ => 1 := by
  exact funext (by decide +kernel)

/-- Any additive image in F₂ of a magic map is a scalar multiple of the parity vector. -/
private theorem scalar_labels (φ : Labels →+ Bit) (f : Vertex → Labels) (γ : Labels)
    (hmagic : ∀ v, (∑ w ∈ graph.neighborFinset v, f w) = γ) :
    (φ ∘ f) = φ γ • parity := by
  have hsum : adjacency *ᵥ (φ ∘ f) = fun _ => φ γ := by
    funext v
    rw [adjacency, SimpleGraph.adjMatrix_mulVec_apply]
    change (∑ w ∈ graph.neighborFinset v, φ (f w)) = φ γ
    rw [← map_sum, hmagic v]
  have hparity : adjacency *ᵥ (φ γ • parity) = fun _ => φ γ := by
    rw [Matrix.mulVec_smul, adjacency_parity]
    funext v
    simp [Pi.smul_apply, smul_eq_mul]
  calc
    (φ ∘ f) = leftInverse *ᵥ (adjacency *ᵥ (φ ∘ f)) := by
      rw [Matrix.mulVec_mulVec, inverse_mul_adjacency, Matrix.one_mulVec]
    _ = leftInverse *ᵥ (adjacency *ᵥ (φ γ • parity)) := by rw [hsum, hparity]
    _ = φ γ • parity := by
      rw [Matrix.mulVec_mulVec, inverse_mul_adjacency, Matrix.one_mulVec]

private def project : Labels →+ Bit × Bit where
  toFun x := (x.1, x.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

private def functional (a b : Bit) : (Bit × Bit) →+ Bit where
  toFun x := a * x.1 + b * x.2
  map_zero' := by simp
  map_add' x y := by
    change a * (x.1 + y.1) + b * (x.2 + y.2) =
      (a * x.1 + b * x.2) + (a * y.1 + b * y.2)
    simp only [mul_add, add_assoc, add_left_comm]

private theorem annihilator : ∀ c : Bit × Bit,
    ∃ a b : Bit, a * c.1 + b * c.2 = 0 ∧ (a ≠ 0 ∨ b ≠ 0) := by decide +kernel

private theorem no_generating_magic (f : Vertex → Labels) (γ : Labels)
    (hmagic : ∀ v, (∑ w ∈ graph.neighborFinset v, f w) = γ)
    (hgen : AddSubgroup.closure (Set.range f) = ⊤) : False := by
  obtain ⟨a, b, hγ, hnonzero⟩ := annihilator (project γ)
  let φ := (functional a b).comp project
  have hφ : φ γ = 0 := hγ
  have hlabels : φ ∘ f = 0 := by
    rw [scalar_labels φ f γ hmagic, hφ, zero_smul]
  have hclosure : AddSubgroup.closure (Set.range f) ≤ φ.ker := by
    apply (AddSubgroup.closure_le φ.ker).mpr
    rintro _ ⟨v, rfl⟩
    exact congrFun hlabels v
  rw [hgen] at hclosure
  have hkill (x : Labels) : φ x = 0 := hclosure (show x ∈ (⊤ : AddSubgroup Labels) by simp)
  have ha : a = 0 := by simpa [φ, functional, project] using hkill (1, 0, 0)
  have hb : b = 0 := by simpa [φ, functional, project] using hkill (0, 1, 0)
  exact hnonzero.elim (fun h => h ha) (fun h => h hb)

/-- A twelve-vertex graph refutes Batal's Conjecture 4.4. -/
theorem result : ¬ claim := by
  intro h
  have hlabel : IsOrdinaryDistanceMagic graph := by
    refine ⟨ordinaryLabelEquiv, 25, fun v => ?_⟩
    change (∑ w ∈ graph.neighborFinset v, (ordinaryLabel w : ℤ)) = 25
    rw [← Nat.cast_sum, ordinary_magic v]
    rfl
  have hcard : Fintype.card Labels = Fintype.card Vertex := by
    simp [Labels, Vertex, Fintype.card_prod, ZMod.card]
  obtain ⟨f, ⟨γ, hmagic⟩, hgen⟩ :=
    h Vertex inferInstance graph inferInstance hlabel Labels inferInstance inferInstance hcard
  exact no_generating_magic f γ hmagic hgen

end Trureturing.OpenProblems.BatalDistanceMagic
