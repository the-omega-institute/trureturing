/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisSharedCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisSharedCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For three-axis blocks joined on s shared vertices, variable-or-constant leaf weights have a division-free circuit with at most three to the s times a linear block and vertex budget. Rational permanent lower bounds transfer to this budget. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSharedVertices
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSharedCircuit

open Finset MvPolynomial Nc KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation KleinOctantSATAxisSharedVertices
set_option autoImplicit false
variable {X I : Type}
private theorem sum_cost [Fintype I] (f : I → MvPolynomial X ℚ) (s : ℕ) (h : ∀ i, Computes (f i) s) :
    Computes (∑ i, f i) (Fintype.card I*(s+1)+1) := by
  classical
  have each (i : I) : CSize (f i) s (univ.sup fun j => (f j).totalDegree) :=
    ⟨h i,le_sup (f:=fun j => (f j).totalDegree) (mem_univ i)⟩
  simpa only [card_univ] using (CSize.sum univ (fun i _ => each i)).1

private theorem prod_cost (D : Finset I) (f : I → MvPolynomial X ℚ) (s : I → ℕ)
    (h : ∀ i, Computes (f i) (s i)) : Computes (∏ i ∈ D, f i) ((∑ i ∈ D, (s i+1))+1) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa using (CSize.const (X:=X) (1:ℚ)).1
  | insert i a hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact ((h i).join ih (Or.inr rfl)).mono (by omega)

private theorem leaves [Fintype I] (w : I → X ⊕ ℚ) :
    Computes (∏ i, OmegaMatching.leaf (w i)) (2*Fintype.card I+1) := by
  have h (i : I) : Computes (OmegaMatching.leaf (w i)) 1 := by
    cases w i with
    | inl x => exact (CSize.var x).1
    | inr r => exact (CSize.const r).1
  simpa [Nat.mul_comm] using prod_cost univ _ (fun _ => 1) h

def gates (shared privateCount blocks : ℕ) := 3^shared * (2*shared+12*privateCount+14*blocks+4)+1

variable {S C : Type} {B P J : C → Type}
variable [Fintype S] [Fintype C] [∀ c, Fintype (B c)] [∀ c, Fintype (P c)] [∀ c, Fintype (J c)]
variable (attach : (c : C) → B c → S) (faces : (c : C) → Faces (B c ⊕ P c) (J c))
variable (seed : (c : C) → J c) (conn : ∀ c j, Relation.ReflTransGen (Touch (faces c)) (seed c) j)
variable (cover : ∀ c v, ∃ j i, faces c j i=v)

include seed conn cover

theorem circuit (w : Vertex S P → Axis → X ⊕ ℚ) :
    Statement.Computes (value attach faces (fun v t => OmegaMatching.leaf (w v t)))
      (gates (Fintype.card S) (∑ c, Fintype.card (P c)) (Fintype.card C)) := by
  classical
  rw [factor]
  let block (x : S → Axis) (c : C) :=
    ∑ z : Extension attach faces x c, ∏ p : P c, OmegaMatching.leaf (w (.inr ⟨c,p⟩) (z.val.val (.inr p)))
  let perBlock (c : C) := 12*Fintype.card (P c)+13
  have localCost (x : S → Axis) (c : C) : Computes (block x c) (perBlock c) := by
    have h := sum_cost (fun z : Extension attach faces x c =>
      ∏ p : P c, OmegaMatching.leaf (w (.inr ⟨c,p⟩) (z.val.val (.inr p)))) (2*Fintype.card (P c)+1)
      (fun z => leaves (fun p => w (.inr ⟨c,p⟩) (z.val.val (.inr p))))
    have le := Nat.mul_le_mul_right (2*Fintype.card (P c)+1+1) (six attach faces c (seed c) (conn c) (cover c) x)
    exact h.mono (by dsimp [perBlock]; omega)
  let shared (x : S → Axis) := ∏ s, OmegaMatching.leaf (w (.inl s) (x s))
  let oneCost := 2*Fintype.card S+12*(∑ c, Fintype.card (P c))+14*Fintype.card C+3
  have each (x : S → Axis) : Computes (shared x * ∏ c, block x c) oneCost := by
    have pub := leaves (fun s => w (.inl s) (x s))
    have priv := prod_cost univ (block x) perBlock (localCost x)
    apply (pub.join priv (Or.inr rfl)).mono
    simp [oneCost,perBlock,Finset.sum_add_distrib,Nat.mul_comm,←Finset.sum_mul]
    omega
  have h := sum_cost (fun x => shared x * ∏ c, block x c) oneCost each
  have size : Fintype.card (S → Axis)*(oneCost+1)+1=gates (Fintype.card S) (∑ c, Fintype.card (P c)) (Fintype.card C) := by
    simp [gates,oneCost,Axis,Nat.add_assoc]
  exact size ▸ h

theorem permanent_limit :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : Vertex S P → Axis → (Fin n × Fin n) ⊕ ℚ,
      value attach faces (fun v t => OmegaMatching.leaf (w v t)) = Statement.perm ℚ n →
      Statement.Beyond (1/1600^2) n (gates (Fintype.card S) (∑ c, Fintype.card (P c)) (Fintype.card C)) := by
  obtain ⟨n₀,lb⟩ := OmegaMatching.rationalPermanentFixed
  refine ⟨n₀,fun n hn w eq => lb n hn _ ?_⟩
  rw [←eq]
  exact circuit attach faces seed conn cover w

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSharedCircuit
