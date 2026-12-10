/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMultipleCutBudget
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMultipleCutBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A sum of independently partitioned exact rational queries, or a disjunction of independently partitioned matching certificates, obeys an exponential lower bound on the sum of their widths weighted by their binary partition distances to any reference midpoint. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBinaryCutRank
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCutReassignment

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMultipleCutBudget
set_option autoImplicit false

open Finset Matrix KleinOctantSATBalancedCellPacking KleinOctantSATOrderedPermanentProbe
open KleinOctantSATBinaryCutRank KleinOctantSATOrderedCutBounds KleinOctantSATCutReassignment

variable {n : ℕ} {T : Type*} [Fintype T]
abbrev Bits (n : ℕ) := Cell n → Bool
def adjacency (x : Bits n) : Square n := fun i j => if x (i,j) then 1 else 0
private def encode (A : Square n) : Bits n := fun p => decide (A p.1 p.2=1)

private theorem recover (D : Finset (Cell n)) (A B : Square n) (a : Binary A) (b : Binary B) :
    adjacency (mergeBits D (encode A) (encode B))=splice D A B := by
  ext i j
  by_cases h : (i,j)∈D
  · rcases a i j with ha|ha <;> simp [adjacency,mergeBits,encode,splice,h,ha]
  · rcases b i j with hb|hb <;> simp [adjacency,mergeBits,encode,splice,h,hb]

variable (Q : T → Finset (Cell n)) (J : T → Type*) [∀ t,Fintype (J t)]

def budget (D : Finset (Cell n)) := ∑ t,Fintype.card (J t)*2^(distance D (Q t))

private abbrev Channel (D : Finset (Cell n)) := (t : T) × (J t × Guess D (Q t))

private theorem channels (D : Finset (Cell n)) : Fintype.card (Channel Q J D)=budget Q J D := by
  simp [Channel,budget,distance,pow_add]

/-- Local functions can depend on the query's entire assigned half and can have
arbitrary rational signs. Only correctness on binary inputs is required. -/
theorem exact_budget (order : Cell n ≃ Fin (n*n))
    (L : ∀ t,J t → View (Q t) → ℚ) (R : ∀ t,J t → Outside (Q t) → ℚ)
    (correct : ∀ x,(adjacency x).permanent =
      ∑ t,∑ j,L t j (readLeft (Q t) x)*R t j (readRight (Q t) x)) :
    2^(n/8)≤budget Q J (firstHalf order) := by
  classical
  let D := firstHalf order
  rw [←channels]
  apply binary_exact_width order
    (fun A (p : Channel Q J D) => leftWeight D (Q p.1) (L p.1 p.2.1) (encode A) p.2.2)
    (fun B (p : Channel Q J D) => rightWeight D (Q p.1) (R p.1 p.2.1) (encode B) p.2.2)
  intro A B a b
  rw [←recover _ _ _ a b,correct,Fintype.sum_sigma]
  apply sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  exact expand D (Q t) (L t j) (R t j) (encode A) (encode B)

/-- An accepting query and its certificate may be selected existentially on
each input. The list of partitions is fixed in advance. -/
theorem witness_budget (order : Cell n ≃ Fin (n*n))
    (L : ∀ t,J t → View (Q t) → Prop) (R : ∀ t,J t → Outside (Q t) → Prop)
    (correct : ∀ x,0<(adjacency x).permanent ↔
      ∃ t j,L t j (readLeft (Q t) x) ∧ R t j (readRight (Q t) x)) :
    2^(n/8)≤budget Q J (firstHalf order) := by
  classical
  let D := firstHalf order
  rw [←channels]
  apply witness_width order
    (fun A (p : Channel Q J D) => leftAccept D (Q p.1) (L p.1 p.2.1) (encode A) p.2.2)
    (fun B (p : Channel Q J D) => rightAccept D (Q p.1) (R p.1 p.2.1) (encode B) p.2.2)
  intro A B a b
  rw [←recover _ _ _ a b,correct]
  constructor
  · rintro ⟨t,j,h⟩
    obtain ⟨z,hz⟩ := (accept D (Q t) (L t j) (R t j) (encode A) (encode B)).mp h
    exact ⟨⟨t,j,z⟩,hz⟩
  · rintro ⟨⟨t,j,z⟩,hz⟩
    exact ⟨t,j,(accept D (Q t) (L t j) (R t j) (encode A) (encode B)).mpr ⟨z,hz⟩⟩

theorem uniform_budget (D : Finset (Cell n)) (w d : ℕ)
    (width : ∀ t,Fintype.card (J t)≤w) (moved : ∀ t,distance D (Q t)≤d) :
    budget Q J D≤Fintype.card T*w*2^d := by
  calc
    _ ≤ ∑ _ : T,w*2^d := sum_le_sum fun t _ => Nat.mul_le_mul (width t)
      (Nat.pow_le_pow_right (by decide) (moved t))
    _ = _ := by simp [Nat.mul_assoc]

theorem eight_faces_at_208 : 8*(64:ℕ)^3*2^4 < 2^(208/8) := by decide


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMultipleCutBudget
