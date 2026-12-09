/- GID: D5/S3/Geometry/AngularReadouts/ExactOneJointChordSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneJointChordSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Enumerating incident edge choices and residual chord bits computes the original weighted witness sum, counting each supported matching exactly once. -/
import D5.S3.Geometry.AngularReadouts.ExactOneJointChordDecoder

namespace D5.S3.Geometry.AngularReadouts.ExactOneJointChordSum
open ExactOneJointChordDensity ExactOneChordDensity ExactOneJointChordDecoder ExactOneChordParity
open ExactOneMatchingChordCode ExactOneMatchingSupport ExactOneMatchingWeights ExactOneChordEquality
open ExactOneChordTrace SignedMatchingIsolation Finset
set_option autoImplicit false
variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] {R : Type*} [CommSemiring R]

abbrev Choices (E : Edges n) (p : Perm n) (v : J → Vertex n) :=
  ((j : J) → ↥(star E (v j))) × Code (residual E p v)

def term (E : Edges n) (p : Perm n) (v : J → Vertex n) (A : Matrix (Fin n) (Fin n) R) (x : Choices E p v) :=
  (decode E p v (fun j => (x.1 j).val) x.2).elim 0 (fun f => ∏ j, A (f j) j)

def evaluate (E : Edges n) (p : Perm n) (v : J → Vertex n) (A : Matrix (Fin n) (Fin n) R) :=
  ∑ x, term E p v A x

theorem choices_card (E : Edges n) (p : Perm n) (v : J → Vertex n) :
    Fintype.card (Choices E p v)=(∏ j, (star E (v j)).card)*2^rank (residual E p v) := by
  simp only [Choices,Code,Fintype.card_prod,Fintype.card_pi,Fintype.card_coe,Fintype.card_bool,
    prod_const,card_univ,Fintype.card_fin]

theorem evaluate_eq (E : Edges n) (p : Perm n) (v : J → Vertex n) (A : Matrix (Fin n) (Fin n) R) :
    evaluate E p v A=total E A := by
  let := supportedType E
  let pack (q : {q : Perm n // Supported E q}) : Choices E p v :=
    (fun j => ⟨cellAt q.val (v j),in_star E q.property _⟩,encode (residual E p v) q.val)
  have back (q : {q : Perm n // Supported E q}) :
      decode E p v (fun j => ((pack q).1 j).val) (pack q).2=some (q.val : Fin n → Fin n) :=
    roundtrip E p q.val q.property v
  have inj : Function.Injective pack := by
    intro x y eq
    have same := congrArg (fun z : Choices E p v => decode E p v (fun j => (z.1 j).val) z.2) eq
    rw [back,back] at same
    exact Subtype.ext (Equiv.ext (congrFun (Option.some.inj same)))
  let emb : {q : Perm n // Supported E q} ↪ Choices E p v := ⟨pack,inj⟩
  rw [terms]
  symm
  calc
    _ = ∑ q, term E p v A (emb q) := by
      apply sum_congr rfl
      intro q _
      simp only [term,emb,Function.Embedding.coeFn_mk,back,Option.elim_some]
    _ = ∑ x ∈ univ.map emb, term E p v A x := (sum_map ..).symm
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro x _ outside
      cases h : decode E p v (fun j => (x.1 j).val) x.2 with
      | none => simp [term,h]
      | some f =>
        obtain ⟨q,hq,_,heads,bits⟩ := (decode_iff E p v _ _ f).mp h
        exact False.elim (outside (mem_map.mpr ⟨⟨q,hq⟩,mem_univ _,Prod.ext (funext (fun j => Subtype.ext (heads j).symm)) bits⟩))

/-- Clearing all input denominators by a common scale multiplies every witness weight by c^n. -/
theorem scale (E : Edges n) (p : Perm n) (v : J → Vertex n) (A : Matrix (Fin n) (Fin n) R) (c : R) :
    evaluate E p v (fun i j => c*A i j)=c^n*evaluate E p v A := by
  let := supportedType E
  let scaled : Matrix (Fin n) (Fin n) R := fun i j => c*A i j
  change evaluate E p v scaled=_
  rw [evaluate_eq E p v scaled,evaluate_eq E p v A,terms E scaled,terms E A,mul_sum]
  apply sum_congr rfl
  intro q _
  simp [scaled,prod_mul_distrib]

omit [DecidableEq J] in
/-- This bounds intermediate sums for any ordering of the candidate descriptions. -/
theorem partial_bound (E : Edges n) (p : Perm n) (v : J → Vertex n) (A : Matrix (Fin n) (Fin n) ℤ)
    (Z : ℕ) (bound : ∀ i j, |A i j|≤(Z:ℤ)) (U : Finset (Choices E p v)) :
    |∑ x ∈ U, term E p v A x|≤(U.card:ℤ)*(Z:ℤ)^n := by
  calc
    _ ≤ ∑ x ∈ U, |term E p v A x| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _x ∈ U, (Z:ℤ)^n := by
      apply sum_le_sum
      intro x _
      cases h : decode E p v (fun j => (x.1 j).val) x.2 with
      | none => simp [term,h]
      | some f =>
        simp only [term,h,Option.elim_some,abs_prod]
        calc
          _ ≤ ∏ _j : Fin n, (Z:ℤ) := Finset.prod_le_prod₀ (fun j _ => abs_nonneg (A (f j) j)) (fun j _ => bound (f j) j)
          _ = _ := by simp
    _ = _ := by simp


end D5.S3.Geometry.AngularReadouts.ExactOneJointChordSum
