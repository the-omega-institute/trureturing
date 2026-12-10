/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseResidueBounds
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseResidueBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the modulus, every queried weight and the integer oracle answer in binary using the number of board literals and the entry precision. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseResidue

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseResidueBounds
open Finset ThreeLiteralRookClauses
open KleinOctantSATTwoClauseResidue (partition signed residue)
open KleinOctantSATTwoClauseRookCurve (BoardModel)
set_option autoImplicit false
variable {k : ℕ}

abbrev slots (k : ℕ) := Area k+k
def exponent (k b : ℕ) := slots k*(b+1)
def radius (k b : ℕ) : ℕ := 2^exponent k b
def modulus (k b : ℕ) : ℤ := 2*(radius k b : ℤ)+1

private theorem card_models (k : ℕ) : Fintype.card (BoardModel k)≤2^(slots k) := by
  simpa using Fintype.card_le_of_injective (fun a : BoardModel k => a.val) Subtype.coe_injective

theorem partition_bound (w : Fin (slots k) → ℤ) (b : ℕ) (hw : ∀ i, (w i).natAbs≤2^b) :
    (partition w).natAbs≤radius k b := by
  have one (a : BoardModel k) : (∏ s, if a.val s then w s else 1).natAbs ≤ (2^b)^(slots k) := by
    change Int.natAbsHom (∏ s, if a.val s then w s else 1)≤_
    rw [map_prod]
    calc
      _ ≤ ∏ _s : Fin (slots k), 2^b := by
        apply prod_le_prod (fun s _ => ?_)
        cases a.val s <;> simp [hw,Int.natAbsHom,Nat.one_le_two_pow]
      _ = _ := by simp
  calc
    (partition w).natAbs ≤ ∑ a : BoardModel k, (∏ s, if a.val s then w s else 1).natAbs :=
      Int.natAbs_sum_le ..
    _ ≤ ∑ _a : BoardModel k, (2^b)^(slots k) := sum_le_sum (fun a _ => one a)
    _ = Fintype.card (BoardModel k)*(2^b)^(slots k) := by simp
    _ ≤ 2^(slots k)*(2^b)^(slots k) := Nat.mul_le_mul_right _ (card_models k)
    _ = radius k b := by rw [←pow_mul,←pow_add]; congr 1; unfold exponent; ring

theorem signed_bound (A : Matrix (Fin k) (Fin k) ℤ) (b : ℕ) (hA : ∀ i j, (A i j).natAbs≤2^b)
    (s : Fin (slots k)) : (signed A s).natAbs≤2^b := by
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective s
  cases u with
  | inl c =>
    simp only [signed,ThreeLiteralReverseProjection.substitution,Equiv.symm_apply_apply,Sum.elim_inl]
    exact hA _ _
  | inr i => simp [signed,ThreeLiteralReverseProjection.substitution,Nat.one_le_two_pow]

theorem modulus_pos (k b : ℕ) : 0 < modulus k b := by unfold modulus; positivity

theorem residue_bits (w : Fin (slots k) → ℤ) (b : ℕ) (s : Fin (slots k)) :
    0≤residue (modulus k b) w s ∧ (residue (modulus k b) w s).natAbs.size≤exponent k b+2 := by
  let M := modulus k b
  have pos : 0<M := modulus_pos k b
  have lo := Int.emod_nonneg (w s) pos.ne'
  have hi := Int.emod_lt_of_pos (w s) pos
  refine ⟨lo,Nat.size_le.mpr ?_⟩
  have cast : (((w s%M).natAbs : ℕ) : ℤ)=w s%M := by omega
  change (w s%M).natAbs<2^(exponent k b+2)
  rw [pow_add]
  have bound : M≤(2:ℤ)^exponent k b*2^2 := by
    dsimp only [M,modulus,radius]
    push_cast
    have : (0:ℤ)<2^exponent k b := by positivity
    omega
  exact_mod_cast (show (((w s%M).natAbs : ℕ) : ℤ)<((2:ℤ)^exponent k b*2^2) by omega)

theorem answer_bits (w : Fin (slots k) → ℤ) (b : ℕ) :
    0≤partition (residue (modulus k b) w) ∧
    (partition (residue (modulus k b) w)).natAbs.size≤exponent k (exponent k b+2)+1 := by
  constructor
  · apply sum_nonneg; intro a _
    apply prod_nonneg; intro s _
    cases a.val s <;> simp [residue,Int.emod_nonneg _ (modulus_pos k b).ne']
  · have h := partition_bound (residue (modulus k b) w) (exponent k b+2) (fun s =>
      (Nat.size_le.mp (residue_bits w b s).2).le)
    apply Nat.size_le.mpr
    unfold radius at h
    rw [pow_succ]
    have : 0<2^exponent k (exponent k b+2) := Nat.two_pow_pos _
    omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseResidueBounds
