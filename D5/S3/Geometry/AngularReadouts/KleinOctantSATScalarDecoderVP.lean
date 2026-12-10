/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATScalarDecoderVP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATScalarDecoderVP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Distinguish VP postprocessing of k or fewer fixed scalar answers from linear-size postprocessing of k+1 answers. The lower bound already holds on cubic-bit integer inputs. Upper circuits count constants and input gates. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPolynomialQueryTradeoff
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Final.CClasses

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarDecoderVP
open Filter Finset MvPolynomial
open KleinOctantSATScalarGridExtension (ReadsGrid)
open KleinOctantSATTwoClauseFixedNodes (fileValue)
set_option autoImplicit false

def family (r : ℕ → ℕ) (p : (k : ℕ) → MvPolynomial (Fin (r k)) ℚ) : Statement.Family ℚ :=
  {vars := fun k => Fin (r k), poly := p}

theorem eventually_pow_add_lt_two_pow (a : ℕ) : ∀ᶠ k : ℕ in atTop, k^a+a<2^k := by
  have h : ∀ᶠ k : ℕ in atTop, (k : ℝ)^(a+1)/(2:ℝ)^k<1 :=
    (tendsto_pow_const_div_const_pow_of_one_lt (a+1) (by norm_num : (1:ℝ)<2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [h,eventually_ge_atTop (a+2)] with k hk hka
  have strict : k^(a+1)<2^k := by
    have bound := (div_lt_iff₀ (by positivity : (0:ℝ)<2^k)).mp hk
    exact_mod_cast (by simpa only [one_mul] using bound : (k : ℝ)^(a+1)<(2:ℝ)^k)
  have one : 1≤k^a := Nat.one_le_pow _ _ (by omega)
  apply lt_of_le_of_lt _ strict
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_right (k^a) hka]

/-- Any family of correct polynomial decoders of polynomially bounded degree eventually needs k+1 queries. -/
theorem eventually_many (r : ℕ → ℕ) (t : (k : ℕ) → Fin (r k) → ℚ)
    (ht : ∀ k i,0≤t k i) (p : (k : ℕ) → MvPolynomial (Fin (r k)) ℚ)
    (reads : ∀ k,ReadsGrid k (2^k) (t k) (p k))
    (degree : ∃ a : ℕ,∀ k,(p k).totalDegree≤k^a+a) : ∀ᶠ k : ℕ in atTop, k+1≤r k := by
  obtain ⟨a,ha⟩ := degree
  filter_upwards [eventually_pow_add_lt_two_pow a,eventually_ge_atTop 1] with k growth pos
  by_contra! few
  have hN : 1<2^k := Nat.one_lt_two_pow_iff.mpr (by omega)
  have lb := KleinOctantSATPolynomialQueryTradeoff.grid_lower pos (by omega : r k≤k) hN (t k) (ht k) (p k) (reads k)
  exact (not_lt_of_ge lb) ((ha k).trans_lt growth)

theorem vp_queries (r : ℕ → ℕ) (t : (k : ℕ) → Fin (r k) → ℚ)
    (ht : ∀ k i,0≤t k i) (p : (k : ℕ) → MvPolynomial (Fin (r k)) ℚ)
    (reads : ∀ k,ReadsGrid k (2^k) (t k) (p k))
    (vp : family r p∈Statement.VP ℚ) : ∀ᶠ k : ℕ in atTop, k+1≤r k := by
  obtain ⟨a,ha⟩ := vp
  exact eventually_many r t ht p reads ⟨a,fun k => (ha k).2.1⟩

/-- Nonuniform rational constants are counted as gates. Only the scalar answers are input variables. -/
theorem vp_upper :
    ∃ (t : (k : ℕ) → Fin (k+1) → ℚ) (p : (k : ℕ) → MvPolynomial (Fin (k+1)) ℚ),
      family (·+1) p∈Statement.VP ℚ ∧ ∀ k, (∀ i,0≤t k i) ∧
        Nc.CSize (p k) (4*(k+1)+1) 1 ∧
        ∀ A : Matrix (Fin k) (Fin k) ℚ, eval (fun j => fileValue A (t k j)) (p k)=A.permanent := by
  have rows (k : ℕ) := (KleinOctantSATTwoClauseFixedNodes.file_optimal (k:=k) (r:=0)).1
  choose t c ht hc using rows
  let p (k : ℕ) : MvPolynomial (Fin (k+1)) ℚ := ∑ j, C (c k j)*X j
  have gates (k : ℕ) : Nc.CSize (p k) (4*(k+1)+1) 1 := by
    simpa [p,Nat.mul_comm] using Nc.CSize.sum univ
      (fun (i : Fin (k+1)) _ => (Nc.CSize.const (c k i)).mul (Nc.CSize.var i))
  refine ⟨t,p,⟨10,fun k => ?_⟩,fun k => ⟨ht k,gates k,?_⟩⟩
  · have bound : 4*(k+1)+1≤k^10+10 := by
      rcases k with _ | _ | k
      · decide
      · decide
      · have h : (k+2)^3≤(k+2)^10 := Nat.pow_le_pow_right (by omega) (by decide)
        change 4*((k+2)+1)+1≤(k+2)^10+10
        apply le_trans _ (Nat.add_le_add_right h 10)
        nlinarith [Nat.zero_le (k^3),Nat.zero_le (k^2)]
    change Fintype.card (Fin (k+1))≤_ ∧ (p k).totalDegree≤_ ∧ _
    rw [Fintype.card_fin]
    exact ⟨by omega,(gates k).2.trans (by omega),(gates k).1.mono bound⟩
  · intro A
    simpa only [p,map_sum,map_mul,eval_C,eval_X] using (hc k A).symm

end D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarDecoderVP
