import NativeDyadic
import Mathlib.Analysis.SpecificLimits.Normed

namespace NativeHopfNormal
open NativeWords Filter
noncomputable section

def tail (f : ℕ → ℝ) (n : ℕ) := ∑' j : ℕ, f (2^j*n)

theorem invert (f : ℕ → ℝ) (hf : controlled f) :
    controlled (tail f) ∧ delta2 (tail f) =ᶠ[atTop] f := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  have a (n : ℕ) (hn : N ≤ n) :
      |tail f n| ≤ 4*C*windowRate n ∧ delta2 (tail f) n = f n := by
    have large (j : ℕ) : N ≤ 2^j*n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have step (j : ℕ) : windowRate (2^j*n) ≤ windowRate n*(3/4:ℝ)^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        have e := (hN _ (large j)).2
        rw [pow_succ' (2:ℕ),mul_assoc,pow_succ]
        linarith
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num : (3/4:ℝ) < 1)).mul_left (C*windowRate n)
    have ub (j : ℕ) : ‖f (2^j*n)‖ ≤ C*windowRate n*(3/4:ℝ)^j := by
      rw [Real.norm_eq_abs,mul_assoc]
      exact (hN _ (large j)).1.trans (mul_le_mul_of_nonneg_left (step j) hC)
    have hs : Summable (fun j : ℕ => f (2^j*n)) := .of_norm_bounded hg.summable ub
    constructor
    · rw [tail,← Real.norm_eq_abs]
      have hnrm := Summable.of_nonneg_of_le (fun j => norm_nonneg _) ub hg.summable
      apply (norm_tsum_le_tsum_norm hnrm).trans
      apply (hnrm.tsum_le_tsum ub hg.summable).trans
      rw [hg.tsum_eq]
      exact le_of_eq (by ring)
    · rw [delta2,tail,tail,hs.tsum_eq_zero_add]
      simp only [pow_succ,mul_assoc,pow_zero,one_mul,add_sub_cancel_right]
  exact ⟨⟨4*C,by positivity,eventually_atTop.2 ⟨N,fun n hn => (a n hn).1⟩⟩,
    eventually_atTop.2 ⟨N,fun n hn => (a n hn).2⟩⟩

def branch (x : ℝ) : ℤ := ⌊x/256+1/2⌋
def reduceArc (x : ℝ) := x - 256*(branch x:ℝ)

theorem nearest (x : ℝ) : circular x = |reduceArc x| := by
  have h : |x+256*((-branch x:ℤ):ℝ)| ≤ 128 := by
    rw [abs_le,Int.cast_neg]
    unfold branch
    constructor <;> linarith [Int.floor_le (x/256+1/2),Int.lt_floor_add_one (x/256+1/2)]
  rw [← circular_shift x (-branch x),circular_small _ h,Int.cast_neg,mul_neg,← sub_eq_add_neg]
  rfl

theorem normal (f : ℕ → ℝ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, circular (threeScale f n) ≤ C*windowRate n) ↔
    ∃ r : ℕ → ℝ, controlled r ∧ ∀ᶠ n in atTop,
      ∃ k : ℤ, threeScale (fun i => f i - r i) n = 256*(k:ℝ) := by
  have id2 (g : ℕ → ℝ) : threeScale g = delta2 (delta2 g) := by
    funext n
    unfold threeScale delta2
    rw [show 2*(2*n) = 4*n by omega]
    ring
  constructor
  · rintro ⟨C,hC,h⟩
    let a := fun n => reduceArc (threeScale f n)
    have ha : controlled a := by
      refine ⟨C,hC,?_⟩
      filter_upwards [h] with n hn
      rwa [nearest] at hn
    obtain ⟨hb,eb⟩ := invert a ha
    obtain ⟨hr,er⟩ := invert (tail a) hb
    refine ⟨tail (tail a),hr,?_⟩
    filter_upwards [eb,er,twice_top.eventually er] with n b c d
    refine ⟨branch (threeScale f n),?_⟩
    have q : threeScale (tail (tail a)) n = a n := by
      rw [id2,delta2,c,d]
      exact b
    change threeScale (tail (tail a)) n = threeScale f n - 256*(branch (threeScale f n):ℝ) at q
    unfold threeScale at q ⊢
    linarith
  · rintro ⟨r,hr,h⟩
    obtain ⟨C,hC,hb⟩ := forward _ (forward _ hr)
    refine ⟨C,hC,?_⟩
    filter_upwards [h,hb] with n hn b
    obtain ⟨k,hk⟩ := hn
    have e : threeScale f n = threeScale r n + 256*(k:ℝ) := by
      unfold threeScale at hk ⊢
      linarith
    rw [e,circular_shift,id2]
    have ub (x : ℝ) : circular x ≤ |x| := by
      have hl : BddBelow (Set.range (fun k : ℤ => |x - 256*(k:ℝ)|)) :=
        ⟨0,by rintro _ ⟨k,rfl⟩; exact abs_nonneg _⟩
      simpa [circular] using ciInf_le hl (0:ℤ)
    exact (ub _).trans b

#print axioms invert
#print axioms normal
end
end NativeHopfNormal
