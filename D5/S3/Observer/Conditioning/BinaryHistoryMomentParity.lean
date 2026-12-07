/- GID: D5/S3/Observer/Conditioning/BinaryHistoryMomentParity
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/BinaryHistoryMomentParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For binary retain-or-redraw histories the first unmatched moment changes every word probability by the same magnitude and the parity of its failures sets the sign. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.BinaryHistoryMomentParity

def observe (s : ℕ → ℝ) (b : Bool) (k : ℕ) : ℝ :=
  if b then s (k+1) else s k - s (k+1)

/-- The prior, weighted by the likelihood of a most-recent-first history. -/
def prior (M : ℕ → ℝ) (r : ℝ) : List Bool → ℕ → ℝ
  | [], k => M k
  | b::w, k => r*observe (prior M r w) b k + (1-r)*observe (prior M r w) b 0*M k

def word (M : ℕ → ℝ) (r : ℝ) (b : Bool) (w : List Bool) := observe (prior M r w) b 0

def sign (b : Bool) : ℝ := if b then 1 else -1

def parity : List Bool → ℝ
  | [] => 1
  | b::w => sign b*parity w

private lemma congr_prior (M N : ℕ → ℝ) (r : ℝ) (w : List Bool) (k : ℕ)
    (hm : ∀ i≤k+w.length, M i=N i) : prior M r w k=prior N r w k := by
  induction w generalizing k with
  | nil => exact hm k (by simp)
  | cons b w ih =>
    have a (i : ℕ) (hi : i≤k+1) : prior M r w i=prior N r w i :=
      ih i (fun t ht => hm t (by simp only [List.length_cons]; omega))
    cases b <;> simp only [prior,observe,Bool.false_eq_true,↓reduceIte] <;>
      simp only [a (k+1) (by omega),a 1 (by omega),hm k (by simp),a k (by omega),a 0 (by omega)]

private lemma leading (M N : ℕ → ℝ) (r : ℝ) (w : List Bool) (k : ℕ) (hk : 0<k)
    (hm : ∀ i<k+w.length, M i=N i) :
    prior M r w k - prior N r w k = r^w.length*parity w*(M (k+w.length)-N (k+w.length)) := by
  induction w generalizing k with
  | nil => simp [prior,parity]
  | cons b w ih =>
    have low (i : ℕ) (hi : i≤k) : prior M r w i=prior N r w i :=
      congr_prior M N r w i (fun t ht => hm t (by simp only [List.length_cons]; omega))
    have m : M k=N k := hm k (by simp)
    have shift : k+1+w.length=k+(w.length+1) := by omega
    have top := ih (k+1) (by omega) (fun t ht => hm t (by simp only [List.length_cons]; omega))
    rw [shift] at top
    cases b <;> simp only [prior,observe,parity,sign,List.length_cons,Bool.false_eq_true,↓reduceIte] <;>
      simp only [m,low k (by omega),low 0 (by omega),low 1 (by omega),pow_succ] <;>
      first | linear_combination r*top | linear_combination -r*top

/-- A word with last bit b after an earlier most-recent-first history w uses
the first unmatched moment only through its no-redraw term. All lower moments
are shared by the two stationary laws. -/
theorem word_parity (M N : ℕ → ℝ) (r : ℝ) (b : Bool) (w : List Bool)
    (hm : ∀ i≤w.length, M i=N i) :
    word M r b w-word N r b w =
    r^w.length*parity (b::w)*(M (w.length+1)-N (w.length+1)) := by
  have h0 := congr_prior M N r w 0 (by simpa only [Nat.zero_add] using hm)
  have h1 := leading M N r w 1 (by decide) (fun i hi => hm i (by omega))
  rw [Nat.add_comm 1 w.length] at h1
  cases b <;> simp only [word,observe,parity,sign,Bool.false_eq_true,↓reduceIte] <;>
    first | (rw [h0]; linear_combination -h1) | simpa using h1

end D5.S3.Observer.Conditioning.BinaryHistoryMomentParity
