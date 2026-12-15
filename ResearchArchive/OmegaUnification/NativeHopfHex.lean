import NativeHopfTime

namespace NativeHopfHex
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfFrame NativeHopfTime
local notation "Q" => Quaternion ℝ
noncomputable section

def sgn (a d : ℕ) : ℝ := if a / d % 2 = 0 then 1 else -1
def spin (a : ℕ) : Q := ⟨1/2,sgn a 4/2,sgn a 2/2,sgn a 1/2⟩

theorem unit (a : ℕ) : normSq (spin a) = 1 := by
  simp [normSq_def',spin,sgn]
  split_ifs <;> norm_num

def response (v : Q) (b : ℕ) :=
  sgn b 4*sgn b 2*(v.imI*v.imJ) + sgn b 4*sgn b 1*(v.imI*v.imK) +
    sgn b 2*sgn b 1*(v.imJ*v.imK)

theorem formula (v : Q) (b : ℕ) :
    dot v (H (star (spin b)) v) = response v b := by
  simp [dot,H,spin,response,sgn]
  split_ifs <;> ring

def onAxis (v : Q) :=
  (v.imI = 0 ∧ v.imJ = 0) ∨ (v.imI = 0 ∧ v.imK = 0) ∨ (v.imJ = 0 ∧ v.imK = 0)

def good (v : Q) (g : Fin 64) := ∀ p q : Q, normSq p = 1 → normSq q = 1 →
  4*drift p q ≤ delay (spin (g.val / 8)) (star (spin (g.val % 8))) v p q

variable {v : Q}

theorem gate (hv : v.re = 0) (hn : dot v v = 1) (g : Fin 64) :
    good v g ↔ response v (g.val % 8) = 0 := by
  unfold good
  rw [best (unit _) (by rw [normSq_star,unit]) hv hn,formula]

theorem universal (hv : v.re = 0) (hn : dot v v = 1) :
    (∀ g : Fin 64, good v g) ↔ onAxis v := by
  simp only [gate hv hn]
  constructor
  · intro h
    have a := h 0
    have b := h 1
    have c := h 2
    norm_num [response,sgn] at a b c
    have x : v.imI*v.imJ = 0 := by linarith
    have y : v.imI*v.imK = 0 := by linarith
    have z : v.imJ*v.imK = 0 := by linarith
    rw [mul_eq_zero] at x y z
    unfold onAxis
    tauto
  · intro h g
    rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp [response,a,b]

def penalty (v : Q) :=
  |v.imI*v.imJ| + |v.imI*v.imK| + |v.imJ*v.imK|

theorem bound (v : Q) (b : ℕ) : |response v b| ≤ penalty v := by
  have e (d : ℕ) : |sgn b d| = 1 := by unfold sgn; split <;> simp
  unfold response
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp [abs_mul,e,penalty]

theorem attain (v : Q) : ∃ g : Fin 64, response v (g.val % 8) = penalty v := by
  unfold penalty
  simp only [abs_mul]
  rcases le_total 0 v.imI with x|x <;> rcases le_total 0 v.imJ with y|y <;>
    rcases le_total 0 v.imK with z|z
  · refine ⟨0,?_⟩
    rw [abs_of_nonneg x,abs_of_nonneg y,abs_of_nonneg z]
    norm_num [response,sgn]
  · refine ⟨1,?_⟩
    rw [abs_of_nonneg x,abs_of_nonneg y,abs_of_nonpos z]
    norm_num [response,sgn]
  · refine ⟨2,?_⟩
    rw [abs_of_nonneg x,abs_of_nonpos y,abs_of_nonneg z]
    norm_num [response,sgn]
  · refine ⟨3,?_⟩
    rw [abs_of_nonneg x,abs_of_nonpos y,abs_of_nonpos z]
    norm_num [response,sgn]
  · refine ⟨4,?_⟩
    rw [abs_of_nonpos x,abs_of_nonneg y,abs_of_nonneg z]
    norm_num [response,sgn]
  · refine ⟨5,?_⟩
    rw [abs_of_nonpos x,abs_of_nonneg y,abs_of_nonpos z]
    norm_num [response,sgn]
  · refine ⟨6,?_⟩
    rw [abs_of_nonpos x,abs_of_nonpos y,abs_of_nonneg z]
    norm_num [response,sgn]
  · refine ⟨7,?_⟩
    rw [abs_of_nonpos x,abs_of_nonpos y,abs_of_nonpos z]
    norm_num [response,sgn]

theorem worst (hv : v.re = 0) (hn : dot v v = 1) (K : ℝ) :
    (∀ (g : Fin 64) (p q : Q), normSq p = 1 → normSq q = 1 →
      K*drift p q ≤ delay (spin (g.val / 8)) (star (spin (g.val % 8))) v p q) ↔
      K ≤ 4*(1-penalty v) := by
  have u (a : ℕ) : normSq (star (spin a)) = 1 := by rw [normSq_star,unit]
  simp only [sharp_time (unit _) (u _) hv hn, formula]
  constructor
  · intro h
    obtain ⟨g,hg⟩ := attain v
    specialize h g
    rw [hg] at h
    linarith [le_abs_self (penalty v)]
  · intro h g
    linarith [bound v (g.val % 8)]

#print axioms worst
#print axioms formula
#print axioms gate
#print axioms universal
end
end NativeHopfHex
