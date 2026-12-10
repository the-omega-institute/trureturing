/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension
   mirror-E: none(waiver:literal-signed-diamond-cap-sector)
   anchors: []
   utility: none
   digest: Exact finite exchangeability range for the capped signed-diamond sector. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
noncomputable section

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.ExchangeableCapExtension

def a (m : ℝ) := m*(m-1)*(128*m-158)
def b (m : ℝ) := 252*(m-1)
def c : ℝ := 324
def emptyWt (m r : ℝ) := a m-r*b m+c*r*(r+1)/2
def singletonWt (m r : ℝ) := b m-r*c

theorem forced (m r u v w : ℝ)
    (h2 : w=c) (h1 : v+r*w=b m) (h0 : u+r*v+r*(r-1)*w/2=a m) :
    u=emptyWt m r ∧ v=singletonWt m r ∧ w=c := by
  subst w
  have hv : v=singletonWt m r := by unfold singletonWt; linarith
  subst v
  refine ⟨?_,rfl,rfl⟩
  unfold singletonWt at h0
  unfold emptyWt
  linarith only [h0,show
    a m-r*b m+c*r*(r+1)/2 = a m-r*(b m-r*c)-r*(r-1)*c/2 by ring]

theorem emptyWt_positive (m r : ℝ) (hm : 3≤m) (hr : 0≤r) :
    0<emptyWt m r := by
  have h₁ : 0<m-1 := by linarith
  have hs : 4≤(m-1)^2 := by
    have h := mul_nonneg (show 0≤m-3 by linarith) (show 0≤m+1 by linarith)
    nlinarith only [h]
  have hp : 0<128*(m-1)^2-30 := by linarith
  have hcore := mul_pos h₁ hp
  have e : emptyWt m r = (m-1)*(128*(m-1)^2-30)
      + 2*(9*r-7*(m-1))^2 +162*r := by unfold emptyWt a b c; ring
  rw [e]
  linarith only [hcore,sq_nonneg (9*r-7*(m-1)),hr]

theorem nonnegative_extension_iff (m r : ℝ) (hm : 3≤m) (hr : 0≤r) :
    (∃ u v w : ℝ, 0≤u ∧ 0≤v ∧ 0≤w ∧ w=c ∧ v+r*w=b m ∧
      u+r*v+r*(r-1)*w/2=a m) ↔ 9*r≤7*(m-1) := by
  constructor
  · rintro ⟨u,v,w,_,hv,_,h2,h1,h0⟩
    rw [(forced m r u v w h2 h1 h0).2.1] at hv
    unfold singletonWt b c at hv
    linarith
  · intro h
    refine ⟨emptyWt m r,singletonWt m r,c,(emptyWt_positive m r hm hr).le,?_,?_,rfl,?_,?_⟩
    · unfold singletonWt b c; linarith
    · norm_num [c]
    · unfold singletonWt; ring
    · unfold singletonWt emptyWt; ring

#print axioms forced
#print axioms emptyWt_positive
#print axioms nonnegative_extension_iff
end D5.S3.Combinatorics.FacialRandomEmbeddings.ExchangeableCapExtension

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.ExchangeableCapExtension

/-- Marginal weight of one fixed observed word with k marks, after summing all
binary suffixes of length r. Each recursion chooses the next labelled bit. -/
def fiber (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => f k
  | r+1, k => fiber f r k + fiber f r (k+1)

theorem fiber_nonneg (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (r k : ℕ) :
    0 ≤ fiber f r k := by
  induction r generalizing k with
  | zero => exact hf k
  | succ r ih => exact add_nonneg (ih k) (ih (k+1))

theorem zero_fiber_forces_segment (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (r k : ℕ) (hz : fiber f r k = 0) (j : ℕ) (hj : j ≤ r) :
    f (k+j)=0 := by
  induction r generalizing k j with
  | zero =>
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simpa [fiber] using hz
  | succ r ih =>
    simp only [fiber] at hz
    have z0 : fiber f r k = 0 :=
      le_antisymm (by linarith only [hz,fiber_nonneg f hf r (k+1)]) (fiber_nonneg f hf r k)
    have z1 : fiber f r (k+1) = 0 :=
      le_antisymm (by linarith only [hz,fiber_nonneg f hf r k]) (fiber_nonneg f hf r (k+1))
    cases j with
    | zero => exact ih k z0 0 (Nat.zero_le _)
    | succ j =>
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih (k+1) z1 j (Nat.le_of_succ_le_succ hj)

/-- Only entries reached by the actual finite suffix are used. -/
theorem fiber_congr_segment (f g : ℕ → ℝ) (r k : ℕ)
    (h : ∀ j ≤ r, f (k+j)=g (k+j)) : fiber f r k = fiber g r k := by
  induction r generalizing k with
  | zero => simpa [fiber] using h 0 (by decide)
  | succ r ih =>
    simp only [fiber]
    rw [ih k (fun j hj => h j (Nat.le_succ_of_le hj)),
        ih (k+1) (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j+1) (Nat.succ_le_succ hj))]

def table (u v w : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => u | 1 => v | 2 => w | _ => 0

theorem table_tail (u v w : ℝ) (r k : ℕ) (hk : 3 ≤ k) :
    fiber (table u v w) r k = 0 := by
  induction r generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => cases k with
      | zero => omega
      | succ k => cases k with
        | zero => omega
        | succ k => rfl
  | succ r ih =>
    simp only [fiber, ih k hk, ih (k+1) (by omega), add_zero]

theorem table_marginal (u v w : ℝ) (r : ℕ) :
    fiber (table u v w) r 2 = w ∧
    fiber (table u v w) r 1 = v+(r:ℝ)*w ∧
    fiber (table u v w) r 0 = u+(r:ℝ)*v+(r:ℝ)*((r:ℝ)-1)*w/2 := by
  induction r with
  | zero => norm_num [fiber,table]
  | succ r ih =>
    obtain ⟨h2,h1,h0⟩ := ih
    simp only [fiber, h2, h1, h0, table_tail u v w r 3 (by decide), add_zero,
      Nat.cast_succ, true_and]
    constructor <;> ring

theorem fiber_comp (f : ℕ → ℝ) (m r k : ℕ) :
    fiber (fiber f r) m k = fiber f (r+m) k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ]; change fiber (fiber f r) m k + fiber (fiber f r) m (k+1) = _
    rw [ih, ih]; rfl

/-- Exact finite extension. We use unnormalised weights: dividing by the
common positive total is harmless, and fiber_comp proves equality of totals.
Weights above m+r correspond to no word and are not inspected. -/
theorem finite_exchangeable_extension_iff (m r : ℕ) (hm : 3 ≤ m) :
    (∃ f : ℕ → ℝ, (∀ k, 0 ≤ f k) ∧
      (∀ k ≤ m, fiber f r k = table (a m) (b m) c k)) ↔
      9*r ≤ 7*(m-1) := by
  have hmQ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hrQ : (0 : ℝ) ≤ r := by positivity
  have hc : ((m-1 : ℕ) : ℝ) = (m:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hco : ((9*r : ℕ) : ℝ) = 9*(r:ℝ) := by push_cast; rfl
  have hco2 : ((7*(m-1) : ℕ) : ℝ) = 7*((m:ℝ)-1) := by
    rw [Nat.cast_mul, hc]; rfl
  constructor
  · rintro ⟨f,hf,hobs⟩
    have hz : fiber f r 3 = 0 := hobs 3 hm
    let g := table (f 0) (f 1) (f 2)
    have hcng (k : ℕ) (hk : k ≤ 2) : fiber f r k = fiber g r k := by
      apply fiber_congr_segment
      intro j hj
      by_cases hsmall : k+j ≤ 2
      · have henum : k+j = 0 ∨ k+j = 1 ∨ k+j = 2 := by omega
        rcases henum with h|h|h <;> rw [h] <;> rfl
      · have he : k+j = 3+(k+j-3) := by omega
        rw [he, zero_fiber_forces_segment f hf r 3 hz _ (by omega)]
        simpa only [fiber] using (table_tail (f 0) (f 1) (f 2) 0 (3+(k+j-3)) (by omega)).symm
    obtain ⟨h2,h1,h0⟩ := table_marginal (f 0) (f 1) (f 2) r
    have hrat := (nonnegative_extension_iff (m:ℝ) (r:ℝ) hmQ hrQ).mp
      ⟨f 0,f 1,f 2,hf 0,hf 1,hf 2,
        h2.symm.trans ((hcng 2 (by decide)).symm.trans (hobs 2 (by omega))),
        h1.symm.trans ((hcng 1 (by decide)).symm.trans (hobs 1 (by omega))),
        h0.symm.trans ((hcng 0 (by decide)).symm.trans (hobs 0 (by omega)))⟩
    rw [← hco,← hco2] at hrat
    exact_mod_cast hrat
  · intro hr
    have hrat : 9*(r:ℝ) ≤ 7*((m:ℝ)-1) := by
      rw [← hco,← hco2]; exact_mod_cast hr
    obtain ⟨u,v,w,hu,hv,hw,e2,e1,e0⟩ :=
      (nonnegative_extension_iff (m:ℝ) (r:ℝ) hmQ hrQ).mpr hrat
    refine ⟨table u v w,?_,?_⟩
    · intro k
      cases k with
      | zero => exact hu
      | succ k => cases k with
        | zero => exact hv
        | succ k => cases k with
          | zero => exact hw
          | succ k => exact le_rfl
    · intro k _
      obtain ⟨h2,h1,h0⟩ := table_marginal u v w r
      cases k with
      | zero => exact h0.trans e0
      | succ k => cases k with
        | zero => exact h1.trans e1
        | succ k => cases k with
          | zero => exact h2.trans e2
          | succ k => exact table_tail u v w r _ (by omega)

#print axioms finite_exchangeable_extension_iff
#print axioms fiber_comp
end D5.S3.Combinatorics.FacialRandomEmbeddings.ExchangeableCapExtension

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.ExchangeableCapExtension
/-- Enumerate suffix words, retaining multiplicity even when counts coincide. -/
def suffixCounts : ℕ → List ℕ
  | 0 => [0]
  | r+1 => suffixCounts r ++ (suffixCounts r).map Nat.succ

theorem fiber_is_literal_sum (f : ℕ → ℝ) (r k : ℕ) :
    fiber f r k = ((suffixCounts r).map fun j => f (k+j)).sum := by
  induction r generalizing k with
  | zero => simp [fiber,suffixCounts]
  | succ r ih =>
    rw [fiber, ih k, ih (k+1), suffixCounts, List.map_append, List.sum_append, List.map_map]
    congr 3
    funext j
    simp only [Function.comp_apply]
    congr 1
    omega

theorem max_extension (m r : ℕ) (hm : 3 ≤ m) :
    (∃ f : ℕ → ℝ, (∀ k, 0 ≤ f k) ∧
      (∀ k ≤ m, fiber f r k = table (a m) (b m) c k)) ↔
      r ≤ (7*(m-1))/9 := by
  rw [finite_exchangeable_extension_iff m r hm]
  omega

theorem positive_total (m : ℕ) (hm : 3 ≤ m) :
    0 < fiber (table (a m) (b m) c) m 0 := by
  have hmQ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < (m:ℝ)-1 := by linarith
  have hy : 0 < 128*(m:ℝ)-158 := by linarith
  rw [(table_marginal (a m) (b m) c m).2.2]
  unfold a b c
  positivity
#print axioms fiber_is_literal_sum
#print axioms max_extension
#print axioms positive_total
end D5.S3.Combinatorics.FacialRandomEmbeddings.ExchangeableCapExtension

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.ExchangeableCapExtension
theorem extension_total_eq {m r : ℕ} {f : ℕ → ℝ}
    (h : ∀ k ≤ m, fiber f r k = table (a m) (b m) c k) :
    fiber f (r+m) 0 = fiber (table (a m) (b m) c) m 0 := by
  rw [←fiber_comp]
  apply fiber_congr_segment
  intro j hj
  simpa only [Nat.zero_add] using h j hj

#print axioms extension_total_eq
end D5.S3.Combinatorics.FacialRandomEmbeddings.ExchangeableCapExtension
