/- GID: D5/S3/Combinatorics/SubspaceCodes/ProductMarks/LayerTransport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/ProductMarks/LayerTransport
   mirror-E: none(waiver:proof-of-literal-weighted-circuit-consumer)
   anchors: []
   utility: none
   digest: Independent product rank slices have an actual covering transport on finite configurations. -/

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic

open scoped BigOperators
namespace D5.S3.Combinatorics.SubspaceCodes.ProductMarks

/-- The two adjacent Newton inequalities provide the mixed term needed when
    adding an independent positive coordinate to the elementary symmetric sums. -/
theorem convolution_log_concave
    {a b c d l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hl : 0 ≤ l) (hL : a*c ≤ b^2) (hR : b*d ≤ c^2)
    (hgap : b = 0 ∨ c = 0 → a*d = 0) :
    (b + l*a)*(d + l*c) ≤ (c + l*b)^2 := by
  have hcross : a*d ≤ b*c := by
    by_cases hb0 : b = 0
    · rw [hgap (Or.inl hb0), hb0, zero_mul]
    by_cases hc0 : c = 0
    · rw [hgap (Or.inr hc0), hc0, mul_zero]
    have hbc : 0 < b*c := mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) (lt_of_le_of_ne hc (Ne.symm hc0))
    apply le_of_mul_le_mul_right _ hbc
    calc
      a*d*(b*c) = (a*c)*(b*d) := by ring
      _ ≤ b^2*c^2 := mul_le_mul hL hR (mul_nonneg hb hd) (sq_nonneg b)
      _ = b*c*(b*c) := by ring
  have hc1 : 0 ≤ c^2 - b*d := sub_nonneg.mpr hR
  have hc2 : 0 ≤ b*c - a*d := sub_nonneg.mpr hcross
  have hc3 : 0 ≤ b^2 - a*c := sub_nonneg.mpr hL
  nlinarith only [hc1, mul_nonneg hl hc2, mul_nonneg (sq_nonneg l) hc3]

/-- Ordered last-coordinate inclusion probabilities. This is exactly the
    adjacent-slice monotonicity needed for the three-branch covering coupling. -/
theorem monotone_last_inclusion
    {ePrev e eNext l : ℝ} (hl : 0 ≤ l) (hL : 0 < e + l*ePrev)
    (hR : 0 < eNext + l*e) (hNewton : ePrev*eNext ≤ e^2) :
    l*ePrev/(e + l*ePrev) ≤ l*e/(eNext+l*e) := by
  apply (div_le_div_iff₀ hL hR).2
  have h := mul_le_mul_of_nonneg_left hNewton hl
  nlinarith only [h]


end D5.S3.Combinatorics.SubspaceCodes.ProductMarks


open scoped BigOperators
namespace D5.S3.Combinatorics.SubspaceCodes.ProductMarks

noncomputable def extendCoupling {Ω : Type*} [DecidableEq Ω]
    (p q : ℝ) (m : Ω → ℝ) (L R : Ω → Ω → ℝ)
    (u v : Ω × Fin 2) : ℝ :=
  if u.2 = 0 then
    if v.2 = 0 then (1-q)*R u.1 v.1 else if u.1=v.1 then (q-p)*m u.1 else 0
  else if v.2=0 then 0 else p*L u.1 v.1

private theorem sum_mdiag {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x : Ω)
    (g : Ω → ℝ) (c : ℝ) :
    (∑ y, if x = y then c * g x else 0) = c*g x := by
  simp

private theorem sum_mdiag' {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (y : Ω)
    (g : Ω → ℝ) (c : ℝ) :
    (∑ x, if x = y then c * g x else 0) = c*g y := by simp

theorem extendCoupling_rows {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (l m : Ω → ℝ) (L R : Ω → Ω → ℝ) (p q : ℝ)
    (hL : ∀ x, ∑ y, L x y = l x)
    (hR : ∀ x, ∑ y, R x y = m x)
    (x : Ω) (i : Fin 2) :
    (∑ v, extendCoupling p q m L R (x,i) v) =
      if i = 0 then (1-p)*m x else p*l x := by
  have n : (1 : Fin 2) ≠ 0 := by decide
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  by_cases hi : i = 0
  · simp only [extendCoupling, hi, n, ↓reduceIte]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hR, sum_mdiag]
    ring
  · simp only [extendCoupling, hi, n, ↓reduceIte, zero_add]
    rw [← Finset.mul_sum, hL]

theorem extendCoupling_columns {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (m r : Ω → ℝ) (L R : Ω → Ω → ℝ) (p q : ℝ)
    (hL : ∀ y, ∑ x, L x y = m y)
    (hR : ∀ y, ∑ x, R x y = r y)
    (y : Ω) (j : Fin 2) :
    (∑ u, extendCoupling p q m L R u (y,j)) =
      if j = 0 then (1-q)*r y else q*m y := by
  have n : (1 : Fin 2) ≠ 0 := by decide
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  by_cases hj : j = 0
  · simp only [extendCoupling, hj, n, ↓reduceIte, add_zero]
    rw [← Finset.mul_sum, hR]
  · simp only [extendCoupling, hj, n, ↓reduceIte]
    rw [Finset.sum_add_distrib, sum_mdiag', ← Finset.mul_sum, hL]
    ring

theorem extendCoupling_nonneg {Ω : Type*} [DecidableEq Ω]
    (m : Ω → ℝ) (L R : Ω → Ω → ℝ) (p q : ℝ)
    (hL : ∀ x y, 0 ≤ L x y) (hR : ∀ x y, 0 ≤ R x y)
    (hm : ∀ x, 0 ≤ m x) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (u v : Ω × Fin 2) : 0 ≤ extendCoupling p q m L R u v := by
  unfold extendCoupling
  split
  · split
    · exact mul_nonneg (sub_nonneg.mpr hq) (hR _ _)
    · split
      · exact mul_nonneg (sub_nonneg.mpr hpq) (hm _)
      · exact le_rfl
  · split
    · exact le_rfl
    · exact mul_nonneg hp (hL _ _)

/-- Only the old covering support and the single new coordinate can carry mass.
    It rules out a flip from present to absent, even if old rank couplings overlap. -/
theorem extendCoupling_support {Ω : Type*} [DecidableEq Ω]
    (m : Ω → ℝ) (L R : Ω → Ω → ℝ) (p q : ℝ) (step : Ω → Ω → Prop)
    (hL : ∀ x y, L x y ≠ 0 → step x y) (hR : ∀ x y, R x y ≠ 0 → step x y)
    (u v : Ω × Fin 2) (hne : extendCoupling p q m L R u v ≠ 0) :
    (u.2=v.2 ∧ step u.1 v.1) ∨ (u.2=0 ∧ v.2≠0 ∧ u.1=v.1) := by
  unfold extendCoupling at hne
  split at hne
  next hu =>
    split at hne
    next hv => exact Or.inl ⟨hu.trans hv.symm, hR _ _ (right_ne_zero_of_mul hne)⟩
    next hv =>
      split at hne
      next huv => exact Or.inr ⟨hu,hv,huv⟩
      next _ => exact (hne rfl).elim
  next hu =>
    split at hne
    next _ => exact (hne rfl).elim
    next hv =>
      have hv' := Fin.eq_one_of_ne_zero v.2 hv
      have hu' := Fin.eq_one_of_ne_zero u.2 hu
      exact Or.inl ⟨hu'.trans hv'.symm, hL _ _ (right_ne_zero_of_mul hne)⟩


end D5.S3.Combinatorics.SubspaceCodes.ProductMarks


namespace D5.S3.Combinatorics.SubspaceCodes.ProductMarks

noncomputable def rankCoefficient : List ℝ → ℤ → ℝ
  | [], k => if k = 0 then 1 else 0
  | l :: w, k => rankCoefficient w k + l * rankCoefficient w (k-1)

theorem coefficient_nonneg (w : List ℝ) (h : ∀ l ∈ w, 0 ≤ l) (k : ℤ) :
    0 ≤ rankCoefficient w k := by
  induction w generalizing k with
  | nil => simp only [rankCoefficient]; split <;> norm_num
  | cons l w ih =>
      have hw : ∀ v ∈ w, 0 ≤ v := fun v hv => h v (List.mem_cons_of_mem _ hv)
      have hl : 0 ≤ l := h l List.mem_cons_self
      simpa [rankCoefficient] using
        add_nonneg (ih hw k) (mul_nonneg hl (ih hw (k-1)))

theorem coefficient_outside (w : List ℝ) (k : ℤ)
    (h : k < 0 ∨ (w.length : ℤ) < k) : rankCoefficient w k = 0 := by
  induction w generalizing k with
  | nil =>
      have hn : k ≠ 0 := by
        simpa using h
      simp [rankCoefficient,hn]
  | cons l w ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
      have h₁ : k < 0 ∨ (w.length:ℤ) < k := by rcases h with h|h <;> omega
      have h₂ : k-1 < 0 ∨ (w.length:ℤ) < k-1 := by rcases h with h|h <;> omega
      simp [rankCoefficient, ih k h₁, ih (k-1) h₂]

theorem coefficient_inside (w : List ℝ) (h : ∀ l ∈ w, 0 < l) (k : ℤ)
    (hk : 0 ≤ k) (hk' : k ≤ (w.length : ℤ)) : 0 < rankCoefficient w k := by
  induction w generalizing k with
  | nil =>
      have hk0 : k=0 := by simpa using le_antisymm hk' hk
      simp [rankCoefficient, hk0]
  | cons l w ih =>
      have hw : ∀ v ∈ w, 0 < v := fun v hv => h v (List.mem_cons_of_mem _ hv)
      have hl : 0 < l := h l List.mem_cons_self
      have hwn : ∀ v ∈ w, 0 ≤ v := fun v hv => (hw v hv).le
      simp only [rankCoefficient]
      by_cases h₀ : k ≤ (w.length : ℤ)
      · exact add_pos_of_pos_of_nonneg (ih hw k hk h₀)
          (mul_nonneg hl.le (coefficient_nonneg w hwn (k-1)))
      · apply add_pos_of_nonneg_of_pos (coefficient_nonneg _ hwn _)
        apply mul_pos hl
        apply ih hw <;> simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hk' <;> omega

theorem coefficient_log_concave (w : List ℝ) (h : ∀ l ∈ w, 0 < l) (k : ℤ) :
    rankCoefficient w (k-1) * rankCoefficient w (k+1) ≤ (rankCoefficient w k)^2 := by
  induction w generalizing k with
  | nil =>
      simp only [rankCoefficient]
      split <;> split <;> split <;> (try norm_num) <;> omega
  | cons l w ih =>
      have hw : ∀ v ∈ w, 0 < v := fun v hv => h v (List.mem_cons_of_mem _ hv)
      have hwn : ∀ v ∈ w, 0 ≤ v := fun v hv => (hw v hv).le
      have hl : 0 < l := h l List.mem_cons_self
      simp only [rankCoefficient, add_sub_cancel_right]
      let a := rankCoefficient w (k-1-1)
      let b := rankCoefficient w (k-1)
      let c := rankCoefficient w k
      let d := rankCoefficient w (k+1)
      change (b+l*a)*(d+l*c) ≤ (c+l*b)^2
      have hgap : b=0 ∨ c=0 → a*d=0 := by
        rintro (hb|hc)
        · by_cases hh : k-1 < 0 ∨ (w.length : ℤ) < k-1
          · rcases hh with hh|hh
            · unfold a
              rw [coefficient_outside w _ (Or.inl (by omega)), zero_mul]
            · unfold d
              rw [coefficient_outside w _ (Or.inr (by omega)), mul_zero]
          · exact False.elim ((ne_of_gt (coefficient_inside w hw _ (by omega) (by omega))) hb)
        · by_cases hh : k < 0 ∨ (w.length : ℤ) < k
          · rcases hh with hh|hh
            · unfold a
              rw [coefficient_outside w _ (Or.inl (by omega)), zero_mul]
            · unfold d
              rw [coefficient_outside w _ (Or.inr (by omega)), mul_zero]
          · exact False.elim ((ne_of_gt (coefficient_inside w hw _ (by omega) (by omega))) hc)
      have hL : a*c ≤ b^2 := by
        have h₀ := ih hw (k-1)
        simpa [a,b,c,sub_add_cancel] using h₀
      exact convolution_log_concave (coefficient_nonneg w hwn _) (coefficient_nonneg w hwn _)
        (coefficient_nonneg w hwn _) (coefficient_nonneg w hwn _) hl.le hL
        (ih hw k) hgap


end D5.S3.Combinatorics.SubspaceCodes.ProductMarks


open scoped BigOperators
namespace D5.S3.Combinatorics.SubspaceCodes.ProductMarks

def Config : ℕ → Type
  | 0 => Unit
  | n+1 => Config n × Fin 2

instance configFintype (n : ℕ) : Fintype (Config n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    change Fintype (Config n × Fin 2)
    letI := ih
    infer_instance

instance configDecidableEq (n : ℕ) : DecidableEq (Config n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih =>
    change DecidableEq (Config n × Fin 2)
    letI := ih
    infer_instance

def configRank : (n : ℕ) → Config n → ℤ
  | 0, _ => 0
  | n+1, x => configRank n x.1 + if x.2 = 0 then 0 else 1

noncomputable def configWeight : (w : List ℝ) → Config w.length → ℝ
  | [], _ => 1
  | l :: w, x => (if x.2 = 0 then 1 else l) * configWeight w x.1

theorem rank_inside (n : ℕ) (x : Config n) :
    0 ≤ configRank n x ∧ configRank n x ≤ n := by
  induction n with
  | zero => simp [configRank]
  | succ n ih =>
    change Config n × Fin 2 at x
    rcases ih x.1 with ⟨lo,hi⟩
    simp only [configRank, Nat.cast_succ]
    split <;> constructor <;> omega

/-- The recursive coefficients are exactly the masses of the corresponding
    rank layers of the literal independent-coordinate product sample. -/
theorem coefficient_is_slice_mass (w : List ℝ) (k : ℤ) :
    (∑ x : Config w.length, if configRank w.length x = k then configWeight w x else 0) =
      rankCoefficient w k := by
  induction w generalizing k with
  | nil =>
    change (∑ _ : Unit, if (0 : ℤ) = k then (1 : ℝ) else 0) = _
    simp [rankCoefficient,eq_comm]
  | cons l w ih =>
    change (∑ x : Config w.length × Fin 2,
      if configRank (w.length+1) x = k then configWeight (l::w) x else 0) = _
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, configRank, configWeight]
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h1, ↓reduceIte, add_zero, one_mul, ← eq_sub_iff_add_eq]
    have unit (x : Config w.length) :
        (if configRank w.length x = k-1 then l*configWeight w x else 0) =
          l*(if configRank w.length x = k-1 then configWeight w x else 0) := by
      split <;> simp_all
    simp_rw [unit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih k, ih (k-1),rankCoefficient]

noncomputable def conditionalRankMass (w : List ℝ) (k : ℤ) (x : Config w.length) : ℝ :=
  (if configRank w.length x = k then configWeight w x else 0) / rankCoefficient w k

theorem conditionalRankMass_sum (w : List ℝ) (h : ∀ l ∈ w, 0 < l)
    (k : ℤ) (hk : 0 ≤ k) (hu : k ≤ w.length) :
    (∑ x, conditionalRankMass w k x) = 1 := by
  unfold conditionalRankMass
  rw [← Finset.sum_div, coefficient_is_slice_mass, div_self (coefficient_inside w h k hk hu).ne']

end D5.S3.Combinatorics.SubspaceCodes.ProductMarks


open scoped BigOperators
namespace D5.S3.Combinatorics.SubspaceCodes.ProductMarks

def cover : (n : ℕ) → Config n → Config n → Prop
  | 0, _, _ => False
  | n+1, u, v => (u.2=v.2 ∧ cover n u.1 v.1) ∨ (u.2=0 ∧ v.2≠0 ∧ u.1=v.1)

theorem cover_rank {n : ℕ} {x y : Config n} (h : cover n x y) :
    configRank n y = configRank n x + 1 := by
  induction n with
  | zero => exact False.elim h
  | succ n ih =>
    change (x.2=y.2 ∧ cover n x.1 y.1) ∨ (x.2=0 ∧ y.2≠0 ∧ x.1=y.1) at h
    rcases h with ⟨hbit,hcov⟩ | ⟨hx,hy,hxy⟩
    · have hl := ih hcov
      simp [configRank,hbit,hl]
      omega
    · simp [configRank,hx,hy,hxy]

theorem configWeight_nonneg (w : List ℝ) (h : ∀ l ∈ w, 0 ≤ l) (x : Config w.length) :
    0 ≤ configWeight w x := by
  induction w with
  | nil => simp [configWeight]
  | cons l w ih =>
    simp only [configWeight]
    apply mul_nonneg
    · split
      · norm_num
      · exact h _ List.mem_cons_self
    · exact ih (fun l hl => h l (List.mem_cons_of_mem _ hl)) x.1

noncomputable def lastRate (l : ℝ) (w : List ℝ) (k : ℤ) :=
  l * rankCoefficient w (k-1) / rankCoefficient (l::w) k

private theorem rate_complement {l : ℝ} {w : List ℝ} {k : ℤ}
    (h : rankCoefficient (l::w) k ≠ 0) :
    1 - lastRate l w k = rankCoefficient w k / rankCoefficient (l::w) k := by
  unfold lastRate
  apply (eq_div_iff h).2
  rw [sub_mul]
  have hh : rankCoefficient (l::w) k = rankCoefficient w k + l*rankCoefficient w (k-1) := rfl
  rw [show (l * rankCoefficient w (k-1) / rankCoefficient (l::w) k) *
        rankCoefficient (l::w) k = l * rankCoefficient w (k-1) from div_mul_cancel₀ _ h]
  linarith only [hh]

theorem actual_blend (l : ℝ) (w : List ℝ) (hw : ∀ r ∈ w, 0 < r)
    (k : ℤ) (h : 0 < rankCoefficient (l::w) k)
    (x : Config w.length) (i : Fin 2) :
    conditionalRankMass (l::w) k (x,i) =
      if i=0 then (1-lastRate l w k)*conditionalRankMass w k x
      else lastRate l w k*conditionalRankMass w (k-1) x := by
  rw [rate_complement h.ne']
  by_cases hi : i=0
  · subst i
    have step : configRank (l::w).length (x,0) = configRank w.length x := by
      change configRank (w.length+1) (x,0) = _
      simp [configRank]
    simp only [conditionalRankMass,step,configWeight,↓reduceIte,one_mul]
    by_cases he : configRank w.length x = k
    · have hx := rank_inside w.length x
      rw [he] at hx
      have hn := (coefficient_inside w hw k hx.1 hx.2).ne'
      simp only [he,↓reduceIte]
      field_simp
    · simp [he]
  · have step : configRank (l::w).length (x,i) = configRank w.length x + 1 := by
      change configRank (w.length+1) (x,i) = _
      simp [configRank,hi]
    simp only [conditionalRankMass,lastRate,step,configWeight,hi,↓reduceIte,← eq_sub_iff_add_eq]
    by_cases he : configRank w.length x = k-1
    · have hx := rank_inside w.length x
      rw [he] at hx
      have hn := (coefficient_inside w hw (k-1) hx.1 hx.2).ne'
      simp only [he,↓reduceIte]
      field_simp
      <;> ring
    · simp [he]

private theorem row_scaled {A : Type*} [Fintype A] [DecidableEq A]
    (l m : A → ℝ) (L R : A → A → ℝ) (p q : ℝ)
    (hL : ∀ x, p*(∑ y, L x y)=p*l x)
    (hR : ∀ x, (1-q)*(∑ y, R x y)=(1-q)*m x) (x : A) (i : Fin 2) :
    (∑ v, extendCoupling p q m L R (x,i) v) =
        if i=0 then (1-p)*m x else p*l x := by
  have hn : (1 : Fin 2) ≠ 0 := by decide
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  by_cases hi : i=0
  · simp only [extendCoupling, hi, hn, ↓reduceIte]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hR]
    rw [show (∑ y, if x=y then (q-p)*m x else 0)=(q-p)*m x by simp]
    ring
  · simp only [extendCoupling, hi, hn, ↓reduceIte,zero_add]
    rw [← Finset.mul_sum,hL]

private theorem col_scaled {A : Type*} [Fintype A] [DecidableEq A]
    (m r : A → ℝ) (L R : A → A → ℝ) (p q : ℝ)
    (hL : ∀ y, p*(∑ x, L x y)=p*m y)
    (hR : ∀ y, (1-q)*(∑ x, R x y)=(1-q)*r y) (y : A) (j : Fin 2) :
    (∑ u, extendCoupling p q m L R u (y,j)) =
        if j=0 then (1-q)*r y else q*m y := by
  have hn : (1 : Fin 2) ≠ 0 := by decide
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  by_cases hj : j=0
  · simp only [extendCoupling, hj, hn, ↓reduceIte,add_zero]
    rw [← Finset.mul_sum,hR]
  · simp only [extendCoupling, hj, hn, ↓reduceIte]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hL]
    rw [show (∑ x, if x=y then (q-p)*m x else 0)=(q-p)*m y by simp]
    ring

/-- Adjacent product-weighted layers have an actual nonnegative coupling
    supported on adding exactly one bit, including the two boundary ranks. -/
theorem actual_adjacent_coupling (w : List ℝ) (h : ∀ l ∈ w, 0 < l)
    (k : ℤ) (hk : 0 ≤ k) (hu : k < w.length) :
    ∃ K : Config w.length → Config w.length → ℝ,
      (∀ x y, 0 ≤ K x y) ∧
      (∀ x y, K x y ≠ 0 → cover w.length x y) ∧
      (∀ x, (∑ y, K x y)=conditionalRankMass w k x) ∧
      (∀ y, (∑ x, K x y)=conditionalRankMass w (k+1) y) := by
  induction w generalizing k with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero] at hu
    omega
  | cons l w ih =>
    have hw : ∀ r ∈ w, 0 < r := fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hn : ∀ r ∈ w, 0 ≤ r := fun z hz => (hw z hz).le
    have hl := h l List.mem_cons_self
    have h0 := coefficient_inside (l::w) h k hk hu.le
    have h1 := coefficient_inside (l::w) h (k+1) (by omega) (by omega)
    let p := lastRate l w k
    let q := lastRate l w (k+1)
    have hp : 0 ≤ p := div_nonneg (mul_nonneg hl.le (coefficient_nonneg w hn _)) h0.le
    have hpq : p ≤ q := by
      unfold p q lastRate
      have h1' : 0 < rankCoefficient w (k+1) + l*rankCoefficient w k := by
        simpa only [rankCoefficient,add_sub_cancel_right] using h1
      simpa only [rankCoefficient, add_sub_cancel_right] using
        monotone_last_inclusion hl.le h0 h1' (coefficient_log_concave w hw k)
    have hq : q ≤ 1 := by
      have hc := rate_complement h1.ne'
      change 1-q = _ at hc
      have hh := div_nonneg (coefficient_nonneg w hn (k+1)) h1.le
      linarith only [hc,hh]
    let m := conditionalRankMass w k
    have hm (x : Config w.length) : 0 ≤ m x := by
      unfold m conditionalRankMass
      apply div_nonneg _ (coefficient_nonneg w hn k)
      split
      · exact configWeight_nonneg w hn _
      · exact le_rfl
    have hexL : ∃ L : Config w.length → Config w.length → ℝ,
        (∀ x y, 0 ≤ L x y) ∧ (∀ x y, L x y ≠ 0 → cover w.length x y) ∧
        (∀ x, p*(∑ y,L x y)=p*conditionalRankMass w (k-1) x) ∧
        (∀ y, p*(∑ x,L x y)=p*m y) := by
      by_cases hp0 : k=0
      · have he : p=0 := by
          unfold p lastRate
          rw [coefficient_outside w _ (Or.inl (by omega)), mul_zero,zero_div]
        exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ he => (he rfl).elim,
          fun _ => by simp [he],fun _ => by simp [he]⟩
      · obtain ⟨L,hLp,hLs,hLr,hLc⟩ := ih hw (k-1) (by omega) (by
          simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hu; omega)
        refine ⟨L,hLp,hLs,fun x => by rw [hLr],fun y => ?_⟩
        rw [hLc]
        simp [m,sub_add_cancel]
    have hexR : ∃ R : Config w.length → Config w.length → ℝ,
        (∀ x y, 0 ≤ R x y) ∧ (∀ x y, R x y ≠ 0 → cover w.length x y) ∧
        (∀ x, (1-q)*(∑ y,R x y)=(1-q)*m x) ∧
        (∀ y, (1-q)*(∑ x,R x y)=(1-q)*conditionalRankMass w (k+1) y) := by
      by_cases hr : k < w.length
      · obtain ⟨R,hRp,hRs,hRr,hRc⟩ := ih hw k hk hr
        exact ⟨R,hRp,hRs,fun x => by rw [hRr],fun y => by rw [hRc]⟩
      · have he : 1-q=0 := by
          unfold q
          rw [rate_complement h1.ne',coefficient_outside w _ (Or.inr (by omega)),zero_div]
        exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ he => (he rfl).elim,
          fun _ => by simp [he],fun _ => by simp [he]⟩
    obtain ⟨L,hLp,hLs,hLr,hLc⟩ := hexL
    obtain ⟨R,hRp,hRs,hRr,hRc⟩ := hexR
    refine ⟨extendCoupling p q m L R, extendCoupling_nonneg m L R p q hLp hRp hm hp hpq hq,
      extendCoupling_support m L R p q _ hLs hRs, ?_, ?_⟩
    · rintro ⟨x,i⟩
      rw [actual_blend l w hw k h0]
      exact row_scaled _ m L R p q hLr hRr x i
    · rintro ⟨y,j⟩
      rw [actual_blend l w hw (k+1) h1]
      rw [show k+1-1=k by omega]
      exact col_scaled m _ L R p q hLc hRc y j

end D5.S3.Combinatorics.SubspaceCodes.ProductMarks
