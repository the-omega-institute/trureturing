/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/VisibleMaskMinimax
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/VisibleMaskMinimax
   mirror-E: none(waiver:visible-mask-minimax)
   anchors: []
   utility: none
   digest: Finite visible-mask decision-game density bound and exact sexagenary residue certificates. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteFibreMinimax
import D5.S3.Arith.Coding.ResidueCodeDynamicRange

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.VisibleMaskMinimax
set_option autoImplicit false
variable {S X Y : Type*} [Fintype S] [Fintype X] [DecidableEq X] [DecidableEq Y]

/-- The correct-message diagonal masses of an observed-mask decoder. -/
def Feasible (r : S → X → Y) (d : S → X → ℚ) : Prop :=
  (∀ s x, 0 ≤ d s x) ∧
  ∀ s y, ∑ x ∈ FiniteFibreMinimax.fibre (r s) y, d s x ≤ 1

def success (p : S → ℚ) (d : S → X → ℚ) (x : X) : ℚ :=
  ∑ s, p s * d s x

def ratio (r : S → X → Y) (p : S → ℚ) (A : Finset X) : ℚ :=
  (∑ s, p s * ((A.image (r s)).card : ℚ)) / (A.card : ℚ)

omit [Fintype S] [DecidableEq X] in
theorem decoder_diagonal_feasible (r : S → X → Y) (D : S → Y → X → ℚ)
    (hn : ∀ s y x, 0 ≤ D s y x) (hs : ∀ s y, ∑ x,D s y x = 1) :
    Feasible r (fun s x => D s (r s x) x) := by
  refine ⟨fun s x => hn s (r s x) x,?_⟩
  intro s y
  have he : ∑ x ∈ FiniteFibreMinimax.fibre (r s) y, D s (r s x) x =
      ∑ x ∈ FiniteFibreMinimax.fibre (r s) y, D s y x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [he,← hs s y]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hn s y x)

omit [Fintype S] [DecidableEq X] in
theorem subset_fibre_bound (r : S → X → Y) (d : S → X → ℚ)
    (hd : Feasible r d) (A : Finset X) (s : S) :
    ∑ x ∈ A, d s x ≤ ((A.image (r s)).card : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem (r s) hx) (d s)]
  calc
    _ ≤ ∑ _y ∈ A.image (r s), (1:ℚ) := by
      apply Finset.sum_le_sum
      intro y hy
      apply le_trans _ (hd.2 s y)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
      · intro x _ _
        exact hd.1 s x
    _ = _ := by simp

omit [DecidableEq X] in
theorem subset_total_success (r : S → X → Y) (p : S → ℚ)
    (hp : ∀ s, 0 ≤ p s) (d : S → X → ℚ) (hd : Feasible r d) (A : Finset X) :
    ∑ x ∈ A, success p d x ≤ ∑ s, p s * ((A.image (r s)).card : ℚ) := by
  unfold success
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (subset_fibre_bound r d hd A s) (hp s))

omit [DecidableEq X] in
/-- Any nonempty message subset is a universal worst-message upper certificate. -/
theorem subset_ratio_upper (r : S → X → Y) (p : S → ℚ) (hp : ∀ s,0 ≤ p s)
    (d : S → X → ℚ) (hd : Feasible r d) (A : Finset X) (hA : A.Nonempty) :
    ∃ x ∈ A, success p d x ≤ ratio r p A := by
  by_contra! hn
  have hstrict : ∑ x ∈ A, ratio r p A < ∑ x ∈ A, success p d x :=
    Finset.sum_lt_sum_of_nonempty hA hn
  have hc : (A.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hA)
  rw [Finset.sum_const,nsmul_eq_mul] at hstrict
  unfold ratio at hstrict
  have he : (A.card : ℚ) * ((∑ s,p s*((A.image (r s)).card : ℚ))/(A.card : ℚ)) =
      ∑ s,p s*((A.image (r s)).card : ℚ) := by field_simp
  rw [he] at hstrict
  linarith [subset_total_success r p hp d hd A]

variable [Nonempty X]

/-- A feasible diagonal allocation extends to a full probability decoder.
Unused allocation is uniformly distributed inside each observed fibre. -/
noncomputable def fillDecoder (r : S → X → Y) (d : S → X → ℚ) (s : S) (y : Y) (x : X) : ℚ :=
  if (FiniteFibreMinimax.fibre (r s) y).Nonempty then
    if r s x = y then d s x + (1 - ∑ z ∈ FiniteFibreMinimax.fibre (r s) y,d s z) /
      FiniteFibreMinimax.count (r s) y else 0
  else if x = Classical.choice (inferInstance : Nonempty X) then 1 else 0

omit [Fintype S] in
theorem fill_decoder_nonneg (r : S → X → Y) (d : S → X → ℚ) (hd : Feasible r d) :
    ∀ s y x,0 ≤ fillDecoder r d s y x := by
  intro s y x
  unfold fillDecoder
  split
  · rename_i hne
    split
    · exact add_nonneg (hd.1 s x) (div_nonneg (sub_nonneg.mpr (hd.2 s y)) (by
        unfold FiniteFibreMinimax.count; positivity))
    · norm_num
  · split <;> norm_num

omit [Fintype S] in
theorem fill_decoder_sum (r : S → X → Y) (d : S → X → ℚ) (s : S) (y : Y) :
    ∑ x, fillDecoder r d s y x = 1 := by
  unfold fillDecoder
  by_cases hf : (FiniteFibreMinimax.fibre (r s) y).Nonempty
  · simp only [ite_eq_left hf]
    rw [← Finset.sum_filter]
    change ∑ x ∈ FiniteFibreMinimax.fibre (r s) y,
      (d s x + (1 - ∑ z ∈ FiniteFibreMinimax.fibre (r s) y,d s z) /
        FiniteFibreMinimax.count (r s) y) = 1
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    have hc : FiniteFibreMinimax.count (r s) y ≠ 0 := by
      unfold FiniteFibreMinimax.count
      exact_mod_cast (Finset.card_ne_zero.mpr hf)
    change _ + FiniteFibreMinimax.count (r s) y * (_ / FiniteFibreMinimax.count (r s) y) = 1
    field_simp
    ring
  · simp [hf]

omit [Fintype S] in
theorem fill_decoder_diagonal (r : S → X → Y) (d : S → X → ℚ) (hd : Feasible r d)
    (s : S) (x : X) : d s x ≤ fillDecoder r d s (r s x) x := by
  have h : (FiniteFibreMinimax.fibre (r s) (r s x)).Nonempty := ⟨x,by simp [FiniteFibreMinimax.fibre]⟩
  unfold fillDecoder
  simp only [ite_eq_left h,ite_true]
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hd.2 s (r s x))) (by unfold FiniteFibreMinimax.count; positivity))


/-- A certified stochastic game optimum: explicit feasible decoder lower
bound and a matching universal worst-message upper bound. -/
def Optimal (r : S → X → Y) (p : S → ℚ) (q : ℚ) : Prop :=
  (∃ D : S → Y → X → ℚ, (∀ s y x, 0 ≤ D s y x) ∧
      (∀ s y, ∑ x, D s y x = 1) ∧
      (∀ x, q ≤ success p (fun s x => D s (r s x) x) x)) ∧
  (∀ D : S → Y → X → ℚ, (∀ s y x, 0 ≤ D s y x) →
      (∀ s y, ∑ x, D s y x = 1) →
      ∃ x, success p (fun s x => D s (r s x) x) x ≤ q)

theorem matching_subset_certificate (r : S → X → Y) (p : S → ℚ)
    (hp : ∀ s, 0 ≤ p s) (d : S → X → ℚ) (hd : Feasible r d)
    (A : Finset X) (hA : A.Nonempty)
    (hl : ∀ x, ratio r p A ≤ success p d x) :
    Optimal r p (ratio r p A) := by
  constructor
  · refine ⟨fillDecoder r d,fill_decoder_nonneg r d hd,fill_decoder_sum r d,?_⟩
    intro x
    apply (hl x).trans
    exact Finset.sum_le_sum (fun s _ =>
      mul_le_mul_of_nonneg_left (fill_decoder_diagonal r d hd s x) (hp s))
  · intro D hn hs
    obtain ⟨x,_,hx⟩ := subset_ratio_upper r p hp _ (decoder_diagonal_feasible r D hn hs) A hA
    exact ⟨x,hx⟩

omit [Nonempty X] [DecidableEq X] in
/-- Existing one-readout uniform fibre decoder is a feasible diagonal allocation
in the stochastic interface, reusing its row properties. -/
theorem deterministic_fibre_alloc (r : X → Y) (hr : Function.Surjective r) :
    Feasible (fun _ : Unit => r) (fun (_ : Unit) x => FiniteFibreMinimax.row r (r x) x) :=
  decoder_diagonal_feasible (fun _ : Unit => r) (fun _ => FiniteFibreMinimax.row r)
    (fun _ => FiniteFibreMinimax.row_nonneg r hr) (fun _ => FiniteFibreMinimax.row_sum r hr)

section Literal
open D5.S3.Arith.Coding.ResidueCodeDynamicRange

def moduli : ℕ → ℕ := fun i => if i=0 then 3 else if i=1 then 4 else 5

def readValue {K : ℕ} (s : Fin 3) (x : Fin K) : ℕ :=
  residueWord moduli 3 x.val s

def read {K : ℕ} (s : Fin 3) (x : Fin K) : Fin 5 :=
  ⟨readValue s x, by
    unfold readValue residueWord
    have hpos : 0 < moduli s.val := by fin_cases s <;> decide
    have hle : moduli s.val ≤ 5 := by fin_cases s <;> decide
    exact lt_of_lt_of_le (Nat.mod_lt _ hpos) hle⟩

def thirds (_s : Fin 3) : ℚ := 1/3

theorem thirds_nonneg (s : Fin 3) : 0 ≤ thirds s := by norm_num [thirds]

def alloc4 : Fin 3 → Fin 4 → ℚ :=
  ![![1/2,1,1,1/2],![1,1,1,1],![1,1,1,1]]
def alloc5 : Fin 3 → Fin 5 → ℚ :=
  ![![3/4,1/4,1,1/4,3/4],![1/2,1,1,1,1/2],![1,1,1,1,1]]
def alloc7 : Fin 3 → Fin 7 → ℚ :=
  ![![1,2/3,1/3,0,1/3,2/3,0],![2/3,1,1/3,1,1/3,0,2/3],![0,0,1,1,1,1,1]]

def witness4 : Finset (Fin 4) := {0,3}
def witness5 : Finset (Fin 5) := {0,1,3,4}
def witness7 : Finset (Fin 7) := {0,1,2,4,5,6}

theorem alloc4_feasible : Feasible (@read 4) alloc4 := by
  constructor
  · intro s x
    fin_cases s <;> fin_cases x <;> norm_num [alloc4]
  · intro s y
    fin_cases s <;> fin_cases y <;>
      norm_num [FiniteFibreMinimax.fibre,Finset.sum_filter,Fin.sum_univ_succ,
        read,readValue,residueWord,moduli,alloc4]
theorem alloc5_feasible : Feasible (@read 5) alloc5 := by
  constructor
  · intro s x
    fin_cases s <;> fin_cases x <;> norm_num [alloc5]
  · intro s y
    fin_cases s <;> fin_cases y <;>
      norm_num [FiniteFibreMinimax.fibre,Finset.sum_filter,Fin.sum_univ_succ,
        read,readValue,residueWord,moduli,alloc5]
theorem alloc7_feasible : Feasible (@read 7) alloc7 := by
  constructor
  · intro s x
    fin_cases s <;> fin_cases x <;> norm_num [alloc7]
  · intro s y
    fin_cases s <;> fin_cases y <;>
      norm_num [FiniteFibreMinimax.fibre,Finset.sum_filter,Fin.sum_univ_succ,
        read,readValue,residueWord,moduli,alloc7]

theorem literal4_optimal : Optimal (@read 4) thirds (5/6) := by
  have hq : ratio (@read 4) thirds witness4 = 5/6 := by
    norm_num [ratio,thirds,witness4,Fin.sum_univ_succ,read,readValue,residueWord,moduli]
  rw [← hq]
  apply matching_subset_certificate _ _ thirds_nonneg alloc4 alloc4_feasible witness4 (by decide)
  intro x
  rw [hq]
  fin_cases x <;> norm_num [success,thirds,alloc4,Fin.sum_univ_succ]

theorem literal5_optimal : Optimal (@read 5) thirds (3/4) := by
  have hq : ratio (@read 5) thirds witness5 = 3/4 := by
    norm_num [ratio,thirds,witness5,Fin.sum_univ_succ,read,readValue,residueWord,moduli]
  rw [← hq]
  apply matching_subset_certificate _ _ thirds_nonneg alloc5 alloc5_feasible witness5 (by decide)
  intro x
  rw [hq]
  fin_cases x <;> norm_num [success,thirds,alloc5,Fin.sum_univ_succ]

theorem literal7_optimal : Optimal (@read 7) thirds (5/9) := by
  have hq : ratio (@read 7) thirds witness7 = 5/9 := by
    norm_num [ratio,thirds,witness7,Fin.sum_univ_succ,read,readValue,residueWord,moduli]
  rw [← hq]
  apply matching_subset_certificate _ _ thirds_nonneg alloc7 alloc7_feasible witness7 (by decide)
  intro x
  rw [hq]
  fin_cases x <;> norm_num [success,thirds,alloc7,Fin.sum_univ_succ]

theorem literal_full_prior_values :
    ratio (@read 4) thirds Finset.univ = 11/12 ∧
    ratio (@read 5) thirds Finset.univ = 4/5 ∧
    ratio (@read 7) thirds Finset.univ = 4/7 := by
  have h4 : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by ext x; fin_cases x <;> simp
  have h5 : (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} := by ext x; fin_cases x <;> simp
  have h7 : (Finset.univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} := by ext x; fin_cases x <;> simp
  rw [h4,h5,h7]
  constructor
  · norm_num [ratio,thirds,Fin.sum_univ_succ,read,readValue,residueWord,moduli]
  · constructor <;> norm_num [ratio,thirds,Fin.sum_univ_succ,read,readValue,residueWord,moduli]

/-- Sharp finite proper-bucket slack for the full (3,4,5) period. -/
theorem literal_period_slack (a b c : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 3)
    (hb : 1 ≤ b) (hb' : b ≤ 4) (hc : 1 ≤ c) (hc' : c ≤ 5)
    (hproper : a+b+c < 12) :
    84 + 12*(a*b*c) ≤ 60*(a+b+c) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *

/-- Each residue remainder contributes no more than its quadratic deficit. -/
theorem remainder_excess_bound (m b s : ℤ) (hs : 0 ≤ s) (hsm : s ≤ m) :
    m * min b s - s*b ≤ s*(m-s) := by
  rcases le_total b s with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hsm)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr h)]

/-- Summing the three literal remainder budgets costs at most twelve. -/
theorem literal_remainder_deficit (s t u : ℤ)
    (hs : 0 ≤ s) (hs' : s < 3) (ht : 0 ≤ t) (ht' : t < 4)
    (hu : 0 ≤ u) (hu' : u < 5) :
    s*(3-s)+t*(4-t)+u*(5-u) ≤ 12 := by
  interval_cases s <;> interval_cases t <;> interval_cases u <;> norm_num

/-- A single complete-period slack absorbs the entire remainder deficit. -/
theorem period_slack_absorbs (q r b P C : ℤ) (hq : 1 ≤ q)
    (hslack : 12 ≤ 60*b-12*P) (hrem : 12*C-r*b ≤ 12) :
    12*(q*P+C) ≤ (60*q+r)*b := by
  have h := mul_le_mul_of_nonneg_left hslack (show 0 ≤ q by omega)
  nlinarith

end Literal

end D5.S3.Combinatorics.FacialRandomEmbeddings.VisibleMaskMinimax
