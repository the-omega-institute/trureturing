/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/CalibratedKernelEffect
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/CalibratedKernelEffect
   mirror-E: none(waiver:strict-fixed-source-kernel-effect)
   anchors: []
   utility: none
   digest: The signed fixed-source rank-one slack and the two row equations uniquely determine the calibrated effect. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RTCalibratedKernelEffect
local notation "𝒞" => starRingEnd ℂ
open scoped BigOperators

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev CMat (ι : Type*) := ι → ι → ℂ

def act (S : CMat ι) (v : ι → ℂ) (i : ι) : ℂ := ∑ j, S i j*v j
def row (S : CMat ι) (i : ι) : ℂ := ∑ j, S i j

noncomputable def candidate (B : CMat ι) (p : ι → ℂ) (l : ℂ) (i j : ι) : ℂ :=
  B i j/l+(if i=j then p i-row B i/l else 0)

def residual (B : CMat ι) (q : ι → ℂ) (i : ι) : ℂ :=
  row B i*q i-act B q i

def total (B : CMat ι) (q : ι → ℂ) : ℂ :=
  ∑ i, 𝒞 (q i)*residual B q i

private theorem row_candidate (B : CMat ι) (p : ι → ℂ) (l : ℂ) (i : ι) :
    row (candidate B p l) i=p i := by
  simp [row,candidate,Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul]

private theorem act_candidate (B : CMat ι) (p q : ι → ℂ) (l : ℂ) (i : ι) :
    act (candidate B p l) q i=p i*q i-residual B q i/l := by
  simp only [act,candidate,residual,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  ring

theorem offdiag_row_reconstruction (B S : CMat ι) (p : ι → ℂ) (lam : ℂ)
    (hB : ∀ i, B i i=0) (hrow : ∀ i, row S i=p i)
    (hOff : ∀ i j, i≠j → S i j=lam*B i j) :
    ∀ i j, S i j=lam*B i j+(if i=j then p i-lam*row B i else 0) := by
  intro i j
  have h (k : ι) : S i k=lam*B i k+(if i=k then S i i else 0) := by
    by_cases he : i=k
    · subst k
      simp [hB]
    · simp [he,hOff i k he]
  have hh := hrow i
  change (∑ k, S i k)=p i at hh
  rw [Finset.sum_congr rfl (fun k _ => h k)] at hh
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true] at hh
  change lam*row B i+S i i=p i at hh
  have hd : S i i=p i-lam*row B i := by linear_combination hh
  rw [h j,←hd]

/-- Fixed rows and a unit-phase kernel determine the matrix and positive scalar. -/
theorem tester_reconstruction (B : CMat ι) (p q : ι → ℂ) (bounds : CMat ι → Prop)
    (hB : ∀ i, B i i=0) (hq : ∀ i, 𝒞 (q i)*q i=1) (hp : ∑ i, p i=1) :
    (∃ lam : ℝ, 0<lam ∧ ∃ S : CMat ι, bounds S ∧
       (∀ i, row S i=p i) ∧ (∀ i, act S q i=0) ∧
       (∀ i j, i≠j → S i j=(lam:ℂ)*B i j)) ↔
    (∃ L : ℝ, 0<L ∧ total B q=(L:ℂ) ∧ bounds (candidate B p (L:ℂ)) ∧
       ∀ i, (L:ℂ)*(p i*q i)=residual B q i) := by
  constructor
  · rintro ⟨lam,hl,S,hbound,hrow,hact,hOff⟩
    have hb := offdiag_row_reconstruction B S p (lam:ℂ) hB hrow hOff
    have hn : (lam:ℂ)≠0 := by exact_mod_cast hl.ne'
    have hS : S=candidate B p (1/(lam:ℂ)) := by
      funext i j
      rw [hb,candidate]
      simp [mul_comm]
    have hr (i : ι) : p i*q i=(lam:ℂ)*residual B q i := by
      have e := hact i
      rw [hS,act_candidate] at e
      rw [sub_eq_zero.mp e]
      simp [mul_comm]
    have hsum : (lam:ℂ)*total B q=1 := calc
      _ = ∑ i, 𝒞 (q i)*((lam:ℂ)*residual B q i) := by
        unfold total
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, p i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [←hr]
        calc
          _ = p i*(𝒞 (q i)*q i) := by ring
          _ = _ := by rw [hq,mul_one]
      _ = 1 := hp
    have hT : total B q=1/(lam:ℂ) := by
      apply (eq_div_iff hn).mpr
      simpa [mul_comm] using hsum
    have hcast : ((1/lam:ℝ):ℂ)=1/(lam:ℂ) := by push_cast; rfl
    refine ⟨1/lam,by positivity,by rwa [hcast],?_,?_⟩
    · rw [hcast,←hS]
      exact hbound
    · intro i
      rw [hcast,hr]
      field_simp
  · rintro ⟨L,hL,ht,hbound,hr⟩
    have hn : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
    refine ⟨1/L,by positivity,candidate B p (L:ℂ),hbound,row_candidate B p _,?_,?_⟩
    · intro i
      rw [act_candidate,←hr]
      field_simp
      ring
    · intro i j hne
      simp only [candidate,hne,ite_false,add_zero,Complex.ofReal_div,Complex.ofReal_one]
      ring


/-- The negative sign is dictated by error = target minus Hadamard product.
    This normalization puts the positive multiplier on the PSD null slack. -/
noncomputable def physicalKernelEffect (H : CMat ι) (a : ι → ℂ) (i j : ι) : ℂ :=
  if i=j then 0 else -(a i*𝒞 (a j))/𝒞 (H i j)

omit [Fintype ι] in
theorem physical_kernel_slack (H : CMat ι) (a : ι → ℂ)
    (hH : ∀ i j, i≠j → H i j≠0) (i j : ι) (hne : i≠j) :
    -(𝒞 (H i j)*physicalKernelEffect H a i j)=a i*𝒞 (a j) := by
  have hn : 𝒞 (H i j)≠0 := by
    intro h0
    apply hH i j hne
    simpa using congrArg (fun z : ℂ => 𝒞 z) h0
  simp only [physicalKernelEffect,hne,ite_false]
  field_simp

omit [Fintype ι] in
/-- Real paired score on one off-diagonal entry of the actual calibrated error
    difference. The sign is tested on the original stationary score, not chosen
    to make the reconstructed effect positive. -/
theorem signed_score_entry (H : CMat ι) (a : ι → ℂ)
    (hH : ∀ i j, i≠j → H i j≠0) (i j : ι) (hne : i≠j)
    (l : ℝ) (variation : ℂ) :
    ((l:ℂ)*physicalKernelEffect H a i j)*𝒞 (-(H i j*variation)) =
      (l:ℂ)*(a i*𝒞 (a j))*𝒞 variation := by
  simp only [map_neg,map_mul]
  calc
    _ = (l:ℂ)* (-(𝒞 (H i j)*physicalKernelEffect H a i j))*𝒞 variation := by ring
    _ = _ := by rw [physical_kernel_slack H a hH i j hne]

theorem physical_tester_reconstruction (H : CMat ι) (a p q : ι → ℂ)
    (bounds : CMat ι → Prop) (hH : ∀ i j, i≠j → H i j≠0)
    (hq : ∀ i, 𝒞 (q i)*q i=1) (hp : ∑ i, p i=1) :
    let B := physicalKernelEffect H a
    (∃ lam : ℝ, 0<lam ∧ ∃ S : CMat ι, bounds S ∧
       (∀ i, row S i=p i) ∧ (∀ i, act S q i=0) ∧
       (∀ i j, i≠j → -(𝒞 (H i j)*S i j)=(lam:ℂ)*(a i*𝒞 (a j)))) ↔
    (∃ L : ℝ, 0<L ∧ total B q=(L:ℂ) ∧ bounds (candidate B p (L:ℂ)) ∧
       ∀ i, (L:ℂ)*(p i*q i)=residual B q i) := by
  let B := physicalKernelEffect H a
  have hB (i : ι) : B i i=0 := by simp [B,physicalKernelEffect]
  have he (i j : ι) (hne : i≠j) : -(𝒞 (H i j)*B i j)=a i*𝒞 (a j) :=
    physical_kernel_slack H a hH i j hne
  change _ ↔ ∃ L : ℝ, 0<L ∧ total B q=(L:ℂ) ∧ bounds (candidate B p (L:ℂ)) ∧
       ∀ i, (L:ℂ)*(p i*q i)=residual B q i
  rw [←tester_reconstruction B p q bounds hB hq hp]
  have heq (i j : ι) (hne : i≠j) (lam : ℝ) (z : ℂ) :
      -(𝒞 (H i j)*z)=(lam:ℂ)*(a i*𝒞 (a j)) ↔ z=(lam:ℂ)*B i j := by
    rw [←he i j hne]
    have hmul : (lam:ℂ)* (-(𝒞 (H i j)*B i j))= -(𝒞 (H i j)*((lam:ℂ)*B i j)) := by ring
    rw [hmul,neg_inj]
    refine ⟨mul_left_cancel₀ ?_,fun h => by rw [h]⟩
    intro h0
    apply hH i j hne
    simpa using congrArg (fun w : ℂ => 𝒞 w) h0
  constructor
  · rintro ⟨lam,hl,S,hb,hr,hq0,hoff⟩
    exact ⟨lam,hl,S,hb,hr,hq0,fun i j h => (heq i j h lam _).mp (hoff i j h)⟩
  · rintro ⟨lam,hl,S,hb,hr,hq0,hoff⟩
    exact ⟨lam,hl,S,hb,hr,hq0,fun i j h => (heq i j h lam _).mpr (hoff i j h)⟩

/-- Literal sum pairing with the doubled normalized coherent off-diagonal
    entries and the PSD kernel projector. -/
theorem pairing_with_normalized_product (H G K : CMat ι) (a : ι → ℂ)
    (hH : ∀ i j, i≠j → H i j≠0)
    (hDiag : ∀ i, G i i=1)
    (hK : ∀ i j, i≠j → K i j=2*H i j*G i j)
    (hKer : ∑ i, ∑ j, (a i*𝒞 (a j))*𝒞 (G i j)=0) :
    ∑ i, ∑ j, physicalKernelEffect H a i j*𝒞 (K i j) =
      2*(∑ i, a i*𝒞 (a i)) := by
  have he (i j : ι) :
      physicalKernelEffect H a i j*𝒞 (K i j) =
        -2*((a i*𝒞 (a j))*𝒞 (G i j))+(if i=j then 2*(a i*𝒞 (a i)) else 0) := by
    by_cases hij : i=j
    · subst j
      simp [physicalKernelEffect,hDiag]
    · simp only [hK i j hij,map_mul,map_ofNat,hij,ite_false,add_zero]
      have e := physical_kernel_slack H a hH i j hij
      calc
        _ = 2*(-(𝒞 (H i j)*physicalKernelEffect H a i j))*(-𝒞 (G i j)) := by ring
        _ = _ := by rw [e]; ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  rw [hKer,mul_zero,zero_add,Finset.mul_sum]

/-- The physical product-Gram null vector directly supplies the calibration pairing. -/
theorem kernel_gives_pairing (H G K : CMat ι) (a : ι → ℂ)
    (hH : ∀ i j, i≠j → H i j≠0) (hDiag : ∀ i, G i i=1)
    (hK : ∀ i j, i≠j → K i j=2*H i j*G i j)
    (hNull : ∀ i, act G a i=0) :
    ∑ i, ∑ j, physicalKernelEffect H a i j*𝒞 (K i j) =
      2*(∑ i, a i*𝒞 (a i)) := by
  apply pairing_with_normalized_product H G K a hH hDiag hK
  calc
    _ = ∑ i, a i*𝒞 (act G a i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [act,map_sum,map_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by simp [hNull]

def flatTrace (B : CMat ι) : ℂ := ∑ i, row B i
def phaseTrace (B : CMat ι) (q : ι → ℂ) : ℂ := ∑ i, 𝒞 (q i)*act B q i

omit [DecidableEq ι] in
theorem total_is_trace_difference (B : CMat ι) (q : ι → ℂ)
    (hq : ∀ i, 𝒞 (q i)*q i=1) : total B q=flatTrace B-phaseTrace B q := by
  simp only [total,flatTrace,phaseTrace,residual,mul_sub,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = row B i*(𝒞 (q i)*q i) := by ring
    _ = _ := by rw [hq,mul_one]

omit [DecidableEq ι] in
/-- Read the exact physical kernel pairing directly in the two calibrated
    coherent phase directions. -/
theorem coherent_trace_pairing (B K : CMat ι) (q : ι → ℂ) (δ : ℝ)
    (h : ∀ i j, B i j*𝒞 (K i j) =
       B i j*𝒞 ((1-(δ:ℂ))+(δ:ℂ)*q i*𝒞 (q j))) :
    ∑ i, ∑ j, B i j*𝒞 (K i j)=(1-(δ:ℂ))*flatTrace B+(δ:ℂ)*phaseTrace B q := by
  simp only [flatTrace,phaseTrace,row,act,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h]
  simp only [map_add,map_sub,map_one,map_mul,Complex.conj_conj,Complex.conj_ofReal]
  ring

end

/-- Correct-sign scalar consequence of the two norming directions and
    the physical kernel pairing. No such conclusion is drawn without
    the diagonal trace sandwich. -/
theorem positive_slack_window {δ L E Q n s : ℝ}
    (hL : 0<L) (hn : 0<n) (hS : 1/4≤s)
    (hd : δ<1/4) (hl : L=E-Q)
    (hcal : (1-δ)*E+δ*Q=2*n)
    (hmin : s≤E/L) (hmax : E/L≤1-s) :
    (s-δ)/(2*n)≤1/L ∧ 1/L≤(1-s-δ)/(2*n) ∧ 0<(s-δ)/(2*n) := by
  have he : E=δ*L+2*n := by rw [hl]; linear_combination hcal
  have hn' : 0<2*n := by positivity
  refine ⟨?_,?_,div_pos (by linarith) hn'⟩
  · apply (div_le_iff₀ hn').mpr
    rw [div_mul_eq_mul_div,one_mul]
    apply (le_div_iff₀ hL).mpr
    have h0 := (le_div_iff₀ hL).mp hmin
    rw [he] at h0
    nlinarith only [h0]
  · apply (le_div_iff₀ hn').mpr
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ hL).mpr
    have h0 := (div_le_iff₀ hL).mp hmax
    rw [he] at h0
    nlinarith only [h0]

theorem four_weight_square_floor {p₀ p₁ p₂ p₃ : ℝ}
    (h : p₀+p₁+p₂+p₃=1) : 1/4≤p₀^2+p₁^2+p₂^2+p₃^2 := by
  have hh : p₀^2+p₁^2+p₂^2+p₃^2-1/4 =
      (p₀-1/4)^2+(p₁-1/4)^2+(p₂-1/4)^2+(p₃-1/4)^2 := by
    linear_combination (1/2)*h
  nlinarith only [hh,sq_nonneg (p₀-1/4),sq_nonneg (p₁-1/4),sq_nonneg (p₂-1/4),
    sq_nonneg (p₃-1/4)]

/-- An erroneous opposite slack sign would manufacture a false subquarter exclusion. -/
theorem opposite_sign_incompatible {δ L E Q n : ℝ}
    (hL : 0<L) (hn : 0<n) (hd : δ<1/4) (hl : L=E-Q)
    (hcal : (1-δ)*E+δ*Q= -2*n) (hmin : 1/4≤E/L) : False := by
  have he : E=δ*L-2*n := by rw [hl]; linear_combination hcal
  have hf := (le_div_iff₀ hL).mp hmin
  rw [he] at hf
  have hg := mul_pos (show 0<1/4-δ by linarith) hL
  nlinarith only [hf,hg,hn]

open scoped BigOperators in
/-- In the actual coherent readout, the original PSD null vector fixes the
    normalization of the multiplier.  All trace inequalities must still come
    from the true tester sandwich; they are not inferred from a numeric fit. -/
theorem calibrated_multiplier_window {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H G K : CMat ι) (a q : ι → ℂ) (δ L E Q n s : ℝ)
    (hH : ∀ i j, i≠j → H i j≠0) (hDiag : ∀ i, G i i=1)
    (hK : ∀ i j, i≠j → K i j=2*H i j*G i j)
    (hCoh : ∀ i j, i≠j → K i j=(1-(δ:ℂ))+(δ:ℂ)*q i*𝒞 (q j))
    (hNull : ∀ i, act G a i=0)
    (hq : ∀ i, 𝒞 (q i)*q i=1) (hnc : ∑ i, a i*𝒞 (a i)=(n:ℂ))
    (hEc : flatTrace (physicalKernelEffect H a)=(E:ℂ))
    (hQc : phaseTrace (physicalKernelEffect H a) q=(Q:ℂ))
    (hLc : total (physicalKernelEffect H a) q=(L:ℂ))
    (hL : 0<L) (hn : 0<n) (hS : 1/4≤s) (hd : δ<1/4)
    (hmin : s≤E/L) (hmax : E/L≤1-s) :
    (s-δ)/(2*n)≤1/L ∧ 1/L≤(1-s-δ)/(2*n) ∧ 0<(s-δ)/(2*n) := by
  have hfit (i j : ι) :
      physicalKernelEffect H a i j*𝒞 (K i j) =
      physicalKernelEffect H a i j*𝒞 ((1-(δ:ℂ))+(δ:ℂ)*q i*𝒞 (q j)) := by
    by_cases hij : i=j
    · subst j
      simp [physicalKernelEffect]
    · rw [hCoh i j hij]
  have hp := (coherent_trace_pairing (physicalKernelEffect H a) K q δ hfit).symm.trans
    (kernel_gives_pairing H G K a hH hDiag hK hNull)
  rw [hEc,hQc,hnc] at hp
  have hl := total_is_trace_difference (physicalKernelEffect H a) q hq
  rw [hLc,hEc,hQc] at hl
  exact positive_slack_window hL hn hS hd (by exact_mod_cast hl)
    (by exact_mod_cast hp) hmin hmax

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def qform (M : CMat ι) (x y : ι → ℂ) : ℂ := ∑ i, 𝒞 (x i)*act M y i

omit [DecidableEq ι] in
private theorem qform_eq (M : CMat ι) (x y : ι → ℂ) :
    qform M x y=∑ i, ∑ j, 𝒞 (x i)*M i j*y j := by
  simp only [qform,act,Finset.mul_sum,mul_assoc]

omit [DecidableEq ι] in
private theorem qform_sub (M : CMat ι) (x y : ι → ℂ) :
    qform M (fun i => x i-y i) (fun i => x i-y i)=
      qform M x x-qform M x y-qform M y x+qform M y y := by
  simp only [qform_eq,map_sub,sub_mul,mul_sub,Finset.sum_sub_distrib]
  ring

omit [DecidableEq ι] in
private theorem qform_conj (M : CMat ι) (x y : ι → ℂ)
    (hM : ∀ i j, M i j=𝒞 (M j i)) :
    𝒞 (qform M x y)=qform M y x := by
  simp only [qform_eq,map_sum,map_mul,Complex.conj_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [←hM i j]
  ring

/-- A PSD effect that maps a normalized unit-phase vector to its weighted
    image has diagonal at least the squared probabilities. This is the
    literal one-coordinate Schur inequality; positivity is used once. -/
theorem normed_psd_diagonal (M : CMat ι) (q : ι → ℂ) (p : ι → ℝ)
    (hM : ∀ i j, M i j=𝒞 (M j i))
    (hPSD : ∀ w, 0≤(qform M w w).re)
    (hq : ∀ i, 𝒞 (q i)*q i=1) (hp : ∑ i, (p i:ℂ)=1)
    (hm : ∀ i, act M q i=(p i:ℂ)*q i)
    (k : ι) : (p k)^2≤(M k k).re := by
  let x (i : ι) := if i=k then q k else 0
  let y (i : ι) := (p k:ℂ)*q i
  have hxx : qform M x x=M k k := by
    simp only [qform_eq,x,apply_ite,map_zero,ite_mul,zero_mul,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    calc
      _ = M k k*(𝒞 (q k)*q k) := by ring
      _ = _ := by rw [hq,mul_one]
  have hxy : qform M x y=((p k)^2:ℝ) := by
    have he (i : ι) : act M y i=(p k:ℂ)*act M q i := by
      simp only [act,y,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp only [qform,x,he,hm,apply_ite,map_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Complex.ofReal_pow]
    calc
      _ = (p k:ℂ)^2*(𝒞 (q k)*q k) := by ring
      _ = _ := by rw [hq,mul_one]
  have hyx : qform M y x=((p k)^2:ℝ) := by
    simpa using (qform_conj M x y hM).symm.trans (congrArg (fun z : ℂ => 𝒞 z) hxy)
  have hyy : qform M y y=((p k)^2:ℝ) := by
    have he (i : ι) : act M y i=(p k:ℂ)*act M q i := by
      simp only [act,y,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc
      _ = ∑ i, (p k:ℂ)^2*p i := by
        simp only [qform,he,hm,y,map_mul,Complex.conj_ofReal]
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = (p k:ℂ)^2*p i*(𝒞 (q i)*q i) := by ring
          _ = _ := by rw [hq,mul_one]
      _ = _ := by rw [←Finset.mul_sum,hp,mul_one,Complex.ofReal_pow]
  have h := hPSD (fun i => x i-y i)
  rw [qform_sub,hxx,hxy,hyx,hyy] at h
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re] at h
  linarith only [h]

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace window follows from the two original positive effects and
    their different unit norming directions, with no optimization. -/
theorem dual_effect_trace_sandwich (S T : CMat ι) (q : ι → ℂ) (p : ι → ℝ)
    (hS : ∀ i j, S i j=𝒞 (S j i)) (hT : ∀ i j, T i j=𝒞 (T j i))
    (hSP : ∀ w, 0≤(qform S w w).re) (hTP : ∀ w, 0≤(qform T w w).re)
    (hq : ∀ i, 𝒞 (q i)*q i=1) (hp : ∑ i, (p i:ℂ)=1)
    (hsrow : ∀ i, row S i=(p i:ℂ))
    (htq : ∀ i, act T q i=(p i:ℂ)*q i)
    (hDiag : ∀ i, S i i+T i i=(p i:ℂ)) :
    (∑ i, (p i)^2)≤(∑ i, (T i i).re) ∧ (∑ i, (T i i).re)≤1-(∑ i, (p i)^2) := by
  have hsr (i : ι) : act S (fun _ => 1) i=(p i:ℂ)*1 := by simpa [act,row] using hsrow i
  have hS1 : (∑ i, (p i)^2)≤∑ i, (S i i).re :=
    Finset.sum_le_sum (fun i _ => normed_psd_diagonal S (fun _ => 1) p hS hSP
      (fun _ => by simp) hp hsr i)
  have hT1 : (∑ i, (p i)^2)≤∑ i, (T i i).re :=
    Finset.sum_le_sum (fun i _ => normed_psd_diagonal T q p hT hTP hq hp htq i)
  have hSum : (∑ i, (S i i).re)+(∑ i, (T i i).re)=1 := by
    rw [←Finset.sum_add_distrib]
    have h (i : ι) : (S i i).re+(T i i).re=p i := by
      simpa using congrArg Complex.re (hDiag i)
    simp_rw [h]
    let reAdd : ℂ →+ ℝ := ⟨⟨Complex.re, rfl⟩,fun _ _ => rfl⟩
    have hh := congrArg reAdd hp
    rw [map_sum] at hh
    exact hh
  exact ⟨hT1,by linarith only [hSum,hS1]⟩

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem reconstructed_effect_trace (B T : CMat ι) (q : ι → ℂ) (p : ι → ℝ)
    (E L : ℝ) (hB : ∀ i, B i i=0) (hEc : flatTrace B=(E:ℂ))
    (hS : ∀ i j, candidate B (fun k => (p k:ℂ)) (L:ℂ) i j =
      𝒞 (candidate B (fun k => (p k:ℂ)) (L:ℂ) j i))
    (hT : ∀ i j, T i j=𝒞 (T j i))
    (hSP : ∀ w, 0≤(qform (candidate B (fun k => (p k:ℂ)) (L:ℂ)) w w).re)
    (hTP : ∀ w, 0≤(qform T w w).re)
    (hq : ∀ i, 𝒞 (q i)*q i=1) (hp : ∑ i, (p i:ℂ)=1)
    (htq : ∀ i, act T q i=(p i:ℂ)*q i)
    (hD : ∀ i, candidate B (fun k => (p k:ℂ)) (L:ℂ) i i+T i i=(p i:ℂ)) :
    (∑ i, (p i)^2)≤E/L ∧ E/L≤1-(∑ i, (p i)^2) := by
  have hi (i : ι) : T i i=row B i/(L:ℂ) := by
    have h := hD i
    simp only [candidate,hB,zero_div,ite_true,zero_add] at h
    linear_combination h
  have htrc : ∑ i, T i i=((E/L:ℝ):ℂ) := by
    simp only [hi,div_eq_mul_inv,←Finset.sum_mul,Complex.ofReal_mul,Complex.ofReal_inv]
    change flatTrace B*(L:ℂ)⁻¹=(E:ℂ)*(L:ℂ)⁻¹
    rw [hEc]
  have htr : ∑ i, (T i i).re=E/L := by
    let reAdd : ℂ →+ ℝ := ⟨⟨Complex.re, rfl⟩,fun _ _ => rfl⟩
    have hh := congrArg reAdd htrc
    rw [map_sum] at hh
    exact hh
  have hb := dual_effect_trace_sandwich (candidate B (fun k => (p k:ℂ)) (L:ℂ))
    T q p hS hT hSP hTP hq hp (row_candidate B _ _) htq hD
  rwa [htr] at hb

end

end RTCalibratedKernelEffect
