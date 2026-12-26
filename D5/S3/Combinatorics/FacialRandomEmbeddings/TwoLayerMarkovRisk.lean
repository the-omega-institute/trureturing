/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerMarkovRisk
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerMarkovRisk
   mirror-E: none(waiver:exact-two-layer-markov-risk)
   anchors: []
   utility: none
   digest: Parametric labelled singleton-pair experiments and exact shifted cardinal optimizer switches. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.ApproximateBudgetCardinalRisk

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.TwoLayerMarkovRisk
open EqualExcessBudgetDecision
noncomputable section
set_option autoImplicit false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The positive parameter A is the singleton weight relative to twice
the pair weight. All labels outside the two true classes have zero mass. -/
def layerKernel (A : ℝ) (S : Latent α) (U : Finset α) : ℝ :=
  if U ⊆ S.val then
    if U.card = 1 then A / ((S.val.card : ℝ) * (S.val.card - 1 + A))
    else if U.card = 2 then 2 / ((S.val.card : ℝ) * (S.val.card - 1 + A))
    else 0
  else 0

def layerMass (A : ℝ) (S : Latent α) (u : ℕ) : ℝ :=
  ∑ U ∈ S.val.powersetCard u, layerKernel A S U

def pairWeight (A x : ℝ) : ℝ := x/(x+A)
def pairRetention (A B x : ℝ) : ℝ := (x+A)/(x+B)

/-- Actual normalized labelled count law of every positive singleton/pair
weight and exact recovery of both already protected physical kernels. -/
theorem layer_mass_and_physical_specialization (A : ℝ) (hA : 0 < A)
    (S : Latent α) :
    (layerMass A S 1 = A / (S.val.card - 1 + A) ∧
      layerMass A S 2 = pairWeight A (S.val.card - 1)) ∧
    (∀ U : Finset α, layerKernel 7 S U = budgetKernel true S U ∧
      layerKernel 1 S U = budgetKernel false S U) := by
  let s : ℝ := S.val.card
  have hs : 0 < s := by
    change (0:ℝ) < S.val.card
    exact_mod_cast Finset.card_pos.mpr S.property
  have hs1 : 1 ≤ s := by
    change (1:ℝ) ≤ S.val.card
    exact_mod_cast Finset.card_pos.mpr S.property
  have hd : 0 < s-1+A := by linarith
  have h1 : layerMass A S 1 =
      (S.val.card.choose 1 : ℝ)*(A/(s*(s-1+A))) := by
    unfold layerMass
    calc
      _ = ∑ U ∈ S.val.powersetCard 1, A/(s*(s-1+A)) := by
        apply Finset.sum_congr rfl
        intro U hU
        have hu := Finset.mem_powersetCard.mp hU
        simp [layerKernel, hu.1, hu.2, s]
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have h2 : layerMass A S 2 =
      (S.val.card.choose 2 : ℝ)*(2/(s*(s-1+A))) := by
    unfold layerMass
    calc
      _ = ∑ U ∈ S.val.powersetCard 2, 2/(s*(s-1+A)) := by
        apply Finset.sum_congr rfl
        intro U hU
        have hu := Finset.mem_powersetCard.mp hU
        simp [layerKernel, hu.1, hu.2, s]
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  rw [Nat.choose_one_right] at h1
  rw [Nat.cast_choose_two] at h2
  refine ⟨?_,?_⟩
  · change layerMass A S 1 = A/(s-1+A) ∧
      layerMass A S 2 = (s-1)/(s-1+A)
    rw [h1,h2]
    dsimp [s] at *
    constructor <;> field_simp <;> ring
  · intro U
    by_cases hU : U ⊆ S.val
    · by_cases h1 : U.card = 1
      · simp [layerKernel, budgetKernel, hU, h1]
        ring_nf <;> trivial
      · by_cases h2 : U.card = 2
        · simp [layerKernel, budgetKernel, hU, h1, h2]
          ring_nf <;> trivial
        · simp [layerKernel, budgetKernel, hU, h1, h2]
    · simp [layerKernel, budgetKernel, hU]

def forwardGap (A B M x : ℝ) : ℝ :=
  (B-A)*M*x/((x+A)*((M+B)*x+M*B))

def reverseGap (A B M x : ℝ) : ℝ :=
  (B-A)*M*x*(M-x)/((M+B)*(x+B)*((2*M+A)*x+A*M))

private theorem forward_den (A B M x : ℝ)
    (hA : 0<A) (hAB : A<B) (hM : 1≤M) (hx : 1≤x) :
    0<(x+A)*((M+B)*x+M*B) := by
  have hB : 0<B := lt_trans hA hAB
  have hM0 : 0<M := by linarith
  have hx0 : 0<x := by linarith
  positivity

private theorem reverse_den (A B M x : ℝ)
    (hA : 0<A) (hAB : A<B) (hM : 1≤M) (hx : 1≤x) :
    0<(M+B)*(x+B)*((2*M+A)*x+A*M) := by
  have hB : 0<B := lt_trans hA hAB
  have hM0 : 0<M := by linarith
  have hx0 : 0<x := by linarith
  positivity

/-- Both all-site parametric risks have exact monotone quadratic adjacent
tests; the two protected physical risk curves are their A=1,B=7 case. -/
theorem exact_adjacent_switches (A B M x : ℝ)
    (hA : 0<A) (hAB : A<B) (hM : 1≤M) (hx : 1≤x) :
    (forwardGap A B M x ≤ forwardGap A B M (x+1) ↔
      0≤A*B*M-(M+B)*x*(x+1)) ∧
    (reverseGap A B M x ≤ reverseGap A B M (x+1) ↔
      0≤A*B*M*(M-1-2*x)-(A*B+2*M*(A+B)+2*M^2)*x*(x+1)) ∧
    (forwardGap 1 7 M x =
       ApproximateBudgetCardinalRisk.jointGap (M+1) (x+1) ∧
     reverseGap 1 7 M x =
       ApproximateBudgetCardinalRisk.splitGap (M+1) (x+1)) := by
  have hB : 0<B := lt_trans hA hAB
  have hM0 : 0<M := by linarith
  have hx1 : 1≤x+1 := by linarith
  have hfac : 0<(B-A)*M := mul_pos (sub_pos.mpr hAB) hM0
  have hMB : 0<M+B := by positivity
  have hfd := forward_den A B M x hA hAB hM hx
  have hfd' := forward_den A B M (x+1) hA hAB hM hx1
  have hrd := reverse_den A B M x hA hAB hM hx
  have hrd' := reverse_den A B M (x+1) hA hAB hM hx1
  refine ⟨?_,?_,?_,?_⟩
  · unfold forwardGap
    rw [div_le_div_iff₀ hfd hfd']
    have he :
        (B-A)*M*(x+1)*((x+A)*((M+B)*x+M*B)) -
          (B-A)*M*x*((x+1+A)*((M+B)*(x+1)+M*B)) =
        ((B-A)*M)*(A*B*M-(M+B)*x*(x+1)) := by ring
    rw [← sub_nonneg,he]
    exact mul_nonneg_iff_of_pos_left hfac
  · unfold reverseGap
    rw [div_le_div_iff₀ hrd hrd']
    have he :
        (B-A)*M*(x+1)*(M-(x+1))*((M+B)*(x+B)*((2*M+A)*x+A*M)) -
          (B-A)*M*x*(M-x)*((M+B)*(x+1+B)*((2*M+A)*(x+1)+A*M)) =
        ((B-A)*M*(M+B))*
          (A*B*M*(M-1-2*x)-(A*B+2*M*(A+B)+2*M^2)*x*(x+1)) := by ring
    rw [← sub_nonneg,he]
    exact mul_nonneg_iff_of_pos_left (mul_pos hfac hMB)
  · have hd1 : 0<(x+1)*((M+7)*x+M*7) := by positivity
    have hd2 : 0<(x+1)*((M+1+6)*(x+1)+6*(M+1)-13) := by
      convert hd1 using 1 <;> ring
    unfold forwardGap ApproximateBudgetCardinalRisk.jointGap
    have hd3 : (M+7)*x+M*7 ≠ 0 := by positivity
    have hd4 : (M+1+6)*(x+1)+6*(M+1)-13 ≠ 0 := by
      have hp : 0 < (M+7)*x+M*7 := by positivity
      convert hp.ne' using 1 <;> ring
    have hn : M*7+M*x+x*7 ≠ 0 := by positivity
    field_simp [hd1.ne',hd2.ne',hd3,hd4] <;> ring_nf <;> field_simp [hn] <;> ring
  · have hd1 : 0<(M+7)*(x+7)*((2*M+1)*x+M) := by positivity
    have hd2 : 0<(2*(M+1)*(x+1)-(M+1)-(x+1))*(x+1+6) := by
      have hp : 0<((2*M+1)*x+M)*(x+7) := by positivity
      convert hp using 1 <;> ring
    have hd3 : 0<M+1+6 := by positivity
    unfold reverseGap ApproximateBudgetCardinalRisk.splitGap
    have hd4 : (2*M+1)*x+M ≠ 0 := by positivity
    have hd5 : 2*(M+1)*(x+1)-(M+1)-(x+1) ≠ 0 := by
      have hp : 0 < (2*M+1)*x+M := by positivity
      convert hp.ne' using 1 <;> ring
    have hn : M+M*x*2+x ≠ 0 := by positivity
    field_simp [hd1.ne',hd2.ne',hd3.ne',hd4,hd5] <;> ring_nf <;> field_simp [hn] <;> ring


/-- Exact local event lower/upper certificates. The first direction uses
the true pair event, singleton departure budget and pair hit fraction;
the reverse uses the pair-retention intervals at x and M. For an upper
certificate in the first direction, the three event deficits are exactly
the true singleton deficit, true pair deficit and outside pair leakage. -/
theorem two_layer_event_certificates (A B M x ε : ℝ)
    (hA : 0<A) (hAB : A<B) (hM : 1≤M) (hx : 1≤x) (hxM : x≤M)
    (hε : 0≤ε) :
    (forwardGap A B M x≤ε ↔
      pairWeight A x-ε≤pairWeight B x+(1-pairWeight B x)*ε*(x/M)) ∧
    (forwardGap A B M x≤ε →
      ε*(1-pairWeight B x)-(pairWeight A x-pairWeight B x)≤ε ∧
      pairWeight A x-pairWeight B x-ε*(1-pairWeight B x)*(x/M)≤ε ∧
      ε*(1-pairWeight B x)*(1-x/M)≤ε) ∧
    (reverseGap A B M x≤ε ↔
      pairRetention A B M-ε/pairWeight A M≤
        pairRetention A B x+ε/pairWeight A x) := by
  have hB : 0<B := lt_trans hA hAB
  have hM0 : 0<M := by linarith
  have hx0 : 0<x := by linarith
  have hxa : 0<x+A := by positivity
  have hxb : 0<x+B := by positivity
  have hma : 0<M+A := by positivity
  have hmb : 0<M+B := by positivity
  have ha : 0<pairWeight A x := by unfold pairWeight; positivity
  have hb : 0<pairWeight B x := by unfold pairWeight; positivity
  have hc : 0<pairWeight A M := by unfold pairWeight; positivity
  have hbl : pairWeight B x≤1 := by
    unfold pairWeight
    exact (div_le_one hxb).2 (by linarith)
  have hgap : 0≤pairWeight A x-pairWeight B x := by
    apply sub_nonneg.mpr
    unfold pairWeight
    apply (div_le_div_iff₀ hxb hxa).2
    nlinarith only [mul_nonneg hx0.le (sub_nonneg.mpr hAB.le)]
  have hf0 : 0≤x/M := div_nonneg hx0.le hM0.le
  have hf1 : x/M≤1 := (div_le_one hM0).2 hxM
  have hd : 0<1+(1-pairWeight B x)*(x/M) :=
    add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hbl) hf0)
  have he :
      forwardGap A B M x =
        (pairWeight A x-pairWeight B x)/(1+(1-pairWeight B x)*(x/M)) := by
    unfold forwardGap pairWeight
    have hfd := forward_den A B M x hA hAB hM hx
    dsimp [pairWeight] at hd
    have ht : (M+B)*x+M*B ≠ 0 := by positivity
    have hn : B*x+B*M+x*M ≠ 0 := by positivity
    field_simp [hfd.ne',hxa.ne',hxb.ne',hM0.ne',hd.ne',ht] <;> ring_nf <;> field_simp [hn] <;> ring
  have hi : forwardGap A B M x≤ε ↔
      pairWeight A x-ε≤pairWeight B x+(1-pairWeight B x)*ε*(x/M) := by
    rw [he,div_le_iff₀ hd]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨hi,?_,?_⟩
  · intro h
    have hh := hi.mp h
    refine ⟨?_,by linarith only [hh],?_⟩
    · have hp := mul_nonneg hε hb.le
      nlinarith only [hp,hgap]
    · have h1 : ε*(1-pairWeight B x)≤ε := by
        nlinarith only [mul_nonneg hε hb.le]
      have h2 : 0≤ε*(1-pairWeight B x) :=
        mul_nonneg hε (sub_nonneg.mpr hbl)
      calc
        _ ≤ ε*(1-pairWeight B x)*1 :=
          mul_le_mul_of_nonneg_left (by linarith only [hf0]) h2
        _ ≤ ε := by simpa using h1
  · have hsum : 0<1/pairWeight A M+1/pairWeight A x :=
      add_pos (one_div_pos.mpr hc) (one_div_pos.mpr ha)
    have heR : reverseGap A B M x =
        (pairRetention A B M-pairRetention A B x)/
          (1/pairWeight A M+1/pairWeight A x) := by
      unfold reverseGap pairRetention pairWeight
      have hrd := reverse_den A B M x hA hAB hM hx
      dsimp [pairWeight] at hsum
      field_simp [hrd.ne',hM0.ne',hx0.ne',hma.ne',hxa.ne',hmb.ne',hxb.ne',
        hsum.ne'] <;> ring
    rw [heR,div_le_iff₀ hsum]
    constructor <;> intro h
    all_goals
      simp only [div_eq_mul_inv,one_mul] at h ⊢
      linarith only [h]

#print axioms two_layer_event_certificates
#print axioms layer_mass_and_physical_specialization
#print axioms exact_adjacent_switches
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.TwoLayerMarkovRisk
