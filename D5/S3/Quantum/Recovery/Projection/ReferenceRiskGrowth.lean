/- GID: D5/S3/Quantum/Recovery/Projection/ReferenceRiskGrowth
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ReferenceRiskGrowth
   mirror-E: none(waiver:actual-integer-incidence-reference-growth)
   anchors: []
   utility: none
   digest: Actual heterogeneous incidence route transfer and sharp scaled reference-risk comparison. -/
import D5.S3.Quantum.Recovery.Projection.IncidenceSupportHierarchy
import D5.S3.Quantum.Recovery.Projection.SymmetricRowRisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.ReferenceRiskGrowth
open IncidenceRecoveryCone
open IncidenceSupportHierarchy (supportedProb routeBudget)
open SymmetricRowRisk (bilinear)
noncomputable section
set_option autoImplicit false

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The literal nonzero integer branching support. -/
def referenceSupport (N : J → I → ℕ) (j : J) : Finset I :=
  Finset.univ.filter fun i=>0<N j i

/-- The exact own Schmidt denominator and cross depolarized denominator
from the physical integer branching cone. -/
def referenceDenom (N : J → I → ℕ) (k : ℕ) (j : J) (l i : I) : ℝ :=
  if i=l then (N j l:ℝ)*min (N j l:ℝ) (k:ℝ)
  else (N j l:ℝ)*(k:ℝ)

def referenceKernel (N : J → I → ℕ) (k : ℕ) (a : I → J → I → ℝ)
    (j : J) (l i : I) : ℝ := a i j l/referenceDenom N k j l i

/-- All actual row tests: the support cutoff is the full finite carrier,
so this does not replace the physical cone by a smaller adversary. -/
def referenceTests (N : J → I → ℕ) (k : ℕ) (t : ℝ)
    (a : I → J → I → ℝ) : Prop :=
  ∀ j p q, supportedProb (referenceSupport N j) (Fintype.card I) p →
    supportedProb (referenceSupport N j) (Fintype.card I) q →
      rowProbability t (referenceKernel N k a j) p q

private theorem denom_compare (N : J → I → ℕ) (k L : ℕ)
    (hk : 0<k) (hkL : k≤L) (j : J) (l i : I) (hn : 0<N j l) :
    0<referenceDenom N k j l i ∧
    referenceDenom N k j l i≤referenceDenom N L j l i ∧
    (k:ℝ)*referenceDenom N L j l i≤(L:ℝ)*referenceDenom N k j l i := by
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hL : (k:ℝ)≤L := by exact_mod_cast hkL
  have hnR : 0<(N j l:ℝ) := by exact_mod_cast hn
  let n : ℝ := N j l
  have hn' : 0<n := hnR
  have hmin : min n (k:ℝ)≤min n (L:ℝ) := min_le_min_left _ hL
  have hs : (k:ℝ)*min n (L:ℝ)≤(L:ℝ)*min n (k:ℝ) := by
    by_cases h : n≤(k:ℝ)
    · rw [min_eq_left h,min_eq_left (h.trans hL)]
      exact mul_le_mul_of_nonneg_right hL hn'.le
    · rw [min_eq_right (le_of_not_ge h)]
      have hh := mul_le_mul_of_nonneg_left (min_le_right n (L:ℝ)) hkR.le
      nlinarith only [hh]
  by_cases he : i=l
  · simp only [referenceDenom,he,if_true]
    change 0<n*min n (k:ℝ) ∧ n*min n (k:ℝ)≤n*min n (L:ℝ) ∧
      (k:ℝ)*(n*min n (L:ℝ))≤(L:ℝ)*(n*min n (k:ℝ))
    refine ⟨mul_pos hn' (lt_min_iff.mpr ⟨hn',hkR⟩),
      mul_le_mul_of_nonneg_left hmin hn'.le,?_⟩
    have hh := mul_le_mul_of_nonneg_left hs hn'.le
    nlinarith only [hh]
  · simp only [referenceDenom,he,if_false]
    refine ⟨mul_pos hnR hkR,mul_le_mul_of_nonneg_left hL hnR.le,?_⟩
    ring_nf <;> exact le_rfl

private theorem entry_compare (N : J → I → ℕ) (k L : ℕ)
    (hk : 0<k) (hkL : k≤L) (a : I → J → I → ℝ)
    (ha : ∀ i j l,0≤a i j l) (j : J) (l i : I) :
    (k:ℝ)/(L:ℝ)*referenceKernel N k a j l i≤referenceKernel N L a j l i ∧
    referenceKernel N L a j l i≤referenceKernel N k a j l i := by
  by_cases hn : N j l=0
  · simp [referenceKernel,referenceDenom,hn]
  · have hN : 0<N j l := Nat.pos_of_ne_zero hn
    obtain ⟨hdk,hmono,hscale⟩ := denom_compare N k L hk hkL j l i hN
    have hdl : 0<referenceDenom N L j l i := hdk.trans_le hmono
    have hLR : 0<(L:ℝ) := by exact_mod_cast (hk.trans_le hkL)
    unfold referenceKernel
    refine ⟨?_,div_le_div_of_nonneg_left (ha i j l) hdk hmono⟩
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ (mul_pos hLR hdk) hdl).2
    have hh := mul_le_mul_of_nonneg_right hscale (ha i j l)
    nlinarith only [hh]

private theorem score_compare (N : J → I → ℕ) (k L : ℕ)
    (hk : 0<k) (hkL : k≤L) (a : I → J → I → ℝ)
    (ha : ∀ i j l,0≤a i j l) (j : J) (p q : I → ℝ)
    (hp : prob p) (hq : prob q) :
    (k:ℝ)/(L:ℝ)*bilinear (referenceKernel N k a j) p q≤
      bilinear (referenceKernel N L a j) p q ∧
    bilinear (referenceKernel N L a j) p q≤
      bilinear (referenceKernel N k a j) p q := by
  constructor
  · unfold bilinear
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    apply Finset.sum_le_sum
    intro i _
    have hh := mul_le_mul_of_nonneg_right (entry_compare N k L hk hkL a ha j l i).1
      (mul_nonneg (hp.1 i) (hq.1 l))
    nlinarith only [hh]
  · unfold bilinear
    apply Finset.sum_le_sum
    intro l _
    apply Finset.sum_le_sum
    intro i _
    have hh := mul_le_mul_of_nonneg_right (entry_compare N k L hk hkL a ha j l i).2
      (mul_nonneg (hp.1 i) (hq.1 l))
    nlinarith only [hh]

private theorem overlap_le_one (p q : I → ℝ) (hp : prob p) (hq : prob q) :
    (∑ i,Real.sqrt (p i*q i))^2≤1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (q i))
  simp_rw [Real.sq_sqrt (hp.1 _),Real.sq_sqrt (hq.1 _),
    ←Real.sqrt_mul (hp.1 _),hp.2,hq.2,mul_one] at h
  exact h

/-- The same actual compatible route transfers in both directions.
Increasing processed reference dimension weakens every route coefficient,
but loses at most the exact factor k/L. The full probability cone then
gives the sharp scaled-risk comparison, without truncating its adversary. -/
theorem actual_reference_route_transfer (N : J → I → ℕ) (k L : ℕ)
    (hk : 0<k) (hkL : k≤L) (a : I → J → I → ℝ)
    (ha : routeBudget (referenceSupport N) a) (t : ℝ) :
    (referenceTests N L t a → referenceTests N k t a) ∧
    (referenceTests N k t a →
      referenceTests N L (1-(k:ℝ)/(L:ℝ)*(1-t)) a) := by
  constructor
  · intro H j p q hp hq
    have h := H j p q hp hq
    have hc := (score_compare N k L hk hkL a ha.1 j p q hp.1 hq.1).2
    change (∑ i,Real.sqrt (p i*q i))^2≤t+bilinear (referenceKernel N k a j) p q
    change (∑ i,Real.sqrt (p i*q i))^2≤t+bilinear (referenceKernel N L a j) p q at h
    linarith only [h,hc]
  · intro H j p q hp hq
    have h := H j p q hp hq
    have hc := (score_compare N k L hk hkL a ha.1 j p q hp.1 hq.1).1
    have hF := overlap_le_one p q hp.1 hq.1
    have hLR : 0<(L:ℝ) := by exact_mod_cast (hk.trans_le hkL)
    have hkR : 0≤(k:ℝ) := by positivity
    have hkLR : (k:ℝ)≤L := by exact_mod_cast hkL
    have hα : 0≤(k:ℝ)/(L:ℝ) := div_nonneg hkR hLR.le
    have hβ : 0≤1-(k:ℝ)/(L:ℝ) :=
      sub_nonneg.mpr ((div_le_one hLR).2 hkLR)
    change (∑ i,Real.sqrt (p i*q i))^2≤t+bilinear (referenceKernel N k a j) p q at h
    change (∑ i,Real.sqrt (p i*q i))^2≤
      (1-(k:ℝ)/(L:ℝ)*(1-t))+bilinear (referenceKernel N L a j) p q
    have hh := mul_le_mul_of_nonneg_left h hα
    have hh' := mul_le_mul_of_nonneg_left hF hβ
    nlinarith only [hh,hh',hc]

private theorem singleton_criterion (n k : ℕ) (hk : 0<k) (hkn : k≤n)
    (a : Fin 1 → Fin 1 → Fin 1 → ℝ)
    (ha : routeBudget (referenceSupport (fun (_ : Fin 1) (_ : Fin 1)=>n)) a)
    (t : ℝ) :
    referenceTests (fun (_ : Fin 1) (_ : Fin 1)=>n) k t a ↔
      1-1/((n:ℝ)*(k:ℝ))≤t := by
  have hn : 0<n := hk.trans_le hkn
  have hknR : (k:ℝ)≤n := by exact_mod_cast hkn
  have hkR : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have he : (k:ℝ)⁻¹*(n:ℝ)⁻¹=1/((n:ℝ)*(k:ℝ)) := by
    field_simp [hkR,hnR] <;> ring
  have hroute : a 0 0 0=1 := by
    simpa [Fin.sum_univ_one] using ha.2.2 0
  have hone : supportedProb (referenceSupport (fun (_ : Fin 1) (_ : Fin 1)=>n) 0)
      (Fintype.card (Fin 1)) (fun _=>1) := by
    refine ⟨⟨by simp,by simp⟩,Finset.univ,?_,by simp,?_⟩
    · simp [referenceSupport,hn]
    · intro i hi
      exact (hi (Finset.mem_univ i)).elim
  constructor
  · intro H
    have h := H 0 (fun _=>1) (fun _=>1) hone hone
    unfold rowProbability referenceKernel referenceDenom at h
    simp [Fin.sum_univ_one,hroute,min_eq_right hknR] at h
    rw [he] at h
    linarith
  · intro H j p q hp hq
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    have hp' : p 0=1 := by simpa [Fin.sum_univ_one] using hp.1.2
    have hq' : q 0=1 := by simpa [Fin.sum_univ_one] using hq.1.2
    unfold rowProbability referenceKernel referenceDenom
    simp [Fin.sum_univ_one,hp',hq',hroute,min_eq_right hknR]
    rw [he]
    linarith

/-- Actual single-incidence channels attain equality in the scaled-risk
bound for every pair of reference dimensions not exceeding the integer
multiplicity. Every compatible route is the forced unit route. -/
theorem actual_single_incidence_scaled_sharp (n k L : ℕ)
    (hk : 0<k) (hkL : k≤L) (hLn : L≤n) :
    (∃ a : Fin 1 → Fin 1 → Fin 1 → ℝ,
      routeBudget (referenceSupport (fun (_ : Fin 1) (_ : Fin 1)=>n)) a) ∧
    (∀ a : Fin 1 → Fin 1 → Fin 1 → ℝ,
      routeBudget (referenceSupport (fun (_ : Fin 1) (_ : Fin 1)=>n)) a →
        (∀ t : ℝ,referenceTests (fun (_ : Fin 1) (_ : Fin 1)=>n) k t a ↔
          1-1/((n:ℝ)*(k:ℝ))≤t) ∧
        (∀ t : ℝ,referenceTests (fun (_ : Fin 1) (_ : Fin 1)=>n) L t a ↔
          1-1/((n:ℝ)*(L:ℝ))≤t)) ∧
    1-1/((n:ℝ)*(L:ℝ))=
      1-(k:ℝ)/(L:ℝ)*(1-(1-1/((n:ℝ)*(k:ℝ)))) := by
  have hn : 0<n := hk.trans_le (hkL.trans hLn)
  have hkR : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have hLR : (L:ℝ)≠0 := by exact_mod_cast (hk.trans_le hkL).ne'
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  refine ⟨⟨fun _ _ _=>1,?_⟩,?_,?_⟩
  · simp [routeBudget,referenceSupport,hn,Fin.sum_univ_one]
  · intro a ha
    exact ⟨singleton_criterion n k hk (hkL.trans hLn) a ha,
      singleton_criterion n L (hk.trans_le hkL) hLn a ha⟩
  · field_simp [hkR,hLR,hnR] <;> ring

section Dual
variable {Z : Type*} [Fintype Z]

/-- Expected physical route coefficient of an arbitrary finite mixture
of actual probability tests. The row label is shared between the two
probability vectors of a test. -/
def expectedReferenceCoeff (N : J → I → ℕ) (k : ℕ)
    (row : Z → J) (μ : Z → ℝ) (p q : Z → I → ℝ)
    (j : J) (l i : I) : ℝ :=
  ∑ z,if row z=j then μ z*p z i*q z l/referenceDenom N k j l i else 0

private theorem expected_fraction (N : J → I → ℕ) (k : ℕ)
    (row : Z → J) (μ : Z → ℝ) (p q : Z → I → ℝ)
    (j : J) (l i : I) :
    expectedReferenceCoeff N k row μ p q j l i =
      (∑ z,if row z=j then μ z*p z i*q z l else 0)/referenceDenom N k j l i := by
  unfold expectedReferenceCoeff
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : row z=j <;> simp [h]

private theorem expected_score_exchange (N : J → I → ℕ) (k : ℕ)
    (row : Z → J) (μ : Z → ℝ) (p q : Z → I → ℝ)
    (a : I → J → I → ℝ) :
    (∑ z,μ z*bilinear (referenceKernel N k a (row z)) (p z) (q z)) =
      ∑ i,∑ j,∑ l,a i j l*expectedReferenceCoeff N k row μ p q j l i := by
  classical
  let f (z : Z) (l i : I) (j : J) : ℝ :=
    a i j l*(if row z=j then μ z*p z i*q z l/referenceDenom N k j l i else 0)
  calc
    _ = ∑ z,∑ l,∑ i,∑ j,f z l i j := by
      unfold bilinear
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (row z)]
      · simp [f,referenceKernel] <;> ring
      · intro b _ hb
        simp [f,Ne.symm hb]
      · simp
    _ = ∑ l,∑ z,∑ i,∑ j,f z l i j := by rw [Finset.sum_comm]
    _ = ∑ l,∑ i,∑ z,∑ j,f z l i j := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
    _ = ∑ l,∑ i,∑ j,∑ z,f z l i j := by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i,∑ l,∑ j,∑ z,f z l i j := by rw [Finset.sum_comm]
    _ = ∑ i,∑ j,∑ l,∑ z,f z l i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [f,expectedReferenceCoeff,Finset.mul_sum]

private theorem expected_coeff_monotone (N : J → I → ℕ) (k L : ℕ)
    (hk : 0<k) (hkL : k≤L) (row : Z → J) (μ : Z → ℝ)
    (p q : Z → I → ℝ) (hμ : ∀ z,0≤μ z)
    (hp : ∀ z,prob (p z)) (hq : ∀ z,prob (q z))
    (j : J) (l i : I) :
    expectedReferenceCoeff N L row μ p q j l i≤
      expectedReferenceCoeff N k row μ p q j l i := by
  rw [expected_fraction,expected_fraction]
  by_cases hn : N j l=0
  · simp [referenceDenom,hn]
  · obtain ⟨hdk,hmono,_⟩ := denom_compare N k L hk hkL j l i (Nat.pos_of_ne_zero hn)
    apply div_le_div_of_nonneg_left _ hdk hmono
    apply Finset.sum_nonneg
    intro z _
    split
    · exact mul_nonneg (mul_nonneg (hμ z) ((hp z).1 i)) ((hq z).1 l)
    · exact le_rfl

private theorem own_route_lower (N : J → I → ℕ) (L : ℕ)
    (hL : 0<L) (a : I → J → I → ℝ) (t : ℝ)
    (H : referenceTests N L t a) (j : J) (i : I) (hn : 0<N j i) :
    referenceDenom N L j i i*(1-t)≤a i j i := by
  classical
  let u : I → ℝ := fun l=>if l=i then 1 else 0
  have hu : supportedProb (referenceSupport N j) (Fintype.card I) u := by
    refine ⟨⟨?_,?_⟩,{i},?_,?_,?_⟩
    · intro l
      by_cases he : l=i <;> simp [u,he]
    · simp [u]
    · simp [referenceSupport,hn]
    · simpa using Finset.card_le_card (Finset.subset_univ ({i}:Finset I))
    · intro l hl
      have hne : l≠i := by simpa using hl
      simp [u,hne]
  have h := H j u u hu hu
  change (∑ l,Real.sqrt (u l*u l))^2≤t+bilinear (referenceKernel N L a j) u u at h
  have hF : (∑ l,Real.sqrt (u l*u l))=1 := by
    rw [Finset.sum_eq_single i]
    · simp [u]
    · intro b _ hb
      simp [u,hb]
    · simp
  have hB : bilinear (referenceKernel N L a j) u u=referenceKernel N L a j i i := by
    unfold bilinear
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [u]
      · intro b _ hb
        simp [u,hb]
      · simp
    · intro b _ hb
      simp [u,hb]
    · simp
  rw [hF,hB] at h
  unfold referenceKernel at h
  have hd := (denom_compare N L L hL le_rfl j i i hn).1
  have hh : 1-t≤a i j i/referenceDenom N L j i i := by
    norm_num at h
    linarith
  have hh' := (le_div_iff₀ hd).mp hh
  nlinarith only [hh']

/-- Exact finite dual growth certificate for the full actual incidence
cone. The source multipliers dominate all expected k-route coefficients
and agree with every compatible own coefficient. A valid L-route must
retain positive own allocations from its literal singleton tests.
This yields the sharper lower bound from the actual denominators.
Existence of an optimal dual mixture and the active-subsystem plateau
classification are separate written mathematics. -/
theorem actual_reference_dual_growth (N : J → I → ℕ) (k L : ℕ)
    (hk : 0<k) (hkL : k≤L) (row : Z → J)
    (μ : Z → ℝ) (p q : Z → I → ℝ)
    (hμ : ∀ z,0≤μ z) (hμsum : ∑ z,μ z=1)
    (hp : ∀ z,supportedProb (referenceSupport N (row z)) (Fintype.card I) (p z))
    (hq : ∀ z,supportedProb (referenceSupport N (row z)) (Fintype.card I) (q z))
    (lam : I → ℝ) (hlam : ∀ i,0≤lam i)
    (hmax : ∀ i j l,expectedReferenceCoeff N k row μ p q j l i≤lam i)
    (hown : ∀ i j,0<N j i →
      expectedReferenceCoeff N k row μ p q j i i=lam i)
    (a : I → J → I → ℝ) (ha : routeBudget (referenceSupport N) a)
    (t : ℝ) (H : referenceTests N L t a) :
    let D := ∑ i,∑ j,lam i*(referenceDenom N L j i i-referenceDenom N k j i i)
    ((∑ z,μ z*(∑ i,Real.sqrt (p z i*q z i))^2)-
      (∑ i,lam i)+D)/(1+D)≤t := by
  classical
  dsimp only
  let Ck := expectedReferenceCoeff N k row μ p q
  let CL := expectedReferenceCoeff N L row μ p q
  let D := ∑ i,∑ j,lam i*(referenceDenom N L j i i-referenceDenom N k j i i)
  have hcoef (j : J) (l i : I) : CL j l i≤Ck j l i :=
    expected_coeff_monotone N k L hk hkL row μ p q hμ
      (fun z=>(hp z).1) (fun z=>(hq z).1) j l i
  have htest :
      (∑ z,μ z*(∑ i,Real.sqrt (p z i*q z i))^2)≤
        t+∑ i,∑ j,∑ l,a i j l*CL j l i := by
    have h (z : Z) : μ z*(∑ i,Real.sqrt (p z i*q z i))^2≤
        μ z*(t+bilinear (referenceKernel N L a (row z)) (p z) (q z)) :=
      mul_le_mul_of_nonneg_left (H (row z) (p z) (q z) (hp z) (hq z)) (hμ z)
    have hh := Finset.sum_le_sum (fun z (_ : z∈Finset.univ)=>h z)
    rw [show (∑ z,μ z*(t+bilinear (referenceKernel N L a (row z)) (p z) (q z))) =
      (∑ z,μ z)*t+∑ z,μ z*bilinear (referenceKernel N L a (row z)) (p z) (q z) by
        simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]] at hh
    rw [hμsum,one_mul,expected_score_exchange] at hh
    exact hh
  have hcost : (∑ i,∑ j,∑ l,a i j l*Ck j l i)≤∑ i,lam i := by
    calc
      _ ≤ ∑ i,∑ j,∑ l,a i j l*lam i := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro l _
        exact mul_le_mul_of_nonneg_left (hmax i j l) (ha.1 i j l)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simp_rw [←Finset.sum_mul]
        rw [ha.2.2 i,one_mul]
  have hownterm (i : I) (j : J) :
      (1-t)*(lam i*(referenceDenom N L j i i-referenceDenom N k j i i))≤
        a i j i*(Ck j i i-CL j i i) := by
    by_cases hn : N j i=0
    · have hpos := mul_nonneg (ha.1 i j i) (sub_nonneg.mpr (hcoef j i i))
      simpa [referenceDenom,hn] using hpos
    · have hN : 0<N j i := Nat.pos_of_ne_zero hn
      obtain ⟨hdk,hmon,_⟩ := denom_compare N k L hk hkL j i i hN
      have hdl : 0<referenceDenom N L j i i := hdk.trans_le hmon
      have hr : CL j i i=Ck j i i*referenceDenom N k j i i/referenceDenom N L j i i := by
        dsimp [CL,Ck]
        rw [expected_fraction,expected_fraction]
        field_simp [hdk.ne',hdl.ne'] <;> ring
      have he : referenceDenom N L j i i*(1-t)*(Ck j i i-CL j i i)=
          (1-t)*(lam i*(referenceDenom N L j i i-referenceDenom N k j i i)) := by
        rw [hr,show Ck j i i=lam i from hown i j hN]
        field_simp [hdl.ne'] <;> ring
      have hh := mul_le_mul_of_nonneg_right
        (own_route_lower N L (hk.trans_le hkL) a t H j i hN)
        (sub_nonneg.mpr (hcoef j i i))
      rw [he] at hh
      exact hh
  have hsum : (1-t)*D≤∑ i,∑ j,∑ l,a i j l*(Ck j l i-CL j l i) := by
    dsimp [D]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact (hownterm i j).trans (Finset.single_le_sum
      (fun l (_ : l∈Finset.univ)=>mul_nonneg (ha.1 i j l) (sub_nonneg.mpr (hcoef j l i)))
      (Finset.mem_univ i))
  have hdiff : (∑ i,∑ j,∑ l,a i j l*Ck j l i)-
      (∑ i,∑ j,∑ l,a i j l*CL j l i) =
        ∑ i,∑ j,∑ l,a i j l*(Ck j l i-CL j l i) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
  have hD : 0≤D := by
    dsimp [D]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (hlam i)
    by_cases hn : N j i=0
    · simp [referenceDenom,hn]
    · exact sub_nonneg.mpr (denom_compare N k L hk hkL j i i (Nat.pos_of_ne_zero hn)).2.1
  change ((∑ z,μ z*(∑ i,Real.sqrt (p z i*q z i))^2)-(∑ i,lam i)+D)/(1+D)≤t
  apply (div_le_iff₀ (by positivity : 0<1+D)).2
  nlinarith only [htest,hcost,hsum,hdiff]

end Dual

#print axioms actual_reference_route_transfer
#print axioms actual_single_incidence_scaled_sharp
#print axioms actual_reference_dual_growth
end
end D5.S3.Quantum.Recovery.Projection.ReferenceRiskGrowth
