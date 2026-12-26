/- GID: D5/S3/Quantum/FourierCircuit/KramersRowwiseCommutingDependency
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersRowwiseCommutingDependency
   mirror-E: none(waiver:rowwise-commuting-relative-diagonal-dependency)
   anchors: []
   utility: none
   digest: Rank-two transverse cyclic correlations force an actual real affine relation between rowwise commuting quaternionic diagonals. -/
import D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped Quaternion ComplexConjugate
noncomputable section
namespace D5.S3.Quantum.FourierCircuit.KramersRowwiseCommutingDependency
private abbrev H := ℍ[ℝ]

def weightedCorr (z : Fin 3→ℂ) (s : Fin 3→ℝ) : ℂ :=
  z 0*(s 0*s 1:ℝ)+z 1*(s 1*s 2:ℝ)+z 2*(s 2*s 0:ℝ)

private theorem real_kernel (a b : ℂ) (x y : ℝ)
    (hdet : a.re*b.im-a.im*b.re≠0) (he : a*(x:ℂ)+b*(y:ℂ)=0) :
    x=0 ∧ y=0 := by
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [Complex.mul_re,Complex.mul_im] at hr hi
  have hx : (a.re*b.im-a.im*b.re)*x=0 := by
    linear_combination b.im*hr-b.re*hi
  have hy : (a.re*b.im-a.im*b.re)*y=0 := by
    linear_combination a.re*hi-a.im*hr
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet,(mul_eq_zero.mp hy).resolve_left hdet⟩

/-- Two real nonzero cyclic coefficient sequences with the same
rank-two transverse correlation satisfy an exact common ratio.
A cyclic relabeling puts any independent pair of correlation columns
in the first two positions. Signs of coefficients are unrestricted. -/
theorem actual_cyclic_rank_two_ratio (z : Fin 3→ℂ) (s t : Fin 3→ℝ)
    (hs : ∀ i,s i≠0) (ht : ∀ i,t i≠0)
    (hdet : (z 0).re*(z 1).im-(z 0).im*(z 1).re≠0)
    (hS : weightedCorr z s=0) (hT : weightedCorr z t=0) :
    ∃ R : ℝ,R≠0 ∧ ∀ i,t i=R*s i := by
  unfold weightedCorr at hS hT
  have he : z 0*((s 2*s 0*(t 0*t 1)-t 2*t 0*(s 0*s 1):ℝ):ℂ)+
      z 1*((s 2*s 0*(t 1*t 2)-t 2*t 0*(s 1*s 2):ℝ):ℂ)=0 := by
    push_cast at hS hT ⊢
    linear_combination (s 2:ℂ)*(s 0:ℂ)*hT-(t 2:ℂ)*(t 0:ℂ)*hS
  obtain ⟨h0,h1⟩ := real_kernel _ _ _ _ hdet he
  have h01 : s 0*t 1-t 0*s 1=0 := by
    have hh : (s 2*t 2)*(s 0*t 1-t 0*s 1)=0 := by linear_combination h1
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (hs 2) (ht 2))
  have h12 : s 2*t 1-t 2*s 1=0 := by
    have hh : (s 0*t 0)*(s 2*t 1-t 2*s 1)=0 := by linear_combination h0
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (hs 0) (ht 0))
  refine ⟨t 1/s 1,div_ne_zero (ht 1) (hs 1),?_⟩
  intro i
  fin_cases i
  · change t 0=t 1/s 1*s 0
    field_simp [hs 1]
    linear_combination -h01
  · change t 1=t 1/s 1*s 1
    field_simp [hs 1]
  · change t 2=t 1/s 1*s 2
    field_simp [hs 1]
    linear_combination -h12

/-- Literal cyclic autocorrelation of the actual scaled transverse
components. -/
def scaledBetaCorr (T : Fin 3→ℂ) (s : Fin 3→ℝ) : ℂ :=
  T 1*(s 1:ℂ)*conj (T 0*(s 0:ℂ))+
    T 2*(s 2:ℂ)*conj (T 1*(s 1:ℂ))+
    T 0*(s 0:ℂ)*conj (T 2*(s 2:ℂ))

private theorem scaled_beta_factor (T : Fin 3→ℂ) (s : Fin 3→ℝ) :
    scaledBetaCorr T s=weightedCorr (fun i=>T (i+1)*conj (T i)) s := by
  unfold scaledBetaCorr weightedCorr
  simp only [map_mul,Complex.conj_ofReal]
  push_cast
  change T 1*(s 1:ℂ)*(conj (T 0)*(s 0:ℂ))+
    T 2*(s 2:ℂ)*(conj (T 1)*(s 1:ℂ))+
    T 0*(s 0:ℂ)*(conj (T 2)*(s 2:ℂ))=_
  ring

private def diagQ (r s : ℝ) (K : H) : H := ⟨r+s*K.re,s*K.imI,s*K.imJ,s*K.imK⟩

/-- Literal beta components of the rowwise commuting relative
diagonals U=r+s K, V=p+t K, W=U*V with relative imaginary
coefficient r t−s p. If the three cyclic transverse correlations
span rank two, their exact correlations force V=R U−Q in every
row, with REAL coefficients. Thus the common-index packet lines
of F,diag(U)F,diag(V)F are dependent (the Fourier assembly remains
written). The rank-one transverse case is not included. -/
theorem actual_rowwise_commuting_affine_dependency
    (T : Fin 3→ℂ) (K : Fin 3→H) (r s p t : Fin 3→ℝ)
    (hs : ∀ i,s i≠0) (ht : ∀ i,t i≠0)
    (hw : ∀ i,r i*t i-s i*p i≠0)
    (hdet : (T 1*conj (T 0)).re*(T 2*conj (T 1)).im-
      (T 1*conj (T 0)).im*(T 2*conj (T 1)).re≠0)
    (hS : scaledBetaCorr T s=0)
    (hT : scaledBetaCorr T t=0)
    (hW : scaledBetaCorr T (fun i=>r i*t i-s i*p i)=0) :
    ∃ R Q : ℝ,R≠0 ∧ Q≠0 ∧ ∀ i,
      t i=R*s i ∧ p i=R*r i-Q ∧
      diagQ (p i) (t i) (K i)=
        ⟨R*(diagQ (r i) (s i) (K i)).re-Q,
          R*(diagQ (r i) (s i) (K i)).imI,
          R*(diagQ (r i) (s i) (K i)).imJ,
          R*(diagQ (r i) (s i) (K i)).imK⟩ := by
  rw [scaled_beta_factor] at hS hT hW
  let z : Fin 3→ℂ := fun i=>T (i+1)*conj (T i)
  have hz : (z 0).re*(z 1).im-(z 0).im*(z 1).re≠0 := hdet
  obtain ⟨R,hR,hRt⟩ := actual_cyclic_rank_two_ratio z s t hs ht hz hS hT
  obtain ⟨Q,hQ,hQw⟩ := actual_cyclic_rank_two_ratio z s
    (fun i=>r i*t i-s i*p i) hs hw hz hS hW
  refine ⟨R,Q,hR,hQ,?_⟩
  intro i
  have he := hQw i
  rw [hRt i] at he
  have hh : s i*(p i-(R*r i-Q))=0 := by linear_combination -he
  have hp : p i=R*r i-Q :=
    sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hs i))
  refine ⟨hRt i,hp,?_⟩
  rw [hRt i,hp]
  ext <;> simp [diagQ] <;> ring

#print axioms actual_cyclic_rank_two_ratio
#print axioms actual_rowwise_commuting_affine_dependency
end D5.S3.Quantum.FourierCircuit.KramersRowwiseCommutingDependency
