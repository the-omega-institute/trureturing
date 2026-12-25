/- GID: D5/S3/Quantum/Tomography/MUB/MonochromeQuaternionQuartet
   generality: I
   mirror-B: D5/B/S3/Quantum/Tomography/MUB/MonochromeQuaternionQuartet
   mirror-E: none(waiver:common-c3-monochrome-physical-quaternion-quartet)
   anchors: []
   utility: none
   digest: Literal quaternion packet closures and zero-profile matching exclude a monochrome quartet. -/

import D5.S3.Quantum.FourierCircuit.MonochromeCollinearity
import D5.S3.Quantum.Tomography.MUB.MonochromeGramPencil
import D5.S3.Quantum.FourierCircuit.MonochromeRepeatedSector
import D5.S3.Quantum.Gauge.FiniteSpectralTripleSM
import D5.S3.Quantum.AURICOmega.QuaternionComparisonModel

open Matrix
open scoped Quaternion ComplexConjugate Matrix BigOperators InnerProductSpace

namespace D5.S3.Quantum.Tomography.MUB.MonochromeQuaternionQuartet

open D5.S3.Quantum.Gauge.FiniteSpectralTripleSM (quatMatrix quatHom)
open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel (unitI inner_eq_components)
open D5.S3.Quantum.FourierCircuit.BipartiteBlochRank (blochGram)
open D5.S3.Quantum.FourierCircuit.MonochromeCollinearity (adjacent_profile_collinear)
open D5.S3.Quantum.Tomography.MUB.MonochromeGramPencil (edgeProfile repeated_sector_gram)
open D5.S3.Quantum.FourierCircuit.MonochromeRepeatedSector (no_repeated_sector)

private def alpha (q : ℍ[ℝ]) : ℂ := ⟨q.re,q.imI⟩
private def beta (q : ℍ[ℝ]) : ℂ := ⟨q.imJ,q.imK⟩

private theorem component_norm (q : ℍ[ℝ]) :
    Complex.normSq (alpha q) + Complex.normSq (beta q) = Quaternion.normSq q := by
  simp [alpha, beta, Complex.normSq_apply, Quaternion.normSq_def'] <;> ring

private theorem frame_eq (q : ℍ[ℝ]) :
    quatMatrix q = !![alpha q,beta q; -conj (beta q),conj (alpha q)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatMatrix,alpha,beta,Complex.conj_re,Complex.conj_im]

private theorem frame_relative (p q : ℍ[ℝ]) :
    (quatMatrix p)ᴴ * quatMatrix q = quatMatrix (star p * q) := by
  change star (quatHom p) * quatHom q = quatHom (star p * q)
  rw [map_mul,map_star]

private def relative (q : Fin 4 → Fin 3 → ℍ[ℝ]) (i j : Fin 4) (s : Fin 3) : ℍ[ℝ] :=
  star (q i s) * q j s

private theorem relative_norm (q : Fin 4 → Fin 3 → ℍ[ℝ])
    (hu : ∀ i s, Quaternion.normSq (q i s)=1) (i j : Fin 4) (s : Fin 3) :
    Quaternion.normSq (relative q i j s)=1 := by
  simp [relative,map_mul,Quaternion.normSq_star,hu]

private theorem relative_cancel (q : Fin 4 → Fin 3 → ℍ[ℝ])
    (hu : ∀ i s, Quaternion.normSq (q i s)=1) (i j k : Fin 4) (s : Fin 3) :
    star (relative q i j s) * relative q i k s = relative q j k s := by
  unfold relative
  rw [star_mul,star_star]
  rw [show star (q j s) * q i s * (star (q i s) * q k s) =
    star (q j s) * (q i s * star (q i s)) * q k s by noncomm_ring,
    Quaternion.self_mul_star,hu i s]
  simp

private theorem relative_self (q : Fin 4 → Fin 3 → ℍ[ℝ])
    (hu : ∀ i s, Quaternion.normSq (q i s)=1) (i : Fin 4) (s : Fin 3) :
    relative q i i s=1 := by
  simp [relative,Quaternion.star_mul_self,hu]

private theorem frame_cycle (f : Fin 3 → ℍ[ℝ])
    (ha : (∑ s : Fin 3, alpha (f s) * conj (alpha (f (s+1))))=0)
    (hb : (∑ s : Fin 3, beta (f s) * conj (beta (f (s+1))))=0)
    (l k : Fin 2) :
    ∑ s : Fin 3, quatMatrix (f s) l k * conj (quatMatrix (f (s+1)) l k)=0 := by
  have ha' := congrArg (starRingEnd ℂ) ha
  have hb' := congrArg (starRingEnd ℂ) hb
  simp only [map_sum,map_mul,map_zero,starRingEnd_self_apply] at ha' hb'
  fin_cases l <;> fin_cases k
  · simpa [frame_eq] using ha
  · simpa [frame_eq] using hb
  · simpa [frame_eq] using hb'
  · simpa [frame_eq] using ha'

/-- The actual axial image under a quaternion sector frame. -/
private def axial (q : ℍ[ℝ]) : ℍ[ℝ] := q * (unitI : ℍ[ℝ]) * star q

private theorem axial_re_zero (q : ℍ[ℝ]) : (axial q).re=0 := by
  have hI : (unitI : ℍ[ℝ]) = ⟨0,1,0,0⟩ := rfl
  rw [axial,hI]
  simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,
    Quaternion.imK_mul,Quaternion.re_star,Quaternion.imI_star,
    Quaternion.imJ_star,Quaternion.imK_star]
  ring

/-- The actual sector Bloch axes are the imaginary coordinates of the
transported quaternion axis.  The Gram identity below is computed in the
relative frame, using the protected quaternion component inner product. -/
private def axes (q : Fin 4 → Fin 3 → ℍ[ℝ]) (s : Fin 3) :
    Matrix (Fin 3) (Fin 4) ℝ := fun k i =>
  let h := axial (q i s)
  ![h.imI,h.imJ,h.imK] k

private theorem gram_entry (q : Fin 4 → Fin 3 → ℍ[ℝ])
    (hu : ∀ i s, Quaternion.normSq (q i s)=1) (s : Fin 3) (i j : Fin 4) :
    blochGram (axes q s) i j =
      2*Complex.normSq (alpha (relative q i j s))-1 := by
  let p := q i s
  let z := q j s
  let h := relative q i j s
  have hg : blochGram (axes q s) i j = ⟪axial p,axial z⟫_ℝ := by
    rw [inner_eq_components,axial_re_zero p,axial_re_zero z]
    simp [axes,p,z,blochGram,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
  have htransport : ⟪axial p,axial z⟫_ℝ =
      ⟪(unitI : ℍ[ℝ]),axial h⟫_ℝ := by
    rw [Quaternion.inner_def,Quaternion.inner_def]
    unfold axial
    dsimp only [h,relative,p,z]
    simp only [star_mul,star_star]
    let a := q i s
    let b := q j s
    let e := (unitI : ℍ[ℝ])
    change (a * e * star a * (b * (star e * star b))).re =
      (e * ((star a * b) * (star e * (star b * a)))).re
    calc
      _ = (a * (e * star a * (b * (star e * star b)))).re := by
        congr 1
        noncomm_ring
      _ = ((e * star a * (b * (star e * star b))) * a).re := by
        simp only [Quaternion.re_mul]
        ring
      _ = _ := by
        congr 1
        noncomm_ring
  have hn : Quaternion.normSq h=1 := relative_norm q hu i j s
  have hI : (unitI : ℍ[ℝ]) = ⟨0,1,0,0⟩ := rfl
  have hcoord : ⟪(unitI : ℍ[ℝ]),axial h⟫_ℝ =
      2*Complex.normSq (alpha h)-1 := by
    rw [inner_eq_components]
    rw [axial,hI]
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,
      Quaternion.imK_mul,Quaternion.re_star,Quaternion.imI_star,
      Quaternion.imJ_star,Quaternion.imK_star,alpha,Complex.normSq_apply]
    rw [Quaternion.normSq_def'] at hn
    nlinarith only [hn]
  rw [hg,htransport,hcoord]

private theorem third (r s : Fin 3) (hrs : r≠s) :
    ∃ t : Fin 3, r≠t ∧ s≠t := by
  have h : ∀ a b : Fin 3, a≠b → ∃ t : Fin 3, a≠t ∧ b≠t := by decide
  exact h r s hrs

private theorem cycle_ordered (f : Fin 3 → ℂ)
    (h : (∑ s : Fin 3, f s * conj (f (s+1)))=0)
    (r s t : Fin 3) (hrs : r≠s) (hrt : r≠t) (hst : s≠t) :
    f r * conj (f s) + f s * conj (f t) + f t * conj (f r)=0 := by
  have hc := congrArg (starRingEnd ℂ) h
  simp only [map_sum,map_mul,map_zero,starRingEnd_self_apply] at hc
  norm_num [Fin.sum_univ_three,Fin.reduceAdd] at h hc
  fin_cases r <;> fin_cases s <;> fin_cases t <;> try contradiction
  all_goals first
    | change f 0 * conj (f 1) + f 1 * conj (f 2) + f 2 * conj (f 0) = 0
      exact h
    | change f 0 * conj (f 2) + f 2 * conj (f 1) + f 1 * conj (f 0) = 0
      linear_combination hc
    | change f 1 * conj (f 0) + f 0 * conj (f 2) + f 2 * conj (f 1) = 0
      linear_combination hc
    | change f 1 * conj (f 2) + f 2 * conj (f 0) + f 0 * conj (f 1) = 0
      linear_combination h
    | change f 2 * conj (f 0) + f 0 * conj (f 1) + f 1 * conj (f 2) = 0
      linear_combination h
    | change f 2 * conj (f 1) + f 1 * conj (f 0) + f 0 * conj (f 2) = 0
      linear_combination hc

/-- Literal relative unit-quaternion data of four monochrome two-packet
bases cannot simultaneously satisfy the MU cyclic closures, balanced
first-component Born sums, and the zero-profile matching condition.

The first two physical premises are the cyclic autocorrelation and
Parseval identities of three-point Fourier flatness; the last is the
zero-shape exclusion, stated explicitly rather than hidden in the
Gram-pencil or orbit argument. -/
theorem no_monochrome_quartet (q : Fin 4 → Fin 3 → ℍ[ℝ])
    (hu : ∀ i s, Quaternion.normSq (q i s)=1)
    (ha : ∀ i j : Fin 4, i≠j →
      let a : Fin 3 → ℂ := fun s =>
        ⟨(star (q i s)*q j s).re,(star (q i s)*q j s).imI⟩
      (∑ s : Fin 3, a s * conj (a (s+1)))=0)
    (hb : ∀ i j : Fin 4, i≠j →
      let b : Fin 3 → ℂ := fun s =>
        ⟨(star (q i s)*q j s).imJ,(star (q i s)*q j s).imK⟩
      (∑ s : Fin 3, b s * conj (b (s+1)))=0)
    (hm : ∀ i j : Fin 4, i≠j →
      (∑ s : Fin 3, Complex.normSq
        (⟨(star (q i s)*q j s).re,(star (q i s)*q j s).imI⟩ : ℂ))=3/2)
    (hzero : ∀ i j k : Fin 4, i≠j → i≠k → j≠k →
      ¬((∀ s : Fin 3, Complex.normSq
          (⟨(star (q i s)*q j s).re,(star (q i s)*q j s).imI⟩ : ℂ)=1/2) ∧
        (∀ s : Fin 3, Complex.normSq
          (⟨(star (q i s)*q k s).re,(star (q i s)*q k s).imI⟩ : ℂ)=1/2))) :
    False := by
  classical
  let w := axes q
  have hG (s : Fin 3) (i j : Fin 4) :
      blochGram (w s) i j = 2*Complex.normSq (alpha (relative q i j s))-1 :=
    gram_entry q hu s i j
  have hdiag (s : Fin 3) (i : Fin 4) : blochGram (w s) i i=1 := by
    rw [hG,relative_self q hu]
    norm_num [alpha,Complex.normSq_apply]
  have hmean : (∑ s, blochGram (w s)) =
      (3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    by_cases hij : i=j
    · subst j
      simp [hdiag]
    · have hmass : (∑ s : Fin 3, Complex.normSq (alpha (relative q i j s)))=3/2 :=
        hm i j hij
      simp only [if_neg hij,mul_zero,hG,Finset.sum_sub_distrib,← Finset.mul_sum,hmass]
      norm_num
  have harea : ∀ i j k : Fin 4, i≠j → i≠k → j≠k →
      (∑ s : Fin 3, (edgeProfile w i j s * edgeProfile w i k (s+1) -
        edgeProfile w i j (s+1) * edgeProfile w i k s))=0 := by
    intro i j k hij hik hjk
    let P : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun s => quatMatrix (relative q i j s)
    let Q : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun s => quatMatrix (relative q i k s)
    have hP (s : Fin 3) :
        P s = !![P s 0 0,P s 0 1;-conj (P s 0 1),conj (P s 0 0)] := by
      simp [P,frame_eq]
    have hQ (s : Fin 3) :
        Q s = !![Q s 0 0,Q s 0 1;-conj (Q s 0 1),conj (Q s 0 0)] := by
      simp [Q,frame_eq]
    have hnP (s : Fin 3) : Complex.normSq (P s 0 0)+Complex.normSq (P s 0 1)=1 := by
      simpa [P,frame_eq,component_norm] using relative_norm q hu i j s
    have hnQ (s : Fin 3) : Complex.normSq (Q s 0 0)+Complex.normSq (Q s 0 1)=1 := by
      simpa [Q,frame_eq,component_norm] using relative_norm q hu i k s
    have hcP := frame_cycle (relative q i j) (ha i j hij) (hb i j hij)
    have hcQ := frame_cycle (relative q i k) (ha i k hik) (hb i k hik)
    have hpq (s : Fin 3) : (P s)ᴴ * Q s = quatMatrix (relative q j k s) := by
      dsimp [P,Q]
      rw [frame_relative,relative_cancel q hu]
    have hcR (l k' : Fin 2) : (∑ s : Fin 3, ((P s)ᴴ * Q s) l k' *
        conj (((P (s+1))ᴴ * Q (s+1)) l k'))=0 := by
      simp_rw [hpq]
      exact frame_cycle (relative q j k) (ha j k hjk) (hb j k hjk) l k'
    have h := adjacent_profile_collinear P Q hP hQ hnP hnQ hcP hcQ hcR
    simpa [edgeProfile,hG,P,Q,frame_eq] using h
  have hmatch : ∀ i j k : Fin 4, i≠j → i≠k → j≠k →
      ¬(edgeProfile w i j=0 ∧ edgeProfile w i k=0) := by
    intro i j k hij hik hjk h
    apply hzero i j k hij hik hjk
    constructor
    · intro s
      have he := congrFun h.1 s
      change blochGram (w s) i j=0 at he
      rw [hG] at he
      change Complex.normSq (alpha (relative q i j s))=1/2
      linarith
    · intro s
      have he := congrFun h.2 s
      change blochGram (w s) i k=0 at he
      rw [hG] at he
      change Complex.normSq (alpha (relative q i k s))=1/2
      linarith
  obtain ⟨r,s,hrs,heq⟩ := repeated_sector_gram w hdiag hmean harea hmatch
  obtain ⟨t,hrt,hst⟩ := third r s hrs
  apply no_repeated_sector q r s t hu
  · intro i j hij
    exact cycle_ordered (fun m => alpha (relative q i j m)) (ha i j hij) r s t hrs hrt hst
  · intro i j hij
    exact cycle_ordered (fun m => beta (relative q i j m)) (hb i j hij) r s t hrs hrt hst
  · intro i j _
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) heq
    change blochGram (w r) i j=blochGram (w s) i j at h
    rw [hG,hG] at h
    change Complex.normSq (alpha (relative q i j r)) =
      Complex.normSq (alpha (relative q i j s))
    linarith

#print axioms no_monochrome_quartet
end D5.S3.Quantum.Tomography.MUB.MonochromeQuaternionQuartet
