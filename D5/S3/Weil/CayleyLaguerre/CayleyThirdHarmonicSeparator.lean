/- GID: D5/S3/Weil/CayleyLaguerre/CayleyThirdHarmonicSeparator
   generality: I
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/CayleyThirdHarmonicSeparator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Matching two Cayley phase moments forces a measurable third-harmonic discrepancy for three distinct nontrivial zeta zeros. -/
import D5.S3.Midline.Cayley.CayleyUnitarityDefect
import D5.S3.Weil.Mertens.Cryptids.VonMangoldtCount.Foundation
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
open Finset Complex
open scoped ComplexConjugate
open D5.S3.Midline.Cayley.CayleyUnitarityDefect
open ConjectureMachines.Semantics.Riemann.VonMangoldtCount

def moment {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (k : ℕ) :=
  ∑ i,(p i:ℂ)*(z i)^k

def vanish (u v z : ℂ) := (z-1)*(z-u)*(z-v)

private def constant (a b c : ℂ) := 1+normSq a+normSq b+normSq c
private def first (a b c : ℂ) := b*conj c+a*conj b+conj a
private def second (a b c : ℂ) := a*conj c+conj b

private theorem polynomial_energy (a b c z : ℂ) (unit : z*conj z=1) :
    normSq (z^3+a*z^2+b*z+c) = constant a b c+
      2*(first a b c*z).re+2*(second a b c*z^2).re+2*(conj c*z^3).re := by
  let d := z^3+a*z^2+b*z+c
  have identity : d*conj d = 1+a*conj a+b*conj b+c*conj c+
      (first a b c*z+conj (first a b c*z))+
      (second a b c*z^2+conj (second a b c*z^2))+
      (conj c*z^3+conj (conj c*z^3)) := by
    dsimp only [d,first,second]
    simp only [map_add,map_mul,map_pow,Complex.conj_conj]
    linear_combination ((conj a)*a + (conj b)*b + b*(conj z)^2 + (conj z)*((conj a)*b + a) + z^2*((conj a)*(conj z) + (conj b) + (conj z)^2) + z*((conj a)*a*(conj z) + (conj a) + (conj b)*a + a*(conj z)^2 + (conj z)) + 1)*unit
  have realid := congrArg Complex.re identity
  simp only [Complex.add_re,Complex.conj_re,Complex.mul_conj,Complex.ofReal_re,
    Complex.one_re] at realid
  change normSq d=_
  dsimp [constant]
  linarith only [realid]

private theorem weighted_real {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (a : ℂ) (k : ℕ) :
    (∑ i,p i*(a*z i^k).re) = (a*moment p z k).re := by
  simp only [moment,Finset.mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp [Complex.mul_re,Complex.mul_im]
  ring

private theorem weighted_energy {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ)
    (mass : ∑ i,p i=1) (unit : ∀ i,z i*conj (z i)=1) (u v : ℂ) :
    (∑ i,p i*normSq (vanish u v (z i))) =
       constant (-(1+u+v)) (u+v+u*v) (-(u*v))+
       2*(first (-(1+u+v)) (u+v+u*v) (-(u*v))*moment p z 1).re+
       2*(second (-(1+u+v)) (u+v+u*v) (-(u*v))*moment p z 2).re-
       2*(conj (u*v)*moment p z 3).re := by
  let a := -(1+u+v)
  let b := u+v+u*v
  let c := -(u*v)
  have expand (i : Fin n) : vanish u v (z i)=z i^3+a*z i^2+b*z i+c := by dsimp [vanish,a,b,c];ring
  simp_rw [expand,polynomial_energy a b c _ (unit _)]
  have collect (f : Fin n → ℝ) :
      (∑ i,p i*(2*f i))=2*∑ i,p i*f i := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _;ring
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,mass,one_mul,collect]
  have one := weighted_real p z (first a b c) 1
  simp only [pow_one] at one
  rw [one,weighted_real,weighted_real]
  simp [a,b,c,sub_eq_add_neg]
  ring

def anchor (u v : ℂ) : Fin 3 → ℂ := ![1,u,v]

def gap {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ) (u v : ℂ) :=
  -2*(conj (u*v)*(moment p z 3 - moment q (anchor u v) 3)).re

private theorem energy_of_match {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (u v : ℂ) (unit : ∀ i,z i*conj (z i)=1) (unit_u : u*conj u=1) (unit_v : v*conj v=1)
    (mass : ∑ i,p i=1) (modelMass : ∑ i,q i=1)
    (m1 : moment p z 1=moment q (anchor u v) 1)
    (m2 : moment p z 2=moment q (anchor u v) 2) :
    gap p z q u v = ∑ i,p i*normSq (vanish u v (z i)) := by
  have target (j : Fin 3) : anchor u v j*conj (anchor u v j)=1 := by
    fin_cases j <;> simp [anchor,unit_u,unit_v]
  have zeros (i : Fin 3) : vanish u v (anchor u v i)=0 := by fin_cases i <;> simp [vanish,anchor]
  have e := weighted_energy q (anchor u v) modelMass target u v
  simp only [zeros,map_zero,mul_zero,sum_const_zero] at e
  rw [weighted_energy p z mass unit u v,m1,m2]
  dsimp only [gap]
  rw [mul_sub,Complex.sub_re]
  linarith only [e]

private theorem exists_uncovered {n : ℕ} (z : Fin n → ℂ) (u v : ℂ)
    (three : Fin 3 → Fin n) (inj : Function.Injective (fun i => z (three i))) :
    ∃ i,z (three i)≠u ∧ z (three i)≠v := by
  classical
  by_contra! bad
  let f : Fin 3 → Bool := fun i => decide (z (three i)=u)
  have inject : Function.Injective f := by
    intro i j eq
    apply inj
    by_cases a : z (three i)=u
    · have b : z (three j)=u := by simpa [f,a] using eq.symm
      exact a.trans b.symm
    · have b : z (three j)≠u := by simpa [f,a] using eq.symm
      exact (bad i a).trans (bad j b).symm
  have dim := Fintype.card_le_of_injective f inject
  norm_num at dim

private theorem positive_witness {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (u v : ℂ) (pos : ∀ i,0<p i) (nonAnchor : ∀ i,z i≠1)
    (three : Fin 3 → Fin n) (inj : Function.Injective (fun i => z (three i)))
    (eq : gap p z q u v=∑ i,p i*normSq (vanish u v (z i))) :
    ∃ i, 0 < p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v) ∧
      p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v)≤gap p z q u v := by
  obtain ⟨j,hu,hv⟩ := exists_uncovered z u v three inj
  let i := three j
  have expand : p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v)=p i*normSq (vanish u v (z i)) := by
    simp [vanish,map_mul,mul_assoc]
  refine ⟨i,?_,?_⟩
  · exact mul_pos (mul_pos (mul_pos (pos i) (Complex.normSq_pos.mpr (sub_ne_zero.mpr (nonAnchor i))))
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hu))) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hv))
  · rw [expand,eq]
    exact Finset.single_le_sum (fun k _ => mul_nonneg (pos k).le (Complex.normSq_nonneg (vanish u v (z k)))) (mem_univ i)

/-- A finite sample from the project predicate for nontrivial zeros of classical zeta. -/
abbrev ZeroPacket (n : ℕ) := Fin n → {ρ : ℂ // IsNontrivialZetaZero ρ}

private theorem phase_geometry (ρ : ℂ) (critical : ρ.re=1/2) :
    cayleyCoefficient ρ*conj (cayleyCoefficient ρ)=1 ∧ cayleyCoefficient ρ≠1 := by
  have nz : ρ≠0 := by intro h;rw [h] at critical;norm_num at critical
  constructor
  · rw [Complex.mul_conj,cayleyCoefficient,Complex.normSq_div]
    have norm : normSq (ρ-1)=normSq ρ := by
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,
        Complex.one_im,sub_zero,critical]
      ring
    rw [norm,div_self (ne_of_gt (Complex.normSq_pos.mpr nz))]
    simp
  · intro h
    apply_fun (fun a => a*ρ) at h
    simp [cayleyCoefficient,nz] at h

private theorem inject_phase {x y : ℂ} (hx : x≠0) (hy : y≠0) (eq : cayleyCoefficient x=cayleyCoefficient y) : x=y := by
  have h := (div_eq_div_iff hx hy).mp eq
  linear_combination h

/-- A finite packet of genuine nontrivial zeta zeros under RH, compared with an anchored
model matching its first two complex moments. -/
private theorem rh_third_harmonic (hRH : RiemannHypothesis) {n : ℕ} (s : ZeroPacket n)
    (p : Fin n → ℝ) (q : Fin 3 → ℝ) (u v : ℂ)
    (pos : ∀ i,0<p i) (mass : ∑ i,p i=1) (modelMass : ∑ i,q i=1)
    (unit_u : u*conj u=1) (unit_v : v*conj v=1)
    (three : Fin 3 → Fin n) (distinct : Function.Injective (fun i => (s (three i)).val))
    (m1 : moment p (fun i => cayleyCoefficient ((s i).val)) 1=moment q (anchor u v) 1)
    (m2 : moment p (fun i => cayleyCoefficient ((s i).val)) 2=moment q (anchor u v) 2) :
    let z := fun i => cayleyCoefficient ((s i).val)
    gap p z q u v= ∑ i,p i*normSq (vanish u v (z i)) ∧
    ∃ i,0 < p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v) ∧
      p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v)≤gap p z q u v := by
  let z := fun i => cayleyCoefficient ((s i).val)
  have line (i : Fin n) := hRH ((s i).val) (s i).property.1 (s i).property.2.1 (s i).property.2.2
  have fact (i : Fin n) := phase_geometry ((s i).val) (line i)
  have nz (i : Fin n) := isNontrivialZetaZero_ne_zero (s i).property
  have separation : Function.Injective (fun i => z (three i)) :=
    fun i j eq => distinct (inject_phase (nz (three i)) (nz (three j)) eq)
  have identity := energy_of_match p z q u v (fun i => (fact i).1) unit_u unit_v mass modelMass m1 m2
  exact ⟨identity,positive_witness p z q u v pos (fun i => (fact i).2) three separation identity⟩

structure Observation where
  length : ℕ
  weights : Fin length → ℝ
  phases : Fin length → ℂ

def reading (o : Observation) : ℂ := moment o.weights o.phases 3

def measuredGap {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (u v : ℂ) (read : Observation → ℂ) :=
  -2*(conj (u*v)*(read ⟨n,p,z⟩-read ⟨3,q,anchor u v⟩)).re

def identityLaw {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (u v : ℂ) (read : Observation → ℂ) :=
  measuredGap p z q u v read=∑ i,p i*normSq (vanish u v (z i))

def separatorLaw (read : Observation → ℂ) :=
  (∀ {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ) (u v : ℂ),
    (∀ i,z i*conj (z i)=1) → u*conj u=1 → v*conj v=1 →
    (∑ i,p i)=1 → (∑ i,q i)=1 → moment p z 1=moment q (anchor u v) 1 →
    moment p z 2=moment q (anchor u v) 2 → identityLaw p z q u v read) ∧
  (∀ (_ : RiemannHypothesis) {n : ℕ} (s : ZeroPacket n) (p : Fin n → ℝ) (q : Fin 3 → ℝ)
    (u v : ℂ), (∀ i,0<p i) → (∑ i,p i)=1 → (∑ i,q i)=1 →
    u*conj u=1 → v*conj v=1 → ∀ three : Fin 3 → Fin n,
    Function.Injective (fun i => (s (three i)).val) →
    let z := fun i => cayleyCoefficient ((s i).val)
    moment p z 1=moment q (anchor u v) 1 → moment p z 2=moment q (anchor u v) 2 →
    ∃ i,0 < p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v) ∧
      p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v)≤measuredGap p z q u v read)

/-- On the unit circle, matching mass and two moments identifies a signed cubic energy.
With RH, a positively weighted packet containing three distinct nontrivial zeta zeros has a
strictly positive measured gap against each matching anchored model. -/
theorem cayley_third_harmonic_separator : separatorLaw reading := by
  refine ⟨fun p z q u v => energy_of_match p z q u v,?_⟩
  intro rh n packet p q u v pos mass model U V three inj z one two
  exact (rh_third_harmonic rh packet p q u v pos mass model U V three inj one two).2

end D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
