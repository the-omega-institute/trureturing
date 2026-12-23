/- GID: D5/S3/Weil/CayleyLaguerre/CayleyThirdHarmonicSeparator
   generality: I
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/CayleyThirdHarmonicSeparator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For nonnegative samples with three distinct positively weighted nontrivial zeta zeros, every anchored model of equal mass and equal first two Cayley phase moments has a positive projected third-moment gap. -/
import D5.S3.Midline.Cayley.CayleyCriticalLineZetaCriterion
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
    (unit : ∀ i,z i*conj (z i)=1) (u v : ℂ) :
    (∑ i,p i*normSq (vanish u v (z i))) =
       (∑ i,p i) * constant (-(1+u+v)) (u+v+u*v) (-(u*v))+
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
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,collect]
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
    (common : (∑ i,p i) = ∑ i,q i)
    (m1 : moment p z 1=moment q (anchor u v) 1)
    (m2 : moment p z 2=moment q (anchor u v) 2) :
    gap p z q u v = ∑ i,p i*normSq (vanish u v (z i)) := by
  have target (j : Fin 3) : anchor u v j*conj (anchor u v j)=1 := by
    fin_cases j <;> simp [anchor,unit_u,unit_v]
  have zeros (i : Fin 3) : vanish u v (anchor u v i)=0 := by fin_cases i <;> simp [vanish,anchor]
  have e := weighted_energy q (anchor u v) target u v
  simp only [zeros,map_zero,mul_zero,sum_const_zero] at e
  rw [weighted_energy p z unit u v,common,m1,m2]
  dsimp only [gap]
  rw [mul_sub,Complex.sub_re]
  linarith only [e]

private theorem energy_zero_iff {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ)
    (u v : ℂ) (nonneg : ∀ i, 0 ≤ p i) :
    (∑ i,p i*normSq (vanish u v (z i))) = 0 ↔
      ∀ i, 0 < p i → z i = 1 ∨ z i = u ∨ z i = v := by
  have terms (i : Fin n) : 0 ≤ p i * normSq (vanish u v (z i)) :=
    mul_nonneg (nonneg i) (Complex.normSq_nonneg _)
  constructor
  · intro zero i positive
    have upper := Finset.single_le_sum (s := Finset.univ)
      (f := fun k => p k * normSq (vanish u v (z k))) (fun k _ => terms k) (mem_univ i)
    rw [zero] at upper
    have atom := (mul_eq_zero.mp (le_antisymm upper (terms i))).resolve_left positive.ne'
    simpa [vanish, mul_eq_zero, sub_eq_zero, or_assoc] using (Complex.normSq_eq_zero.mp atom)
  · intro support
    apply Finset.sum_eq_zero
    intro i _
    rcases (nonneg i).eq_or_lt with zero | positive
    · rw [←zero, zero_mul]
    · rcases support i positive with h | h | h <;> simp [vanish, h]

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

private theorem weighted_cubic {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ)
    (unit : ∀ i,z i*conj (z i)=1) (u v : ℂ) :
    (∑ i,(p i:ℂ)*conj (z i)*vanish u v (z i)) =
      moment p z 2 - (1+u+v)*moment p z 1 +
      (u+v+u*v)*((∑ i,p i):ℝ) - u*v*conj (moment p z 1) := by
  simp only [moment, pow_one, Complex.ofReal_sum, map_sum, map_mul, Complex.conj_ofReal,
    Finset.mul_sum, ←Finset.sum_sub_distrib, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [vanish]
  linear_combination (p i:ℂ) * ((z i)^2-(1+u+v)*z i+(u+v+u*v)) * unit i

private theorem cubic_cancellation {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ)
    (q : Fin 3 → ℝ) (u v : ℂ) (unit : ∀ i,z i*conj (z i)=1)
    (U : u*conj u=1) (V : v*conj v=1) (common : (∑ i,p i) = ∑ i,q i)
    (one : moment p z 1=moment q (anchor u v) 1)
    (two : moment p z 2=moment q (anchor u v) 2) :
    (∑ i,(p i:ℂ)*conj (z i)*vanish u v (z i)) = 0 := by
  have target (i : Fin 3) : anchor u v i*conj (anchor u v i)=1 := by
    fin_cases i <;> simp [anchor,U,V]
  rw [weighted_cubic p z unit u v,common,one,two,←weighted_cubic q _ target]
  apply Finset.sum_eq_zero
  intro i _
  fin_cases i <;> simp [anchor,vanish]

private theorem atom_strict {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (u v : ℂ)
    (nonneg : ∀ i, 0 ≤ p i) (unit : ∀ i,z i*conj (z i)=1)
    (cancel : (∑ i,(p i:ℂ)*conj (z i)*vanish u v (z i)) = 0)
    (i : Fin n) (positive : 0 < p i*normSq (vanish u v (z i))) :
    p i * normSq (vanish u v (z i)) < ∑ k,p k * normSq (vanish u v (z k)) := by
  classical
  let term (k : Fin n) := (p k:ℂ)*conj (z k)*vanish u v (z k)
  let energy (k : Fin n) := p k*normSq (vanish u v (z k))
  have nonnegative (k) : 0 ≤ energy k := mul_nonneg (nonneg k) (Complex.normSq_nonneg _)
  have active : term i ≠ 0 := by
    have hw : 0 < p i := pos_of_mul_pos_left positive (Complex.normSq_nonneg _)
    have hv : vanish u v (z i) ≠ 0 := Complex.normSq_pos.mp (pos_of_mul_pos_right positive (nonneg i))
    have hz : conj (z i) ≠ 0 := by intro h; simpa [h] using unit i
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hw.ne') hz) hv
  have other : ∃ j, j≠i ∧ term j≠0 := by
    by_contra! alone
    apply active
    calc
      term i = ∑ j, term j := (Finset.sum_eq_single i (fun j _ hj => alone j hj) (by simp)).symm
      _ = 0 := cancel
  obtain ⟨j,diff,nonzero⟩ := other
  have otherPos : 0 < energy j := by
    have pw : p j ≠ 0 := by intro h; exact nonzero (by simp [term,h])
    have pv : vanish u v (z j) ≠ 0 := by intro h; exact nonzero (by simp [term,h])
    exact mul_pos (lt_of_le_of_ne (nonneg j) pw.symm) (Complex.normSq_pos.mpr pv)
  have pair : energy i + energy j ≤ ∑ k,energy k := by
    have bound := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j} : Finset (Fin n)))
      (f := energy) (fun k _ _ => nonnegative k)
    simpa [diff.symm] using bound
  exact lt_of_lt_of_le (lt_add_of_pos_right _ otherPos) pair

/-- A finite sample from the project predicate for nontrivial zeros of classical zeta. -/
abbrev ZeroPacket (n : ℕ) := Fin n → {ρ : ℂ // IsNontrivialZetaZero ρ}

private theorem phase_geometry (ρ : ℂ) (critical : ρ.re=1/2) :
    cayleyCoefficient ρ*conj (cayleyCoefficient ρ)=1 ∧ cayleyCoefficient ρ≠1 := by
  have nz : ρ≠0 := by intro h;rw [h] at critical;norm_num at critical
  constructor
  · have unit := (D5.S3.Midline.Cayley.CayleyCriticalLineZetaCriterion.cayley_critical_line_zeta_criterion.1 ρ).2 critical
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]
    norm_num
  · intro h
    apply_fun (fun a => a*ρ) at h
    simp [cayleyCoefficient,nz] at h

private theorem inject_phase {x y : ℂ} (hx : x≠0) (hy : y≠0) (eq : cayleyCoefficient x=cayleyCoefficient y) : x=y := by
  have h := (div_eq_div_iff hx hy).mp eq
  linear_combination h

/-- A finite packet of genuine nontrivial zeta zeros under RH, compared with an anchored
model of the same total mass and the same first two complex moments. -/
private theorem rh_third_harmonic (hRH : RiemannHypothesis) {n : ℕ} (s : ZeroPacket n)
    (p : Fin n → ℝ) (q : Fin 3 → ℝ) (u v : ℂ)
    (nonneg : ∀ i,0≤p i) (common : (∑ i,p i) = ∑ i,q i)
    (unit_u : u*conj u=1) (unit_v : v*conj v=1)
    (three : Fin 3 → Fin n) (distinct : Function.Injective (fun i => (s (three i)).val))
    (positive : ∀ j, 0 < p (three j))
    (m1 : moment p (fun i => cayleyCoefficient ((s i).val)) 1=moment q (anchor u v) 1)
    (m2 : moment p (fun i => cayleyCoefficient ((s i).val)) 2=moment q (anchor u v) 2) :
    let z := fun i => cayleyCoefficient ((s i).val)
    gap p z q u v= ∑ i,p i*normSq (vanish u v (z i)) ∧
    ∃ i,0 < p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v) ∧
      p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v)<gap p z q u v := by
  let z := fun i => cayleyCoefficient ((s i).val)
  have line (i : Fin n) := hRH ((s i).val) (s i).property.1 (s i).property.2.1 (s i).property.2.2
  have fact (i : Fin n) := phase_geometry ((s i).val) (line i)
  have nz (i : Fin n) := isNontrivialZetaZero_ne_zero (s i).property
  have separation : Function.Injective (fun i => z (three i)) :=
    fun i j eq => distinct (inject_phase (nz (three i)) (nz (three j)) eq)
  have identity := energy_of_match p z q u v (fun i => (fact i).1) unit_u unit_v common m1 m2
  obtain ⟨j,hu,hv⟩ := exists_uncovered z u v three separation
  let i := three j
  have hi : 0 < p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v) :=
    mul_pos (mul_pos (mul_pos (positive j) (Complex.normSq_pos.mpr (sub_ne_zero.mpr (fact i).2)))
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hu))) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hv))
  have factor : p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v) = p i*normSq (vanish u v (z i)) := by
    simp [vanish,map_mul,mul_assoc]
  refine ⟨identity,i,hi,?_⟩
  rw [identity,factor]
  exact atom_strict p z u v nonneg (fun i => (fact i).1)
    (cubic_cancellation p z q u v (fun i => (fact i).1) unit_u unit_v common m1 m2) i (factor ▸ hi)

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
    (∑ i,p i)=(∑ i,q i) → moment p z 1=moment q (anchor u v) 1 →
    moment p z 2=moment q (anchor u v) 2 → identityLaw p z q u v read ∧
      ((∀ i, 0 ≤ p i) → (measuredGap p z q u v read = 0 ↔
        ∀ i, 0 < p i → z i = 1 ∨ z i = u ∨ z i = v) ∧
        ∀ i, 0 < p i * normSq (vanish u v (z i)) →
          p i * normSq (vanish u v (z i)) < measuredGap p z q u v read)) ∧
  (∀ (_ : RiemannHypothesis) {n : ℕ} (s : ZeroPacket n) (p : Fin n → ℝ) (q : Fin 3 → ℝ)
    (u v : ℂ), (∀ i,0≤p i) → (∑ i,p i)=(∑ i,q i) →
    u*conj u=1 → v*conj v=1 → ∀ three : Fin 3 → Fin n,
    Function.Injective (fun i => (s (three i)).val) → (∀ j,0<p (three j)) →
    let z := fun i => cayleyCoefficient ((s i).val)
    moment p z 1=moment q (anchor u v) 1 → moment p z 2=moment q (anchor u v) 2 →
    ∃ i,0 < p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v) ∧
      p i*normSq (z i-1)*normSq (z i-u)*normSq (z i-v)<measuredGap p z q u v read)

/-- Equal real masses and two matched unit-circle moments identify the signed cubic energy.
For nonnegative source weights the gap vanishes exactly on anchored positive support, and
every positive summand is strictly below the gap. RH supplies a positive witness when
three distinct nontrivial zeta zeros have positive source weights. -/
theorem cayley_third_harmonic_separator : separatorLaw reading := by
  constructor
  · intro n p z q u v unit U V common one two
    have h := energy_of_match p z q u v unit U V common one two
    refine ⟨h, fun nonneg => ?_⟩
    constructor
    · change gap p z q u v = 0 ↔ _
      rw [h, energy_zero_iff p z u v nonneg]
    · intro i positive
      change _ < gap p z q u v
      rw [h]
      exact atom_strict p z u v nonneg unit (cubic_cancellation p z q u v unit U V common one two) i positive
  · intro rh n packet p q u v nonneg common U V three inj positive z one two
    exact (rh_third_harmonic rh packet p q u v nonneg common U V three inj positive one two).2

def discrepancy {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (u v : ℂ) (k : ℕ) := moment p z k-moment q (anchor u v) k

def lowerOne (u v : ℂ) := -2*conj (1+u+v) - conj (u*v)*(1+u+v)^2
def lowerTwo (u v : ℂ) := 2*conj (u*v)*(1+u+v)

private theorem coefficients (u v : ℂ) (hu : u*conj u=1) (hv : v*conj v=1) :
    let a := -(1+u+v)
    let b := u+v+u*v
    let c := -(u*v)
    b*conj c + a*conj b + conj a = lowerOne u v ∧
    a*conj c + conj b = lowerTwo u v := by
  dsimp [lowerOne,lowerTwo]
  have lift : u+v+u*v=u*v*conj (1+u+v) := by
    simp only [map_add,map_one]
    linear_combination -v*hu - u*hv
  rw [lift]
  simp only [map_neg,map_mul,Complex.conj_conj]
  constructor
  · linear_combination -(conj (1+u+v))*(v*conj v)*hu - (conj (1+u+v))*hv
  · ring

private theorem full_correction {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (u v : ℂ) (unit : ∀ i,z i*conj (z i)=1) (hu : u*conj u=1) (hv : v*conj v=1)
    :
    (∑ i,p i*normSq (vanish u v (z i)))-gap p z q u v =
      ((∑ i,p i)-(∑ i,q i))*constant (-(1+u+v)) (u+v+u*v) (-(u*v)) +
      2*(lowerOne u v*discrepancy p z q u v 1+lowerTwo u v*discrepancy p z q u v 2).re := by
  let a := -(1+u+v)
  let b := u+v+u*v
  let c := -(u*v)
  let C := 1+normSq a+normSq b+normSq c
  obtain ⟨h1,h2⟩ := coefficients u v hu hv
  have e1 := weighted_energy p z unit u v
  change _ = (∑ i,p i)*C+2*((b*conj c+a*conj b+conj a)*_).re
    +2*((a*conj c+conj b)*_).re-2*(conj (u*v)*_).re at e1
  have target (j : Fin 3) : anchor u v j*conj (anchor u v j)=1 := by
    fin_cases j <;> simp [anchor,hu,hv]
  have roots (i : Fin 3) : vanish u v (anchor u v i)=0 := by fin_cases i <;> simp [vanish,anchor]
  have e2 := weighted_energy q (anchor u v) target u v
  simp only [roots,map_zero,mul_zero,sum_const_zero] at e2
  change _ = (∑ i,q i)*C+2*((b*conj c+a*conj b+conj a)*_).re
    +2*((a*conj c+conj b)*_).re-2*(conj (u*v)*_).re at e2
  change b*conj c+a*conj b+conj a=lowerOne u v at h1
  change a*conj c+conj b=lowerTwo u v at h2
  rw [h1,h2] at e1 e2
  simp only [discrepancy,gap,mul_sub,Complex.sub_re,Complex.add_re]
  change _ = ((∑ i,p i)-(∑ i,q i))*C + _
  rw [sub_mul]
  linarith only [e1,e2]

private theorem correction {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (u v : ℂ) (unit : ∀ i,z i*conj (z i)=1) (hu : u*conj u=1) (hv : v*conj v=1)
    (mass : ∑ i,p i=1) (model : ∑ i,q i=1) :
    (∑ i,p i*normSq (vanish u v (z i)))-gap p z q u v =
      2*(lowerOne u v*discrepancy p z q u v 1+lowerTwo u v*discrepancy p z q u v 2).re := by
  simpa only [mass,model,sub_self,zero_mul,zero_add] using full_correction p z q u v unit hu hv

private theorem modulus_one (u : ℂ) (hu : u*conj u=1) : ‖u‖=1 := by
  have h := congrArg (fun w : ℂ => ‖w‖) hu
  simp only [norm_mul,Complex.norm_conj,norm_one] at h
  nlinarith only [h,norm_nonneg u]

private theorem gain_constants (u v : ℂ) (hu : u*conj u=1) (hv : v*conj v=1) :
    ‖lowerOne u v‖ ≤ 15 ∧ ‖lowerTwo u v‖ ≤ 6 := by
  have U := modulus_one _ hu
  have V := modulus_one _ hv
  have hs : ‖1+u+v‖ ≤ 3 := calc
    ‖1+u+v‖ ≤ ‖1+u‖+‖v‖ := norm_add_le _ _
    _ ≤ (‖(1:ℂ)‖+‖u‖)+‖v‖ := by gcongr; exact norm_add_le _ _
    _ = 3 := by rw [norm_one,U,V]; norm_num
  have hsq := mul_self_le_mul_self (norm_nonneg (1+u+v)) hs
  constructor
  · unfold lowerOne
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul,norm_neg,Complex.norm_two,Complex.norm_conj,norm_pow,U,V,one_mul,mul_one]
    nlinarith only [hs,hsq]
  · unfold lowerTwo
    simp only [norm_mul,Complex.norm_two,Complex.norm_conj,U,V,mul_one]
    linarith only [hs]

private theorem noisy_defect_bound {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ)
    (u v : ℂ) (unit : ∀ i,z i*conj (z i)=1) (hu : u*conj u=1) (hv : v*conj v=1)
    (common : (∑ i,p i) = ∑ i,q i) :
    |(∑ i,p i*normSq (vanish u v (z i)))-gap p z q u v| ≤
    30*‖discrepancy p z q u v 1‖+12*‖discrepancy p z q u v 2‖ := by
  obtain ⟨a,b⟩ := gain_constants u v hu hv
  rw [full_correction p z q u v unit hu hv, common, sub_self, zero_mul, zero_add, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  let x := discrepancy p z q u v 1
  let y := discrepancy p z q u v 2
  have hr := Complex.abs_re_le_norm (lowerOne u v*x+lowerTwo u v*y)
  have ht := norm_add_le (lowerOne u v*x) (lowerTwo u v*y)
  simp only [norm_mul] at ht
  have ax := mul_le_mul_of_nonneg_right a (norm_nonneg x)
  have by' := mul_le_mul_of_nonneg_right b (norm_nonneg y)
  change 2*|(lowerOne u v*x+lowerTwo u v*y).re|≤30*‖x‖+12*‖y‖
  linarith only [hr,ht,ax,by']

def errorLaw (read : Observation → ℂ) (A B : ℝ) : Prop :=
  ∀ {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ) (u v : ℂ),
  (∀ i,z i*conj (z i)=1) → u*conj u=1 → v*conj v=1 →
  (∑ i,p i)=(∑ i,q i) →
  |(∑ i,p i*normSq (vanish u v (z i)))-measuredGap p z q u v read| ≤
    A*‖discrepancy p z q u v 1‖+B*‖discrepancy p z q u v 2‖

def positiveErrorLaw (read : Observation → ℂ) (A B : ℝ) : Prop :=
  ∀ {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ) (u v : ℂ),
  (∀ i,0<p i) → (∀ i,0<q i) →
  (∀ i,z i*conj (z i)=1) → u*conj u=1 → v*conj v=1 →
  (∑ i,p i)=(∑ i,q i) →
  |(∑ i,p i*normSq (vanish u v (z i)))-measuredGap p z q u v read| ≤
    A*‖discrepancy p z q u v 1‖+B*‖discrepancy p z q u v 2‖

private def equal : Fin 3 → ℝ := fun _ => 1/3
private def tilt (c : ℝ) : Fin 2 → ℝ := ![(2+c)/3,(1-c)/3]
private def poles : Fin 2 → ℂ := ![1,-1]
private def upper (c : ℝ) : ℂ := ⟨c,√(1-c^2)⟩

private theorem near_threshold (A B c : ℝ) (hc : 0<c) (h1 : c<1)
    (law : positiveErrorLaw reading A B) : 4*(1+2*c) ≤ B := by
  let u := upper c
  let v := conj u
  have sq : (√(1-c^2))^2 = 1-c^2 :=
    Real.sq_sqrt (by nlinarith only [mul_nonneg (le_of_lt hc) (le_of_lt (sub_pos.mpr h1)),h1])
  have U : u*conj u=1 := by
    apply Complex.ext <;> simp [u,upper,Complex.mul_re,Complex.mul_im] <;> nlinarith only [sq]
  have V : v*conj v=1 := by simpa [v,mul_comm] using U
  have P (i : Fin 2) : 0 < tilt c i := by fin_cases i <;> simp [tilt] <;> linarith
  have Qp (i : Fin 3) : 0 < equal i := by norm_num [equal]
  have Z (i : Fin 2) : poles i*conj (poles i)=1 := by fin_cases i <;> simp [poles]
  have mass : ∑ i,tilt c i=1 := by simp [tilt,Fin.sum_univ_two]; ring
  have model : ∑ i,equal i=1 := by norm_num [equal,Fin.sum_univ_three]
  have e1 : discrepancy (tilt c) poles equal u v 1=0 := by
    apply Complex.ext <;>
      simp [discrepancy,moment,anchor,tilt,poles,equal,u,v,upper,Fin.sum_univ_two,
        Fin.sum_univ_three,Complex.mul_re,Complex.mul_im] ; ring
  let d := 4*(1-c^2)/3
  have sqmul : √(1-c*c)*√(1-c*c)=1-c*c := by simpa only [pow_two] using sq
  have e2 : discrepancy (tilt c) poles equal u v 2=(d:ℂ) := by
    apply Complex.ext <;>
      simp [discrepancy,moment,anchor,tilt,poles,equal,u,v,upper,Fin.sum_univ_two,
        Fin.sum_univ_three,Complex.mul_re,Complex.mul_im,pow_two,d] <;> nlinarith only [sqmul]
  have coeff : lowerTwo u v = ((2*(1+2*c):ℝ):ℂ) := by
    simp only [lowerTwo,show u*v=1 from U,map_one,mul_one]
    apply Complex.ext <;> simp [u,v,upper,Complex.mul_re,Complex.mul_im] ; ring
  have pos : 0 < d := by
    dsimp [d]
    nlinarith only [mul_pos (sub_pos.mpr h1) (show 0<1+c by linarith)]
  have measured := law (tilt c) poles equal u v P Qp Z U V (mass.trans model.symm)
  change |(∑ i,tilt c i*normSq (vanish u v (poles i)))-gap (tilt c) poles equal u v| ≤ _ at measured
  rw [correction (tilt c) poles equal u v Z U V mass model,e1,e2,coeff] at measured
  simp only [mul_zero,zero_add,← Complex.ofReal_mul,Complex.ofReal_re,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,norm_zero] at measured
  rw [abs_of_pos (by positivity)] at measured
  exact (mul_le_mul_iff_left₀ pos).mp (by linarith only [measured] : 4*(1+2*c)*d≤B*d)

private theorem positive_first {A B : ℝ} (h : positiveErrorLaw reading A B) : 30≤A := by
  let p : Fin 1 → ℝ := fun _ => 1
  let z : Fin 1 → ℂ := fun _ => -1
  have model : ∑ j,equal j=1 := by norm_num [equal,Fin.sum_univ_three]
  have bound := h p z equal 1 1 (by simp [p]) (by intro i; norm_num [equal]) (by simp [z])
    (by simp) (by simp) (by rw [model]; simp [p])
  have δ1 : discrepancy p z equal 1 1 1 = -2 := by
    norm_num [discrepancy,moment,p,z,equal,anchor,Fin.sum_univ_three]
  have δ2 : discrepancy p z equal 1 1 2 = 0 := by
    norm_num [discrepancy,moment,p,z,equal,anchor,Fin.sum_univ_three]
  change |(∑ i,p i*normSq (vanish 1 1 (z i)))-gap p z equal 1 1|≤_ at bound
  rw [δ1,δ2,norm_zero,norm_neg,Complex.norm_two] at bound
  norm_num [p,z,equal,anchor,gap,moment,vanish,Fin.sum_univ_three,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at bound
  linarith only [bound]

private theorem sharp_positive_constants (A B : ℝ) : positiveErrorLaw reading A B ↔ 30≤A ∧ 12≤B := by
  constructor
  · intro h
    refine ⟨positive_first h,?_⟩
    by_contra! b
    let c := (max 0 ((B-4)/8)+1)/2
    have m : max 0 ((B-4)/8)<1 := max_lt (by norm_num) (by linarith)
    have hz : 0 ≤ max 0 ((B-4)/8) := le_max_left _ _
    have lo : (B-4)/8 ≤ max 0 ((B-4)/8) := le_max_right _ _
    have nb := near_threshold A B c (by dsimp [c]; linarith) (by dsimp [c]; linarith) h
    dsimp [c] at nb
    linarith
  · intro ab n p z q u v _ _ unit hu hv common
    exact (noisy_defect_bound p z q u v unit hu hv common).trans (add_le_add
      (mul_le_mul_of_nonneg_right ab.1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ab.2 (norm_nonneg _)))

private theorem signed_constants (A B : ℝ) : errorLaw reading A B ↔ 30≤A ∧ 12≤B := by
  constructor
  · intro law
    apply (sharp_positive_constants A B).mp
    intro n p z q u v _ _
    exact law p z q u v
  · rintro ⟨a,b⟩ n p z q u v unit hu hv common
    exact (noisy_defect_bound p z q u v unit hu hv common).trans (add_le_add
      (mul_le_mul_of_nonneg_right a (norm_nonneg _)) (mul_le_mul_of_nonneg_right b (norm_nonneg _)))

private theorem anchors_of_max_norm (u v : ℂ) (hu : u * conj u = 1)
    (hv : v * conj v = 1) (maximal : ‖1 + u + v‖ = 3) : u = 1 ∧ v = 1 := by
  have identity : normSq (1 + u + v) + normSq (1 - u) + normSq (1 - v) +
      normSq (u - v) = 3 * (1 + normSq u + normSq v) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have U : normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, modulus_one _ hu]; norm_num
  have V : normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, modulus_one _ hv]; norm_num
  have M : normSq (1 + u + v) = 9 := by rw [Complex.normSq_eq_norm_sq, maximal]; norm_num
  rw [U, V, M] at identity
  have a := Complex.normSq_nonneg (1 - u)
  have b := Complex.normSq_nonneg (1 - v)
  have c := Complex.normSq_nonneg (u - v)
  constructor
  · exact (sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by linarith only [identity,a,b,c] : normSq (1-u)=0))).symm
  · exact (sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by linarith only [identity,a,b,c] : normSq (1-v)=0))).symm

private theorem strict_gain_constants (u v : ℂ) (hu : u*conj u=1) (hv : v*conj v=1)
    (hs : ‖1+u+v‖ < 3) : ‖lowerOne u v‖ < 15 ∧ ‖lowerTwo u v‖ < 6 := by
  have U := modulus_one _ hu
  have V := modulus_one _ hv
  have hsq := mul_self_lt_mul_self (norm_nonneg (1+u+v)) hs
  constructor
  · unfold lowerOne
    apply lt_of_le_of_lt (norm_sub_le _ _)
    simp only [norm_mul,norm_neg,Complex.norm_two,Complex.norm_conj,norm_pow,U,V,one_mul,mul_one]
    nlinarith only [hs,hsq]
  · unfold lowerTwo
    simp only [norm_mul,Complex.norm_two,Complex.norm_conj,U,V,mul_one]
    linarith only [hs]

private theorem strict_noisy_defect_bound {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ)
    (q : Fin 3 → ℝ) (u v : ℂ) (unit : ∀ i,z i*conj (z i)=1)
    (hu : u*conj u=1) (hv : v*conj v=1) (common : (∑ i,p i) = ∑ i,q i)
    (hs : ‖1+u+v‖ < 3)
    (nonzero : 0 < 30*‖discrepancy p z q u v 1‖+12*‖discrepancy p z q u v 2‖) :
    |(∑ i,p i*normSq (vanish u v (z i)))-gap p z q u v| <
      30*‖discrepancy p z q u v 1‖+12*‖discrepancy p z q u v 2‖ := by
  obtain ⟨a,b⟩ := strict_gain_constants u v hu hv hs
  let x := discrepancy p z q u v 1
  let y := discrepancy p z q u v 2
  rw [full_correction p z q u v unit hu hv, common, sub_self, zero_mul, zero_add,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hr := Complex.abs_re_le_norm (lowerOne u v*x+lowerTwo u v*y)
  have ht := norm_add_le (lowerOne u v*x) (lowerTwo u v*y)
  simp only [norm_mul] at ht
  change 0 < 30*‖x‖+12*‖y‖ at nonzero
  change 2*|(lowerOne u v*x+lowerTwo u v*y).re|<30*‖x‖+12*‖y‖
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · have hy : 0 < ‖y‖ := by linarith only [hx,nonzero]
    have strict := mul_lt_mul_of_pos_right b hy
    rw [← hx, mul_zero] at ht ⊢
    linarith only [hr,ht,strict]
  · have strict := mul_lt_mul_of_pos_right a hx
    have bound := mul_le_mul_of_nonneg_right b.le (norm_nonneg y)
    linarith only [hr,ht,strict,bound]

private theorem coincident_real_error_negative {n : ℕ} (p : Fin n → ℝ)
    (z : Fin n → ℂ) (q : Fin 3 → ℝ) (k : ℕ) (unit : ∀ i, ‖z i‖ = 1)
    (nonneg : ∀ i, 0 ≤ p i) (common : (∑ i,p i) = ∑ i,q i)
    (j : Fin n) (pos : 0 < p j) (apart : z j ^ k ≠ 1) :
    (discrepancy p z q 1 1 k).re < 0 := by
  have radius (i : Fin n) : ‖z i ^ k‖ = 1 := by simp [norm_pow, unit]
  have upper (i : Fin n) : (z i ^ k).re ≤ 1 := (Complex.re_le_norm _).trans_eq (radius i)
  have strict : (z j ^ k).re < 1 := by
    refine lt_of_le_of_ne (upper j) ?_
    intro boundary
    have square := Complex.sq_norm_sub_sq_re (z j ^ k)
    rw [radius, boundary] at square
    apply apart
    exact Complex.ext boundary (by change (z j ^ k).im = 0; nlinarith only [square])
  have total : (∑ i, p i * (z i ^ k).re) < ∑ i,p i := by
    apply Finset.sum_lt_sum
    · intro i _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (upper i) (nonneg i)
    · exact ⟨j, Finset.mem_univ _, by simpa only [mul_one] using mul_lt_mul_of_pos_left strict pos⟩
  have anchors (i : Fin 3) : anchor 1 1 i = 1 := by fin_cases i <;> rfl
  simpa [discrepancy, moment, Complex.re_sum, Complex.mul_re, anchors, ←common] using
    (sub_neg.mpr total)

private theorem strict_coincident_defect {n : ℕ} (p : Fin n → ℝ)
    (z : Fin n → ℂ) (q : Fin 3 → ℝ) (unit : ∀ i,z i * conj (z i) = 1)
    (nonneg : ∀ i, 0 ≤ p i) (common : (∑ i,p i) = ∑ i,q i)
    (j : Fin n) (pos : 0 < p j) (plus : z j ≠ 1) (minus : z j ≠ -1) :
    |(∑ i,p i*normSq (vanish 1 1 (z i))) - gap p z q 1 1| <
      30*‖discrepancy p z q 1 1 1‖ + 12*‖discrepancy p z q 1 1 2‖ := by
  let x := discrepancy p z q 1 1 1
  let y := discrepancy p z q 1 1 2
  have lengths (i : Fin n) := modulus_one _ (unit i)
  have hx : x.re < 0 := coincident_real_error_negative p z q 1 lengths nonneg common j pos (by simpa using plus)
  have hy : y.re < 0 := coincident_real_error_negative p z q 2 lengths nonneg common j pos
    (fun eq => (sq_eq_one_iff.mp eq).elim plus minus)
  have coeff₁ : lowerOne 1 1 = (-15 : ℂ) := by
    simp only [lowerOne, map_add, map_mul, map_one]
    norm_num
  have coeff₂ : lowerTwo 1 1 = (6 : ℂ) := by norm_num [lowerTwo]
  have exact_error := full_correction p z q 1 1 unit (by simp) (by simp)
  rw [common, sub_self, zero_mul, zero_add, coeff₁, coeff₂] at exact_error
  change _ = 2*((-15 : ℂ)*x+6*y).re at exact_error
  norm_num [Complex.add_re,Complex.mul_re] at exact_error
  have xbound := Complex.abs_re_le_norm x
  have ybound := Complex.abs_re_le_norm y
  rw [abs_of_neg hx] at xbound
  rw [abs_of_neg hy] at ybound
  change |_ - _| < 30*‖x‖+12*‖y‖
  exact abs_lt.mpr ⟨by linarith only [exact_error,hx,ybound,norm_nonneg x],
    by linarith only [exact_error,hy,xbound,norm_nonneg y]⟩

/-- At a three-zero packet, total energy controls the measured gap and each
positive atom is strictly below that gap plus its lower-moment error budget. -/
def marginLaw (read : Observation → ℂ) :=
  ∀ (_ : RiemannHypothesis) {n : ℕ} (packet : ZeroPacket n) (p : Fin n → ℝ)
    (q : Fin 3 → ℝ) (u v : ℂ), (∀ i, 0 ≤ p i) → (∑ i,p i) = ∑ i,q i →
    u*conj u=1 → v*conj v=1 → ∀ three : Fin 3 → Fin n,
    Function.Injective (fun i => (packet (three i)).val) → (∀ t, 0 < p (three t)) →
    let z := fun i => cayleyCoefficient (packet i).val
    let energy := fun i => p i * normSq (vanish u v (z i))
    let budget := 30*‖discrepancy p z q u v 1‖ + 12*‖discrepancy p z q u v 2‖
    (∃ i, 0 < energy i) ∧
      (budget = 0 → (∑ i,energy i) = measuredGap p z q u v read) ∧
      (0 < budget → |(∑ i,energy i) - measuredGap p z q u v read| < budget) ∧
      ∀ i, 0 < energy i → energy i - budget < measuredGap p z q u v read

private theorem noisy_margin : marginLaw reading := by
  classical
  intro rh n packet p q u v nonneg common U V three inj pos z energy budget
  have geo (i : Fin n) := phase_geometry (packet i).val
    (rh _ (packet i).property.1 (packet i).property.2.1 (packet i).property.2.2)
  have unit (i : Fin n) : z i * conj (z i) = 1 := (geo i).1
  have distinct : Function.Injective (fun i => z (three i)) :=
    fun i j h => inj (inject_phase (isNontrivialZetaZero_ne_zero (packet _).property)
      (isNontrivialZetaZero_ne_zero (packet _).property) h)
  obtain ⟨t, hu, hv⟩ := exists_uncovered z u v three distinct
  have hit : vanish u v (z (three t)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (geo _).2) (sub_ne_zero.mpr hu)) (sub_ne_zero.mpr hv)
  have error := noisy_defect_bound p z q u v unit U V common
  change |(∑ i, energy i) - gap p z q u v| ≤ budget at error
  have total := (abs_le.mp error).2
  have strict (bpos : 0 < budget) : |(∑ i,energy i) - gap p z q u v| < budget := by
    by_cases off : ‖1 + u + v‖ < 3
    · exact strict_noisy_defect_bound p z q u v unit U V common off bpos
    have upper : ‖1 + u + v‖ ≤ 3 := calc
      ‖1 + u + v‖ ≤ ‖1 + u‖ + ‖v‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖u‖) + ‖v‖ := by gcongr; exact norm_add_le _ _
      _ = 3 := by rw [norm_one, modulus_one _ U, modulus_one _ V]; norm_num
    obtain ⟨u1,v1⟩ := anchors_of_max_norm u v U V (le_antisymm upper (le_of_not_gt off))
    obtain ⟨j,plus,minus⟩ := exists_uncovered z 1 (-1) three distinct
    dsimp [energy,budget]
    rw [u1,v1]
    exact strict_coincident_defect p z q unit nonneg common (three j) (pos j) plus minus
  refine ⟨⟨three t, mul_pos (pos t) (Complex.normSq_pos.mpr hit)⟩, ?_, strict, ?_⟩
  · intro zero
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (zero ▸ error))
  intro i positive
  change energy i - budget < gap p z q u v
  have henergy (k : Fin n) : 0 ≤ energy k := mul_nonneg (nonneg k) (Complex.normSq_nonneg _)
  have single := Finset.single_le_sum (s := Finset.univ) (f := energy)
    (fun k _ => henergy k) (Finset.mem_univ i)
  by_cases zero : budget = 0
  · have dz1 : discrepancy p z q u v 1 = 0 := norm_eq_zero.mp (by
      dsimp [budget] at zero
      linarith only [zero, norm_nonneg (discrepancy p z q u v 1), norm_nonneg (discrepancy p z q u v 2)])
    have dz2 : discrepancy p z q u v 2 = 0 := norm_eq_zero.mp (by
      dsimp [budget] at zero
      linarith only [zero, norm_nonneg (discrepancy p z q u v 1), norm_nonneg (discrepancy p z q u v 2)])
    have early := atom_strict p z u v nonneg unit
      (cubic_cancellation p z q u v unit U V common (sub_eq_zero.mp dz1) (sub_eq_zero.mp dz2)) i positive
    change energy i < ∑ k,energy k at early
    linarith only [zero,early,total]
  have bpos : 0 < budget := lt_of_le_of_ne (by dsimp [budget]; positivity) (Ne.symm zero)
  linarith only [(abs_lt.mp (strict bpos)).2, single]

/-- Exact first- and second-moment error transfer to the observed third harmonic. -/
def transferLaw (read : Observation → ℂ) :=
  (∀ {n : ℕ} (p : Fin n → ℝ) (z : Fin n → ℂ) (q : Fin 3 → ℝ) (u v : ℂ),
    (∀ i,z i*conj (z i)=1) → u*conj u=1 → v*conj v=1 →
    (∑ i,p i*normSq (vanish u v (z i)))-measuredGap p z q u v read =
      ((∑ i,p i)-(∑ i,q i))*constant (-(1+u+v)) (u+v+u*v) (-(u*v)) +
      2*(lowerOne u v*discrepancy p z q u v 1+lowerTwo u v*discrepancy p z q u v 2).re) ∧
  (∀ A B : ℝ, (errorLaw read A B ↔ 30≤A ∧ 12≤B) ∧ (positiveErrorLaw read A B ↔ 30≤A ∧ 12≤B)) ∧
  marginLaw read

/-- The cubic energy residual has sharp uniform coefficients thirty and twelve even with
strictly positive weights. On a three-zero packet of equal source and model mass, every positive
atom is strictly smaller than the observed gap plus this budget. -/
theorem cayley_moment_error_transfer : transferLaw reading :=
  ⟨fun p z q u v unit hu hv => full_correction p z q u v unit hu hv,
    fun A B => ⟨signed_constants A B,sharp_positive_constants A B⟩,noisy_margin⟩

end D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
