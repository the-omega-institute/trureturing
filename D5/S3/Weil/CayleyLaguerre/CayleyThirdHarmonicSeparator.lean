/- GID: D5/S3/Weil/CayleyLaguerre/CayleyThirdHarmonicSeparator
   generality: I
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/CayleyThirdHarmonicSeparator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For nonnegative samples with three distinct positively weighted nontrivial zeta zeros, every anchored model of equal mass and equal first two Cayley phase moments has a positive projected third-moment gap. -/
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

end D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
