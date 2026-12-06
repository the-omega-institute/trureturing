/- GID: D5/S3/Quantum/Measurement/LatitudeEnsembleDefect
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/LatitudeEnsembleDefect
   mirror-E: none(waiver:arbitrary-finite-grid)
   anchors: []
   utility: none
   digest: On a finite grid the largest common Ramsey-port difference between ensembles with equal input matrices is twice the weighted uniform distance of their coherence multipliers from constants. -/
import Mathlib

noncomputable section
open scoped BigOperators ComplexConjugate
namespace D5.S3.Quantum.Measurement.LatitudeEnsembleDefect

variable {ι : Type*} [Fintype ι]
abbrev Modes (ι : Type*) := ι → ℂ
abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

/-- The population, the nonnegative pure-state coherence length and its unit disk output factor. -/
structure Grid (ι : Type*) where
  population : ι → ℝ
  nonneg : ∀ i, 0 ≤ population i
  le_one : ∀ i, population i ≤ 1
  multiplier : Modes ι
  contractive : ∀ i, ‖multiplier i‖ ≤ 1

def Grid.arm (g : Grid ι) : Modes ι := fun i => Real.sqrt (g.population i * (1-g.population i))
def Grid.outputArm (g : Grid ι) : Modes ι := fun i => g.arm i * g.multiplier i

/-- At a given latitude two antipodal equatorial phases suffice to realize any
weighted mean of arbitrarily many phases there. -/
structure Prep (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  transverse : Modes ι
  feasible : ∀ i, ‖transverse i‖ ≤ weight i
  total : ∑ i, weight i = 1

private def phase (z : ℂ) := if z = 0 then 1 else z / ‖z‖

private theorem phase_norm (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases h : z = 0
  · simp [phase,h]
  · simp [phase,h,Complex.norm_real]

private theorem magnitude_phase (z : ℂ) : (‖z‖:ℂ) * phase z = z := by
  by_cases h : z = 0
  · simp [h]
  · have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    simp [phase,h]; field_simp

private theorem pure_split (E : Prep ι) (i : ι) :
    ∃ a b : ℝ, ∃ u : ℂ, 0 ≤ a ∧ 0 ≤ b ∧ ‖u‖=1 ∧ a+b=E.weight i ∧
      (a:ℂ)*u + (b:ℂ)*(-u) = E.transverse i := by
  let z := E.transverse i
  let w := E.weight i
  have hw : ‖z‖ ≤ w := E.feasible i
  refine ⟨(w+‖z‖)/2,(w-‖z‖)/2,phase z,by linarith [norm_nonneg z],by linarith,
    phase_norm z,by ring,?_⟩
  push_cast
  calc _ = (‖z‖:ℂ)*phase z := by ring
       _ = z := magnitude_phase z

private def amplitude (x s : Modes ι) := ∑ i, x i * s i

/-- Averaged qubit density matrix, with prescribed diagonal population and
off-diagonal phase sum. Use g.arm on input and g.outputArm on output. -/
def density (g : Grid ι) (x : Modes ι) (E : Prep ι) : Qubit :=
  let p := ∑ i, E.weight i * g.population i
  let z := amplitude x E.transverse
  !![1-(p:ℂ),z;conj z,(p:ℂ)]

/-- Balanced bright Ramsey port for phase zero on a unit-trace input. -/
def bright (M : Qubit) : ℝ := 1/2 + (M 0 1).re

def gaps (g : Grid ι) : Set ℝ := {v | ∃ E F : Prep ι,
  density g g.arm E = density g g.arm F ∧
  v = |bright (density g g.outputArm E) - bright (density g g.outputArm F)|}

private def line (a : Modes ι) := Submodule.span ℂ {a}
private def radius (a x : Modes ι) := ‖(line a).mkQ x‖

private theorem radius_glb (a x : Modes ι) :
    IsGLB (Set.range fun z : ℂ => ‖x-z•a‖) (radius a x) := by
  let L := line a
  have hza (z : ℂ) : L.mkQ (z • a) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr
    (L.smul_mem z (Submodule.mem_span_singleton_self a))
  constructor
  · rintro _ ⟨z,rfl⟩
    have eq : L.mkQ (x-z•a) = L.mkQ x := by rw [map_sub,hza,sub_zero]
    change ‖L.mkQ x‖ ≤ _
    rw [← eq]
    exact Submodule.Quotient.norm_mk_le L _
  · intro r hr
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨y,hy,hlt⟩ := Submodule.Quotient.norm_mk_lt (L.mkQ x) hε
    have hm : x-y ∈ L := (Submodule.Quotient.mk_eq_zero L).mp (by
      rw [Submodule.Quotient.mk_sub,hy]; exact sub_self _)
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hm
    have he : x - z • a = y := by rw [hz]; abel
    exact (hr (Set.mem_range_self z) |>.trans (he ▸ hlt.le))

private theorem dual_weights (a x : Modes ι) :
    ∃ s : Modes ι, (∑ i, ‖s i‖) ≤ 1 ∧ amplitude a s = 0 ∧
    amplitude x s = (radius a x : ℂ) := by
  classical
  let L := line a
  obtain ⟨f,hf,hx⟩ := exists_dual_vector'' ℂ (L.mkQ x)
  let s : Modes ι := fun i => f (L.mkQ (Pi.single i 1))
  have eval (y : Modes ι) : amplitude y s = f (L.mkQ y) := by
    have ex : ∀ i, Pi.single i (y i) = y i • (Pi.single i (1:ℂ) : Modes ι) := by
      intro i; ext j; by_cases h : j=i <;> simp [h]
    conv_rhs => rw [← Finset.univ_sum_single y]
    simp only [map_sum,ex,map_smul,smul_eq_mul,amplitude,s]
  have ha : L.mkQ a = 0 :=
    (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self a)
  refine ⟨s,?_,by rw [eval,ha,map_zero],(eval x).trans hx⟩
  let b : Modes ι := fun i => conj (phase (s i))
  have hb : ‖b‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => by simp [b,phase_norm])
  have he (i : ι) : b i * s i = (‖s i‖:ℂ) := by
    change conj (phase (s i)) * s i = _
    conv_lhs => rhs; rw [← magnitude_phase (s i)]
    rw [mul_left_comm,Complex.conj_mul',phase_norm]; simp
  have hn : f (L.mkQ b) = ((∑ i, ‖s i‖ : ℝ):ℂ) := by
    rw [← eval]; simp [amplitude,he]
  have h := (f.le_opNorm (L.mkQ b)).trans
    (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  rw [hn,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
  exact h.trans ((Submodule.Quotient.norm_mk_le L b).trans hb)

private theorem amplitude_bound (x : Modes ι) (E : Prep ι) :
    ‖amplitude x E.transverse‖ ≤ ‖x‖ := by
  calc
    _ ≤ ∑ i, ‖x i * E.transverse i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖x‖ * E.weight i := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm x i) (E.feasible i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,E.total,mul_one]

private theorem upper (g : Grid ι) {v : ℝ} (hv : v ∈ gaps g) :
    v ≤ 2 * radius g.arm g.outputArm := by
  obtain ⟨E,F,hin,rfl⟩ := hv
  have he : amplitude g.arm E.transverse = amplitude g.arm F.transverse :=
    congrArg (fun M : Qubit => M 0 1) hin
  let x := g.outputArm
  let a := g.arm
  let δ := amplitude x E.transverse - amplitude x F.transverse
  have eq (z : ℂ) : δ = amplitude (x-z•a) E.transverse - amplitude (x-z•a) F.transverse := by
    have act (s : Modes ι) : amplitude (x-z•a) s = amplitude x s-z*amplitude a s := by
      simp [amplitude,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [act,act]; dsimp [δ,a]; rw [he]; ring
  have lower : ‖δ‖/2 ∈ lowerBounds (Set.range fun z : ℂ => ‖x-z•a‖) := by
    rintro _ ⟨z,rfl⟩
    have h := (norm_sub_le (amplitude (x-z•a) E.transverse) (amplitude (x-z•a) F.transverse)).trans
      (add_le_add (amplitude_bound _ E) (amplitude_bound _ F))
    rw [← eq] at h; linarith
  have h := (radius_glb a x).2 lower
  change |(1/2 + (amplitude x E.transverse).re) - (1/2 + (amplitude x F.transverse).re)| ≤ _
  have rhs : (1/2 + (amplitude x E.transverse).re) - (1/2 + (amplitude x F.transverse).re) = δ.re := by
    simp [δ]
  rw [rhs]
  exact (Complex.abs_re_le_norm δ).trans (by linarith)

private theorem attaining (g : Grid ι) [Nonempty ι] :
    2 * radius g.arm g.outputArm ∈ gaps g := by
  classical
  obtain ⟨s,hn,ha,hx⟩ := dual_weights g.arm g.outputArm
  let j : ι := Classical.choice inferInstance
  let w : ι → ℝ := fun i => ‖s i‖ + if i=j then 1-(∑ k, ‖s k‖) else 0
  have hw (i : ι) : ‖s i‖ ≤ w i := by
    dsimp [w]; split_ifs <;> linarith
  have ht : ∑ i, w i = 1 := by simp [w,Finset.sum_add_distrib]
  let E : Prep ι := ⟨w,s,hw,ht⟩
  let F : Prep ι := ⟨w,-s,fun i => by simpa using hw i,ht⟩
  have neg (y : Modes ι) : amplitude y (-s) = -amplitude y s := by simp [amplitude,Finset.sum_neg_distrib]
  refine ⟨E,F,?_,?_⟩
  · simp [density,E,F,neg,ha]
  · simp [bright,density,E,F,neg,hx]
    rw [← two_mul,abs_of_nonneg (show 0 ≤ 2*radius g.arm g.outputArm by unfold radius; positivity)]
    
private theorem zero_criterion (g : Grid ι) : radius g.arm g.outputArm = 0 ↔
    ∃ z : ℂ, ∀ i, g.arm i ≠ 0 → g.multiplier i = z := by
  let L := line g.arm
  let : IsClosed (L : Set (Modes ι)) := L.closed_of_finiteDimensional
  change ‖(L.mkQ g.outputArm : Modes ι ⧸ L)‖ = 0 ↔ _
  rw [norm_eq_zero,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change g.outputArm ∈ Submodule.span ℂ {g.arm} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,fun i hi => ?_⟩
    have eq := congrFun h i
    change z*g.arm i = g.arm i*g.multiplier i at eq
    exact mul_left_cancel₀ hi (by rw [← eq,mul_comm])
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    funext i
    change z*g.arm i = g.arm i*g.multiplier i
    by_cases hi : g.arm i = 0
    · simp [hi]
    · rw [h i hi,mul_comm]

/-- The maximal difference in one common Ramsey-port probability for
equal input density matrices equals twice the best weighted uniform error.
Every aggregate preparation in this optimization has a pure-phase realization. -/
theorem sharp_ramsey (g : Grid ι) [Nonempty ι] :
    ∃ r : ℝ, IsGLB (Set.range fun z : ℂ => ‖g.outputArm - z • g.arm‖) r ∧
      IsGreatest (gaps g) (2*r) ∧
      (r = 0 ↔ ∃ z : ℂ, ∀ i, g.arm i ≠ 0 → g.multiplier i = z) ∧
      ∀ (E : Prep ι) i, ∃ a b : ℝ, ∃ u : ℂ, 0 ≤ a ∧ 0 ≤ b ∧ ‖u‖=1 ∧
        a+b=E.weight i ∧ (a:ℂ)*u + (b:ℂ)*(-u) = E.transverse i := by
  exact ⟨_,radius_glb _ _,⟨attaining g,fun _ => upper g⟩,zero_criterion g,pure_split⟩

end D5.S3.Quantum.Measurement.LatitudeEnsembleDefect
