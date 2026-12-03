/- GID: D5/S3/Geometry/Distances/RationalWindowOrder
   generality: G
   mirror-B: D5/B/S3/Geometry/Distances/RationalWindowOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A square class governs positive rational ties between projection orders, with a sharp height gap on the half-step. -/
import D5.S3.Geometry.Distances.PellRotationSeparation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace D5.S3.Geometry.Distances.RationalWindowOrder

open Matrix
open D5.S3.Geometry.Distances.PellRotationSeparation (pair sharp_odd_cap)

abbrev Vec (n : ℕ) := Fin n → ℚ

/-- The rational orthogonal projection onto the line of the window vector. -/
def project {n : ℕ} (u x : Vec n) : Vec n := ((u ⬝ᵥ x)/(u ⬝ᵥ u)) • u

/-- Fraction of the input's squared norm retained by first u and then v. -/
def energy {n : ℕ} (u v x : Vec n) : ℚ :=
  let y := project v (project u x)
  (y ⬝ᵥ y)/(x ⬝ᵥ x)

private theorem positive_length {n : ℕ} {u : Vec n} (h : u ≠ 0) : 0 < u ⬝ᵥ u := by
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp h))

private theorem measured {n : ℕ} (u v x : Vec n) (hu : u≠0) (hv : v≠0) (hx : x≠0) :
    energy u v x = (u ⬝ᵥ v)^2*(u ⬝ᵥ x)^2 /
      ((u ⬝ᵥ u)^2*(v ⬝ᵥ v)*(x ⬝ᵥ x)) := by
  have hA := (positive_length hu).ne'
  have hB := (positive_length hv).ne'
  have hX := (positive_length hx).ne'
  simp only [energy, project, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm v u]
  field_simp

private theorem same {n : ℕ} (u v x : Vec n) (hu : u≠0) (hv : v≠0)
    (hx : x≠0) (hk : u ⬝ᵥ v≠0) :
    energy u v x = energy v u x ↔
      (v ⬝ᵥ v)*(u ⬝ᵥ x)^2=(u ⬝ᵥ u)*(v ⬝ᵥ x)^2 := by
  have hA := (positive_length hu).ne'
  have hB := (positive_length hv).ne'
  have hX := (positive_length hx).ne'
  rw [measured u v x hu hv hx, measured v u x hv hu hx, dotProduct_comm v u]
  field_simp
/-- The signed energy formula holds on each input. For two nonorthogonal
windows, positive rational ties exist exactly for a square length ratio. -/
theorem rational_order {n : ℕ} (u v : Vec n) (hk : u ⬝ᵥ v≠0) :
    (∀ x : Vec n, x≠0 →
      energy u v x - energy v u x =
        (u ⬝ᵥ v)^2 / ((u ⬝ᵥ u)*(v ⬝ᵥ v)*(x ⬝ᵥ x)) *
        ((u ⬝ᵥ x)^2/(u ⬝ᵥ u) - (v ⬝ᵥ x)^2/(v ⬝ᵥ v))) ∧
    ((∃ x : Vec n, x≠0 ∧ 0 < energy u v x ∧ energy u v x = energy v u x) ↔
      IsSquare ((u ⬝ᵥ u)/(v ⬝ᵥ v))) := by
  have hu : u≠0 := by rintro rfl; simp at hk
  have hv : v≠0 := by rintro rfl; simp at hk
  have hA := positive_length hu
  have hB := positive_length hv
  constructor
  · intro x hx
    have hX := positive_length hx
    rw [measured u v x hu hv hx, measured v u x hv hu hx, dotProduct_comm v u]
    field_simp
  constructor
  · rintro ⟨x,hx,hp,eq⟩
    have hq := (same u v x hu hv hx hk).mp eq
    have hs : v ⬝ᵥ x ≠ 0 := by
      intro z
      rw [eq,measured v u x hv hu hx,z] at hp
      simp at hp
    refine ⟨(u ⬝ᵥ x)/(v ⬝ᵥ x),?_⟩
    field_simp
    linear_combination -hq
  · rintro ⟨t,ht⟩
    have ht' : u ⬝ᵥ u = t^2*(v ⬝ᵥ v) := by
      rw [div_eq_iff hB.ne'] at ht
      simpa [pow_two] using ht
    have ht0 : t≠0 := by intro z; rw [z] at ht'; simp_all
    let D := (u ⬝ᵥ u)*(v ⬝ᵥ v)-(u ⬝ᵥ v)^2
    by_cases hD : D=0
    · refine ⟨u,hu,?_,(same u v u hu hv hu hk).mpr ?_⟩
      · rw [measured u v u hu hv hu]
        positivity
      · have det := sub_eq_zero.mp hD
        rw [dotProduct_comm v u]
        linear_combination (u ⬝ᵥ u)*det
    let x := ((v ⬝ᵥ v)*t-(u ⬝ᵥ v)) • u + ((u ⬝ᵥ u)-(u ⬝ᵥ v)*t) • v
    have ux : u ⬝ᵥ x = D*t := by
      simp only [x,D,dotProduct_add,dotProduct_smul,smul_eq_mul]; ring
    have vx : v ⬝ᵥ x = D := by
      simp only [x,D,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm v u]; ring
    have hx : x ≠ 0 := by
      intro z; rw [z,dotProduct_zero] at vx; exact hD vx.symm
    refine ⟨x,hx,?_,(same u v x hu hv hx hk).mpr ?_⟩
    · rw [measured u v x hu hv hx,ux]
      have hX := positive_length hx
      exact div_pos (mul_pos (sq_pos_of_ne_zero hk) (sq_pos_of_ne_zero (mul_ne_zero hD ht0))) (by positivity)
    · rw [ux,vx,ht']; ring

/-- Two-dimensional rational representative of a lattice input. -/
def ray (a b : ℤ) : Vec 2 := ![(a:ℚ),(b:ℚ)]

/-- Signed retained-energy difference at the anchor and its half-step. -/
def gap (a b : ℤ) : ℚ :=
  energy (ray 1 0) (ray 1 1) (ray a b) - energy (ray 1 1) (ray 1 0) (ray a b)

def height (a b : ℤ) : ℤ := a^2+b^2

private theorem half_formula (a b : ℤ) :
    gap a b = ((a^2-2*a*b-b^2 : ℤ):ℚ)/(4*(height a b:ℚ)) := by
  simp [gap, energy, project, ray, dotProduct, Fin.sum_univ_two, height, Pi.smul_apply,
    div_eq_mul_inv, _root_.mul_inv_rev]
  ring

private theorem defect_ne {a b : ℤ} (h : a≠0 ∨ b≠0) : a^2-2*a*b-b^2 ≠ 0 := by
  intro z
  have eq : (a+b)^2=2*a^2 := by nlinarith
  have ha : a≠0 := by rintro rfl; simp_all
  have ha' : (a:ℚ)≠0 := by exact_mod_cast ha
  have impossible : IsSquare (2:ℚ) := by
    refine ⟨((a:ℚ)+b)/a,?_⟩
    have hcast : ((a:ℚ)+b)^2=2*(a:ℚ)^2 := by exact_mod_cast eq
    field_simp
    nlinarith only [hcast]
  have noSquare : ¬IsSquare (2:ℚ) := by
    change ¬IsSquare ((2:ℕ):ℚ)
    rw [Rat.isSquare_natCast_iff]
    rintro ⟨w,hw⟩
    rcases le_or_gt w 1 with h|h <;> nlinarith
  exact noSquare impossible

private theorem sequence_primitive (j : ℕ) :
    let (a,b) := pair j
    IsCoprime a b ∧ a^2-2*a*b-b^2 = (-1:ℤ)^j := by
  induction j with
  | zero => norm_num [pair]
  | succ j ih =>
    rcases hp : pair j with ⟨a,b⟩
    simp only [pair,hp] at ih ⊢
    obtain ⟨⟨c,d,e⟩,norm⟩ := ih
    refine ⟨⟨d,c-2*d,?_⟩,?_⟩
    · linear_combination e
    · rw [pow_succ]; linear_combination -norm

/-- The gap is separated from zero at every nonzero integral input. At unbounded
primitive inputs the signed gap alternates and its absolute value attains the bound. -/
theorem sharp_half_step :
    (∀ a b : ℤ, a≠0 ∨ b≠0 →
      1/(4*(height a b:ℚ)) ≤ |gap a b|) ∧
    (∀ j : ℕ, let (a,b) := pair j
      IsCoprime a b ∧ (j:ℤ)+1 ≤ height a b ∧
      gap a b = (-1:ℚ)^j/(4*(height a b:ℚ))) := by
  constructor
  · intro a b h
    have pos : 0 < height a b := by
      rcases h with h|h <;> unfold height <;> positivity
    have den : 0 < (4:ℚ)*(height a b:ℚ) := by positivity
    have nz := defect_ne h
    have lb : 1 ≤ |a^2-2*a*b-b^2| := by
      have := abs_pos.mpr nz
      omega
    rw [half_formula,abs_div,abs_of_pos den]
    exact div_le_div_of_nonneg_right (by exact_mod_cast lb) den.le
  · intro j
    have h := (sharp_odd_cap.2 j)
    have hp := sequence_primitive j
    rcases eq : pair j with ⟨a,b⟩
    simp only [eq] at h hp
    refine ⟨hp.1,h.1,?_⟩
    rw [half_formula,hp.2]
    push_cast
    rfl

end D5.S3.Geometry.Distances.RationalWindowOrder
