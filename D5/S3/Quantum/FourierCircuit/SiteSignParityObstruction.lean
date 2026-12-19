/- GID: D5/S3/Quantum/FourierCircuit/SiteSignParityObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/SiteSignParityObstruction
   mirror-E: none(waiver:physical-four-site-gram-gauge-obstruction)
   anchors: []
   utility: none
   digest: A single raw-site sign flip preserves signed Heron and Bell Gram tests but destroys fixed double-transposition kernel parity. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open Matrix
namespace D5.S3.Quantum.FourierCircuit.SiteSignParityObstruction
noncomputable section

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev V4 := Fin 4 → ℝ

def SiteSign (i : Fin 4) : ℝ := if i=0 then -1 else 1

def D : M4 := diagonal SiteSign

def flip (G : M4) : M4 := D*G*D

def flipV (v : V4) : V4 := D *ᵥ v

def swapSites : Fin 4 → Fin 4 := ![1,0,3,2]

def HasParity (v : V4) : Prop :=
  ∃ s : ℝ, (s=1 ∨ s= -1) ∧ ∀ i, v (swapSites i)=s*v i

def PairHeron (x y z : ℝ) : Prop :=
  x+y+z=0 ∧
  0 ≤ 12-12*(x^2+y^2+z^2)-(x^2+y^2+z^2)^2-48*x*y*z ∧
  0 ≤ 12-12*(x^2+y^2+z^2)-(x^2+y^2+z^2)^2+48*x*y*z

def Gate (G J : M4) : Prop :=
  let T := trace (G*J)
  let W := trace ((G*J)*(G*J))
  T ≤ 4 ∧ 2*(T^2-W) ≤ (4-T)^2

theorem sign_sq (i : Fin 4) : SiteSign i * SiteSign i = 1 := by
  unfold SiteSign
  split <;> norm_num

theorem flip_entry (G : M4) (i j : Fin 4) :
    flip G i j = SiteSign i * G i j * SiteSign j := by
  simp [flip,D,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem flip_vec_entry (v : V4) (i : Fin 4) : flipV v i = SiteSign i * v i := by
  simp [flipV,D,mulVec,dotProduct,diagonal_apply]

theorem D_sq : D*D=1 := by
  simp [D, Matrix.diagonal_mul_diagonal, sign_sq, Matrix.diagonal_one]

theorem flip_flip (G : M4) : flip (flip G)=G := by
  unfold flip
  calc
    D*(D*G*D)*D = (D*D)*G*(D*D) := by simp only [mul_assoc]
    _ = G := by rw [D_sq,one_mul,mul_one]

theorem flip_mul (G J : M4) : flip G*flip J=flip (G*J) := by
  unfold flip
  calc
    D*G*D*(D*J*D) = D*G*(D*D)*J*D := by simp only [mul_assoc]
    _ = D*(G*J)*D := by rw [D_sq,mul_one,mul_assoc D G J]

theorem flip_trace (G : M4) : trace (flip G)=trace G := by
  unfold flip
  rw [trace_mul_comm (D*G) D, ← mul_assoc,D_sq,one_mul]

theorem flip_gate (G J : M4) : Gate (flip G) (flip J) ↔ Gate G J := by
  simp only [Gate, flip_mul,flip_trace]

theorem flip_kernel (G : M4) (v : V4) (h : G *ᵥ v=0) : flip G *ᵥ flipV v=0 := by
  unfold flip flipV
  rw [mulVec_mulVec, mul_assoc, D_sq,mul_one,
      ← mulVec_mulVec, h, mulVec_zero]

theorem flip_dot (u v : V4) : flipV u ⬝ᵥ flipV v = u ⬝ᵥ v := by
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [flip_vec_entry,flip_vec_entry]
  calc
    SiteSign i*u i*(SiteSign i*v i) = (SiteSign i*SiteSign i)*(u i*v i) := by ring
    _ = _ := by rw [sign_sq,one_mul]

theorem flipV_flipV (v : V4) : flipV (flipV v)=v := by
  unfold flipV
  rw [mulVec_mulVec,D_sq,one_mulVec]

theorem flip_kernel_iff (G : M4) (v : V4) :
    flip G *ᵥ flipV v=0 ↔ G *ᵥ v=0 := by
  constructor
  · intro h
    simpa only [flip_flip,flipV_flipV] using flip_kernel (flip G) (flipV v) h
  · exact flip_kernel G v

private theorem PairHeron.neg_iff {x y z : ℝ} : PairHeron (-x) (-y) (-z) ↔ PairHeron x y z := by
  constructor <;> rintro ⟨h,u,v⟩ <;> exact ⟨by linarith only [h],
      by nlinarith only [v],by nlinarith only [u]⟩

theorem flip_heron (G J K : M4) (i j : Fin 4) :
    PairHeron (flip G i j) (flip J i j) (flip K i j) ↔
      PairHeron (G i j) (J i j) (K i j) := by
  simp only [flip_entry,SiteSign]
  split <;> split <;> simp [PairHeron.neg_iff]

theorem flip_diag (G : M4) (i : Fin 4) : flip G i i = G i i := by
  rw [flip_entry]
  calc
    SiteSign i*G i i*SiteSign i = (SiteSign i*SiteSign i)*G i i := by ring
    _ = _ := by rw [sign_sq,one_mul]

theorem flip_symmetric (G : M4) (h : ∀ i j, G i j=G j i) :
    ∀ i j, flip G i j=flip G j i := by
  intro i j
  rw [flip_entry,flip_entry,h i j]
  ring

theorem flip_psd_form (G : M4) (h : ∀ v, 0 ≤ v ⬝ᵥ (G *ᵥ v)) :
    ∀ v, 0 ≤ v ⬝ᵥ (flip G *ᵥ v) := by
  intro v
  have e : flipV v ⬝ᵥ (G *ᵥ flipV v) = v ⬝ᵥ (flip G *ᵥ v) := by
    have q (u : V4) : flipV v ⬝ᵥ u = v ⬝ᵥ flipV u := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      rw [flip_vec_entry,flip_vec_entry]
      ring
    rw [q]
    unfold flipV flip
    simp only [mulVec_mulVec,mul_assoc]
  rw [← e]
  exact h (flipV v)

theorem flip_sum_three (G J K : M4) (h : G+J+K=3 • (1 : M4)) :
    flip G+flip J+flip K=3 • (1 : M4) := by
  unfold flip
  rw [← add_mul,← add_mul,← mul_add,← mul_add,h]
  change D * ((3:ℕ) • (1:M4)) * D = (3:ℕ) • (1:M4)
  have hs (n : ℕ) : D * (n • (1:M4)) * D = n • (1:M4) := by
    induction n with
    | zero => simp
    | succ n hn => simp only [succ_nsmul,mul_add,add_mul,mul_one,D_sq,hn]
  exact hs 3

/-- The single-site gauge reverses the parity response on the first pair
but leaves the second one unchanged. A kernel with both pairs active loses
literal parity, not its status as a Gram null vector. -/
theorem flip_loses_fixed_parity (v : V4) (h0 : v 0 ≠ 0) (h2 : v 2 ≠ 0)
    (hp : HasParity v) : ¬ HasParity (flipV v) := by
  rintro ⟨t,ht,hq⟩
  obtain ⟨s,hs,hp⟩ := hp
  have h1 : v 1=s*v 0 := hp 0
  have h3 : v 3=s*v 2 := hp 2
  have j1 : v 1=t*(-v 0) := by
    simpa [swapSites,flip_vec_entry,SiteSign,Matrix.cons_val_zero,Matrix.cons_val_succ] using hq 0
  have j3 : v 3=t*v 2 := by
    simpa [swapSites,flip_vec_entry,SiteSign,Matrix.cons_val_zero,Matrix.cons_val_succ] using hq 2
  have a : (s+t)*v 0=0 := by linear_combination j1-h1
  have b : (s-t)*v 2=0 := by linear_combination j3-h3
  have ea := (mul_eq_zero.mp a).resolve_right h0
  have eb := (mul_eq_zero.mp b).resolve_right h2
  rcases hs with r|r <;> linarith only [ea,eb,r]

/-- Pair signs, not a Born lift: both literal Gram systems have exactly the
same paired-Heron and two Bell moments, while a common fixed parity chart
separates their transported genuine kernels. -/
theorem paired_heron_bell_cannot_distinguish_fixed_parity
    (G J K : M4) (v : V4) (hk : G *ᵥ v=0)
    (h0 : v 0 ≠ 0) (h2 : v 2 ≠ 0) (hp : HasParity v) :
    (∀ i j, PairHeron (flip G i j) (flip J i j) (flip K i j) ↔
      PairHeron (G i j) (J i j) (K i j)) ∧
    (Gate (flip G) (flip J) ↔ Gate G J) ∧ (Gate (flip J) (flip K) ↔ Gate J K) ∧
    (Gate (flip K) (flip G) ↔ Gate K G) ∧
    flip G *ᵥ flipV v=0 ∧ ¬ HasParity (flipV v) :=
  ⟨flip_heron G J K,flip_gate G J,flip_gate J K,flip_gate K G,flip_kernel G v hk,
    flip_loses_fixed_parity v h0 h2 hp⟩

end
end D5.S3.Quantum.FourierCircuit.SiteSignParityObstruction
