/- GID: D5/S3/Geometry/AngularReadouts/SignedMatchingIsolation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SignedMatchingIsolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer magnitudes in {1,n!+1} make the sign of any selected nonzero matching dominate the complete signed matching sum. All intermediate integer evaluations have an explicit size bound. -/
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.SignedMatchingIsolation
open Finset
set_option autoImplicit false

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Weights (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def monomial {n : ℕ} (w : Weights n) (p : Perm n) := ∏ j, w (p j) j
noncomputable def eval {n : ℕ} (c : Perm n → ℤ) (w : Weights n) := ∑ p, c p * monomial w p

def height (n : ℕ) : ℤ := n.factorial + 1
def budget (n : ℕ) : ℤ := n.factorial * height n ^ n
def peak {n : ℕ} (p : Perm n) : Weights n := fun i j => if i=p j then height n else 1
def Box {n : ℕ} (B : ℤ) (w : Weights n) := ∀ i j, 0 < w i j ∧ w i j ≤ B

theorem height_pos (n : ℕ) : 0 < height n := by unfold height; positivity

theorem peak_box {n : ℕ} (p : Perm n) : Box (height n) (peak p) := by
  intro i j
  have h := height_pos n
  simp only [peak]; split <;> omega

theorem term_bound {n : ℕ} {w : Weights n} {B : ℤ} (box : Box B w) (p : Perm n) :
    0 < monomial w p ∧ monomial w p ≤ B^n := by
  refine ⟨Finset.prod_pos fun j _ => (box (p j) j).1,?_⟩
  simpa [monomial] using (Finset.prod_le_prod₀ (s:=Finset.univ) (fun j _ => (box (p j) j).1.le)
    (fun j _ => (box (p j) j).2))

theorem eval_bound {n : ℕ} (c : Perm n → ℤ) (hc : ∀ p, |c p|≤1) {w : Weights n} (box : Box (height n) w) :
    |eval c w| ≤ budget n := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have bound (p : Perm n) : |c p * monomial w p| ≤ height n ^ n := by
    obtain ⟨pos,upper⟩ := term_bound box p
    rw [abs_mul,abs_of_pos pos]
    simpa using (mul_le_mul_of_nonneg_right (hc p) pos.le).trans (by simpa using upper : 1 * monomial w p ≤ _)
  simpa [budget,Fintype.card_perm] using Finset.sum_le_sum (s:=Finset.univ) (fun p _ => bound p)

private theorem other {n : ℕ} (p q : Perm n) (neq : q≠p) :
    height n * monomial (peak p) q ≤ height n ^ n := by
  obtain ⟨j,hj⟩ : ∃ j, q j ≠ p j := Classical.not_forall.mp (fun h => neq (Equiv.ext h))
  have box := peak_box p
  have rem : (∏ t ∈ univ.erase j, peak p (q t) t) ≤ ∏ _t ∈ univ.erase j, height n :=
    Finset.prod_le_prod₀ (fun i _ => (box _ i).1.le) (fun i _ => (box _ i).2)
  unfold monomial
  rw [←Finset.mul_prod_erase univ (fun t => peak p (q t) t) (mem_univ j)]
  have factor : peak p (q j) j=1 := ite_eq_right hj
  rw [factor,one_mul]
  have same := Finset.mul_prod_erase univ (fun _ : Fin n => height n) (mem_univ j)
  exact (mul_le_mul_of_nonneg_left rem (height_pos n).le).trans_eq (by simpa using same)

theorem isolation {n : ℕ} (c : Perm n → ℤ) (hc : ∀ p, |c p|≤1) (p : Perm n) :
    (c p=1 → 0<eval c (peak p)) ∧ (c p= -1 → eval c (peak p)<0) := by
  classical
  let rest := univ.erase p
  let f (q : Perm n) := c q * monomial (peak p) q
  let M := height n
  have pos : 0 < M := height_pos n
  have power : 0 < M^n := pow_pos pos _
  have per (q) (hq : q∈rest) : M * |f q| ≤ M^n := by
    obtain ⟨wpos,_⟩ := term_bound (peak_box p) q
    have small : |f q| ≤ monomial (peak p) q := by
      unfold f
      rw [abs_mul,abs_of_pos wpos]
      simpa using mul_le_mul_of_nonneg_right (hc q) wpos.le
    exact (mul_le_mul_of_nonneg_left small pos.le).trans (other p q (Finset.mem_erase.mp hq).1)
  have tail : M * |∑ q ∈ rest, f q| ≤ (rest.card:ℤ) * M^n := by
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs f rest) pos.le).trans
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum per
  have cardinal : (rest.card:ℤ) < M := by
    have upper := Finset.card_le_card (Finset.erase_subset p (univ : Finset (Perm n)))
    simp only [card_univ,Fintype.card_perm,Fintype.card_fin] at upper
    dsimp [M,height,rest]; exact_mod_cast Nat.lt_succ_of_le upper
  have bound : |∑ q ∈ rest, f q| < M^n := by
    exact (mul_lt_mul_iff_right₀ pos).mp (tail.trans_lt (mul_lt_mul_of_pos_right cardinal power))
  have main : monomial (peak p) p=M^n := by simp [monomial,peak,M]
  have split : eval c (peak p)=(∑ q ∈ rest, f q)+c p*M^n := by
    rw [←main]; exact (Finset.sum_erase_add univ f (mem_univ p)).symm
  obtain ⟨lo,hi⟩ := abs_lt.mp bound
  constructor <;> intro eq <;> rw [split,eq] <;> linarith

end D5.S3.Geometry.AngularReadouts.SignedMatchingIsolation
