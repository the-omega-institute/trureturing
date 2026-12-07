/- GID: D5/S3/Geometry/AngularReadouts/AffinePortGluing
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AffinePortGluing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nonzero rational affine angular weights have nonsingular gluing matrices and admit free-ended realizations of length at most two. -/
import D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Joining angular ports with a rational affine weight

The joining matrix records the first three weighted angular moments. Its determinant
is nonzero for every nonzero rational affine weight. A path on the physical grid
realizes each such weight up to a single nonzero rational normalization at every address.

[Weighted joining](https://github.com/the-omega-institute/trureturing-books/issues/4409#issuecomment-7470652147)
[Free-ended construction](https://github.com/the-omega-institute/trureturing-books/issues/4409#issuecomment-7470826961)
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace D5.S3.Geometry.AngularReadouts.AffinePortGluing
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer

private def S (k : ℕ) : ℚ := ∑ i : Address, angle i ^ k
private def A := S 0 * S 2 - S 1 ^ 2
private def B := S 0 * S 3 - S 1 * S 2
private def C := S 1 * S 3 - S 2 ^ 2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem certificate : A ≠ 0 ∧ ¬ IsSquare (B^2-4*A*C) := by decide +kernel
/-- A nonzero affine weight leaves the compressed joining matrix invertible over the rationals. -/
theorem affine_join (u v : ℚ) (hne : u ≠ 0 ∨ v ≠ 0) :
    (∑ i : Address, (u+v*angle i)) * (∑ i : Address, (u+v*angle i)*angle i^2) -
      (∑ i : Address, (u+v*angle i)*angle i)^2 ≠ 0 := by
  have moment (k : ℕ) : (∑ i : Address, (u+v*angle i)*angle i^k) = u*S k+v*S (k+1) := by
    unfold S
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  have m0 := moment 0
  have m1 := moment 1
  simp only [pow_zero, mul_one, zero_add] at m0
  simp only [pow_one] at m1
  rw [m0, m1, moment 2]
  intro hh
  have eqn : A*u^2+B*u*v+C*v^2 = 0 := by
    unfold A B C
    linear_combination hh
  by_cases hv : v = 0
  · subst v
    have hu := hne.resolve_right (by simp)
    exact (mul_ne_zero certificate.1 (pow_ne_zero 2 hu)) (by simpa using eqn)
  · apply certificate.2
    refine ⟨(2*A*u+B*v)/v, ?_⟩
    field_simp
    linear_combination -4*A*eqn
private abbrev s : ℚ := ∑ i : Address, angle i
private abbrev h : ℚ := S 2
/-- Sum the raw edge over its free endpoint with the indicated terminal weight. -/
def raw (t : ℚ) (g : Address → ℚ) (i : Address) := ∑ j, coupling t i j*g j
/-- The affine angular readout with the two rational coefficients. -/
def form (u v : ℚ) (i : Address) := u+v*angle i
private def kern (i j : Address) := coupling 2 i j-1
private theorem row_sums (i : Address) :
    (∑ j, kern i j) = (64:ℚ)/3 + (s/6)*angle i ∧
    (∑ j, kern i j*angle j) = s/3+(h/6)*angle i := by
  let angles := Vector.ofFn angle
  let m := s; let n := h
  let ok (x : Address) := let row := Vector.ofFn (kern x)
    (∑ j : Address, row[j.val]) == (64/3 + m/6*angles[x.val]) &&
    (∑ j : Address, row[j.val]*angles[j.val]) == (m/3+n/6*angles[x.val])
  have checked : (List.finRange 64).all ok = true := by
    decide +kernel
  simpa [ok,angles,m,n] using List.all_eq_true.mp checked i (by simp)

/-- One physical edge acts linearly on the two coefficients of an affine readout. -/
theorem integrate (t u v : ℚ) :
    raw t (form u v) = form ((t+2)/3*(64*u+s*v)) ((t-1)/6*(s*u+h*v)) := by
  funext i
  have ker (j : Address) : coupling t i j = 1+(t-1)*kern i j := by
    unfold kern coupling
    norm_num
  have c (j : Address) :
      coupling t i j*form u v j =
        u+v*angle j+(t-1)*u*kern i j + (t-1)*v*(kern i j*angle j) := by
    rw [ker]
    unfold form
    ring
  simp only [raw,c,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [(row_sums i).1,(row_sums i).2]
  change _ = _+_*angle i
  have constant : (∑ _ : Address, u) = 64*u := by simp [Address]
  rw [constant]
  change 64*u+v*s+_+_ = _
  ring

/-- Equality up to one nonzero rational factor shared by all 64 addresses. -/
def projective (g : Address → ℚ) (u v : ℚ) : Prop :=
  ∃ k : ℚ, k ≠ 0 ∧ ∀ i, g i = k*form u v i

private theorem one_leaf (u v : ℚ) (hne : s*u-128*v ≠ 0) :
    ∃ t : ℚ, projective (raw t (fun _ => 1)) u v := by
  have hs : s ≠ 0 := by decide +kernel
  let d := s*u-128*v
  let t := (s*u+256*v)/d
  refine ⟨t,64*s/d,div_ne_zero (mul_ne_zero (by norm_num) hs) hne,?_⟩
  intro i
  have e : (fun _ : Address => (1:ℚ)) = form 1 0 := by funext j; simp [form]
  rw [e,integrate]
  change (((s*u+256*v)/d+2)/3*(64*1+s*0)) + (((s*u+256*v)/d-1)/6*(s*1+h*0))*angle i = 64*s/d*(u+v*angle i)
  generalize hd : d = w
  have hw : w ≠ 0 := hd ▸ hne
  field_simp [hw]
  rw [← hd]
  dsimp [d]
  ring

/-- Every nonzero rational affine unary is a scalar multiple of the weight
induced by one or two free-ended raw edges, with outer parameter zero in the second case. -/
theorem realization (u v : ℚ) (hn : u ≠ 0 ∨ v ≠ 0) :
    (∃ t, projective (raw t (fun _ => 1)) u v) ∨
    (∃ t, projective (raw 0 (raw t (fun _ => 1))) u v) := by
  by_cases done : s*u-128*v ≠ 0
  · exact Or.inl (one_leaf u v done)
  · right
    have he : s*u = 128*v := by simpa [sub_eq_zero] using done
    have gram : 0 < 64*h-s^2 := by decide +kernel
    have hu : u ≠ 0 := by
      intro hz
      subst u
      simp at he
      rcases hn with bad | bad <;> simp_all
    let a := 2*h*u+8*s*v
    let b := -2*s*u-512*v
    have p : s*a-128*b ≠ 0 := by
      have hn' : (2*s*h+256*s+(8*s^2+65536)*(s/128))*u ≠ 0 :=
        mul_ne_zero (by decide +kernel) hu
      convert hn' using 1
      dsimp [a,b]
      linear_combination -(8*s^2+65536)/128*he
    obtain ⟨t,k,hk,entries⟩ := one_leaf a b p
    refine ⟨t,k*(4/3)*(64*h-s^2),mul_ne_zero (mul_ne_zero hk (by norm_num)) gram.ne',?_⟩
    intro i
    have lin : raw 0 (raw t (fun _ => 1)) i = k*raw 0 (form a b) i := by
      unfold raw at entries ⊢
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [entries x]
      ring
    rw [lin, integrate]
    dsimp [form,a,b]
    ring

end D5.S3.Geometry.AngularReadouts.AffinePortGluing
