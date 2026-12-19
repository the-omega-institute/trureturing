/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility
   mirror-E: none(waiver:rank-two-oriented-three-anchor-signature)
   anchors: []
   utility: none
   digest: One oriented triangle fixes the unique positive metric candidate and exact edge tests certify its entire rank-two signed signature. -/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OrientedTriangle

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def realCycle (a b x y : R) : R :=
  x*(a+x)*(b+x) + y^2*(a+b+x)
def imagCycle (a b x y : R) : R :=
  y*((a+x)*(b+x)-y^2) - x*y*(a+b+2*x)
def det (a b x y : R) : R := a*b-x^2-y^2

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem imaginary_cycle_exact (a b x y : R) :
    imagCycle a b x y = det a b x y*y := by
  unfold imagCycle det
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem real_cycle_from_edges (a b x y : R) :
    2*realCycle a b x y = a*((b+x)^2+y^2)+b*((a+x)^2+y^2)+
      (a+b+2*x)*(x^2+y^2)-a*b*(a+b+2*x) := by
  unfold realCycle
  ring

/-- Prescribed complete unnormalized signed signature in the basis
    e₁,e₂,e₁+e₂. Distinct, nonzero physical rays are used upstream to obtain this basis. -/
def Realizes (a b c d r s t u v x y : R) : Prop :=
  c = a+b+2*x ∧ d = det a b x y ∧ r = x^2+y^2 ∧
    s = (b+x)^2+y^2 ∧ t = (a+x)^2+y^2 ∧
    u = realCycle a b x y ∧ v = imagCycle a b x y

/-- Under the rank-two real cycle relation, only the determinant and the two
    unused edge magnitudes need checking at the explicit oriented candidate. -/
theorem anchor_feasibility_iff (a b c d r s t u v : R)
    (hd : 0<d) (hr : r=a*b-d)
    (hu : 2*u=a*s+b*t+c*r-a*b*c) :
    let x := (c-a-b)/2
    let y := v/d
    (∃ xy : R × R, Realizes a b c d r s t u v xy.1 xy.2) ↔
      (d=det a b x y ∧ s=(b+x)^2+y^2 ∧ t=(a+x)^2+y^2) := by
  let x := (c-a-b)/2
  let y := v/d
  have hc : c=a+b+2*x := by dsimp [x]; ring
  have hv : d*y=v := by
    dsimp [y]
    field_simp [ne_of_gt hd]
  constructor
  · rintro ⟨⟨p,q⟩,hp,hdp,_,hsp,htp,_,hvq⟩
    have hp' : p=x := by linarith
    have hq' : q=y := by
      rw [imaginary_cycle_exact, ← hdp] at hvq
      exact mul_left_cancel₀ (ne_of_gt hd) (hvq.symm.trans hv.symm)
    simpa only [hp',hq'] using And.intro hdp (And.intro hsp htp)
  · intro H
    change d=det a b x y ∧ s=(b+x)^2+y^2 ∧ t=(a+x)^2+y^2 at H
    obtain ⟨hdet,hs,ht⟩ := H
    have hrr : r=x^2+y^2 := by
      unfold det at hdet
      linarith only [hr,hdet]
    have hreal : u=realCycle a b x y := by
      have he := real_cycle_from_edges a b x y
      rw [← hs,← ht,← hc,← hrr] at he
      linarith only [hu,he]
    exact ⟨(x,y),hc,hdet,hrr,hs,ht,hreal,by rw [imaginary_cycle_exact,← hdet,hv]⟩

theorem anchor_candidate_unique (a b c d r s t u v x y : R)
    (hd : 0<d) (h : Realizes a b c d r s t u v x y) :
    x=(c-a-b)/2 ∧ y=v/d := by
  refine ⟨by linarith only [h.1],?_⟩
  have hy := h.2.2.2.2.2.2
  rw [imaginary_cycle_exact,← h.2.1] at hy
  apply (eq_div_iff (ne_of_gt hd)).2
  rw [mul_comm]
  exact hy.symm

/-- The reconstructed Hermitian form is positive on all nonzero actual
    spinors once its first diagonal and determinant are positive. -/
theorem anchor_positive (a b x y p q r s : R) (ha : 0<a) (hd : 0<det a b x y)
    (h : p≠0 ∨ q≠0 ∨ r≠0 ∨ s≠0) :
    0 < a*(p^2+q^2)+b*(r^2+s^2)+2*(p*(x*r-y*s)+q*(x*s+y*r)) := by
  let U := p+(x*r-y*s)/a
  let V := q+(x*s+y*r)/a
  have hw : a*(p^2+q^2)+b*(r^2+s^2)+2*(p*(x*r-y*s)+q*(x*s+y*r)) =
      a*(U^2+V^2) + (det a b x y/a)*(r^2+s^2) := by
    dsimp [U,V,det]
    field_simp [ne_of_gt ha]
    ring
  have hsums (m n : R) (hm : m≠0 ∨ n≠0) : 0<m^2+n^2 := by
    rcases hm with hm|hn
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hm) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
  rw [hw]
  by_cases hrs : r=0 ∧ s=0
  · obtain ⟨hr,hs⟩ := hrs
    have hpq : p≠0 ∨ q≠0 := by simpa [hr,hs] using h
    have hu : U=p := by simp [U,hr,hs]
    have hv : V=q := by simp [V,hr,hs]
    simpa [hu,hv,hr,hs] using mul_pos ha (hsums _ _ hpq)
  · have hnot : r≠0 ∨ s≠0 := by
      by_cases h0 : r=0
      · exact Or.inr fun h1 => hrs ⟨h0,h1⟩
      · exact Or.inl h0
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg ha.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_pos (div_pos hd ha) (hsums _ _ hnot))

end OrientedTriangle
