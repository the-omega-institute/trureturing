/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PivotDisk
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PivotDisk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Hermitian moment feasibility via two intensity lines inside an oriented overlap disk. -/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace RT.PivotDisk

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def quad (a b s t u v x y : R) : R :=
  a*(u^2+v^2)+b*(x^2+y^2)+2*(s*(u*x+v*y)+t*(v*x-u*y))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem complete_square (a b s t u v x y : R) :
    a*quad a b s t u v x y =
      (a*u+s*x-t*y)^2 + (a*v+s*y+t*x)^2 +
        (a*b-s^2-t^2)*(x^2+y^2) := by
  unfold quad
  ring

theorem positive_iff (a b s t : R) (ha : 0<a) :
    (∀ (u v x y : R), (u ≠ 0 ∨ v ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) →
      0 < quad a b s t u v x y) ↔ s^2+t^2 < a*b := by
  constructor
  · intro h
    have hpos := h (-s/a) (-t/a) 1 0 (Or.inr (Or.inr (Or.inl one_ne_zero)))
    have he : a * quad a b s t (-s/a) (-t/a) 1 0 = a*b-s^2-t^2 := by
      rw [complete_square]
      field_simp
      ring
    have hm := mul_pos ha hpos
    rw [he] at hm
    linarith
  · intro hd u v x y hn
    have hdet : 0 < a*b-s^2-t^2 := by linarith
    have hp : 0 < a*quad a b s t u v x y := by
      rw [complete_square]
      by_cases hx : x = 0
      · by_cases hy : y = 0
        · subst x; subst y
          simp only [ne_eq, not_true_eq_false, or_false] at hn
          rcases hn with hu | hv
          · have h := sq_pos_of_ne_zero (mul_ne_zero ha.ne' hu)
            nlinarith only [h, sq_nonneg (a*v)]
          · have h := sq_pos_of_ne_zero (mul_ne_zero ha.ne' hv)
            nlinarith only [h, sq_nonneg (a*u)]
        · have hy2 := sq_pos_of_ne_zero hy
          have hxy : 0 < x^2+y^2 := by nlinarith [sq_nonneg x]
          linarith only [mul_pos hdet hxy, sq_nonneg (a*u+s*x-t*y), sq_nonneg (a*v+s*y+t*x)]
      · have hx2 := sq_pos_of_ne_zero hx
        have hxy : 0 < x^2+y^2 := by nlinarith [sq_nonneg y]
        linarith only [mul_pos hdet hxy, sq_nonneg (a*u+s*x-t*y), sq_nonneg (a*v+s*y+t*x)]
    exact pos_of_mul_pos_right hp ha.le

theorem line_disk (p q c radius : R) (hn : 0 < p^2+q^2) :
    (∃ x y : R, p*x+q*y = c ∧ x^2+y^2 < radius) ↔
      c^2 < (p^2+q^2)*radius := by
  constructor
  · rintro ⟨x,y,h,hinside⟩
    have hLess := mul_lt_mul_of_pos_left hinside hn
    have he : (p^2+q^2)*(x^2+y^2) = c^2+(q*x-p*y)^2 := by
      rw [← h]
      ring
    rw [he] at hLess
    linarith [sq_nonneg (q*x-p*y)]
  · intro h
    let d := p^2+q^2
    have hd : d ≠ 0 := hn.ne'
    have h0 : p*(p*c/d)+q*(q*c/d)=c := by
      field_simp
      rfl
    refine ⟨p*c/d,q*c/d,h0,?_⟩
    have h1 : d*((p*c/d)^2+(q*c/d)^2)=c^2 := by
      field_simp
      dsimp [d]
      ring
    by_contra! hbad
    have hm := mul_le_mul_of_nonneg_left hbad (le_of_lt hn)
    change d*radius ≤ d*((p*c/d)^2+(q*c/d)^2) at hm
    rw [h1] at hm
    exact (not_le_of_gt h) hm

theorem dependent_lines (p q r s c d x y : R)
    (hdet : p*s=q*r) (hn : p ≠ 0 ∨ q ≠ 0)
    (h1 : p*x+q*y=c) :
    r*x+s*y=d ↔ r*c=p*d ∧ s*c=q*d := by
  have ha : p*(r*x+s*y)=r*c := by
    rw [← h1]
    calc
      p * (r*x+s*y) = p*r*x + (p*s)*y := by ring
      _ = p*r*x + (q*r)*y := by rw [hdet]
      _ = r*(p*x+q*y) := by ring
  have hb : q*(r*x+s*y)=s*c := by
    rw [← h1]
    calc
      q * (r*x+s*y) = (q*r)*x + q*s*y := by ring
      _ = (p*s)*x + q*s*y := by rw [← hdet]
      _ = s*(p*x+q*y) := by ring
  constructor
  · intro hh
    rw [hh] at ha hb
    exact ⟨ha.symm,hb.symm⟩
  · rintro ⟨hpc,hqc⟩
    rcases hn with hp | hq
    · exact mul_left_cancel₀ hp (ha.trans hpc)
    · exact mul_left_cancel₀ hq (hb.trans hqc)

theorem line_disk_dependent (p q r s c d radius : R)
    (hdet : p*s=q*r) (hn : 0<p^2+q^2) :
    (∃ x y : R, p*x+q*y=c ∧ r*x+s*y=d ∧ x^2+y^2<radius) ↔
      r*c=p*d ∧ s*c=q*d ∧ c^2<(p^2+q^2)*radius := by
  have hn' : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    norm_num at hn
  constructor
  · rintro ⟨x,y,hp,hq,hd⟩
    obtain ⟨ha,hb⟩ := (dependent_lines p q r s c d x y hdet hn' hp).mp hq
    exact ⟨ha,hb,(line_disk p q c radius hn).mp ⟨x,y,hp,hd⟩⟩
  · rintro ⟨ha,hb,hd⟩
    obtain ⟨x,y,hp,hxy⟩ := (line_disk p q c radius hn).mpr hd
    exact ⟨x,y,hp,(dependent_lines p q r s c d x y hdet hn' hp).mpr ⟨ha,hb⟩,hxy⟩

theorem line_disk_independent (p q r s c d radius : R) (hn : p*s-q*r ≠ 0) :
    (∃ x y : R, p*x+q*y=c ∧ r*x+s*y=d ∧ x^2+y^2<radius) ↔
      (s*c-q*d)^2+(p*d-r*c)^2 < (p*s-q*r)^2*radius := by
  set Δ := p*s-q*r with hΔ
  have hp : 0 < Δ^2 := sq_pos_of_ne_zero hn
  constructor
  · rintro ⟨x,y,h1,h2,hinside⟩
    have hx : s*c-q*d=Δ*x := by rw [← h1,← h2,hΔ]; ring
    have hy : p*d-r*c=Δ*y := by rw [← h1,← h2,hΔ]; ring
    rw [hx,hy]
    have ho := mul_lt_mul_of_pos_left hinside hp
    calc
      (Δ*x)^2+(Δ*y)^2 = Δ^2*(x^2+y^2) := by ring
      _ < Δ^2*radius := ho
  · intro h
    let x := (s*c-q*d)/Δ
    let y := (p*d-r*c)/Δ
    have hx : Δ*x=s*c-q*d := by dsimp [x]; field_simp
    have hy : Δ*y=p*d-r*c := by dsimp [y]; field_simp
    have ha : p*x+q*y=c := by dsimp [x,y]; field_simp; rw [hΔ]; ring
    have hb : r*x+s*y=d := by dsimp [x,y]; field_simp; rw [hΔ]; ring
    refine ⟨x,y,ha,hb,?_⟩
    have hineq : Δ^2*(x^2+y^2) < Δ^2*radius := by
      calc
        Δ^2*(x^2+y^2) = (Δ*x)^2+(Δ*y)^2 := by ring
        _ = (s*c-q*d)^2+(p*d-r*c)^2 := by rw [hx,hy]
        _ < Δ^2*radius := h
    by_contra! hbad
    exact (not_le_of_gt hineq) (mul_le_mul_of_nonneg_left hbad hp.le)

structure Coord (R : Type*) where
  u : R
  v : R
  x : R
  y : R

def Coord.p (J : Coord R) := J.u*J.x+J.v*J.y
def Coord.q (J : Coord R) := J.v*J.x-J.u*J.y
def Coord.rhs (J : Coord R) (a b e : R) :=
  (e-a*(J.u^2+J.v^2)-b*(J.x^2+J.y^2))/2

theorem Coord.normal_ne (J : Coord R)
    (hL : J.u ≠ 0 ∨ J.v ≠ 0) (hR : J.x ≠ 0 ∨ J.y ≠ 0) :
    0 < J.p^2+J.q^2 := by
  have hsum (a b : R) (h : a ≠ 0 ∨ b ≠ 0) : 0 < a^2+b^2 := by
    rcases h with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have h : J.p^2+J.q^2=(J.u^2+J.v^2)*(J.x^2+J.y^2) := by
    unfold Coord.p Coord.q
    ring
  rw [h]
  exact mul_pos (hsum _ _ hL) (hsum _ _ hR)

theorem Coord.quad_iff (J : Coord R) (a b e s t : R) :
    quad a b s t J.u J.v J.x J.y=e ↔ J.p*s+J.q*t=J.rhs a b e := by
  unfold quad Coord.p Coord.q Coord.rhs
  constructor <;> intro h <;> linarith only [h]

/-- An ordered basis of two rays fixes both diagonal moments. The other two
    coordinate rows then determine exactly whether the common Hermitian Gram
    is positive, even when their intensity lines are parallel. -/
theorem pivot_feasibility (J K : Coord R) (a b e f : R) (ha : 0<a)
    (hL : J.u ≠ 0 ∨ J.v ≠ 0) (hR : J.x ≠ 0 ∨ J.y ≠ 0) :
    (∃ s t : R, quad a b s t J.u J.v J.x J.y=e ∧ quad a b s t K.u K.v K.x K.y=f ∧
      ∀ (u v x y : R), (u ≠ 0 ∨ v ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) → 0<quad a b s t u v x y) ↔
    (if J.p*K.q=J.q*K.p then
      K.p*J.rhs a b e=J.p*K.rhs a b f ∧
      K.q*J.rhs a b e=J.q*K.rhs a b f ∧
      (J.rhs a b e)^2<(J.p^2+J.q^2)*(a*b)
    else
      (K.q*J.rhs a b e-J.q*K.rhs a b f)^2+
      (J.p*K.rhs a b f-K.p*J.rhs a b e)^2<
      (J.p*K.q-J.q*K.p)^2*(a*b)) := by
  simp only [J.quad_iff,K.quad_iff,positive_iff a b _ _ ha]
  split
  · rename_i h
    exact line_disk_dependent _ _ _ _ _ _ _ h (J.normal_ne hL hR)
  · rename_i h
    exact line_disk_independent _ _ _ _ _ _ _ (sub_ne_zero.mpr h)

#print axioms pivot_feasibility
#print axioms positive_iff
#print axioms line_disk
#print axioms line_disk_dependent
#print axioms line_disk_independent
end RT.PivotDisk
