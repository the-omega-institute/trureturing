/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSlabInterface
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSlabInterface
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two consecutive slabs meet face to face. The common barycentric coordinates are supported exactly on the shared vertices of the outgoing and incoming tetrahedra. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabSeparation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabInterface
set_option autoImplicit false

open KleinOctantSATTranslatingSlab KleinOctantSATSlabFaces Finset

private theorem coordinates {x p r s : ℝ} {S P w} (h : Weights (points x p r s) S P w) :
    P 0=x+r*(w 1+w 6+w 7) ∧ P 1=s*(p*w 2-r*(w 4+w 6)) ∧ P 2=s*(p*w 3-r*(w 5+w 7)) := by
  have mass := h.mass
  rw [Fin.sum_univ_eight] at mass
  refine ⟨?_,?_,?_⟩
  · rw [h.point,Fin.sum_univ_eight]; simp [points]; linear_combination x*mass
  · rw [h.point,Fin.sum_univ_eight]; simp [points]; ring
  · rw [h.point,Fin.sum_univ_eight]; simp [points]; ring

def outgoing : Fin 3 → Fin 8 := ![1,6,7]
def entering : Fin 3 → Fin 8 := ![0,2,3]

/-- Barycentric membership on the part of the moving interface belonging to both cells. -/
def shared (x r s : ℝ) (i j : Fin 5) (P : Pt ℝ) :=
  ∃ v : Fin 3 → ℝ, (∀ k,0≤v k) ∧ (∑ k,v k)=1 ∧
    (∀ k, (outgoing k∉verts i ∨ entering k∉verts j) → v k=0) ∧
    P 0=x+r ∧ P 1= -(s*r)*v 1 ∧ P 2= -(s*r)*v 2

theorem adjacent (x p r t s : ℝ) (hr : 0<r) (ht : 0<t) (hs : s≠0) (i j : Fin 5) (P : Pt ℝ) :
    hull (points x p r s) (verts i) P ∧ hull (points (x+r) r t (-s)) (verts j) P ↔ shared x r s i j P := by
  constructor
  · rintro ⟨⟨w,h⟩,⟨u,g⟩⟩
    obtain ⟨xw,yw,zw⟩ := coordinates h
    obtain ⟨xu,yu,zu⟩ := coordinates g
    have mw := h.mass
    have mu := g.mass
    simp only [Fin.sum_univ_eight] at mw mu
    have wn := h.nonneg
    have un := g.nonneg
    have upper : w 1+w 6+w 7≤1 := by linarith [wn 0,wn 2,wn 3,wn 4,wn 5]
    have lower : 0≤u 1+u 6+u 7 := by linarith [un 1,un 6,un 7]
    have plus := mul_nonneg ht.le lower
    have minus := mul_nonneg hr.le (sub_nonneg.mpr upper)
    have plane : P 0=x+r := by linarith
    have whole := sub_eq_zero.mp ((mul_eq_zero.mp (show r*((w 1+w 6+w 7)-1)=0 by linarith only [xw,plane])).resolve_left hr.ne')
    have none : u 1+u 6+u 7=0 := (mul_eq_zero.mp (show t*(u 1+u 6+u 7)=0 by linarith)).resolve_left ht.ne'
    have rem := show w 0=0 ∧ w 2=0 ∧ w 3=0 ∧ w 4=0 ∧ w 5=0 by
      refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [mw,whole,wn 0,wn 2,wn 3,wn 4,wn 5]
    obtain ⟨_,w2,w3,w4,w5⟩ := rem
    have u1 : u 1=0 := by linarith [un 1,un 6,un 7]
    have u6 : u 6=0 := by linarith [un 1,un 6,un 7]
    have u7 : u 7=0 := by linarith [un 1,un 6,un 7]
    simp only [w2,w3,w4,w5,zero_add,mul_zero,zero_sub,u6,u7,add_zero] at yw zw yu zu
    have ratio (a b c : ℝ) (eq : s* -(r*a)= -s*(r*b-t*c)) (an : 0≤a) (cn : 0≤c)
        (alt : b=0 ∨ c=0) : c=0 ∧ a=b := by
      have e : r*a=r*b-t*c := neg_injective (mul_left_cancel₀ hs (by linarith only [eq] : s* -(r*a)=s* -(r*b-t*c)))
      rcases alt with z|z
      · rw [z,mul_zero,zero_sub] at e
        have zc : c=0 := (mul_eq_zero.mp (le_antisymm (by linarith [mul_nonneg hr.le an]) (mul_nonneg ht.le cn))).resolve_left ht.ne'
        exact ⟨zc,by rw [zc,mul_zero,neg_zero] at e; exact ((mul_eq_zero.mp e).resolve_left hr.ne').trans z.symm⟩
      · exact ⟨z,mul_left_cancel₀ hr.ne' (by simpa [z] using e)⟩
    have exclusive : ∀ c : Fin 5, (2∉verts c ∨ 4∉verts c) ∧ (3∉verts c ∨ 5∉verts c) := by decide +kernel
    obtain ⟨u4,y⟩ := ratio _ _ _ (yw.symm.trans yu) (wn 6) (un 4) ((exclusive j).1.imp (g.support 2) (g.support 4))
    obtain ⟨u5,z⟩ := ratio _ _ _ (zw.symm.trans zu) (wn 7) (un 5) ((exclusive j).2.imp (g.support 3) (g.support 5))
    have origin : w 1=u 0 := by linarith
    refine ⟨fun k => w (outgoing k),fun _ => wn _,by simpa [outgoing,Fin.sum_univ_three] using whole,?_,plane,?_,?_⟩
    · intro k miss
      rcases miss with l|r'
      · exact h.support _ l
      · have id : w (outgoing k)=u (entering k) := by fin_cases k <;> assumption
        exact id.trans (g.support _ r')
    · simpa [outgoing,mul_assoc] using yw
    · simpa [outgoing,mul_assoc] using zw
  · rintro ⟨v,nn,mass,ok,X,Y,Z⟩
    rw [Fin.sum_univ_three] at mass
    let w : Fin 8 → ℝ := ![0,v 0,0,0,0,0,v 1,v 2]
    let u : Fin 8 → ℝ := ![v 0,0,v 1,v 2,0,0,0,0]
    constructor
    · refine ⟨w,fun k => ?_,fun k hk => ?_,?_,fun k => ?_⟩
      · fin_cases k <;> first | exact nn _ | exact le_rfl
      · fin_cases k <;> first | rfl | exact ok 0 (Or.inl hk) | exact ok 1 (Or.inl hk) | exact ok 2 (Or.inl hk)
      · simpa [w,Fin.sum_univ_eight] using mass
      · fin_cases k <;> simp [w,Fin.sum_univ_eight,points,X,Y,Z] <;> first | linear_combination -(x+r)*mass | ring
    · refine ⟨u,fun k => ?_,fun k hk => ?_,?_,fun k => ?_⟩
      · fin_cases k <;> first | exact nn _ | exact le_rfl
      · fin_cases k <;> first | rfl | exact ok 0 (Or.inr hk) | exact ok 1 (Or.inr hk) | exact ok 2 (Or.inr hk)
      · simpa [u,Fin.sum_univ_eight] using mass
      · fin_cases k <;> simp [u,Fin.sum_univ_eight,points,X,Y,Z] <;> first | linear_combination -(x+r)*mass | ring


end D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabInterface
