/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantEndpointMixtures
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantEndpointMixtures
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An interior convex combination of nonnegative third-grid and half-grid endpoints supplies both integer certificates required for a projected lift. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantEndpointLifts

namespace D5.S3.Geometry.AngularReadouts.KleinOctantEndpointMixtures
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantEndpointLifts
variable {n : ℕ}
private def denom (s : Bool) : ℤ := if s then 2 else 3
private def point (s : Bool) (u : Array107 ℤ) (j : Fin 107) : ℚ := (u j:ℚ)/(denom s:ℚ)

theorem coverage (a : Array107 ℚ) (s : Fin n → Bool) (u : Fin n → Array107 ℤ) (w : Fin n → ℚ)
    (eqs : ∀ i, equations (denom (s i)) (u i)) (one : ∀ i, root (denom (s i)) (u i)=1)
    (pos : ∀ i j, 0≤u i j) (weights : ∀ i, 0≤w i) (total : ∑ i, w i=1)
    (mixed : ∀ j, a j=∑ i, w i*point (s i) (u i) j)
    (lo : 1/3<root 1 a) (hi : root 1 a<1/2) : covered a := by
  have nonneg (i : Fin n) (j : Fin 107) : 0≤point (s i) (u i) j := by
    unfold point; apply div_nonneg (by exact_mod_cast pos i j)
    cases h : s i <;> norm_num [denom]
  have shares (i : Fin n) (hw : 0<w i) : supports a (u i) := by
    intro j hz
    have le := Finset.single_le_sum (f:=fun k => w k*point (s k) (u k) j)
      (fun k _ => mul_nonneg (weights k) (nonneg k j)) (Finset.mem_univ i)
    rw [←mixed,hz] at le
    have p : point (s i) (u i) j=0 := by
      by_contra! neq
      exact (not_lt_of_ge le) (mul_pos hw (lt_of_le_of_ne (nonneg _ _) (Ne.symm neq)))
    have cast : (u i j:ℚ)=0 := by
      cases h : s i <;> simpa [point,h,denom] using p
    exact_mod_cast cast
  have read (i : Fin n) : point (s i) (u i) (coord 0 2)=if s i then 1/2 else 2/3 := by
    have hx := one i
    unfold root at hx
    cases h : s i
    · have v : u i (coord 0 2)=2 := by simp [h,denom] at hx; omega
      norm_num [point,denom,v]
    · have v : u i (coord 0 2)=1 := by simp [h,denom] at hx; omega
      norm_num [point,denom,v]
  have massEq : a (coord 0 2)=∑ i, w i*(if s i then (1/2:ℚ) else 2/3) := by
    simpa only [read] using mixed (coord 0 2)
  have pick (b : Bool) : ∃ i, 0<w i ∧ s i=b := by
    by_contra! none
    have term (i : Fin n) : w i*(if s i then (1/2:ℚ) else 2/3)=w i*(if b then 2/3 else 1/2) := by
      by_cases z : w i=0
      · simp [z]
      · have neq := none i (lt_of_le_of_ne (weights i) (Ne.symm z))
        cases hb : b <;> cases hs : s i <;> simp_all
    simp_rw [term] at massEq
    rw [←Finset.sum_mul,total,one_mul] at massEq
    unfold root at lo hi
    cases b <;> norm_num at massEq <;> linarith
  obtain ⟨i,wi,si⟩ := pick false
  obtain ⟨j,wj,sj⟩ := pick true
  have ends (k : Fin n) (hk : 0<w k) : endpoint (denom (s k)) a (u k) := ⟨eqs k,one k,shares k hk⟩
  exact ⟨u i,u j,by simpa [si,denom] using ends i wi,by simpa [sj,denom] using ends j wj⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantEndpointMixtures
