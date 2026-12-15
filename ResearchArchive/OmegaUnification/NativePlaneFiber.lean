import NativeSProjection

namespace NativeWords.PlaneFiber
noncomputable section

def ray (p : Quaternion ℝ) := p * axisI * star p
def reflectK (p : Quaternion ℝ) : Quaternion ℝ := ⟨p.re,-p.imI,-p.imJ,p.imK⟩
def phaseRelated (p q : Quaternion ℝ) : Prop :=
  ∃ z : Quaternion ℝ, Quaternion.normSq z = 1 ∧ z*axisI = axisI*z ∧ q = p*z

theorem ray_class (p q : Quaternion ℝ)
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) :
    ray p = ray q ↔ phaseRelated p q := by
  constructor
  · intro h
    have hl : star p*p = 1 := by rw [Quaternion.star_mul_self,hp]; simp
    have hr : p*star p = 1 := by rw [Quaternion.self_mul_star,hp]; simp
    have hm : star q*q = 1 := by rw [Quaternion.star_mul_self,hq]; simp
    refine ⟨star p*q,by rw [map_mul,Quaternion.normSq_star,hp,hq,one_mul],?_,?_⟩
    · calc
        _ = star p * ray q * q := by
          simp only [ray,mul_assoc,hm,mul_one]
        _ = _ := by rw [← h,ray,← mul_assoc,← mul_assoc,hl,one_mul,mul_assoc]
    · rw [← mul_assoc,hr,one_mul]
  · rintro ⟨z,hz,hc,rfl⟩
    have he : z*star z = 1 := by rw [Quaternion.self_mul_star,hz]; simp
    unfold ray
    rw [star_mul,mul_assoc p z axisI,hc,← mul_assoc p axisI z,
      mul_assoc (p*axisI) z,← mul_assoc z,he,one_mul]

theorem reflect_ray (p : Quaternion ℝ) :
    ray (reflectK p) = ⟨(ray p).re,(ray p).imI,(ray p).imJ,-(ray p).imK⟩ := by
  ext <;> simp [ray,reflectK,axisI] <;> ring

theorem depth (p : Quaternion ℝ) (hp : Quaternion.normSq p = 1) :
    (ray p).imK^2 = 1-4*((planeHopf p).1-1/2)^2-4*(planeHopf p).2^2 := by
  have hn : Quaternion.normSq (ray p) = 1 := by
    rw [ray,map_mul,map_mul,Quaternion.normSq_star,hp]
    norm_num [axisI,Quaternion.normSq_def']
  have hs : (ray p).re = 0 := by simp [ray,axisI]; ring
  rw [Quaternion.normSq_def',hs] at hn
  change _ = 1-4*((1+(ray p).imI)/2-1/2)^2-4*((ray p).imJ/2)^2
  linarith

theorem mirror_unit (p : Quaternion ℝ) (hp : Quaternion.normSq p = 1) :
    Quaternion.normSq (reflectK p) = 1 := by
  simpa [reflectK,Quaternion.normSq_def'] using hp

theorem plane_class (p q : Quaternion ℝ) (hp : Quaternion.normSq p = 1)
    (hq : Quaternion.normSq q = 1) :
    planeHopf p = planeHopf q ↔ phaseRelated p q ∨ phaseRelated (reflectK p) q := by
  rw [← ray_class p q hp hq,← ray_class _ q (mirror_unit p hp) hq]
  have h0 (u : Quaternion ℝ) : (ray u).re = 0 := by simp [ray,axisI]; ring
  constructor
  · intro h
    have hs := depth p hp
    rw [h,← depth q hq] at hs
    have hi : (ray p).imI = (ray q).imI := by
      have he : (1+(ray p).imI)/2 = (1+(ray q).imI)/2 := congrArg Prod.fst h
      linarith
    have hj : (ray p).imJ = (ray q).imJ := by
      have he : (ray p).imJ/2 = (ray q).imJ/2 := congrArg Prod.snd h
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hk|hk
    · exact .inl (Quaternion.ext _ _ ((h0 p).trans (h0 q).symm) hi hj hk)
    · right
      rw [reflect_ray]
      exact Quaternion.ext _ _ ((h0 p).trans (h0 q).symm) hi hj (by simp [hk])
  · change _ → ((1+(ray p).imI)/2,(ray p).imJ/2) = ((1+(ray q).imI)/2,(ray q).imJ/2)
    rintro (h|h)
    · rw [h]
    · rw [← h,reflect_ray]

theorem merge_iff (p : Quaternion ℝ) (hp : Quaternion.normSq p = 1) :
    phaseRelated p (reflectK p) ↔ ((planeHopf p).1-1/2)^2 + (planeHopf p).2^2 = 1/4 := by
  rw [← ray_class _ _ hp (mirror_unit p hp),reflect_ray]
  have hd := depth p hp
  constructor
  · intro h
    have he : (ray p).imK = -(ray p).imK := congrArg (fun u : Quaternion ℝ => u.imK) h
    nlinarith
  · intro h
    have he : (ray p).imK = 0 := by nlinarith
    exact Quaternion.ext _ _ rfl rfl rfl (by simp [he])

theorem s_split (p : Quaternion ℝ) (b : Bool) (r : ℝ)
    (hp : Quaternion.normSq p = 1) (he : planeHopf p = (sU b r,sW b r)) :
    (ray p).imK^2 = 1/(1+r^2) ∧ ¬ phaseRelated p (reflectK p) := by
  have hd := depth p hp
  rw [he] at hd
  have hr := (s_room b r).2
  have hk : (ray p).imK^2 = 1/(1+r^2) := by
    dsimp only at hd
    rw [show 1/(1+r^2) = 4*(1/(4*(1+r^2))) by field_simp]
    linarith
  refine ⟨hk,?_⟩
  rw [merge_iff p hp,he]
  dsimp only at hd ⊢
  have hpos : 0 < 1/(1+r^2) := by positivity
  intro h
  linarith

#print axioms s_split
#print axioms plane_class
#print axioms merge_iff
#print axioms ray_class
#print axioms depth
end
end NativeWords.PlaneFiber
