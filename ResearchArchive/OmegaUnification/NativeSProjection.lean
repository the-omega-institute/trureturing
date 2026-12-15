import NativeSArc

namespace NativeWords
open Filter Real
noncomputable section

def planeHopf (q : Quaternion ℝ) : ℝ × ℝ :=
  let v := q * axisI * star q
  ((1+v.imI)/2,v.imJ/2)

theorem plane_first (q : Quaternion ℝ) (hu : Quaternion.normSq q = 1) :
    (planeHopf q).1 = plusMass q := by
  rw [Quaternion.normSq_def'] at hu
  simp [planeHopf,axisI,plusMass]
  linarith

def diskLift (u w : ℝ) : Quaternion ℝ :=
  ⟨√u,0,√(u*(1-u)-w^2)/√u,w/√u⟩

theorem disk_lift (u w : ℝ) (hu : 0 < u) (hd : w^2 ≤ u*(1-u)) :
    Quaternion.normSq (diskLift u w) = 1 ∧ planeHopf (diskLift u w) = (u,w) := by
  have hn : Quaternion.normSq (diskLift u w) = 1 := by
    simp only [Quaternion.normSq_def',diskLift,div_pow,sq_sqrt hu.le,
      sq_sqrt (sub_nonneg.mpr hd)]
    field_simp
    ring
  refine ⟨hn,Prod.ext ?_ ?_⟩
  · rw [plane_first _ hn]
    simp [plusMass,diskLift,sq_sqrt hu.le]
  · have hp := sqrt_pos.mpr hu
    simp [planeHopf,axisI,diskLift]
    field_simp
    ring

theorem s_room (b : Bool) (r : ℝ) :
    0 < sU b r ∧ sU b r*(1-sU b r)-sW b r^2 = 1/(4*(1+r^2)) := by
  cases b <;> simp [sU,sW] <;> constructor <;> field_simp <;> first | ring1 | nlinarith

def liftedS (b : Bool) (r : ℝ) := diskLift (sU b r) (sW b r)

theorem recover_S (b : Bool) (r : ℝ) :
    Quaternion.normSq (liftedS b r) = 1 ∧ planeHopf (liftedS b r) = (sU b r,sW b r) := by
  obtain ⟨hp,he⟩ := s_room b r
  apply disk_lift _ _ hp
  exact sub_nonneg.mp (he.symm ▸ (show 0 ≤ 1/(4*(1+r^2)) by positivity))

theorem projected_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) (b : ℕ → Bool)
    (q : ℕ → Quaternion ℝ) (h : ∀ᶠ n in atTop, Quaternion.normSq (q n) = 1 ∧
      planeHopf (q n) = (sU (b n) (residual S k n),sW (b n) (residual S k n))) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, 16-cliffEnergy (q n) ≤ C*windowRate n^4) ↔
      RiemannHypothesis := by
  rw [← s_iff_rh S k b]
  refine exists_congr fun C => and_congr_right fun _ => eventually_congr ?_
  filter_upwards [h] with n hn
  have hx := (plane_first _ hn.1).symm.trans (congrArg Prod.fst hn.2)
  obtain ⟨hu,hp⟩ := s_lift (b n) (residual S k n)
  rw [(s_deficit _ (b n) (residual S k n) hn.1 hx).2,(s_deficit _ _ _ hu hp).2]

theorem plane_range (u w : ℝ) :
    (∃ q : Quaternion ℝ, Quaternion.normSq q = 1 ∧ planeHopf q = (u,w)) ↔
    (u-1/2)^2+w^2 ≤ 1/4 := by
  constructor
  · rintro ⟨q,hn,hp⟩
    have hu : plusMass q = u := (plane_first _ hn).symm.trans (congrArg Prod.fst hp)
    have hw : (q * axisI * star q).imJ / 2 = w := congrArg Prod.snd hp
    have hm : minusMass q = 1-u := by
      rw [Quaternion.normSq_def'] at hn
      unfold plusMass at hu
      unfold minusMass
      linarith
    have hc := cliff_hopf q
    rw [cliff_product,hu,hm] at hc
    rw [← hw]
    nlinarith [sq_nonneg (q * axisI * star q).imK]
  · intro h
    have hu : 0 ≤ u := by nlinarith [sq_nonneg w]
    rcases hu.eq_or_lt with e|e
    · subst u
      have hw : w = 0 := by nlinarith
      subst w
      exact ⟨⟨0,0,1,0⟩,by norm_num [Quaternion.normSq_def'],by norm_num [planeHopf,axisI]⟩
    exact ⟨diskLift u w,disk_lift u w e (by nlinarith)⟩

#print axioms plane_range
#print axioms recover_S
#print axioms projected_iff_rh
end
end NativeWords
