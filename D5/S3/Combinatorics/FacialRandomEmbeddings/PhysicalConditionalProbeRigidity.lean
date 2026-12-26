/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalConditionalProbeRigidity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/PhysicalConditionalProbeRigidity
   mirror-E: none(waiver:actual-fixed-excess-probe-rigidity)
   anchors: []
   utility: none
   digest: Exact zero squared-moment rigidity of category-count probes on the full interior physical feasible histogram. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.ReversePhysicalMarkShift

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalConditionalProbeRigidity
open MarkObservationRank PhysicalMarkCountShift ReversePhysicalMarkShift
noncomputable section
set_option autoImplicit false

/-- The actual additive category-count probe on the protected reverse
histogram: coefficients are the original excess-zero, one, two and
five label values. -/
def categoryProbe (n δ : ℕ) (u0 u1 u2 u5 : ℚ) (p : ℕ×ℕ) : ℚ :=
  u5*p.1+u2*p.2+u1*ones δ p+u0*zeros n δ p

private theorem count_linear_rigid (u0 u1 u2 u5 : ℚ) (n δ : ℕ) (t : ℚ)
    (hn : 4≤n) (hd : 5≤δ) (hD : δ+12≤5*n)
    (h : ∀ c b a z : ℕ, c+b+a+z=n → 5*c+2*b+a=δ →
      u5*c+u2*b+u1*a+u0*z=t) :
    u2=2*u1-u0 ∧ u5=5*u1-4*u0 := by
  induction n using Nat.strong_induction_on generalizing δ t with
  | h n ih =>
    by_cases hlarge : 10≤δ
    · apply ih (n-1) (by omega) (δ-5) (t-u5) (by omega) (by omega) (by omega)
      intro c b a z hs he
      have hh:=h (c+1) b a z (by omega) (by omega)
      push_cast at hh
      linarith
    · by_cases hdef : δ+17≤5*n
      · apply ih (n-1) (by omega) δ (t-u0) (by omega) hd (by omega)
        intro c b a z hs he
        have hh:=h c b a (z+1) (by omega) he
        push_cast at hh
        linarith
      · by_cases h9 : δ=9
        · have hn5 : n=5 := by omega
          subst δ
          subst n
          have h1:=h 0 4 1 0 (by decide) (by decide)
          have h2:=h 1 1 2 1 (by decide) (by decide)
          have h3:=h 1 2 0 2 (by decide) (by decide)
          norm_num at h1 h2 h3
          constructor <;> linarith
        · have hn4 : n=4 := by omega
          subst n
          have hh : δ=5 ∨ δ=6 ∨ δ=7 ∨ δ=8 := by omega
          rcases hh with hδ|hδ|hδ|hδ <;> subst δ
          · have h1:=h 0 2 1 1 (by decide) (by decide)
            have h2:=h 0 1 3 0 (by decide) (by decide)
            have h3:=h 1 0 0 3 (by decide) (by decide)
            norm_num at h1 h2 h3
            constructor <;> linarith
          · have h1:=h 0 2 2 0 (by decide) (by decide)
            have h2:=h 0 3 0 1 (by decide) (by decide)
            have h3:=h 1 0 1 2 (by decide) (by decide)
            norm_num at h1 h2 h3
            constructor <;> linarith
          · have h1:=h 0 3 1 0 (by decide) (by decide)
            have h2:=h 1 0 2 1 (by decide) (by decide)
            have h3:=h 1 1 0 2 (by decide) (by decide)
            norm_num at h1 h2 h3
            constructor <;> linarith
          · have h1:=h 0 4 0 0 (by decide) (by decide)
            have h2:=h 1 0 3 0 (by decide) (by decide)
            have h3:=h 1 1 1 1 (by decide) (by decide)
            norm_num at h1 h2 h3
            constructor <;> linarith

private theorem hist_weight_pos (n δ : ℕ) (p : ℕ×ℕ) (hp : p∈reverseHist n δ) :
    0<histMass n δ p := by
  unfold histMass
  rw [countMass_factorial n p.1 p.2 (ones δ p) (zeros n δ p) (reverse_balance n δ p hp).1]
  positivity

private theorem probe_affine (n δ : ℕ) (u0 u1 u2 u5 : ℚ)
    (h2 : u2=2*u1-u0) (h5 : u5=5*u1-4*u0)
    (p : ℕ×ℕ) (hp : p∈reverseHist n δ) :
    categoryProbe n δ u0 u1 u2 u5 p=(n:ℚ)*u0+δ*(u1-u0) := by
  have hs : (p.1:ℚ)+p.2+ones δ p+zeros n δ p=n := by
    exact_mod_cast (reverse_balance n δ p hp).1
  have he : 5*(p.1:ℚ)+2*p.2+ones δ p=δ := by
    exact_mod_cast (reverse_balance n δ p hp).2
  unfold categoryProbe
  rw [h2,h5]
  calc
    _ = ((p.1:ℚ)+p.2+ones δ p+zeros n δ p)*u0+
        (5*(p.1:ℚ)+2*p.2+ones δ p)*(u1-u0) := by ring
    _ = _ := by rw [hs,he]

private theorem probe_constant_moment (n δ : ℕ) (u0 u1 u2 u5 t : ℚ)
    (hZ : 0<totalCoeff n δ) (h2 : u2=2*u1-u0) (h5 : u5=5*u1-4*u0) :
    reverseMoment n δ (fun p=>(categoryProbe n δ u0 u1 u2 u5 p-t)^2) =
      ((n:ℚ)*u0+δ*(u1-u0)-t)^2 := by
  let V := ((n:ℚ)*u0+δ*(u1-u0)-t)^2
  have he : (∑ p∈reverseHist n δ, histMass n δ p*(categoryProbe n δ u0 u1 u2 u5 p-t)^2) =
      (∑ p∈reverseHist n δ,histMass n δ p*1)*V := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [probe_affine n δ u0 u1 u2 u5 h2 h5 p hp,mul_one]
  unfold reverseMoment
  rw [he]
  calc
    ((∑ p∈reverseHist n δ,histMass n δ p*1)*V)/(totalCoeff n δ:ℚ) =
        V*((∑ p∈reverseHist n δ,histMass n δ p*1)/(totalCoeff n δ:ℚ)) := by ring
    _=V := by
      change V*reverseMoment n δ (fun _=>1)=V
      rw [actual_reverse_hist_normalized n δ hZ,mul_one]

/-- A category-count probe with zero actual fixed-excess squared
moment on the full interior histogram must be affine in the literal
excess, and conversely. Thus the count experiment has no further
additive conservation law in this phase. The argument uses the
protected exact physical count masses and five finite seed rows,
extended by literal zero/five additions; no independent-site model
or asymptotic covariance assumption is involved. -/
theorem actual_zero_probe_moment_iff (n δ : ℕ) (u0 u1 u2 u5 t : ℚ)
    (hn : 4≤n) (hd : 5≤δ) (hD : δ+12≤5*n) (hZ : 0<totalCoeff n δ) :
    reverseMoment n δ (fun p=>(categoryProbe n δ u0 u1 u2 u5 p-t)^2)=0 ↔
      u2=2*u1-u0 ∧ u5=5*u1-4*u0 ∧ t=(n:ℚ)*u0+δ*(u1-u0) := by
  constructor
  · intro hm
    have hsum : (∑ p∈reverseHist n δ,histMass n δ p*(categoryProbe n δ u0 u1 u2 u5 p-t)^2)=0 := by
      unfold reverseMoment at hm
      exact (div_eq_zero_iff.mp hm).resolve_right (by exact_mod_cast hZ.ne')
    have hterm (p : ℕ×ℕ) (hp : p∈reverseHist n δ) :
        categoryProbe n δ u0 u1 u2 u5 p=t := by
      have hnon (q : ℕ×ℕ) (hq : q∈reverseHist n δ) :
          0≤histMass n δ q*(categoryProbe n δ u0 u1 u2 u5 q-t)^2 :=
        mul_nonneg (hist_weight_pos n δ q hq).le (sq_nonneg _)
      have hle := Finset.single_le_sum (f:=fun q : ℕ×ℕ =>
          histMass n δ q*(categoryProbe n δ u0 u1 u2 u5 q-t)^2) hnon hp
      rw [hsum] at hle
      have hz := le_antisymm hle (hnon p hp)
      have hs := (mul_eq_zero.mp hz).resolve_left (ne_of_gt (hist_weight_pos n δ p hp))
      exact sub_eq_zero.mp (by simpa [pow_two] using hs)
    have hraw (c b a z : ℕ) (hs : c+b+a+z=n) (he : 5*c+2*b+a=δ) :
        u5*c+u2*b+u1*a+u0*z=t := by
      have ha : ones δ (c,b)=a := by unfold ones; simp only [Prod.fst,Prod.snd]; omega
      have hz : zeros n δ (c,b)=z := by unfold zeros; rw [ha]; simp only [Prod.fst,Prod.snd]; omega
      have hp : (c,b)∈reverseHist n δ :=
        (mem_reverseHist n δ (c,b)).mpr ⟨by simp only [Prod.fst,Prod.snd]; omega,by rw [ha]; simp only [Prod.fst,Prod.snd]; omega⟩
      simpa [categoryProbe,ha,hz] using hterm (c,b) hp
    obtain ⟨h2,h5⟩:=count_linear_rigid u0 u1 u2 u5 n δ t hn hd hD hraw
    have hsq:=probe_constant_moment n δ u0 u1 u2 u5 t hZ h2 h5
    rw [hm] at hsq
    have hz : (n:ℚ)*u0+δ*(u1-u0)-t=0 := by simpa [pow_two] using hsq.symm
    exact ⟨h2,h5,(sub_eq_zero.mp hz).symm⟩
  · rintro ⟨h2,h5,ht⟩
    rw [probe_constant_moment n δ u0 u1 u2 u5 t hZ h2 h5,ht,sub_self]
    norm_num

end
end D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalConditionalProbeRigidity
