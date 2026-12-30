/- GID: D5/S3/Quantum/Recovery/Projection/TwoLevelNarrowSector
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/TwoLevelNarrowSector
   mirror-E: none(waiver:two-level-narrow-sector-physical-moments)
   anchors: []
   utility: none
   digest: Finite narrow-sector projection implies the actual literal moment contraction. -/
import D5.S3.Quantum.Recovery.Projection.CollapsingSectorMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace D5.S3.Quantum.Recovery.Projection.TwoLevelNarrowSector
open D5.S3.Quantum.Recovery.Projection.CollapsingSectorMoments
open scoped BigOperators

/-- Actual selected atom in a narrow bisector chart. Its geometry is supplied
by the written two-level angular and cluster exclusion. -/
structure NarrowAtomBalance (a b d e : ℝ) where
  P : ℝ
  R : ℝ
  Q : ℝ
  S : ℝ
  x : ℝ
  y : ℝ
  V : ℝ
  W : ℝ
  hP : (499/500:ℝ)≤P
  hR : (499/500:ℝ)≤R
  hQ : -(1/30:ℝ)≤Q ∧ Q≤(1/30:ℝ)
  hS : -(1/30:ℝ)≤S ∧ S≤(1/30:ℝ)
  hx : -(1/40:ℝ)≤x ∧ x≤(1/40:ℝ)
  hy : -(1/40:ℝ)≤y ∧ y≤(1/40:ℝ)
  hV : (499/500:ℝ)≤V ∧ V≤(1001/1000:ℝ)
  hW : (499/500:ℝ)≤W ∧ W≤(1001/1000:ℝ)
  horizontal : P*a+R*b+x*d+y*e=0
  vertical : -Q*a+S*b+V*d-W*e=0

/-- Eliminating the other middle coefficient gives the SUM of endpoints
bounded by one chosen middle; no limiting weights or price assumptions. -/
theorem narrow_atom_endpoint_sum {a b d e : ℝ} (q : NarrowAtomBalance a b d e)
    (ha : 0≤a) (hb : 0≤b) (hd : 0≤d) : a+b≤(1/19:ℝ)*d := by
  have hw0 : 0≤q.W := by linarith [q.hW.1]
  have hv0 : 0≤q.V := by linarith [q.hV.1]
  have hwp := mul_le_mul q.hW.1 q.hP (by norm_num : 0≤(499/500:ℝ)) hw0
  have hwr := mul_le_mul q.hW.1 q.hR (by norm_num : 0≤(499/500:ℝ)) hw0
  have hyabs : |q.y|≤(1/40:ℝ) := abs_le.mpr q.hy
  have hQabs : |q.Q|≤(1/30:ℝ) := abs_le.mpr q.hQ
  have hSabs : |q.S|≤(1/30:ℝ) := abs_le.mpr q.hS
  have hyqabs : |q.y*q.Q|≤(1/40:ℝ)*(1/30) := by
    rw [abs_mul]
    exact mul_le_mul hyabs hQabs (abs_nonneg _) (by norm_num)
  have hysabs : |q.y*q.S|≤(1/40:ℝ)*(1/30) := by
    rw [abs_mul]
    exact mul_le_mul hyabs hSabs (abs_nonneg _) (by norm_num)
  have hyq := (abs_le.mp hyqabs).2
  have hys := (abs_le.mp hysabs).1
  have hleft1 : (24/25:ℝ)≤q.W*q.P-q.y*q.Q := by
    norm_num at hwp hyq
    linarith only [hwp,hyq]
  have hleft2 : (24/25:ℝ)≤q.W*q.R+q.y*q.S := by
    norm_num at hwr hys
    linarith only [hwr,hys]
  have h1 := mul_le_mul_of_nonneg_right q.hx.1 hw0
  have h2 := mul_le_mul_of_nonneg_right q.hy.1 hv0
  have h3 := mul_le_mul_of_nonpos_left q.hW.2 (by norm_num : -(1/40:ℝ)≤0)
  have h4 := mul_le_mul_of_nonpos_left q.hV.2 (by norm_num : -(1/40:ℝ)≤0)
  have hright : -(q.W*q.x+q.y*q.V)≤(1001/20000:ℝ) := by
    norm_num at h3 h4
    linarith only [h1,h2,h3,h4]
  have hbal : (q.W*q.P-q.y*q.Q)*a+(q.W*q.R+q.y*q.S)*b =
      -(q.W*q.x+q.y*q.V)*d := by
    have h : q.W*(q.P*a+q.R*b+q.x*d+q.y*e)+
        q.y*(-q.Q*a+q.S*b+q.V*d-q.W*e)=0 := by
      rw [q.horizontal,q.vertical]
      ring
    nlinarith only [h]
  have hlow1 := mul_le_mul_of_nonneg_right hleft1 ha
  have hlow2 := mul_le_mul_of_nonneg_right hleft2 hb
  have hhigh := mul_le_mul_of_nonneg_right hright hd
  have hbound : (24/25:ℝ)*(a+b)≤(1001/20000:ℝ)*d := by
    nlinarith only [hlow1,hlow2,hhigh,hbal]
  nlinarith only [hbound,hd]

/-- Actual finite law sector contraction with geometric chart data, not
a postulated contraction. The selected target may vary with the atom. -/
theorem literal_narrow_sector_budget {I Ω : Type*} [Fintype Ω] [DecidableEq I]
    (t k : ℝ) (n pi : I → ℝ) (C : I → I → ℝ) (z : Ω → I → ℝ)
    (a b : I) (J : Finset I) (pick other : Ω → I)
    (qa : LawMomentRoute t k n pi z a b (C a b))
    (qib : ∀ i∈J, LawMomentRoute t k n pi z i b (C i b))
    (qai : ∀ i∈J, LawMomentRoute t k n pi z a i (C a i))
    (ht : 0<t) (hk : 0<k) (hna : 0<n a) (hpb : 0<pi b)
    (hC : t<C a b) (hW : pi b/n b≤pi a/n a)
    (hCi : ∀ i∈J, t<C i b ∧ t<C a i)
    (hWi : ∀ i∈J, pi b/n b≤pi i/n i ∧ pi i/n i≤pi a/n a)
    (hz : ∀ o i, 0≤z o i)
    (hn : ∀ i∈J, 0≤n i) (hpi : ∀ i∈J, 0≤pi i)
    (hAB : 1≤C a b)
    (hcap : ∀ i∈J, C i b≤(19/18:ℝ) ∧ C a i≤(19/18:ℝ))
    (hchart : ∀ o, 0<z o a*z o b → pick o∈J ∧
      Nonempty (NarrowAtomBalance (z o a) (z o b) (z o (pick o)) (z o (other o)))) :
    n a≤(1/18:ℝ)*(∑ i∈J,n i) ∧ pi b≤(1/18:ℝ)*(∑ i∈J,pi i) := by
  have hbound : ∀ o, 0<z o a*z o b → pick o∈J ∧
      z o a+z o b≤(1/19:ℝ)*z o (pick o) := by
    intro o ho
    obtain ⟨hi,⟨ch⟩⟩ := hchart o ho
    exact ⟨hi,narrow_atom_endpoint_sum ch (hz o a) (hz o b) (hz o (pick o))⟩
  obtain ⟨hnc,hpc⟩ := literal_sector_budget t k (1/19) n pi C z a b J pick
    qa qib qai ht hk hna hpb (by norm_num) hC hW hCi hWi hz hbound
  have hns : (∑ i∈J,n i*C i b)≤(19/18:ℝ)*(∑ i∈J,n i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      rw [mul_comm (19/18:ℝ)]
      exact mul_le_mul_of_nonneg_left (hcap i hi).1 (hn i hi)
  have hps : (∑ i∈J,pi i*C a i)≤(19/18:ℝ)*(∑ i∈J,pi i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      rw [mul_comm (19/18:ℝ)]
      exact mul_le_mul_of_nonneg_left (hcap i hi).2 (hpi i hi)
  have hna' := mul_le_mul_of_nonneg_left hAB hna.le
  have hpb' := mul_le_mul_of_nonneg_left hAB hpb.le
  constructor
  · nlinarith only [hnc,hns,hna']
  · nlinarith only [hpc,hps,hpb']

end D5.S3.Quantum.Recovery.Projection.TwoLevelNarrowSector
