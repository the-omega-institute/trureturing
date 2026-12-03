/- GID: D5/S3/TotalVariation/AffineClassIdentifiability
   generality: G
   mirror-B: D5/B/S3/TotalVariation/AffineClassIdentifiability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One class spanning the observation columns forces all identifiable class expectations to be constant on realized labels. -/
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Tactic

noncomputable section
open Finset
namespace D5.S3.TotalVariation.AffineClassIdentifiability

abbrev Weights (n : ℕ) := Fin n → ℝ
abbrev Columns (n d : ℕ) := Fin n → Fin d → ℝ

def law {n : ℕ} (w : Weights n) : Prop := (∀ i, 0≤w i) ∧ ∑ i,w i=1

def mean {n : ℕ} (w a : Weights n) : ℝ := ∑ i,w i*a i

def observe {n d : ℕ} (C : Columns n d) (w : Weights n) : Fin d → ℝ :=
  fun j => mean w fun i => C i j

/-- Agreement of the observed mixture determines the scalar expectation for all laws. -/
def identifiable {n d : ℕ} (C : Columns n d) (a : Weights n) : Prop :=
  ∀ w v, law w → law v → observe C w = observe C v → mean w a = mean v a

private theorem signed_zero {n d : ℕ} {C : Columns n d} {a : Weights n} (h : identifiable C a)
    {z : Weights n} (hz : ∑ i,z i=0) (ho : observe C z=0) : mean z a=0 := by
  let p i := max (z i) 0
  let q i := max (-z i) 0
  have diff (i) : p i - q i = z i := by dsimp [p,q]; grind
  let m := ∑ i,p i
  have hq : ∑ i,q i=m := by
    simp_rw [←diff] at hz
    rwa [sum_sub_distrib,sub_eq_zero,eq_comm] at hz
  have hp0 i : 0≤p i := le_max_right _ _
  have hq0 i : 0≤q i := le_max_right _ _
  by_cases hm : m=0
  · have allp := (sum_eq_zero_iff_of_nonneg (fun i (_ : i∈univ) => hp0 i)).mp hm
    have allq := (sum_eq_zero_iff_of_nonneg (fun i (_ : i∈univ) => hq0 i)).mp (hq.trans hm)
    exact sum_eq_zero fun i _ => by rw [←diff,allp i (mem_univ _),allq i (mem_univ _)]; simp
  have pos : 0<m := lt_of_le_of_ne (sum_nonneg fun i _ => hp0 i) (Ne.symm hm)
  have normalize (r : Weights n) (hn : ∀ i, 0≤r i) (hs : ∑ i,r i=m) :
      law (fun i => r i/m) :=
    ⟨fun i => div_nonneg (hn i) pos.le,by rw [←sum_div,hs,div_self hm]⟩
  have eq : observe C (fun i => p i/m)=observe C (fun i => q i/m) := by
    funext j
    have hj := congrFun ho j
    change ∑ i,z i*C i j=0 at hj
    simp_rw [←diff,sub_mul] at hj
    rw [sum_sub_distrib,sub_eq_zero] at hj
    simp only [observe,mean,div_mul_eq_mul_div,←sum_div,hj]
  have hi := h _ _ (normalize p hp0 rfl) (normalize q hq0 hq) eq
  simp only [mean,div_mul_eq_mul_div,←sum_div] at hi
  have raw := (div_left_inj' hm).mp hi
  simp only [mean,←diff,sub_mul,sum_sub_distrib,raw,sub_self]

private def point {n : ℕ} (i k : Fin n) : ℝ := if i=k then 1 else 0

/-- If the affine hull of one label contains every observed column, an identifiable
class function must agree with the spanning class at each realized hidden state. -/
theorem spanning_class {n d : ℕ} (C : Columns n d) (label : Fin n → ℕ) (r : ℕ)
    (spans : ∀ i, C i ∈ affineSpan ℝ (C '' {k | label k=r})) (f : ℕ → ℝ) :
    identifiable C (fun i => f (label i)) ↔ ∀ i, f (label i)=f r := by
  classical
  constructor
  · intro h i
    obtain ⟨s,w,hs,hw,repr⟩ := eq_affineCombination_of_mem_affineSpan_image (spans i)
    rw [affineCombination_eq_linear_combination _ _ _ hw] at repr
    let z k := point i k - if k∈s then w k else 0
    have mass : ∑ k,z k=0 := by
      simp [z,point,sum_sub_distrib,hw]
    have zeroObs : observe C z=0 := by
      funext j
      have coord := congrFun repr j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at coord
      simp [observe,mean,z,point,sub_mul,ite_mul,sum_sub_distrib,coord]
    have zero := signed_zero h mass zeroObs
    change ∑ k,z k * f (label k)=0 at zero
    simp [z,point,sub_mul,ite_mul,sum_sub_distrib] at zero
    have const : ∑ k∈s,w k*f (label k)=f r := by
      calc
        _ = ∑ k∈s,w k*f r := sum_congr rfl fun k hk => by rw [show label k=r from hs hk]
        _ = f r := by rw [←sum_mul,hw,one_mul]
    linarith
  · intro h w v hw hv _
    simp only [mean,h,←sum_mul,hw.2,hv.2]

/-- Weight carried by the indicated side of a partition. -/
def sideMass {n : ℕ} (s : Fin n → Bool) (w : Weights n) : ℝ :=
  ∑ i, if s i then w i else 0

/-- Worst absolute error in the true-side probability on these two populations. -/
def pairRisk {n d : ℕ} (C : Columns n d) (s : Fin n → Bool) (p q : Weights n)
    (decode : (Fin d → ℝ) → ℝ) : ℝ :=
  max |decode (observe C p)-sideMass s p| |decode (observe C q)-sideMass s q|

/-- A nonnegative balanced certificate with vanishing signed columns produces
two laws with opposite certain labels, identical observations, and minimax risk one half. -/
theorem signed_collision {n d : ℕ} (C : Columns n d) (s : Fin n → Bool) (w : Weights n)
    (hw : ∀ i, 0≤w i) (hp : 0 < sideMass s w)
    (hb : sideMass s w=sideMass (fun i => !(s i)) w)
    (hc : observe C (fun i => if s i then w i else -w i)=0) :
    ∃ p q : Weights n, law p ∧ law q ∧ observe C p=observe C q ∧
      sideMass s p=1 ∧ sideMass s q=0 ∧
      IsLeast (Set.range (pairRisk C s p q)) (1/2:ℝ) := by
  classical
  let m := sideMass s w
  let p i := (if s i then w i else 0)/m
  let q i := (if !(s i) then w i else 0)/m
  have hq : ∑ i,(if !(s i) then w i else 0)=m := hb.symm
  have hmass : ∑ i,(if s i then w i else 0)=m := rfl
  have mp : 0<m := hp
  have pos i : 0≤p i := by dsimp [p]; apply div_nonneg _ mp.le; split <;> simp_all
  have neg i : 0≤q i := by dsimp [q]; apply div_nonneg _ mp.le; split <;> simp_all
  have pm : ∑ i,p i=1 := by simp only [p,←sum_div,hmass,div_self mp.ne']
  have qm : ∑ i,q i=1 := by simp only [q,←sum_div,hq,div_self mp.ne']
  have obs : observe C p=observe C q := by
    funext j
    have h := congrFun hc j
    change ∑ i,(if s i then w i else -w i)*C i j=0 at h
    have split (i) : (if s i then w i else -w i) =
        (if s i then w i else 0)-(if !(s i) then w i else 0) := by cases s i <;> simp
    simp_rw [split,sub_mul] at h
    rw [sum_sub_distrib,sub_eq_zero] at h
    simp only [observe,mean,p,q,div_mul_eq_mul_div,←sum_div,h]
  have ps : sideMass s p=1 := by
    unfold sideMass
    convert pm using 1
    apply sum_congr rfl
    intro i _
    cases e : s i <;> simp [p,e]
  have qs : sideMass s q=0 := by
    apply sum_eq_zero
    intro i _
    cases e : s i <;> simp [q,e]
  refine ⟨p,q,⟨pos,pm⟩,⟨neg,qm⟩,obs,ps,qs,?_,?_⟩
  · refine ⟨fun _ => 1/2,?_⟩
    norm_num [pairRisk,ps,qs]
  · rintro _ ⟨decode,rfl⟩
    rw [pairRisk,ps,qs,obs,sub_zero]
    have tri := abs_sub_le (1:ℝ) (decode (observe C q)) 0
    rw [sub_zero,abs_one,abs_sub_comm (1:ℝ),sub_zero] at tri
    have h1 := le_max_left |decode (observe C q)-1| |decode (observe C q)|
    have h2 := le_max_right |decode (observe C q)-1| |decode (observe C q)|
    linarith

end D5.S3.TotalVariation.AffineClassIdentifiability
