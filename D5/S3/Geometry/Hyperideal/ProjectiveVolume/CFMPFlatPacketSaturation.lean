/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatPacketSaturation
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatPacketSaturation
   mirror-E: none(waiver:actual-opposite-owner-saturation)
   anchors: []
   utility: none
   digest: Finite exact saturation exclusion for actual same-owner flat opposite pairs with a strict full-turn allocation. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPGlobalAngleSupport
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPFlatPacketSaturation

variable {T E : Type*} [Fintype T] [Fintype E]

abbrev Occ (T : Type*) := T × Fin 6

def ownerMass (p : Occ T → E) (a : Occ T → ℝ) (e : E) : ℝ := by
  classical
  exact ∑ o, if p o=e then a o else 0

omit [Fintype E] in
private theorem sum_masses (p : Occ T → E) (a : Occ T → ℝ) (A : Finset E) :
    (∑ e ∈ A, ownerMass p a e) = ∑ o, if p o ∈ A then a o else 0 := by
  classical
  simp only [ownerMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  simp [Finset.sum_ite_eq]

private theorem sum_cells (a : Occ T → ℝ) (F : Finset T) :
    (∑ o : Occ T, if o.1∈F then a o else 0) = ∑ t∈F, ∑ j : Fin 6, a (t,j) := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    (∑ t, ∑ j : Fin 6, if (t,j).1∈F then a (t,j) else 0) =
        ∑ t, if t∈F then (∑ j : Fin 6, a (t,j)) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t∈F <;> simp [ht]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

private theorem sum_three_le {O : Type*} [Fintype O] (w : O → ℝ)
    (hn : ∀ o, 0≤w o) {x y z : O} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    w x+w y+w z ≤ ∑ o, w o := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({x,y,z} : Finset O) ⊆ Finset.univ by simp) (fun i _ _ => hn i)
  simpa [hxy,hxz,hyz,add_assoc] using h

omit [Fintype E] in
/-- A unit-angle pair on the same owner saturates that owner's full turn.
All incidences of that owner lie in flat cells. -/
private theorem saturated_star (p : Occ T → E) (a : Occ T → ℝ) (F : Finset T)
    (hn : ∀ o, 0≤a o) (hm : ∀ e, ownerMass p a e=2)
    (hpos : ∀ t, t∉F → ∀ j : Fin 6, 0<a (t,j))
    {t : T} {u v : Fin 6} (ht : t∈F) (huv : u≠v)
    (hpuv : p (t,u)=p (t,v)) (hu : a (t,u)=1) (hv : a (t,v)=1)
    (o : Occ T) (ho : p o=p (t,u)) : o.1∈F := by
  classical
  by_contra hnot
  let w : Occ T → ℝ := fun x => if p x=p (t,u) then a x else 0
  have hn' : ∀ x, 0≤w x := by intro x; unfold w; split <;> simp [hn]
  have hxy : (t,u) ≠ (t,v) := by intro h; exact huv (congrArg Prod.snd h)
  have hxz : (t,u) ≠ o := by intro h; exact hnot (congrArg Prod.fst h ▸ ht)
  have hyz : (t,v) ≠ o := by intro h; exact hnot (congrArg Prod.fst h ▸ ht)
  have hs := sum_three_le w hn' hxy hxz hyz
  have hsum : ∑ o, w o = 2 := hm (p (t,u))
  rw [hsum] at hs
  have h1 : w (t,u)=1 := by simp [w,hu]
  have h2 : w (t,v)=1 := by simp [w,← hpuv,hv]
  have h3 : 0<w o := by simp [w,ho,hpos o.1 hnot o.2]
  linarith

/-- Exact no-flat certificate for any finite owner-incidence system. Every
flat cell has a single same-owner opposite pair carrying unit angles; all
other angles there are zero. A second strict allocation with the same full
turn precludes every such flat cell, without any degree hypothesis. -/
theorem paired_flat_impossible
    (p : Occ T → E) (a b : Occ T → ℝ) (F : Finset T)
    (hn : ∀ o, 0≤a o) (hm : ∀ e, ownerMass p a e=2)
    (hpos : ∀ t, t∉F → ∀ j : Fin 6, 0<a (t,j))
    (hflat : ∀ t∈F, ∃ u v : Fin 6, u≠v ∧ p (t,u)=p (t,v) ∧
      ∀ j : Fin 6, a (t,j) = if j=u ∨ j=v then 1 else 0)
    (hb : ∀ o, 0≤b o) (hbm : ∀ e, ownerMass p b e=2)
    (hstrict : ∀ t, (∑ j : Fin 6, b (t,j)) < 2) : F=∅ := by
  classical
  let A : Finset E := Finset.univ.filter (fun e => ∃ t∈F, ∃ j : Fin 6, p (t,j)=e ∧ a (t,j)=1)
  have hA : ∀ o : Occ T, p o∈A → o.1∈F := by
    intro o ho
    have hh : ∃ t∈F, ∃ j : Fin 6, p (t,j)=p o ∧ a (t,j)=1 := by simpa [A] using ho
    obtain ⟨t,ht,j,hj,hja⟩ := hh
    obtain ⟨u,v,huv,hpuv,hval⟩ := hflat t ht
    have hj' : j=u ∨ j=v := by
      by_contra hno
      rw [hval j,ite_eq_right hno] at hja
      norm_num at hja
    have hu : a (t,u)=1 := by simp [hval]
    have hv : a (t,v)=1 := by simp [hval]
    have heq : p o=p (t,u) := by rcases hj' with rfl|rfl <;> aesop
    exact saturated_star p a F hn hm hpos ht huv hpuv hu hv o heq
  have hzero : ∀ o : Occ T, o.1∈F → p o∉A → a o=0 := by
    rintro ⟨t,j⟩ ht hnot
    obtain ⟨u,v,huv,hpuv,hval⟩ := hflat t ht
    by_cases hj : j=u ∨ j=v
    · have ha : a (t,j)=1 := by simp [hval,hj]
      exact False.elim (hnot (by simp [A]; exact ⟨t,ht,j,rfl,ha⟩))
    · simp [hval,hj]
  have hsum : (∑ e∈A, ownerMass p a e) = ∑ t∈F, ∑ j : Fin 6, a (t,j) := by
    rw [sum_masses, ← sum_cells]
    apply Finset.sum_congr rfl
    intro o _
    by_cases h1 : p o∈A
    · simp [h1,hA o h1]
    · by_cases h2 : o.1∈F
      · simp [h1,h2,hzero o h2 h1]
      · simp [h1,h2]
  have hrow : ∀ t∈F, (∑ j : Fin 6, a (t,j)) = 2 := by
    intro t ht
    obtain ⟨u,v,huv,hpuv,hval⟩ := hflat t ht
    rw [Fin.sum_univ_six]
    fin_cases u <;> fin_cases v <;> (try contradiction) <;> norm_num [hval]
  have hcard : (A.card : ℝ)=(F.card : ℝ) := by
    simp only [hm, Finset.sum_const,nsmul_eq_mul] at hsum
    rw [Finset.sum_congr rfl hrow] at hsum
    simp only [Finset.sum_const,nsmul_eq_mul] at hsum
    linarith
  have hble : (∑ e∈A, ownerMass p b e) ≤ ∑ t∈F, ∑ j : Fin 6, b (t,j) := by
    rw [sum_masses,← sum_cells]
    apply Finset.sum_le_sum
    intro o _
    by_cases h1 : p o∈A
    · simp [h1,hA o h1]
    · by_cases h2 : o.1∈F <;> simp [h1,h2,hb o]
  by_contra hne
  have hne' : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hlt : (∑ t∈F, ∑ j : Fin 6, b (t,j)) < ∑ t∈F, (2:ℝ) := by
    exact Finset.sum_lt_sum_of_nonempty hne' (fun t _ => hstrict t)
  simp only [hbm,Finset.sum_const,nsmul_eq_mul] at hble hlt
  linarith


/-- The exact finite counting inequality when split-owner flat pairs occur.
The hypotheses are the two unit slots per flat cell, the occupied slots of
saturated and unsaturated owners, and at most two unsaturated unit slots
per split cell. -/
theorem split_flat_leakage (d f g s t : ℝ)
    (hd : 6≤d)
    (hu : 2*f=2*t+s) (hc : d*t+s≤6*f)
    (hs : s≤2*g) :
    (d-6)*f≤(d-2)*g := by
  have h1 : d*f-d*s/2=d*t := by linear_combination d*hu / 2
  have h2 : 0≤d/2-1 := by linarith
  have h3 := mul_le_mul_of_nonneg_left hs h2
  nlinarith only [h1,hc,h3]



open D5.S3.Geometry.Hyperideal.ActualCornerTransport
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPGlobalAngleSupport

/-- The literal paired-cell interface uses the existing packet table and
sums every quotient-edge occurrence, with no assumption that the owners are
distinct inside a cell. -/
theorem actual_paired_flat_impossible {T : Type*} [Fintype T]
    (q : Pairing T) [Fintype (GlobalEdge q)]
    (a b : Occurrence T → ℝ) (F : Finset T)
    (hn : ∀ o, 0≤a o) (hm : ∀ e, M q a e=2)
    (hpos : ∀ t, t∉F → ∀ j : Fin 6, 0<a (t,j))
    (hpair : ∀ t, P q (t,0)=P q (t,3) ∧ P q (t,1)=P q (t,4) ∧
      P q (t,2)=P q (t,5))
    (hflat : ∀ t∈F, ∃ i : Fin 3, ∀ j : Fin 6,
      a (t,j) = packet (⟨i.val+7,by omega⟩ : Fin 14) j)
    (hb : ∀ o, 0≤b o) (hbm : ∀ e, M q b e=2)
    (hstrict : ∀ c : Corner T, Q b c<1) : F=∅ := by
  classical
  have mass_eq (c : Occurrence T → ℝ) (e : GlobalEdge q) :
      ownerMass (P q) c e = M q c e := by
    unfold ownerMass M
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : P q o=e <;> simp [h]
  apply paired_flat_impossible (P q) a b F hn
  · intro e
    rw [mass_eq]
    exact hm e
  · exact hpos
  · intro t ht
    obtain ⟨i,hi⟩ := hflat t ht
    fin_cases i
    · refine ⟨0,3,by decide,(hpair t).1,?_⟩
      intro j
      rw [hi]
      fin_cases j <;> norm_num [packet]
    · refine ⟨1,4,by decide,(hpair t).2.1,?_⟩
      intro j
      rw [hi]
      fin_cases j <;> norm_num [packet]
    · refine ⟨2,5,by decide,(hpair t).2.2,?_⟩
      intro j
      rw [hi]
      fin_cases j <;> norm_num [packet]
  · exact hb
  · intro e
    rw [mass_eq]
    exact hbm e
  · intro t
    have h0 := hstrict (t,0)
    have h1 := hstrict (t,1)
    have h2 := hstrict (t,2)
    have h3 := hstrict (t,3)
    norm_num [Q,endpoints,Fin.sum_univ_six] at h0 h1 h2 h3 ⊢
    linarith


end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPFlatPacketSaturation
