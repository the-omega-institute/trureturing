/- GID: D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport
   mirror-E: none(waiver:incidence-reference-transport)
   anchors: []
   utility: none
   digest: Exact finite incidence gain transport and local reference-dimension fidelity certificate. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace IncidenceReferenceTransport
noncomputable section
variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]

def adjacent (inc : J → I → Prop) (a b : J) : Prop :=
  ∃ i, inc a i ∧ inc b i

def delta (a j : J) : ℝ := if a=j then 1 else 0

def Transport (inc : J → I → Prop) (H : J → ℝ) (T : J → I → ℝ) : Prop :=
  (∀ j i, ¬inc j i → T j i=0) ∧
  (∀ i, ∑ j, T j i=0) ∧
  (∀ j, ∑ i, T j i=H j)

theorem delta_sum (a : J) : ∑ j, delta a j=1 := by
  classical
  simp [delta]

theorem edge_transport (inc : J → I → Prop) (a b : J) (hab : adjacent inc a b) :
    ∃ T, Transport inc (fun j => delta b j-delta a j) T := by
  classical
  obtain ⟨i,hai,hbi⟩:=hab
  let T : J → I → ℝ := fun j c => if c=i then delta b j-delta a j else 0
  refine ⟨T,?_,?_,?_⟩
  · intro j c h
    by_cases hc : c=i
    · subst c
      have hja : a≠j := by intro hj; subst j; exact h hai
      have hjb : b≠j := by intro hj; subst j; exact h hbi
      simp [T,delta,hja,hjb]
    · simp [T,hc]
  · intro c
    by_cases hc : c=i
    · subst c
      simp only [T,ite_eq_left rfl]
      rw [Finset.sum_sub_distrib,delta_sum,delta_sum,sub_self]
    · simp [T,hc]
  · intro j
    simp [T]

theorem path_transport (inc : J → I → Prop) (a b : J)
    (hab : Relation.ReflTransGen (adjacent inc) a b) :
    ∃ T, Transport inc (fun j => delta b j-delta a j) T := by
  induction hab with
  | refl =>
      exact ⟨fun _ _ => 0, by simp [Transport]⟩
  | tail _ hb ih =>
      obtain ⟨T,hT⟩:=ih
      obtain ⟨U,hU⟩:=edge_transport inc _ _ hb
      refine ⟨fun j i => T j i+U j i,?_,?_,?_⟩
      · intro j i h
        change T j i+U j i=0
        rw [hT.1 j i h,hU.1 j i h,add_zero]
      · intro i
        rw [Finset.sum_add_distrib,hT.2.1,hU.2.1,add_zero]
      · intro j
        rw [Finset.sum_add_distrib,hT.2.2,hU.2.2]
        ring

/-- Every zero-sum row gain on a connected incidence graph is a
column-budget preserving perturbation supported on its actual incidences. -/
theorem connected_transport (inc : J → I → Prop) (a : J)
    (hconn : ∀ b, Relation.ReflTransGen (adjacent inc) a b)
    (H : J → ℝ) (hH : ∑ j, H j=0) :
    ∃ T, Transport inc H T := by
  classical
  choose T hT using fun b => path_transport inc a b (hconn b)
  let U : J → I → ℝ := fun j i => ∑ b, H b*T b j i
  refine ⟨U,?_,?_,?_⟩
  · intro j i h
    simp [U,fun b => (hT b).1 j i h]
  · intro i
    unfold U
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum,fun b => (hT b).2.1 i,mul_zero,Finset.sum_const_zero]
  · intro j
    unfold U
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum,fun b => (hT b).2.2 j,mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,hH,zero_mul,sub_zero]
    simp [delta]

/-- A positive seed can be redistributed into any positive weighted row
profile of total one, with exact source budget conservation and no new
nonincidence entries. -/
theorem weighted_gain_transport (inc : J → I → Prop) (a : J)
    (hconn : ∀ b, Relation.ReflTransGen (adjacent inc) a b)
    (w : I → ℝ) (hw : ∀ i,0<w i)
    (u : J → ℝ) (_hu : ∀ j,0<u j) (hs : ∑ j,u j=1)
    (g : ℝ) (_hg : 0<g) :
    ∃ T : J → I → ℝ,
      (∀ j i, ¬inc j i → T j i=0) ∧
      (∀ i, ∑ j,T j i=0) ∧
      (∀ j, g*delta a j+∑ i,w i*T j i=g*u j) := by
  let H : J → ℝ := fun j => g*u j-g*delta a j
  have hH : ∑ j,H j=0 := by
    unfold H
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,hs,delta_sum,sub_self]
  obtain ⟨V,hV⟩:=connected_transport inc a hconn H hH
  let T : J → I → ℝ := fun j i => V j i/w i
  refine ⟨T,?_,?_,?_⟩
  · intro j i h
    simp [T,hV.1 j i h]
  · intro i
    unfold T
    simp only [div_eq_mul_inv]
    rw [←Finset.sum_mul,hV.2.1,zero_mul]
  · intro j
    have he (i : I) : w i*T j i=V j i := by
      unfold T
      field_simp [(hw i).ne']
    simp only [he,hV.2.2,H]
    ring
/-- The transported seed has strictly positive gain on every row, with
each source budget unchanged, so no row is sacrificed. -/
theorem strict_weighted_gain (inc : J → I → Prop) (a : J)
    (hconn : ∀ b, Relation.ReflTransGen (adjacent inc) a b)
    (w : I → ℝ) (hw : ∀ i,0<w i)
    (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j=1)
    (g : ℝ) (hg : 0<g) :
    ∃ T : J → I → ℝ,
      (∀ j i, ¬inc j i → T j i=0) ∧
      (∀ i, ∑ j,T j i=0) ∧
      (∀ j, 0<g*delta a j+∑ i,w i*T j i) := by
  obtain ⟨T,hsupp,hcol,hrow⟩:=weighted_gain_transport inc a hconn w hw u hu hs g hg
  exact ⟨T,hsupp,hcol,fun j => by rw [hrow]; exact mul_pos hg (hu j)⟩

omit [DecidableEq J] [DecidableEq I] in
/-- Finite supported signed gain transport admits a common positive
step preserving every nonnegative canonical route and its budget. -/
theorem budget_safe_step (inc : J → I → Prop)
    (a T : J → I → ℝ)
    (ha : ∀ j i,0≤a j i) (hpos : ∀ j i,inc j i → 0<a j i)
    (hsupp : ∀ j i,¬inc j i → T j i=0)
    (hcol : ∀ i,∑ j,T j i=0) :
    ∃ ε : ℝ, 0<ε ∧
      (∀ j i,0≤a j i+ε*T j i) ∧
      (∀ i,∑ j,(a j i+ε*T j i)=∑ j,a j i) := by
  classical
  let B : ℝ := 1+∑ j,∑ i, |T j i|/a j i
  have hn (j : J) (i : I) : 0≤|T j i|/a j i :=
    div_nonneg (abs_nonneg _) (ha j i)
  have hb : 0<B := by
    unfold B
    have hsum : 0≤∑ j,∑ i,|T j i|/a j i :=
      Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => hn j i))
    linarith
  refine ⟨1/B,by positivity,?_,?_⟩
  · intro j i
    by_cases hij : inc j i
    · have hi := Finset.single_le_sum (f:=fun c => |T j c|/a j c) (fun c _ => hn j c) (Finset.mem_univ i)
      have hj := Finset.single_le_sum (f:=fun d => ∑ c,|T d c|/a d c)
        (fun d _ => Finset.sum_nonneg (fun c _ => hn d c)) (Finset.mem_univ j)
      have hle : |T j i|/a j i≤B := by unfold B; linarith
      have hle' := (div_le_iff₀ (hpos j i hij)).1 hle
      have hle'' : |T j i|/B≤a j i := (div_le_iff₀ hb).2 (by nlinarith only [hle'])
      have hneg := neg_abs_le (T j i)
      have h := mul_le_mul_of_nonneg_left hneg (show 0≤1/B by positivity)
      have hEq : (1/B)*(-|T j i|) = -(|T j i|/B) := by ring
      rw [hEq] at h
      linarith
    · simp [hsupp j i hij,ha j i]
  · intro i
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hcol,mul_zero,add_zero]

omit [Fintype J] [Fintype I] [DecidableEq J] in
/-- A reference dimension controls the weighted overlap exactly through
the local incidence contrast; unmatched routes contribute zero. -/
theorem local_coefficient (inc : J → I → Prop) (v : I → ℝ)
    (hv : ∀ i,0<v i) (k : ℝ) (hk : 0<k)
    (hlocal : ∀ j i l,inc j i → inc j l → v l≤k*v i)
    (j : J) (i l : I) (hji : inc j i) (hjl : inc j l) :
    v i*v l*(if i=l then 1 else 1/k)≤(v i)^2 := by
  by_cases h : i=l
  · subst l
    simp [pow_two]
  · rw [ite_eq_right h]
    have hh := mul_le_mul_of_nonneg_left (hlocal j i l hji hjl) (hv i).le
    rw [one_div,←div_eq_mul_inv,div_le_iff₀ hk]
    nlinarith only [hh]

omit [DecidableEq J] in
theorem local_fidelity_bound (inc : J → I → Prop) [∀ j i, Decidable (inc j i)] (v : I → ℝ)
    (hv : ∀ i,0<v i) (k : ℝ) (hk : 0<k)
    (hlocal : ∀ j i l,inc j i → inc j l → v l≤k*v i)
    (r : I → J → I → ℝ) (hr : ∀ i j l,0≤r i j l)
    (hn : ∀ i,∑ j,∑ l,r i j l=1) (hunit : ∑ i,(v i)^2=1) :
    (∑ i,∑ j,∑ l,(if inc j i ∧ inc j l then
      v i*v l*(if i=l then 1 else 1/k)*r i j l else 0))≤1 := by
  have hh : ∀ i j l, (if inc j i ∧ inc j l then
      v i*v l*(if i=l then 1 else 1/k)*r i j l else 0)≤(v i)^2*r i j l := by
    intro i j l
    by_cases h : inc j i ∧ inc j l
    · rw [ite_eq_left h]
      exact mul_le_mul_of_nonneg_right (local_coefficient inc v hv k hk hlocal j i l h.1 h.2) (hr i j l)
    · rw [ite_eq_right h]
      positivity [hr i j l]
  calc
    _ ≤ ∑ i,∑ j,∑ l,(v i)^2*r i j l := Finset.sum_le_sum
      (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun l _ => hh i j l)))
    _ = 1 := by simp only [←Finset.mul_sum,hn,mul_one,hunit]

/-- The concrete three-column path eigenvector gives a strict gap
between local and global reference ratios. -/
theorem three_column_contrast :
    let x:=Real.sqrt 3
    0<2-x ∧ 2-x<x-1 ∧ x-1<1 ∧
    3+(x-1)=2+x ∧
    1+2*(x-1)+(2-x)=(2+x)*(x-1) ∧
    (x-1)+(2-x)=(2+x)*(2-x) ∧
    1/(x-1)=(x+1)/2 ∧ (x-1)/(2-x)=1+x ∧
    1/(2-x)=2+x ∧ 2<1+x ∧ 1+x<3 ∧ 3<2+x := by
  let x:=Real.sqrt 3
  have hx : 0≤x := Real.sqrt_nonneg _
  have hx2 : x^2=3 := Real.sq_sqrt (by norm_num)
  have h1 : 1<x := by nlinarith
  have h15 : 3/2<x := by nlinarith
  have h2 : x<2 := by nlinarith
  change 0<2-x ∧ 2-x<x-1 ∧ x-1<1 ∧
    3+(x-1)=2+x ∧
    1+2*(x-1)+(2-x)=(2+x)*(x-1) ∧
    (x-1)+(2-x)=(2+x)*(2-x) ∧
    1/(x-1)=(x+1)/2 ∧ (x-1)/(2-x)=1+x ∧
    1/(2-x)=2+x ∧ 2<1+x ∧ 1+x<3 ∧ 3<2+x
  refine ⟨by linarith,by linarith,by linarith,by ring,by nlinarith,by nlinarith,?_,?_,?_,by linarith,by linarith,by linarith⟩
  · field_simp [show x-1≠0 by linarith]
    nlinarith
  · field_simp [show 2-x≠0 by linarith]
    nlinarith
  · field_simp [show 2-x≠0 by linarith]
    nlinarith

/-- The gain of a single cross-label route is the exact local
contrast excess multiplied by its positive source factor. -/
theorem cross_gain_factor (u k v : ℝ) (hk : k≠0) :
    u*v/k-u^2=(u/k)*(v-k*u) := by
  field_simp [hk]

/-- Missing the local reference threshold is exactly the assertion
that a positive-source cross route has strictly positive gain. -/
theorem cross_gain_positive_iff (u k v : ℝ) (hu : 0<u) (hk : 0<k) :
    0<u*v/k-u^2 ↔ k*u<v := by
  rw [cross_gain_factor u k v hk.ne']
  have h : 0<u/k := div_pos hu hk
  constructor
  · intro hg
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr hn))) hg
  · intro hc
    exact mul_pos h (sub_pos.mpr hc)

end
end IncidenceReferenceTransport
#print axioms IncidenceReferenceTransport.delta_sum
#print axioms IncidenceReferenceTransport.edge_transport
#print axioms IncidenceReferenceTransport.path_transport
#print axioms IncidenceReferenceTransport.connected_transport
#print axioms IncidenceReferenceTransport.weighted_gain_transport
#print axioms IncidenceReferenceTransport.strict_weighted_gain
#print axioms IncidenceReferenceTransport.budget_safe_step
#print axioms IncidenceReferenceTransport.local_coefficient
#print axioms IncidenceReferenceTransport.local_fidelity_bound
#print axioms IncidenceReferenceTransport.three_column_contrast
#print axioms IncidenceReferenceTransport.cross_gain_factor
#print axioms IncidenceReferenceTransport.cross_gain_positive_iff
