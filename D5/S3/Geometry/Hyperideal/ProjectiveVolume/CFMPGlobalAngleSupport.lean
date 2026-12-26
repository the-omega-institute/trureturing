/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport
   mirror-E: none(waiver:literal-paired-angle-polytope)
   anchors: []
   utility: none
   digest: Exact tetrahedron fractional-angle support and global face-pairing owner-angle feasibility. -/

import D5.S3.Geometry.Hyperideal.ActualCornerTransport
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPGlobalAngleSupport
open D5.S3.Geometry.Hyperideal.ActualCornerTransport
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality (deg)

/-- A tetrahedron's closed angle body, normalized by the vertex angle cap.
The literal edge order is that of ActualCornerTransport.endpoints. -/
def localFeasible (x : Fin 6 → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧
  x 0+x 1+x 2 ≤ 1 ∧ x 0+x 4+x 5 ≤ 1 ∧
  x 1+x 3+x 5 ≤ 1 ∧ x 2+x 3+x 4 ≤ 1

/-- Exact finite support packets: zero, six unit edges, three disjoint
edge pairs and four half-weight triangular face cycles. -/
def packet : Fin 14 → Fin 6 → ℝ :=
  ![![0,0,0,0,0,0],
    ![1,0,0,0,0,0], ![0,1,0,0,0,0], ![0,0,1,0,0,0],
    ![0,0,0,1,0,0], ![0,0,0,0,1,0], ![0,0,0,0,0,1],
    ![1,0,0,1,0,0], ![0,1,0,0,1,0], ![0,0,1,0,0,1],
    ![1/2,1/2,0,0,0,1/2], ![1/2,0,1/2,0,1/2,0],
    ![0,1/2,1/2,1/2,0,0], ![0,0,0,1/2,1/2,1/2]]

def score (w x : Fin 6 → ℝ) : ℝ := ∑ j, w j*x j

def localSupport (w : Fin 6 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 14 => score w (packet i))

private theorem packet_feasible (i : Fin 14) : localFeasible (packet i) := by
  unfold localFeasible
  constructor
  · intro j
    fin_cases i <;> fin_cases j <;> norm_num [packet]
  · fin_cases i <;> norm_num [packet]

private theorem packet_le (w : Fin 6 → ℝ) (i : Fin 14) :
    score w (packet i) ≤ localSupport w := by
  unfold localSupport
  exact Finset.le_sup' (fun j : Fin 14 => score w (packet j)) (Finset.mem_univ i)

/-- A constructive fractional vertex-cover certificate for arbitrary
signed edge weights. No optimization or polytope-vertex theorem is
assumed. The total vertex price is exactly the packet support bound m. -/
private theorem cover (a b c d e f m : ℝ)
    (hm : 0 ≤ m)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m)
    (hd : d ≤ m) (he : e ≤ m) (hf : f ≤ m)
    (had : a+d ≤ m) (hbe : b+e ≤ m) (hcf : c+f ≤ m)
    (habf : a+b+f ≤ 2*m) (hace : a+c+e ≤ 2*m)
    (hbcd : b+c+d ≤ 2*m) (hdef : d+e+f ≤ 2*m) :
    ∃ z0 z1 z2 z3 : ℝ,
      0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧
      z0+z1+z2+z3=m ∧
      a ≤ z0+z1 ∧ b ≤ z0+z2 ∧ c ≤ z0+z3 ∧
      d ≤ z2+z3 ∧ e ≤ z1+z3 ∧ f ≤ z1+z2 := by
  let z0 := max 0 (max (a+b-m) (max (a+c-m)
    (max (b+c-m) ((a+b+c-m)/2))))
  have h0 : 0 ≤ z0 := le_max_left _ _
  have h01 : a+b-m ≤ z0 := by
    dsimp [z0]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h02 : a+c-m ≤ z0 := by
    dsimp [z0]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h03 : b+c-m ≤ z0 := by
    dsimp [z0]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have h04 : (a+b+c-m)/2 ≤ z0 := by
    dsimp [z0]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have h0m : z0 ≤ m := by
    dsimp [z0]
    simp only [max_le_iff]
    exact ⟨hm, by linarith, by linarith, by linarith, by linarith⟩
  have h0d : z0 ≤ m-d := by
    dsimp [z0]
    simp only [max_le_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h0e : z0 ≤ m-e := by
    dsimp [z0]
    simp only [max_le_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h0f : z0 ≤ m-f := by
    dsimp [z0]
    simp only [max_le_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h0sum : z0 ≤ m-(d+e+f)/2 := by
    dsimp [z0]
    simp only [max_le_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let R := m-z0
  let L1 := max 0 (a-z0)
  let L2 := max 0 (b-z0)
  let L3 := max 0 (c-z0)
  let U1 := R-d
  let U2 := R-e
  let U3 := R-f
  have hL1 : L1 ≤ U1 := by
    dsimp [L1,U1,R]
    exact max_le (by linarith) (by linarith)
  have hL2 : L2 ≤ U2 := by
    dsimp [L2,U2,R]
    exact max_le (by linarith) (by linarith)
  have hL3 : L3 ≤ U3 := by
    dsimp [L3,U3,R]
    exact max_le (by linarith) (by linarith)
  have hU : R ≤ U1+U2+U3 := by
    dsimp [U1,U2,U3,R]
    linarith
  have hL : L1+L2+L3 ≤ R := by
    dsimp [L1,L2,L3,R]
    by_cases hA : 0 ≤ a-z0 <;> by_cases hB : 0 ≤ b-z0 <;>
      by_cases hC : 0 ≤ c-z0
    all_goals
      try rw [max_eq_right hA]
      try rw [max_eq_left (le_of_lt (lt_of_not_ge hA))]
      try rw [max_eq_right hB]
      try rw [max_eq_left (le_of_lt (lt_of_not_ge hB))]
      try rw [max_eq_right hC]
      try rw [max_eq_left (le_of_lt (lt_of_not_ge hC))]
      linarith
  let z1 := max L1 (R-U2-U3)
  have hz1L : L1 ≤ z1 := le_max_left _ _
  have hz1U : z1 ≤ U1 := max_le hL1 (by linarith)
  have hz1R : R-U2-U3 ≤ z1 := le_max_right _ _
  have hz1sum : z1 ≤ R-L2-L3 := max_le (by linarith) (by linarith)
  let z2 := max L2 (R-z1-U3)
  have hz2L : L2 ≤ z2 := le_max_left _ _
  have hz2U : z2 ≤ U2 := max_le hL2 (by linarith)
  have hz2R : R-z1-U3 ≤ z2 := le_max_right _ _
  have hz2sum : z2 ≤ R-z1-L3 := max_le (by linarith) (by linarith)
  let z3 := R-z1-z2
  have hz3L : L3 ≤ z3 := by dsimp [z3]; linarith
  have hz3U : z3 ≤ U3 := by dsimp [z3]; linarith
  have l10 : 0 ≤ L1 := le_max_left _ _
  have l20 : 0 ≤ L2 := le_max_left _ _
  have l30 : 0 ≤ L3 := le_max_left _ _
  have l1a : a-z0 ≤ L1 := le_max_right _ _
  have l2b : b-z0 ≤ L2 := le_max_right _ _
  have l3c : c-z0 ≤ L3 := le_max_right _ _
  have hsum : z0+z1+z2+z3=m := by dsimp [z3,R]; ring
  have hdu : z1≤m-z0-d := hz1U
  have heu : z2≤m-z0-e := hz2U
  have hfu : z3≤m-z0-f := hz3U
  exact ⟨z0,z1,z2,z3,h0,l10.trans hz1L,l20.trans hz2L,l30.trans hz3L,
    hsum,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- Exact local support, including arbitrary signed objective weights.
The bound is attained by a packet from the literal fourteen-element table. -/
theorem local_support_exact (w : Fin 6 → ℝ) :
    (∀ x, localFeasible x → score w x ≤ localSupport w) ∧
    (∃ i : Fin 14, localFeasible (packet i) ∧ score w (packet i)=localSupport w) := by
  constructor
  · intro x hx
    have h0 := packet_le w 0
    have h1 := packet_le w 1
    have h2 := packet_le w 2
    have h3 := packet_le w 3
    have h4 := packet_le w 4
    have h5 := packet_le w 5
    have h6 := packet_le w 6
    have h7 := packet_le w 7
    have h8 := packet_le w 8
    have h9 := packet_le w 9
    have h10 := packet_le w 10
    have h11 := packet_le w 11
    have h12 := packet_le w 12
    have h13 := packet_le w 13
    norm_num [score,packet,Fin.sum_univ_six] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    let m := localSupport w
    obtain ⟨z0,z1,z2,z3,hz0,hz1,hz2,hz3,hsum,ha,hb,hc,hd,he,hf⟩ :=
      cover (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
        (by dsimp [m]; linarith only [h10]) (by dsimp [m]; linarith only [h11])
        (by dsimp [m]; linarith only [h12]) (by dsimp [m]; linarith only [h13])
    rcases hx with ⟨hn,hp0,hp1,hp2,hp3⟩
    have hA := mul_le_mul_of_nonneg_right ha (hn 0)
    have hB := mul_le_mul_of_nonneg_right hb (hn 1)
    have hC := mul_le_mul_of_nonneg_right hc (hn 2)
    have hD := mul_le_mul_of_nonneg_right hd (hn 3)
    have hE := mul_le_mul_of_nonneg_right he (hn 4)
    have hF := mul_le_mul_of_nonneg_right hf (hn 5)
    have hZ0 := mul_le_mul_of_nonneg_right hp0 hz0
    have hZ1 := mul_le_mul_of_nonneg_right hp1 hz1
    have hZ2 := mul_le_mul_of_nonneg_right hp2 hz2
    have hZ3 := mul_le_mul_of_nonneg_right hp3 hz3
    change score w x ≤ m
    simp only [score,Fin.sum_univ_six]
    linarith only [hA,hB,hC,hD,hE,hF,hZ0,hZ1,hZ2,hZ3,hsum]
  · unfold localSupport
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin 14 => score w (packet j))
    exact ⟨i,packet_feasible i,hi.symm⟩

variable {T : Type*} [Fintype T]

/-- The actual face-pairing angle body at unit vertex budget. -/
def feasible (a : Occurrence T → ℝ) : Prop :=
  (∀ o, 0 ≤ a o) ∧ ∀ c : Corner T, Q a c ≤ 1

private theorem budget_formula (a : Occurrence T → ℝ) (t : T) (v : Fin 4) :
    Q a (t,v) =
      ![a (t,0)+a (t,1)+a (t,2), a (t,0)+a (t,4)+a (t,5),
        a (t,1)+a (t,3)+a (t,5), a (t,2)+a (t,3)+a (t,4)] v := by
  fin_cases v <;> norm_num [Q,endpoints,Fin.sum_univ_six]

private theorem feasible_iff (a : Occurrence T → ℝ) :
    feasible a ↔ ∀ t, localFeasible (fun j => a (t,j)) := by
  constructor
  · rintro ⟨hn,hQ⟩ t
    refine ⟨fun j => hn (t,j),?_,?_,?_,?_⟩
    · simpa [budget_formula] using hQ (t,0)
    · simpa [budget_formula] using hQ (t,1)
    · simpa [budget_formula] using hQ (t,2)
    · simpa [budget_formula] using hQ (t,3)
  · intro h
    refine ⟨fun o => (h o.1).1 o.2,?_⟩
    rintro ⟨t,v⟩
    rw [budget_formula]
    fin_cases v
    · exact (h t).2.1
    · exact (h t).2.2.1
    · exact (h t).2.2.2.1
    · exact (h t).2.2.2.2

/-- Objective of an actual owner cone-angle vector, summed once for
each original owner. -/
def ownerObjective (q : Pairing T) [Fintype (GlobalEdge q)]
    (w : GlobalEdge q → ℝ) (a : Occurrence T → ℝ) : ℝ :=
  ∑ e, w e*M q a e

/-- Exact sum of local packet supports with the actual quotient owner
weights copied to every occurrence, including self-incidences. -/
def ownerSupport (q : Pairing T) (w : GlobalEdge q → ℝ) : ℝ :=
  ∑ t, localSupport (fun j => w (P q (t,j)))

private theorem objective_eq (q : Pairing T) [Fintype (GlobalEdge q)]
    (w : GlobalEdge q → ℝ) (a : Occurrence T → ℝ) :
    ownerObjective q w a = ∑ t, score (fun j => w (P q (t,j))) (fun j => a (t,j)) := by
  classical
  unfold ownerObjective M score
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (o : Occurrence T) :
      (∑ e : GlobalEdge q, w e*(if P q o=e then a o else 0)) =
        w (P q o)*a o := by
    simp only [mul_ite,mul_zero]
    simp [Finset.sum_ite_eq]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]

/-- Exact global support function of the actual cone-angle allocation
body on any literal finite face pairing. Both inequality and attainment
hold, with no independent owner-slot or unpaired-cell assumption. -/
theorem actual_owner_support_exact (q : Pairing T) [Fintype (GlobalEdge q)]
    (w : GlobalEdge q → ℝ) :
    (∀ a, feasible a → ownerObjective q w a ≤ ownerSupport q w) ∧
    (∃ a, feasible a ∧ ownerObjective q w a=ownerSupport q w) := by
  classical
  constructor
  · intro a ha
    rw [objective_eq]
    unfold ownerSupport
    exact Finset.sum_le_sum fun t _ =>
      (local_support_exact (fun j => w (P q (t,j)))).1
        (fun j => a (t,j)) ((feasible_iff a).1 ha t)
  · choose i hi using fun t : T =>
      (local_support_exact (fun j => w (P q (t,j)))).2
    let a : Occurrence T → ℝ := fun o => packet (i o.1) o.2
    refine ⟨a,(feasible_iff a).2 (fun t => (hi t).1),?_⟩
    rw [objective_eq]
    unfold ownerSupport
    exact Finset.sum_congr rfl (fun t _ => (hi t).2)

/-- The exact inherited occurrence degree of the actual quotient owner. -/
def ownerDegree (q : Pairing T) (e : GlobalEdge q) : ℕ := by
  classical
  exact deg (P q) e

/-- Equal share of a prescribed cone-angle target over its actual
occurrence fiber. -/
def equalShare (q : Pairing T) (k : GlobalEdge q → ℝ) (o : Occurrence T) : ℝ :=
  k (P q o)/(ownerDegree q (P q o):ℝ)

private theorem share_sum (q : Pairing T) (k : GlobalEdge q → ℝ)
    (e : GlobalEdge q) (h : 0<ownerDegree q e) :
    M q (equalShare q k) e=k e := by
  classical
  unfold M
  have hterm (o : Occurrence T) :
      (if P q o=e then equalShare q k o else 0)=
      (if P q o=e then k e/(ownerDegree q e:ℝ) else 0) := by
    split
    next he => simp [equalShare,he]
    next he => simp [he]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  change (ownerDegree q e:ℝ)*(k e/(ownerDegree q e:ℝ))=k e
  have hp : (ownerDegree q e:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt h)
  field_simp [hp] <;> ring

/-- Shape-uniform strict angle-allocation box for every actual finite
literal face pairing of minimum occurrence degree seven. The parameter
cap is pi for physical angles, and one for normalized allocations.
This is strict combinatorial angle feasibility, not ordinary
nondegenerate tetrahedral metric realization. -/
theorem actual_degree_seven_angle_box (q : Pairing T)
    (cap : ℝ) (hcap : 0<cap) (k : GlobalEdge q → ℝ)
    (hdeg : ∀ e, 7≤ownerDegree q e)
    (hk : ∀ e, |k e-2*cap|<cap/3) :
    (∀ o, 0<equalShare q k o) ∧
    (∀ c : Corner T, Q (equalShare q k) c<cap) ∧
    (∀ e, M q (equalShare q k) e=k e) := by
  have hp (e : GlobalEdge q) : (0:ℝ)<ownerDegree q e := by
    have hd := hdeg e
    exact_mod_cast (show 0<ownerDegree q e by omega)
  have hlow (e : GlobalEdge q) : 0<k e := by
    have h := (abs_lt.mp (hk e)).1
    linarith
  have hu (e : GlobalEdge q) : k e<7*cap/3 := by
    have h := (abs_lt.mp (hk e)).2
    linarith
  have hs (o : Occurrence T) : equalShare q k o<cap/3 := by
    unfold equalShare
    apply (div_lt_iff₀ (hp (P q o))).2
    have hd : (7:ℝ) ≤ ownerDegree q (P q o) := by exact_mod_cast hdeg (P q o)
    have hm := mul_le_mul_of_nonneg_left hd (show 0≤cap/3 by positivity)
    linarith only [hu (P q o),hm]
  refine ⟨fun o => div_pos (hlow (P q o)) (hp (P q o)),?_,
    fun e => share_sum q k e (by have hd := hdeg e; omega)⟩
  rintro ⟨t,v⟩
  rw [budget_formula]
  fin_cases v
  · change equalShare q k (t,0)+equalShare q k (t,1)+equalShare q k (t,2)<cap
    linarith only [hs (t,0),hs (t,1),hs (t,2)]
  · change equalShare q k (t,0)+equalShare q k (t,4)+equalShare q k (t,5)<cap
    linarith only [hs (t,0),hs (t,4),hs (t,5)]
  · change equalShare q k (t,1)+equalShare q k (t,3)+equalShare q k (t,5)<cap
    linarith only [hs (t,1),hs (t,3),hs (t,5)]
  · change equalShare q k (t,2)+equalShare q k (t,3)+equalShare q k (t,4)<cap
    linarith only [hs (t,2),hs (t,3),hs (t,4)]

#print axioms local_support_exact
#print axioms actual_owner_support_exact
#print axioms actual_degree_seven_angle_box

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPGlobalAngleSupport
