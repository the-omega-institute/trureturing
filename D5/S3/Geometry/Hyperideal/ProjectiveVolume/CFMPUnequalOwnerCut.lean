/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut
   mirror-E: none(waiver:literal-owner-angle-allocation)
   anchors: []
   utility: none
   digest: A concrete weighted corner multiset separates unequal owner angle budgets despite all equal-weight subset tests. -/
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPUnequalOwnerCut

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def mass (x : Nat → K) (l : List Nat) : K := (l.map x).sum

theorem mass_perm (x : Nat→K) {a b : List Nat} (h : a.Perm b) :
    mass x a=mass x b := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [mass] at ih ⊢; rw [ih]
  | swap i j l => simp [mass]; ring
  | trans h k ih ih' => exact ih.trans ih'

theorem mass_joint (x : Nat→K) (l r : List Nat) :
    mass x (l++r)=mass x l+mass x r := by simp [mass]

theorem mass_flat (x : Nat→K) (l : List Nat) (f : Nat→List Nat) :
    mass x (l.flatMap f)=mass (fun z=>mass x (f z)) l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    change mass x (f k++l.flatMap f)=mass x (f k)+mass (fun z=>mass x (f z)) l
    rw [mass_joint,ih]

theorem mass_floor (x : Nat→K) (q : K) (l : List Nat) (h : ∀ i ∈ l, q≤x i) :
    (l.length:K)*q ≤ mass x l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hh := ih (fun i hi=>h i (List.mem_cons_of_mem a hi))
    simp [mass] at hh ⊢
    linarith

theorem mass_cap (x : Nat→K) (q : K) (l : List Nat) (h : ∀ i ∈ l, x i≤q) :
    mass x l ≤ (l.length:K)*q := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hh := ih (fun i hi=>h i (List.mem_cons_of_mem a hi))
    simp [mass] at hh ⊢
    linarith

def abstractFaces : Array (Nat × Nat) := #[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def offsets : Array (List Nat) := #[[3,4,5],[1,2,5],[0,2,4],[0,1,3]]
def benchmarkCorner (c : Nat) : List Nat := offsets[c%4]!.map (fun k => 6*(c/4)+k)
-- Use the actual orbit rows, not a copied 960-entry quotient table.
def ownerRows (n : Nat) : List Nat :=
  let (a,b,row) := CFMPMixedSplice.orbitRows[n]!
  let k := abstractFaces.toList.idxOf (a,b)
  row.flatMap (fun t => [6*t+k,6*(80+CFMPMixedSplice.perm a t)+k])
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000


def weightedCorners : List Nat := [2, 3, 6, 7, 10, 11, 13, 17, 21, 25, 29, 37, 41, 45, 49, 53, 57, 65, 69, 77, 81, 85, 89, 93, 101, 105, 109, 113, 117, 121, 125, 129, 133, 137, 145, 149, 153, 157, 161, 165, 173, 181, 185, 189, 197, 201, 205, 209, 213, 217, 225, 229, 241, 245, 249, 261, 265, 269, 273, 277, 281, 285, 289, 293, 305, 309, 313, 317, 322, 323, 326, 327, 330, 331, 333, 337, 341, 345, 349, 357, 361, 365, 369, 373, 377, 385, 389, 397, 401, 405, 409, 413, 421, 425, 429, 433, 437, 441, 445, 449, 453, 457, 465, 469, 473, 477, 481, 485, 489, 493, 501, 505, 509, 517, 521, 525, 529, 533, 537, 545, 549, 561, 565, 569, 581, 585, 589, 597, 601, 605, 609, 613, 625, 629, 633, 637]
def cornerOccurrences : List Nat := weightedCorners.flatMap benchmarkCorner
def weightedOwners : List Nat := [0,0,2,6].flatMap ownerRows
def surplus : List Nat := weightedOwners.foldl (fun l i => l.erase i) cornerOccurrences

def activeCode (t : Nat) : Nat :=
  (if (ownerRows 0).contains (6*t) then 1 else 0) +
  (if (ownerRows 2).contains (6*t+1) then 2 else 0) +
  (if (ownerRows 6).contains (6*t+2) then 4 else 0)

def activeCodes : List Nat := (List.range 160).map activeCode

theorem actual_projection_type_counts :
    (List.range 8).map (fun k => activeCodes.count k) = [30,0,120,4,0,0,4,2] := by
  decide +kernel

theorem physical_slots_of_active_owners :
    (ownerRows 0).all (fun i => decide (i % 6=0)) = true ∧
    (ownerRows 2).all (fun i => decide (i % 6=1)) = true ∧
    (ownerRows 6).all (fun i => decide (i % 6=2)) = true := by decide +kernel


theorem literal_weighted_cover :
    cornerOccurrences.Perm (weightedOwners ++ surplus) ∧
      weightedCorners.length=136 ∧ surplus.length=260 := by
  refine ⟨List.isPerm_iff.mp ?_, ?_, ?_⟩ <;> decide +kernel

theorem weighted_corners_bounded :
    weightedCorners.all (fun i => decide (i < 640)) = true := by decide +kernel

theorem weighted_surplus_bounded :
    surplus.all (fun i => decide (i < 960)) = true := by decide +kernel

theorem three_literal_degrees :
    (ownerRows 0).length = 6 ∧ (ownerRows 2).length=130 ∧ (ownerRows 6).length=6 := by
  decide +kernel

/-- Literal weights on the three unequal owner totals. The 260 surplus
occurrences are counted with multiplicity and remain at their actual floor. -/
theorem actual_weighted_owner_cut (x : Nat → K) (b₀ b₂ b₆ ε C : K)
    (h₀ : mass x (ownerRows 0)=b₀) (h₂ : mass x (ownerRows 2)=b₂)
    (h₆ : mass x (ownerRows 6)=b₆)
    (hfloor : ∀ i < 960, ε≤x i)
    (hcorner : ∀ c < 640, mass x (benchmarkCorner c)≤C) :
    2*b₀+b₂+b₆ ≤ 136*C-260*ε := by
  have hP := mass_perm x literal_weighted_cover.1
  rw [mass_joint] at hP
  have hw : mass x weightedOwners=b₀+b₀+b₂+b₆ := by
    unfold weightedOwners
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,mass_joint]
    rw [h₀,h₂,h₆]
    ring
  rw [hw] at hP
  have hf := mass_floor x ε surplus
    (fun i hi => hfloor i (of_decide_eq_true (List.all_eq_true.mp weighted_surplus_bounded i hi)))
  rw [literal_weighted_cover.2.2] at hf
  have hc := mass_cap (fun i => mass x (benchmarkCorner i)) C weightedCorners
    (fun i hi => hcorner i (of_decide_eq_true (List.all_eq_true.mp weighted_corners_bounded i hi)))
  rw [← mass_flat,literal_weighted_cover.2.1] at hc
  change mass x cornerOccurrences ≤ (136:K)*C at hc
  norm_num at hf
  linarith

/-- Equal-weight checks survive a common positive perturbation whenever
their caps are at least six and there are at most 25 owners. -/
theorem subset_positive_perturbation (value cap count : K)
    (h : value≤cap) (hc : 6≤cap) (hn : count≤25) :
    (999/1000)*value+count/10000≤cap := by linarith

theorem weighted_positive_fixture (x : Nat → K)
    (h₀ : mass x (ownerRows 0)=6/100000+(1/100)*((999/1000)*6+1/10000))
    (h₂ : mass x (ownerRows 2)=130/100000+(1/100)*((999/1000)*124+1/10000))
    (h₆ : mass x (ownerRows 6)=6/100000+(1/100)*((999/1000)+1/10000))
    (hfloor : ∀ i < 960, 1/100000≤x i)
    (hcorner : ∀ c < 640, mass x (benchmarkCorner c)≤3/100000+1/100) :
    False := by
  have h := actual_weighted_owner_cut x _ _ _ _ _ h₀ h₂ h₆ hfloor hcorner
  linarith

/-- Exact normalized aggregate for two active triangles, four (a,b) cells,
four (b,c) cells and 120 single-b cells. The triangle receives a-part α and
c-part γ; other capacity is used for b. -/
def activeProjection (a b c : K) : Prop :=
  ∃ α γ : K, 0≤α ∧ 0≤γ ∧ α≤a ∧ γ≤c ∧ a-α≤4 ∧ c-γ≤4 ∧
    α+γ≤2 ∧ b≤130-a-c+min α γ

theorem three_owner_projection_iff (a b c : K) (ha : 0≤a) (hc : 0≤c) :
    activeProjection a b c ↔
      a≤6 ∧ c≤6 ∧ a+c≤10 ∧ a+b≤130 ∧ b+c≤130 ∧ a+b+c≤131 ∧
        2*a+b+c≤136 ∧ a+b+2*c≤136 := by
  constructor
  · rintro ⟨α,γ,hα,hγ,hαa,hγc,ha4,hc4,hag,hb⟩
    have hminA : min α γ≤α := min_le_left _ _
    have hminG : min α γ≤γ := min_le_right _ _
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  · rintro ⟨ha6,hc6,hac,hab,hbc,hs,hw₀,hw₆⟩
    let A := max (0:K) (a-4)
    let G := max (0:K) (c-4)
    let T := max (0:K) (a+b+c-130)
    have haA : A≤a := max_le ha (by linarith)
    have hcG : G≤c := max_le hc (by linarith)
    have htA : T≤a := max_le ha (by linarith)
    have htG : T≤c := max_le hc (by linarith)
    have ht1 : T≤1 := max_le (by norm_num) (by linarith)
    have ht6A : T≤6-a := max_le (by linarith) (by linarith)
    have ht6G : T≤6-c := max_le (by linarith) (by linarith)
    have hA : a-4≤A := le_max_right _ _
    have hG : c-4≤G := le_max_right _ _
    have hA₀ : 0≤A := le_max_left _ _
    have hG₀ : 0≤G := le_max_left _ _
    have hAG : A+G≤2 := by
      unfold A G
      rcases le_total (0:K) (a-4) with H|H <;>
        rcases le_total (0:K) (c-4) with J|J <;>
        simp only [max_eq_left,max_eq_right,H,J] <;> linarith
    have hAT : A+T≤2 := by
      unfold A
      rcases le_total (0:K) (a-4) with H|H
      · rw [max_eq_right H]; linarith
      · rw [max_eq_left H]; linarith
    have hGT : G+T≤2 := by
      unfold G
      rcases le_total (0:K) (c-4) with H|H
      · rw [max_eq_right H]; linarith
      · rw [max_eq_left H]; linarith
    refine ⟨max A T,max G T,le_trans hA₀ (le_max_left _ _),
      le_trans hG₀ (le_max_left _ _),max_le haA htA,max_le hcG htG,
      ?_,?_,?_,?_⟩
    · have h := le_trans hA (le_max_left A T)
      linarith
    · have h := le_trans hG (le_max_left G T)
      linarith
    · rcases le_total A T with H|H <;> rcases le_total G T with J|J <;>
        simp only [max_eq_left,max_eq_right,H,J] <;> linarith
    · have ht : T≤min (max A T) (max G T) :=
        le_min (le_max_right _ _) (le_max_right _ _)
      have hj : a+b+c-130≤T := le_max_right _ _
      linarith

/-- Sparse explicit primal witnesses for the unweighted maxima and the
first weighted facet. The unweighted support table, in mask order, is
0, 6, 130, 130, 6, 10, 130, 131. -/
theorem projected_sharp_witnesses :
    activeProjection (6:K) 0 0 ∧ activeProjection (0:K) 130 0 ∧
    activeProjection (0:K) 0 6 ∧ activeProjection (6:K) 0 4 ∧
    activeProjection (1:K) 129 1 ∧ activeProjection (6:K) 123 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    apply (three_owner_projection_iff _ _ _ (by norm_num) (by norm_num)).mpr <;> norm_num

private theorem share_four_caps (b q₀ q₁ q₂ q₃ : K) (hb : 0≤b)
    (h₀ : 0≤q₀) (h₁ : 0≤q₁) (h₂ : 0≤q₂) (h₃ : 0≤q₃)
    (hs : b≤q₀+q₁+q₂+q₃) :
    ∃ p₀ p₁ p₂ p₃ : K, 0≤p₀ ∧ 0≤p₁ ∧ 0≤p₂ ∧ 0≤p₃ ∧
      p₀≤q₀ ∧ p₁≤q₁ ∧ p₂≤q₂ ∧ p₃≤q₃ ∧ p₀+p₁+p₂+p₃=b := by
  let q := q₀+q₁+q₂+q₃
  have hn : 0≤q := by dsimp [q]; linarith
  by_cases hg : q=0
  · have h : b=0 := by dsimp [q] at hg; linarith
    exact ⟨0,0,0,0,le_rfl,le_rfl,le_rfl,le_rfl,h₀,h₁,h₂,h₃,by simp [h]⟩
  · have hp : 0<q := lt_of_le_of_ne hn (fun h => hg h.symm)
    let m := b/q
    have hm0 : 0≤m := div_nonneg hb hn
    have hm1 : m≤1 := (div_le_one hp).2 hs
    have bound (x : K) (hx : 0≤x) : m*x≤x := by
      simpa using mul_le_mul_of_nonneg_right hm1 hx
    refine ⟨m*q₀,m*q₁,m*q₂,m*q₃,mul_nonneg hm0 h₀,mul_nonneg hm0 h₁,
      mul_nonneg hm0 h₂,mul_nonneg hm0 h₃,bound _ h₀,bound _ h₁,bound _ h₂,bound _ h₃,?_⟩
    calc
      _ = m*q := by dsimp [q]; ring
      _ = b := div_mul_cancel₀ b hg

/-- Construct the actual four homogeneous cell-group loads from the facet
test, rather than relying on compact separation. Groups are two triangles,
two pair groups of four each, and 120 b-only cells. -/
theorem projection_group_allocation (a b c : K) (hb : 0≤b)
    (h : activeProjection a b c) :
    ∃ α γ v p q s : K,
      0≤α ∧ α≤a ∧ 0≤γ ∧ γ≤c ∧ 0≤v ∧ 0≤p ∧ 0≤q ∧ 0≤s ∧
      α+γ≤2 ∧ α+v≤2 ∧ γ+v≤2 ∧ (a-α)+p≤4 ∧ (c-γ)+q≤4 ∧
      s≤120 ∧ v+p+q+s=b := by
  rcases h with ⟨α,γ,hα,hγ,ha,hc,ha4,hc4,hag,hb0⟩
  have hev : 0≤2-max α γ := by
    have hm : max α γ≤2 := max_le (by linarith) (by linarith)
    linarith
  have he : (2-max α γ)+(4-a+α)+(4-c+γ)+120 = 130-a-c+min α γ := by
    rcases le_total α γ with H|H
    · rw [max_eq_right H,min_eq_left H]; ring
    · rw [max_eq_left H,min_eq_right H]; ring
  obtain ⟨v,p,q,s,hv,hp,hq,hs,hv2,hp2,hq2,hs2,hB⟩ :=
    share_four_caps b (2-max α γ) (4-a+α) (4-c+γ) 120
      hb hev (by linarith) (by linarith) (by norm_num) (by rw [he]; exact hb0)
  exact ⟨α,γ,v,p,q,s,hα,ha,hγ,hc,hv,hp,hq,hs,hag,
    by linarith [le_max_left α γ],by linarith [le_max_right α γ],
    by linarith,by linarith,hs2,hB⟩

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPUnequalOwnerCut

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPUnequalOwnerCut.actual_weighted_owner_cut
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPUnequalOwnerCut.subset_positive_perturbation
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPUnequalOwnerCut.weighted_positive_fixture

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPUnequalOwnerCut.three_owner_projection_iff

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPUnequalOwnerCut.actual_projection_type_counts
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPUnequalOwnerCut.projected_sharp_witnesses

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPUnequalOwnerCut.projection_group_allocation
