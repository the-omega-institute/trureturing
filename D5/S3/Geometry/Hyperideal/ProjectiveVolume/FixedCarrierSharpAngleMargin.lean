/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/FixedCarrierSharpAngleMargin
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/FixedCarrierSharpAngleMargin
   mirror-E: none(waiver:fixed-cfmp-carrier)
   anchors: []
   utility: none
   digest: Sharp angular floor and corner margin on the actual 160-tetrahedron carrier. -/
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring



import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin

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

/-- Exact occurrence-level dual. Multiplicities are preserved in the
permutation; cancellation is by rows, not by sets of distinct labels. -/
theorem exact_occurrence_dual (x : Nat→K) (b ε δ : K)
    (C : List Nat) (corner : Nat→List Nat) (B₀ B₁ B₂ R : List Nat)
    (hB : (C.flatMap corner).Perm ((B₀++B₁++B₂)++R))
    (hc : C.length=15) (hr : R.length=27)
    (hfloor : ∀ i ∈ R, ε≤x i)
    (hb₀ : mass x B₀=b) (hb₁ : mass x B₁=b) (hb₂ : mass x B₂=b)
    (hcap : ∀ c ∈ C, mass x (corner c)≤1-δ) :
    δ≤1-b/5-9*ε/5 := by
  have htotal := mass_perm x hB
  rw [mass_joint,mass_joint,mass_joint,hb₀,hb₁,hb₂] at htotal
  have hrest := mass_floor x ε R hfloor
  rw [hr] at hrest
  have hA := mass_cap (fun c=>mass x (corner c)) (1-δ) C hcap
  rw [← mass_flat,hc] at hA
  norm_num at hrest hA
  linarith

private theorem mass_floor_rigid (x : Nat→K) (q : K) (l : List Nat)
    (hf : ∀ i ∈ l, q≤x i) (h : mass x l = (l.length:K)*q) :
    ∀ i ∈ l, x i=q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hf' : ∀ i ∈ l, q≤x i := fun i hi=>hf i (List.mem_cons_of_mem a hi)
    have hl := mass_floor x q l hf'
    have hh : x a+mass x l=((l.length:K)+1)*q := by simpa [mass] using h
    have ha' : x a=q := by linarith
    have hl' : mass x l=(l.length:K)*q := by linarith
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ha'
    · exact ih hf' hl' i hi

/-- Equality forces every surplus occurrence to its floor, including
ones counted twice, even when the incidence allocation is nonunique. -/
theorem exact_occurrence_equality (x : Nat→K) (b ε δ : K)
    (C : List Nat) (corner : Nat→List Nat) (B₀ B₁ B₂ R : List Nat)
    (hB : (C.flatMap corner).Perm ((B₀++B₁++B₂)++R))
    (hc : C.length=15) (hr : R.length=27)
    (hfloor : ∀ i ∈ R, ε≤x i)
    (hb₀ : mass x B₀=b) (hb₁ : mass x B₁=b) (hb₂ : mass x B₂=b)
    (hcap : ∀ c ∈ C, mass x (corner c)≤1-δ)
    (he : δ=1-b/5-9*ε/5) : ∀ i ∈ R, x i=ε := by
  have htotal := mass_perm x hB
  rw [mass_joint,mass_joint,mass_joint,hb₀,hb₁,hb₂] at htotal
  have hrest := mass_floor x ε R hfloor
  rw [hr] at hrest
  have hA := mass_cap (fun c=>mass x (corner c)) (1-δ) C hcap
  rw [← mass_flat,hc] at hA
  norm_num at hrest hA
  apply mass_floor_rigid x ε R hfloor
  rw [hr]
  norm_num
  linarith

theorem floor_budget (x : Nat→K) (b ε : K) (R : List Nat) (hr : R.length=154)
    (hfloor : ∀ i ∈ R, ε≤x i) (hb : mass x R=b) : ε≤b/154 := by
  have h := mass_floor x ε R hfloor
  rw [hr,hb] at h
  norm_num at h
  linarith

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin.exact_occurrence_dual
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin.floor_budget


namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin
def selected : List Nat := [1,2,6,10,13,17,20,24,322,326,330,333,338,424,440]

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


def literalCover : List Nat := selected.flatMap benchmarkCorner
def literalBase : List Nat := [0,6,20].flatMap ownerRows
def restCover : List Nat := literalBase.foldl (fun l i => l.erase i) literalCover

theorem fifteen_selected : selected.length = 15 := by decide +kernel
theorem three_budgets_cover :
    literalCover.Perm (literalBase++restCover) ∧ restCover.length = 27 := by
  refine ⟨List.isPerm_iff.mp ?_,?_⟩
  · decide +kernel
  · decide +kernel
theorem literal_degree154 : (ownerRows 1).length=154 := by decide +kernel
theorem rest_bounded : restCover.all (fun i => decide (i < 960)) = true := by decide +kernel
theorem selected_bounded : selected.all (fun i => decide (i < 640)) = true := by decide +kernel
theorem degree154_bounded : (ownerRows 1).all (fun i => decide (i < 960)) = true := by decide +kernel
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- The sparse literal nonnegative weights give an upper bound for every
allocation, not just the affine witness. -/
theorem literal_upper (x : Nat→K) (b ε δ : K)
    (hfloor : ∀ i < 960, ε≤x i)
    (hb : ∀ e < 25, mass x (ownerRows e)=b)
    (hcap : ∀ c < 640, mass x (benchmarkCorner c)≤1-δ) :
    δ≤1-b/5-9*ε/5 := by
  have hP : literalCover.Perm ((ownerRows 0++ownerRows 6++ownerRows 20)++restCover) := by
    change literalCover.Perm (literalBase++restCover)
    exact three_budgets_cover.1
  exact exact_occurrence_dual x b ε δ selected benchmarkCorner
    (ownerRows 0) (ownerRows 6) (ownerRows 20) restCover hP
    fifteen_selected three_budgets_cover.2
    (fun i hi=>hfloor i (of_decide_eq_true (List.all_eq_true.mp rest_bounded i hi)))
    (hb 0 (by decide)) (hb 6 (by decide)) (hb 20 (by decide))
    (fun c hc=>hcap c (of_decide_eq_true (List.all_eq_true.mp selected_bounded c hc)))

theorem floor_upper (x : Nat→K) (b ε : K)
    (hfloor : ∀ i < 960, ε≤x i)
    (hb : ∀ e < 25, mass x (ownerRows e)=b) : ε≤b/154 :=
  floor_budget x b ε (ownerRows 1) literal_degree154
    (fun i hi=>hfloor i (of_decide_eq_true (List.all_eq_true.mp degree154_bounded i hi))) (hb 1 (by decide))


end D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin.literal_upper
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin.floor_upper
