/- GID: D5/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/LatticeTetrahedra/ReznickLatticeWidth
   mirror-E: none(waiver:literal-clean-tetrahedral-lattice-witnesses)
   anchors: [mathlib/module/Mathlib.Data.Int.Basic]
   utility: none
   digest: Exact barycentric lattice points, integer width certificates and counterexamples to minimum-direction plane occupancy. -/
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace D5.S3.Combinatorics.Geometry.LatticeTetrahedra.ReznickLatticeWidth

/-- Integer inequalities obtained from the literal barycentric coordinates of
    the tetrahedron (0,e1,e2,(a,b,n)). -/
def Inside (a b n r s t : ℤ) : Prop :=
  0 < t ∧ t < n ∧ a*t < n*r ∧ b*t < n*s ∧
    n*(r+s) < n+(a+b-1)*t

def Closed (a b n r s t : ℤ) : Prop :=
  0 ≤ t ∧ t ≤ n ∧ a*t ≤ n*r ∧ b*t ≤ n*s ∧
    n*(r+s) ≤ n+(a+b-1)*t

/-- Exact barycentric numerators with positive common denominator n.
The four numerator weights solve the literal vertex affine equation. -/
def PositiveBary (a b n r s t : ℤ) : Prop :=
  ∃ l₀ l₁ l₂ l₃ : ℤ, 0 < l₀ ∧ 0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ ∧
    l₀+l₁+l₂+l₃ = n ∧
    n*r = l₁+a*l₃ ∧ n*s = l₂+b*l₃ ∧ t = l₃

theorem inside_iff_positiveBary (a b n r s t : ℤ) :
    Inside a b n r s t ↔ PositiveBary a b n r s t := by
  constructor
  · rintro ⟨ht,hnt,hr,hs,h⟩
    refine ⟨n+(a+b-1)*t-n*(r+s), n*r-a*t,n*s-b*t,t, ?_,?_,?_,ht,?_,?_,?_,rfl⟩
    · omega
    · omega
    · omega
    · ring
    · ring
    · ring
  · rintro ⟨l₀,l₁,l₂,l₃,h₀,h₁,h₂,h₃,hSum,hr,hs,ht⟩
    subst t
    refine ⟨h₃,by omega,by omega,by omega,?_⟩
    rw [mul_add,hr,hs]
    have hE : n+(a+b-1)*l₃ = n+a*l₃+b*l₃-l₃ := by ring
    rw [hE]
    omega

/-- Exact nonnegative barycentric numerators; when n>0 division by n
gives the usual rational barycentric coordinates. -/
def ClosedBary (a b n r s t : ℤ) : Prop :=
  ∃ l₀ l₁ l₂ l₃ : ℤ, 0 ≤ l₀ ∧ 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧
    l₀+l₁+l₂+l₃ = n ∧
    n*r = l₁+a*l₃ ∧ n*s = l₂+b*l₃ ∧ t = l₃

theorem closed_iff_closedBary (a b n r s t : ℤ) :
    Closed a b n r s t ↔ ClosedBary a b n r s t := by
  constructor
  · rintro ⟨ht,hnt,hr,hs,h⟩
    refine ⟨n+(a+b-1)*t-n*(r+s), n*r-a*t,n*s-b*t,t, ?_,?_,?_,ht,?_,?_,?_,rfl⟩
    · omega
    · omega
    · omega
    · ring
    · ring
    · ring
  · rintro ⟨l₀,l₁,l₂,l₃,h₀,h₁,h₂,h₃,hSum,hr,hs,ht⟩
    subst t
    refine ⟨h₃,by omega,by omega,by omega,?_⟩
    rw [mul_add,hr,hs]
    have hE : n+(a+b-1)*l₃ = n+a*l₃+b*l₃-l₃ := by ring
    rw [hE]
    omega

def dirWidth (a b n u v w : ℤ) : ℤ :=
  let e := a*u+b*v+n*w
  max (max 0 u) (max v e) - min (min 0 u) (min v e)

def NonzeroDir (u v w : ℤ) : Prop := u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0

theorem direction_bounds (a b n u v w d : ℤ)
    (h : dirWidth a b n u v w ≤ d) :
    -d ≤ u ∧ u ≤ d ∧ -d ≤ v ∧ v ≤ d ∧
    -d ≤ a*u+b*v+n*w ∧ a*u+b*v+n*w ≤ d := by
  let e := a*u+b*v+n*w
  change max (max 0 u) (max v e)-min (min 0 u) (min v e) ≤ d at h
  have hmin0 : min (min 0 u) (min v e) ≤ 0 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hmax0 : 0 ≤ max (max 0 u) (max v e) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hmU : min (min 0 u) (min v e) ≤ u :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hMU : u ≤ max (max 0 u) (max v e) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hmV : min (min 0 u) (min v e) ≤ v :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hMV : v ≤ max (max 0 u) (max v e) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hmE : min (min 0 u) (min v e) ≤ e :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hME : e ≤ max (max 0 u) (max v e) :=
    (le_max_right _ _).trans (le_max_right _ _)
  change -d ≤ u ∧ u ≤ d ∧ -d ≤ v ∧ v ≤ d ∧ -d ≤ e ∧ e ≤ d
  omega

theorem inside17 (r s t : ℤ) : Inside 3 5 17 r s t ↔
    (r=1 ∧ s=1 ∧ t=3) ∨ (r=1 ∧ s=2 ∧ t=5) ∨
      (r=2 ∧ s=3 ∧ t=10) := by
  unfold Inside
  constructor
  · intro h
    have ht₁ : 1 ≤ t := by omega
    have ht₂ : t ≤ 16 := by omega
    interval_cases t <;> omega
  · omega

theorem inside43 (r s t : ℤ) : Inside 3 10 43 r s t ↔
    (r=1 ∧ s=1 ∧ t=4) ∨ (r=1 ∧ s=2 ∧ t=8) ∨
      (r=1 ∧ s=3 ∧ t=11) ∨ (r=1 ∧ s=3 ∧ t=12) := by
  unfold Inside
  constructor
  · intro h
    have ht₁ : 1 ≤ t := by omega
    have ht₂ : t ≤ 42 := by omega
    interval_cases t <;> omega
  · omega

theorem clean17 (r s t : ℤ) : Closed 3 5 17 r s t ↔ Inside 3 5 17 r s t ∨
    (r=0 ∧ s=0 ∧ t=0) ∨ (r=1 ∧ s=0 ∧ t=0) ∨
    (r=0 ∧ s=1 ∧ t=0) ∨ (r=3 ∧ s=5 ∧ t=17) := by
  unfold Closed Inside
  omega

theorem clean43 (r s t : ℤ) : Closed 3 10 43 r s t ↔ Inside 3 10 43 r s t ∨
    (r=0 ∧ s=0 ∧ t=0) ∨ (r=1 ∧ s=0 ∧ t=0) ∨
    (r=0 ∧ s=1 ∧ t=0) ∨ (r=3 ∧ s=10 ∧ t=43) := by
  unfold Closed Inside
  omega

theorem width17_ge3 (u v w : ℤ) (hnz : NonzeroDir u v w) :
    3 ≤ dirWidth 3 5 17 u v w := by
  by_contra hh
  have hh' : dirWidth 3 5 17 u v w ≤ 2 := by omega
  obtain ⟨hu₁,hu₂,hv₁,hv₂,he₁,he₂⟩ := direction_bounds _ _ _ _ _ _ _ hh'
  have hw₁ : -1 ≤ w := by omega
  have hw₂ : w ≤ 1 := by omega
  interval_cases u <;> interval_cases v <;> interval_cases w <;>
    norm_num [dirWidth,NonzeroDir] at *

theorem width43_le3_unique (u v w : ℤ) (hnz : NonzeroDir u v w)
    (h : dirWidth 3 10 43 u v w ≤ 3) :
    (u=1 ∧ v=0 ∧ w=0) ∨ (u = -1 ∧ v=0 ∧ w=0) := by
  obtain ⟨hu₁,hu₂,hv₁,hv₂,he₁,he₂⟩ := direction_bounds _ _ _ _ _ _ _ h
  have hw : w = 0 := by omega
  subst w
  interval_cases u <;> interval_cases v <;> norm_num [dirWidth,NonzeroDir] at *

theorem width43_ge3 (u v w : ℤ) (hnz : NonzeroDir u v w) :
    3 ≤ dirWidth 3 10 43 u v w := by
  by_contra h
  have h3 : dirWidth 3 10 43 u v w ≤ 3 := by omega
  rcases width43_le3_unique u v w hnz h3 with h' | h' <;>
    rcases h' with ⟨rfl,rfl,rfl⟩ <;> norm_num [dirWidth] at h

theorem width17_attained : dirWidth 3 5 17 (-3) (-2) 1 = 3 := by decide

theorem width43_attained : dirWidth 3 10 43 1 0 0 = 3 := by decide

theorem missing_plane17 (r s t : ℤ) (h : Inside 3 5 17 r s t) :
    -3*r-2*s+t ≠ -1 := by
  rw [inside17] at h
  omega

theorem missing_plane43 (r s t : ℤ) (h : Inside 3 10 43 r s t) :
    r = 1 := by rw [inside43] at h; omega

/-- In every minimizing signed direction of the stronger witness there is an
    intervening integral layer (between the four vertex values) with no
    interior lattice point. -/
theorem every_minimizer_gap43 (u v w : ℤ) (hnz : NonzeroDir u v w)
    (h : dirWidth 3 10 43 u v w = 3) :
    ∃ q : ℤ,
      min (min 0 u) (min v (3*u+10*v+43*w)) < q ∧
      q < max (max 0 u) (max v (3*u+10*v+43*w)) ∧
      ∀ r s t : ℤ, Inside 3 10 43 r s t → u*r+v*s+w*t ≠ q := by
  rcases width43_le3_unique u v w hnz h.le with hh|hh
  · rcases hh with ⟨rfl,rfl,rfl⟩
    refine ⟨2,by decide,by decide,?_⟩
    intro r s t ht
    have hr := missing_plane43 r s t ht
    omega
  · rcases hh with ⟨rfl,rfl,rfl⟩
    refine ⟨-2,by decide,by decide,?_⟩
    intro r s t ht
    have hr := missing_plane43 r s t ht
    omega

#print axioms inside_iff_positiveBary
#print axioms closed_iff_closedBary
#print axioms direction_bounds
#print axioms inside17
#print axioms inside43
#print axioms clean17
#print axioms clean43
#print axioms width17_ge3
#print axioms width43_le3_unique
#print axioms width43_ge3
#print axioms width17_attained
#print axioms width43_attained
#print axioms missing_plane17
#print axioms missing_plane43
#print axioms every_minimizer_gap43
end D5.S3.Combinatorics.Geometry.LatticeTetrahedra.ReznickLatticeWidth
