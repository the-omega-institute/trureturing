/- GID: D5/S3/Combinatorics/Geometry/LatticeTetrahedra/DuongCanonicalTetrahedron
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/LatticeTetrahedra/DuongCanonicalTetrahedron
   mirror-E: none(waiver:literal-duong-canonical-lattice-coordinates)
   anchors: [mathlib/module/Mathlib.Data.Int.Basic]
   utility: none
   digest: Integral affine equivalence and exact all-parameter interior geometry of Duong's extremal tetrahedra. -/
import D5.S3.Combinatorics.Geometry.LatticeTetrahedra.ReznickLatticeWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace D5.S3.Combinatorics.Geometry.LatticeTetrahedra.DuongCanonicalTetrahedron
open D5.S3.Combinatorics.Geometry.LatticeTetrahedra.ReznickLatticeWidth

def forward (k x y z : ℤ) : ℤ × ℤ × ℤ :=
  (2*k*x-y+1,(4*k+3)*x-z,(12*k+8)*x-3*z)

def inverse (k X Y Z : ℤ) : ℤ × ℤ × ℤ :=
  let x := 3*Y-Z
  (x,2*k*x+1-X,(4*k+3)*x-Y)

/-- Literal integer affine inverse, at every integer point. -/
theorem inverse_forward (k x y z : ℤ) :
    inverse k (forward k x y z).1 (forward k x y z).2.1 (forward k x y z).2.2 = (x,y,z) := by
  simp only [forward,inverse,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem forward_inverse (k X Y Z : ℤ) :
    forward k (inverse k X Y Z).1 (inverse k X Y Z).2.1 (inverse k X Y Z).2.2 = (X,Y,Z) := by
  simp only [forward,inverse,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem forward_vertices (k : ℤ) :
    forward k 0 0 0=(1,0,0) ∧
    forward k 1 0 0=(2*k+1,4*k+3,12*k+8) ∧
    forward k 0 1 0=(0,0,0) ∧
    forward k 3 (6*k+1) (12*k+8)=(0,1,0) := by
  norm_num [forward]
  exact ⟨by ring,by ring,by ring⟩

/-- Actual barycentric numerator permutation under the affine map.
The four input weights correspond to vertices 0,e1,e2,v; the output weights
are the permutation (l₂,l₀,l₃,l₁). -/
theorem forward_bary (k x y z l₀ l₁ l₂ l₃ : ℤ)
    (hSum : l₀+l₁+l₂+l₃=12*k+8)
    (hx : (12*k+8)*x=l₁+3*l₃)
    (hy : (12*k+8)*y=l₂+(6*k+1)*l₃)
    (hz : z=l₃) :
    (12*k+8)*(forward k x y z).1=l₀+(2*k+1)*l₁ ∧
    (12*k+8)*(forward k x y z).2.1=l₃+(4*k+3)*l₁ ∧
    (forward k x y z).2.2=l₁ := by
  simp only [forward]
  constructor
  · calc
      _ = 2*k*((12*k+8)*x)-(12*k+8)*y+(12*k+8) := by ring
      _ = _ := by rw [hx,hy,←hSum]; ring
  constructor
  · calc
      _ = (4*k+3)*((12*k+8)*x)-(12*k+8)*z := by ring
      _ = _ := by rw [hx,hz]; ring
  · rw [hx,hz]; ring

theorem inverse_bary (k X Y Z l₀ l₁ l₂ l₃ : ℤ)
    (hSum : l₀+l₁+l₂+l₃=12*k+8)
    (hX : (12*k+8)*X=l₁+(2*k+1)*l₃)
    (hY : (12*k+8)*Y=l₂+(4*k+3)*l₃)
    (hZ : Z=l₃) :
    (12*k+8)*(inverse k X Y Z).1=l₃+3*l₂ ∧
    (12*k+8)*(inverse k X Y Z).2.1=l₀+(6*k+1)*l₂ ∧
    (inverse k X Y Z).2.2=l₂ := by
  simp only [inverse]
  constructor
  · calc
      _ = 3*((12*k+8)*Y)-(12*k+8)*Z := by ring
      _ = _ := by rw [hY,hZ]; ring
  constructor
  · calc
      _ = 2*k*(3*((12*k+8)*Y)-(12*k+8)*Z)+(12*k+8)-(12*k+8)*X := by ring
      _ = _ := by rw [hY,hZ,hX]; linear_combination -hSum
  · rw [hZ]
    calc
       _ = (12*k+8)*Y-(4*k+3)*l₃ := by ring
       _ = _ := by rw [hY]; ring

theorem forward_inside (k x y z : ℤ) :
    Inside 3 (6*k+1) (12*k+8) x y z ↔
    Inside (2*k+1) (4*k+3) (12*k+8) (forward k x y z).1 (forward k x y z).2.1 (forward k x y z).2.2 := by
  rw [inside_iff_positiveBary,inside_iff_positiveBary]
  constructor
  · rintro ⟨l₀,l₁,l₂,l₃,h₀,h₁,h₂,h₃,hSum,hx,hy,hz⟩
    obtain ⟨hX,hY,hZ⟩ := forward_bary k x y z l₀ l₁ l₂ l₃ hSum hx hy hz
    exact ⟨l₂,l₀,l₃,l₁,h₂,h₀,h₃,h₁,by omega,hX,hY,hZ⟩
  · rintro ⟨l₀,l₁,l₂,l₃,h₀,h₁,h₂,h₃,hSum,hX,hY,hZ⟩
    obtain ⟨hx,hy,hz⟩ := inverse_bary k _ _ _ l₀ l₁ l₂ l₃ hSum hX hY hZ
    have h := inverse_forward k x y z
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h
    have h3 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h
    rw [h1] at hx
    rw [h2] at hy
    rw [h3] at hz
    exact ⟨l₁,l₃,l₀,l₂,h₁,h₃,h₀,h₂,by omega,hx,hy,hz⟩

theorem forward_closed (k x y z : ℤ) :
    Closed 3 (6*k+1) (12*k+8) x y z ↔
    Closed (2*k+1) (4*k+3) (12*k+8) (forward k x y z).1 (forward k x y z).2.1 (forward k x y z).2.2 := by
  rw [closed_iff_closedBary,closed_iff_closedBary]
  constructor
  · rintro ⟨l₀,l₁,l₂,l₃,h₀,h₁,h₂,h₃,hSum,hx,hy,hz⟩
    obtain ⟨hX,hY,hZ⟩ := forward_bary k x y z l₀ l₁ l₂ l₃ hSum hx hy hz
    exact ⟨l₂,l₀,l₃,l₁,h₂,h₀,h₃,h₁,by omega,hX,hY,hZ⟩
  · rintro ⟨l₀,l₁,l₂,l₃,h₀,h₁,h₂,h₃,hSum,hX,hY,hZ⟩
    obtain ⟨hx,hy,hz⟩ := inverse_bary k _ _ _ l₀ l₁ l₂ l₃ hSum hX hY hZ
    have h := inverse_forward k x y z
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h
    have h3 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h
    rw [h1] at hx
    rw [h2] at hy
    rw [h3] at hz
    exact ⟨l₁,l₃,l₀,l₂,h₁,h₃,h₀,h₂,by omega,hx,hy,hz⟩

/-- Literal inside lattice points in the T(3,6k+1,12k+8) carrier.
All and only the k odd-height points lie on x=1,z=2y+1. -/
theorem canonical_inside_iff (k x y z : ℤ) (hk : 1 ≤ k) :
    Inside 3 (6*k+1) (12*k+8) x y z ↔
    x=1 ∧ z=2*y+1 ∧ k+1 ≤ y ∧ y ≤ 2*k := by
  let n : ℤ := 12*k+8
  have hn : 0 < n := by dsimp [n]; omega
  unfold Inside
  rw [show 3+(6*k+1)-1=6*k+3 by ring]
  change (0<z ∧ z<n ∧ 3*z<n*x ∧ (6*k+1)*z<n*y ∧ n*(x+y)<n+(6*k+3)*z) ↔ _
  constructor
  · rintro ⟨hz,hzn,hx,hy,hxy⟩
    let q := z/2
    have hp : z=2*q ∨ z=2*q+1 := by dsimp [q]; omega
    rcases hp with he|ho
    · have hy' : -3*z<n*(y-q) := by
        calc
          -3*z = (6*k+1)*z-n*q := by rw [he]; dsimp [n]; ring
          _ < _ := by rw [mul_sub]; omega
      have hxy' : n*(x+y-q)<n-z := by
        calc
          _ = n*(x+y)-n*q := by ring
          _ < n+(6*k+3)*z-n*q := by omega
          _ = _ := by rw [he]; dsimp [n]; ring
      have hs : 0<n*(x+y-q) := by rw [show n*(x+y-q)=n*x+n*(y-q) by ring]; omega
      have hW : 1 ≤ x+y-q := by
        by_contra! h
        have h' := mul_nonpos_of_nonneg_of_nonpos hn.le (show x+y-q≤0 by omega)
        omega
      have hmul := mul_le_mul_of_nonneg_left hW hn.le
      rw [mul_one] at hmul
      omega
    · have hy' : 6*k+4-3*z<n*(y-q) := by
        calc
          _ = (6*k+1)*z-n*q := by rw [ho]; dsimp [n]; ring
          _ < _ := by rw [mul_sub]; omega
      have hxy' : n*(x+y-q)<n+(6*k+4)-z := by
        calc
          _ = n*(x+y)-n*q := by ring
          _ < n+(6*k+3)*z-n*q := by omega
          _ = _ := by rw [ho]; dsimp [n]; ring
      have hs : 6*k+4<n*(x+y-q) := by rw [show n*(x+y-q)=n*x+n*(y-q) by ring]; omega
      have hW : 1 ≤ x+y-q := by
        by_contra! h
        have h' := mul_nonpos_of_nonneg_of_nonpos hn.le (show x+y-q≤0 by omega)
        omega
      have hW' : x+y-q ≤ 1 := by
        by_contra! h
        have h' := mul_le_mul_of_nonneg_left (show 2≤x+y-q by omega) hn.le
        rw [mul_comm n 2] at h'
        dsimp [n] at *
        omega
      have hW1 : x+y-q=1 := by omega
      rw [hW1,mul_one] at hxy'
      have hxx : 1≤x := by
        by_contra! h
        have h' := mul_nonpos_of_nonneg_of_nonpos hn.le (show x≤0 by omega)
        omega
      have hxx' : x≤1 := by
        by_contra! h
        have h' := mul_le_mul_of_nonneg_left (show y-q≤ -1 by omega) hn.le
        rw [mul_neg_one] at h'
        dsimp [n] at *
        omega
      have hx1 : x=1 := by omega
      have hyq : y=q := by omega
      rw [hx1,mul_one] at hx
      rw [hyq,sub_self,mul_zero] at hy'
      dsimp [n] at *
      omega
  · rintro ⟨rfl,hz,hy₀,hy₁⟩
    have hn0 : 0<z := by omega
    have hn1 : z<n := by dsimp [n]; omega
    have hx : 3*z<n*1 := by dsimp [n]; omega
    have hB : n*y-(6*k+1)*z=3*z-(6*k+4) := by rw [hz]; dsimp [n]; ring
    have hC : n+(6*k+3)*z-n*(1+y)=6*k+4-z := by rw [hz]; dsimp [n]; ring
    exact ⟨hn0,hn1,hx,by omega,by omega⟩

/-- The interior points are indexed bijectively by j=0,...,k−1. -/
theorem canonical_inside_index (k x y z : ℤ) (hk : 1≤k) :
    Inside 3 (6*k+1) (12*k+8) x y z ↔
    ∃ j : ℤ, 0≤j ∧ j<k ∧ x=1 ∧ y=k+1+j ∧ z=2*k+3+2*j := by
  rw [canonical_inside_iff k x y z hk]
  constructor
  · rintro ⟨hx,hz,hy0,hy1⟩
    exact ⟨y-k-1,by omega,by omega,hx,by omega,by omega⟩
  · rintro ⟨j,h0,h1,hx,hy,hz⟩
    exact ⟨hx,by omega,by omega,by omega⟩

private theorem no_multiple_between (n z m : ℤ) (hz : 0<z) (hzn : z<n)
    (hm : z=n*m) : False := by
  have hn : 0<n := by omega
  have hm1 : 1≤m := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos hn.le (show m≤0 by omega)
    omega
  have h' := mul_le_mul_of_nonneg_left hm1 hn.le
  rw [mul_one] at h'
  omega

/-- All literal closed lattice points are precisely the four vertices or
the interior points. This proves cleanness of the extremizer for every k≥1,
not just the interior count. -/
theorem canonical_clean (k x y z : ℤ) (hk : 1≤k) :
    Closed 3 (6*k+1) (12*k+8) x y z ↔
    Inside 3 (6*k+1) (12*k+8) x y z ∨
    (x=0 ∧ y=0 ∧ z=0) ∨ (x=1 ∧ y=0 ∧ z=0) ∨
    (x=0 ∧ y=1 ∧ z=0) ∨ (x=3 ∧ y=6*k+1 ∧ z=12*k+8) := by
  let n : ℤ := 12*k+8
  have hn : 0<n := by dsimp [n]; omega
  unfold Closed
  rw [show 3+(6*k+1)-1=6*k+3 by ring]
  change (0≤z ∧ z≤n ∧ 3*z≤n*x ∧ (6*k+1)*z≤n*y ∧ n*(x+y)≤n+(6*k+3)*z) ↔ _
  constructor
  · rintro ⟨hz,hzn,hx,hy,hxy⟩
    by_cases hz0 : z=0
    · rw [hz0,mul_zero] at hx hy
      rw [hz0,mul_zero,add_zero] at hxy
      have hx0 : 0≤x := by
        by_contra! h
        have h' := mul_neg_of_pos_of_neg hn h
        omega
      have hy0 : 0≤y := by
        by_contra! h
        have h' := mul_neg_of_pos_of_neg hn h
        omega
      have hsum : x+y≤1 := by
        by_contra! h
        have h' := mul_lt_mul_of_pos_left h hn
        rw [mul_one] at h'
        omega
      omega
    by_cases hzn' : z=n
    · have hxn : 3≤x := by
        by_contra! h
        have h' := mul_lt_mul_of_pos_left h hn
        rw [hzn',mul_comm 3 n] at hx
        omega
      have hyn : 6*k+1≤y := by
        by_contra! h
        have h' := mul_lt_mul_of_pos_left h hn
        rw [hzn',mul_comm (6*k+1) n] at hy
        omega
      have hsum : x+y≤6*k+4 := by
        by_contra! h
        have h' := mul_lt_mul_of_pos_left h hn
        rw [hzn'] at hxy
        have h'' : n*(6*k+4)=n+(6*k+3)*n := by ring
        omega
      omega
    have hzpos : 0<z := by omega
    have hzlt : z<n := by omega
    have hxlt : 3*z<n*x := by
      by_contra! h
      have he : 3*z=n*x := by omega
      have hm : z=n*((4*k+3)*x-z) := by
        calc
          z=(4*k+3)*(3*z)-n*z := by dsimp [n]; ring
          _=_ := by rw [he]; ring
      exact no_multiple_between n z _ hzpos hzlt hm
    have hylt : (6*k+1)*z<n*y := by
      by_contra! h
      have he : (6*k+1)*z=n*y := by omega
      have hm : z=n*((2*k+1)*y-k*z) := by
        calc
          z=(2*k+1)*((6*k+1)*z)-k*(n*z) := by dsimp [n]; ring
          _=_ := by rw [he]; ring
      exact no_multiple_between n z _ hzpos hzlt hm
    have hxylt : n*(x+y)<n+(6*k+3)*z := by
      by_contra! h
      have he : (6*k+3)*z=n*(x+y-1) := by rw [mul_sub,mul_one]; omega
      have hm : z=n*((6*k+3)*(x+y-1)-(3*k+1)*z) := by
        calc
          z=(6*k+3)*((6*k+3)*z)-(3*k+1)*(n*z) := by dsimp [n]; ring
          _=_ := by rw [he]; ring
      exact no_multiple_between n z _ hzpos hzlt hm
    left
    unfold Inside
    rw [show 3+(6*k+1)-1=6*k+3 by ring]
    exact ⟨hzpos,hzlt,hxlt,hylt,hxylt⟩
  · rintro (h|h|h|h|h)
    · unfold Inside at h
      rw [show 3+(6*k+1)-1=6*k+3 by ring] at h
      exact ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.1.le,h.2.2.2.2.le⟩
    · rcases h with ⟨rfl,rfl,rfl⟩; simp [hn.le]
    · rcases h with ⟨rfl,rfl,rfl⟩; simp [hn.le]
    · rcases h with ⟨rfl,rfl,rfl⟩; simp [hn.le]
    · rcases h with ⟨rfl,rfl,rfl⟩
      change 0≤n ∧ n≤n ∧ 3*n≤n*3 ∧ (6*k+1)*n≤n*(6*k+1) ∧ n*(3+(6*k+1))≤n+(6*k+3)*n
      refine ⟨hn.le,le_rfl,by rw [mul_comm],by rw [mul_comm],?_⟩
      have h : n*(3+(6*k+1))=n+(6*k+3)*n := by ring
      rw [h]

#print axioms canonical_clean

#print axioms inverse_forward
#print axioms forward_inverse
#print axioms forward_vertices
#print axioms forward_bary
#print axioms inverse_bary
#print axioms forward_inside
#print axioms forward_closed
#print axioms canonical_inside_iff
#print axioms canonical_inside_index

end D5.S3.Combinatorics.Geometry.LatticeTetrahedra.DuongCanonicalTetrahedron
