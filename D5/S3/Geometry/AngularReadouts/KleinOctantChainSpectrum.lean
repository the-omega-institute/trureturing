/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantChainSpectrum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantChainSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An exact residue test characterizes every grid on the folded chain; its least common denominator is 2*4^m+3. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFoldedChain

namespace D5.S3.Geometry.AngularReadouts.KleinOctantChainSpectrum
set_option autoImplicit false

open KleinOctantFoldedChain KleinOctantFoldedInterval ColorSameLayerWire KleinOctantThirdsLink
open ColorSameLayerExpansion (grid grid_comp)

theorem root_grid {m D : ℕ} {f : Chain m} (h : onGrid D f) : grid D (mass (f 0)) :=
  grid_comp _ _ (h 0 (coord 0 2))

def rootAt (m D : ℕ) (k : ℤ) := ∃ f : Chain m, fits f ∧ onGrid D f ∧ (D:ℚ)*(mass (f 0)).1=k

theorem root_iff (m D : ℕ) (k : ℤ) (pos : 0<D) : rootAt m D k ↔
    0<3*k-D ∧ 2*4^m*(3*k-D)<D := by
  have d : (0:ℚ)<D := by exact_mod_cast pos
  constructor
  · rintro ⟨f,h,_,hk⟩
    obtain ⟨l,r⟩ := root_window h
    let t := (mass (f 0)).1
    change (D:ℚ)*t=k at hk
    have eq : (D:ℚ)*(3*t-1)=3*k-D := by linarith only [hk]
    have a : (0:ℚ)<3*k-D := eq ▸ mul_pos d l
    have b := mul_lt_mul_of_pos_left r d
    change (D:ℚ)*(2*4^m*(3*t-1))<(D:ℚ)*1 at b
    rw [show (D:ℚ)*(2*4^m*(3*t-1))=2*4^m*((D:ℚ)*(3*t-1)) by ring,eq,mul_one] at b
    exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  · rintro ⟨l,r⟩
    let x : A := ((k:ℚ)/D,0)
    have hk : (D:ℚ)*x.1=k := by dsimp [x]; field_simp
    have eq : (D:ℚ)*(3*x.1-1)=3*k-D := by linarith only [hk]
    have a : (0:ℚ)<3*k-D := by exact_mod_cast l
    have b : (2:ℚ)*4^m*(3*k-D)<D := by exact_mod_cast r
    rw [←eq] at a b
    have win : window m x.1 := by
      refine ⟨(mul_pos_iff_of_pos_left d).mp a,(mul_lt_mul_iff_right₀ d).mp ?_⟩
      calc (D:ℚ)*(2*4^m*(3*x.1-1)) = 2*4^m*((D:ℚ)*(3*x.1-1)) := by ring
           _ < (D:ℚ)*1 := by simpa using b
    refine ⟨_,(build_spec m x win).1,build_grid (x:=x) ⟨k,hk⟩,?_⟩
    rw [(build_spec m x win).2,hk]

theorem lattice (m D : ℕ) (pos : 0<D) : admits m D ↔
    ∃ k : ℤ, 0<3*k-D ∧ 2*4^m*(3*k-D)<D := by
  simp_rw [←root_iff m D _ pos]
  constructor
  · rintro ⟨f,h,g⟩
    obtain ⟨k,hk⟩ := root_grid g
    exact ⟨k,f,h,g,hk⟩
  · rintro ⟨_,f,h,g,_⟩; exact ⟨f,h,g⟩

theorem residue (m D : ℕ) (pos : 0<D) :
    admits m D ↔ (2:ℤ)*4^m*(3-(D:ℤ)%3)<D := by
  rw [lattice m D pos]
  have mul : (0:ℤ)≤2*4^m := by positivity
  constructor
  · rintro ⟨k,l,h⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by omega : 3-(D:ℤ)%3≤3*k-D) mul) h
  · intro h
    refine ⟨(D:ℤ)/3+1,by omega,?_⟩
    rwa [show 3*((D:ℤ)/3+1)-D=3-(D:ℤ)%3 by omega]

def leastD (m : ℕ) := 2*4^m+3
private theorem pow_mod (m : ℕ) : (4^m:ℤ)%3=1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ,Int.mul_emod,ih]; decide

theorem least (m : ℕ) : admits m (leastD m) ∧ ∀ D, 0<D → admits m D → leastD m≤D := by
  let p : ℤ := 4^m
  have mod3 : p%3=1 := pow_mod m
  have ppos : 0<p := by dsimp [p]; positivity
  have castD : ((leastD m:ℕ):ℤ)=2*p+3 := by simp [leastD,p]
  constructor
  · apply (residue m _ (by unfold leastD; positivity)).mpr
    rw [castD,show (2*p+3)%3=2 by omega]
    change 2*p*(3-2)<2*p+3
    omega
  · intro D pos yes
    have h := (residue m D pos).mp yes
    change 2*p*(3-(D:ℤ)%3)<D at h
    have lo : 2*p+3≤(D:ℤ) := by
      have rem : (D:ℤ)%3=0 ∨ (D:ℤ)%3=1 ∨ (D:ℤ)%3=2 := by omega
      rcases rem with r|r|r <;> rw [r] at h <;> omega
    rw [←castD] at lo
    exact_mod_cast lo


end D5.S3.Geometry.AngularReadouts.KleinOctantChainSpectrum
