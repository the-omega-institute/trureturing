/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantParityProfiles
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantParityProfiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four independent unit transfers in the free vertex rows preserve every signed lift built from the canonical endpoint arrays. In each selected row exactly two numerator bits become odd. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantEndpointLifts

namespace D5.S3.Geometry.AngularReadouts.KleinOctantParityProfiles
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedSpectrum KleinOctantFoldedInterval KleinOctantEndpointLifts

/-- Signed affine coordinates give the two scaled endpoint arrays at (3,1)
and (2,1), without choosing an integer witness for the endpoint itself. -/
def endpointNum (d : ℤ) (j : Fin 107) :=
  (d-1)*(lift (0,0) j).2+(lift (0,1) j).2

abbrev Choice := Fin 4 → Bool
def site : Fin 4 → Vertex := ![3,8,7,10]
private def selected (b : Choice) (v : Vertex) : Bool :=
  if v=3 then b 0 else if v=8 then b 1 else if v=7 then b 2 else if v=10 then b 3 else false
private def dir (b : Choice) (v : Vertex) : Color → ℤ :=
  if selected b v then ![1,-1,0] else 0
def change (b : Choice) := pack (dir b) (fun e =>
  -dir b (forbid e).1 (forbid e).2.2-dir b (forbid e).2.1 (forbid e).2.2)

private theorem ends :
    equations 3 (endpointNum 3) ∧ equations 2 (endpointNum 2) ∧
    (∀ j, 0≤endpointNum 3 j ∧ 0≤endpointNum 2 j) ∧
    endpointNum 3 (coord 0 2)=2 ∧ endpointNum 2 (coord 0 2)=1 ∧
    endpointNum 3 (slack 47)=1 ∧ endpointNum 2 (slack 47)=2 ∧
    endpointNum 3 (coord 4 2)=1 ∧ endpointNum 2 (coord 4 2)=0 := by
  unfold equations
  decide +kernel

private theorem changes (b : Choice) : equations 0 (change b) ∧
    (∀ j, -2≤change b j ∧ (endpointNum 3 j=0 → endpointNum 2 j=0 → 0≤change b j)) ∧
    change b (coord 0 2)=0 ∧ change b (slack 47)=0 ∧ change b (coord 4 2)=0 := by
  revert b
  unfold equations
  decide +kernel

def num (a b : ℤ) (s : Choice) (j : Fin 107) := 4*(a*endpointNum 3 j+b*endpointNum 2 j)+change s j
def signed (t : ℤ) (j : Fin 107) := (1-2*t)*endpointNum 3 j+(3*t-1)*endpointNum 2 j

theorem rows_ok (a b t : ℤ) (s : Choice) :
    equations (4*(3*a+2*b)) (num a b s) ∧ equations 1 (signed t) := by
  have l := ends.1
  have r := ends.2.1
  have u := (changes s).1
  constructor
  · refine ⟨fun c => ?_,fun e he => ?_⟩
    · unfold num; linear_combination 4*a*l.1 c+4*b*r.1 c+u.1 c
    · simp [num,l.2 e he,r.2 e he,u.2 e he]
  · refine ⟨fun c => ?_,fun e he => ?_⟩
    · unfold signed; linear_combination (1-2*t)*l.1 c+(3*t-1)*r.1 c
    · simp [signed,l.2 e he,r.2 e he]

theorem supports_signed {a b : ℤ} (ha : 0<a) (hb : 0<b) (s : Choice) (t : ℤ) (j : Fin 107) :
    0≤num a b s j ∧ (num a b s j=0 → signed t j=0) := by
  obtain ⟨hl,hr⟩ := ends.2.2.1 j
  obtain ⟨bound,zero⟩ := (changes s).2.1 j
  by_cases l : endpointNum 3 j=0
  · by_cases r : endpointNum 2 j=0
    · simpa [num,signed,l,r] using zero l r
    · have pos := mul_pos hb (show 0<endpointNum 2 j by omega)
      have h : 0<num a b s j := by simp only [num,l,mul_zero,zero_add]; omega
      exact ⟨h.le,fun z => (h.ne' z).elim⟩
  · have pos := mul_pos ha (show 0<endpointNum 3 j by omega)
    have non := mul_nonneg hb.le hr
    have h : 0<num a b s j := by unfold num; omega
    exact ⟨h.le,fun z => (h.ne' z).elim⟩

theorem ports (a b t : ℤ) (s : Choice) :
    num a b s (coord 0 2)=4*(2*a+b) ∧ num a b s (slack 47)=4*(a+2*b) ∧
    num a b s (coord 4 2)=4*a ∧ signed t (coord 0 2)=1-t ∧
    signed t (slack 47)=4*t-1 ∧ signed t (coord 4 2)=1-2*t := by
  obtain ⟨l,r,v,w,x,y⟩ := ends.2.2.2
  obtain ⟨z,h,g⟩ := (changes s).2.2
  simp only [num,signed,l,r,v,w,x,y,z,h,g]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem residues (a b : ℤ) (s : Choice) (j : Fin 4) (c : Color) :
    num a b s (coord (site j) c)%4=(if s j then (![1,3,0] : Color → ℤ) c else 0) := by
  have act : selected s (site j)=s j := by fin_cases j <;> simp [selected,site]
  have eq (u : Fin 107) : num a b s u%4=change s u%4 := by unfold num; omega
  rw [eq,change,read_coord,dir,act]
  cases s j <;> fin_cases c <;> decide

def lowSum (u : Array107 ℤ) (v : Vertex) :=
  u (coord v 0)%2+u (coord v 1)%2+u (coord v 2)%2

theorem signature_bits (a b : ℤ) (s : Choice) (j : Fin 4) :
    lowSum (num a b s) (site j)=if s j then 2 else 0 := by
  have act : selected s (site j)=s j := by fin_cases j <;> simp [selected,site]
  have mod2 (i : Fin 107) : num a b s i%2=change s i%2 := by unfold num; omega
  simp only [lowSum,mod2,change,read_coord,dir,act]
  cases s j <;> decide +revert +kernel


end D5.S3.Geometry.AngularReadouts.KleinOctantParityProfiles
