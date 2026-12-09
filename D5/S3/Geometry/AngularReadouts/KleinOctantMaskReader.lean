/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantMaskReader
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantMaskReader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On a power-of-two baseline a free color row and slack 34 split the root offset, while another physical numerator compares the selected part with a threshold. Every such array has compatible lifts at all signed roots. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantEndpointLifts

namespace D5.S3.Geometry.AngularReadouts.KleinOctantMaskReader
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedSpectrum KleinOctantFoldedInterval KleinOctantEndpointLifts
open KleinOctantFoldedAnchors (free)
private def vertex (p d y q : ℤ) (v : Vertex) (j : Color) : ℤ :=
  if v=3 then ![p+q-y,p+y,p-q] j
  else if v=8 ∨ v=7 ∨ v=10 then p
  else (2*p-d)*(lift (0,0) (coord v j)).2+(p+d)*(lift (0,1) (coord v j)).2
private def corner (p d y q : ℤ) := pack (vertex p d y q) (fun e =>
  3*p-vertex p d y q (forbid e).1 (forbid e).2.2-vertex p d y q (forbid e).2.1 (forbid e).2.2)
private def a := corner 1 0 0 0
private def b := corner 4 1 0 0
private def c := corner 4 1 1 0
private def t := corner 4 0 0 1
private def z (k : ℤ) (j : Fin 107) := (lift (0,k) j).2
def data (p d y q : ℤ) (j : Fin 107) :=
  (p-4*d-4*q)*a j+(d-y)*b j+y*c j+q*t j
def signed (k : ℤ) (j : Fin 107) := (1-k)*z 0 j+k*z 1 j
private theorem table :
    equations 3 a ∧ equations 12 b ∧ equations 12 c ∧ equations 12 t ∧ equations 1 (z 0) ∧ equations 1 (z 1) ∧
    ∀ j, 0≤a j ∧ 0≤b j ∧ 0≤c j ∧ 0≤t j ∧ (a j=0 → b j=0 → z 0 j=0 ∧ z 1 j=0) := by
  unfold equations; decide +kernel

theorem rows_ok (p d y q k : ℤ) : equations (3*p) (data p d y q) ∧ equations 1 (signed k) := by
  obtain ⟨A,B,C,T,L,R,_⟩ := table
  constructor
  · refine ⟨fun r => ?_,fun e he => ?_⟩
    · unfold data; linear_combination (p-4*d-4*q)*A.1 r+(d-y)*B.1 r+y*C.1 r+q*T.1 r
    · simp [data,A.2 e he,B.2 e he,C.2 e he,T.2 e he]
  · refine ⟨fun r => ?_,fun e he => ?_⟩
    · unfold signed; linear_combination (1-k)*L.1 r+k*R.1 r
    · simp [signed,L.2 e he,R.2 e he]

/-- Common vanishing coordinates of the two corners carrying positive weights. -/
def zeroCoords : Finset (Fin 107) := Finset.univ.filter fun j => a j=0 ∧ b j=0

theorem zero_count : zeroCoords.card=21 := by decide +kernel

theorem data_zero_iff {p d y q : ℤ} (margin : 4*d+4*q<p) (lt : y<d) (hy : 0≤y) (hq : 0≤q)
    (j : Fin 107) : data p d y q j=0 ↔ j∈zeroCoords := by
  obtain ⟨_,_,_,_,_,_,h⟩ := table
  obtain ⟨A,B,C,T,_⟩ := h j
  have common : ∀ k : Fin 107, a k=0 → b k=0 → c k=0 ∧ t k=0 := by decide +kernel
  simp only [zeroCoords,Finset.mem_filter,Finset.mem_univ,true_and,data]
  constructor
  · intro eq
    have ha : 0<p-4*d-4*q := by omega
    have hb : 0<d-y := by omega
    have la := mul_nonneg ha.le A
    have lb := mul_nonneg hb.le B
    have lc := mul_nonneg hy C
    have ld := mul_nonneg hq T
    constructor
    · by_contra! nz; have := mul_pos ha (show 0<a j by omega); omega
    · by_contra! nz; have := mul_pos hb (show 0<b j by omega); omega
  · rintro ⟨ha,hb⟩
    obtain ⟨hc,ht⟩ := common j ha hb
    simp [ha,hb,hc,ht]

theorem support {p d y q : ℤ} (margin : 4*d+4*q<p) (lt : y<d) (hy : 0≤y) (hq : 0≤q)
    (k : ℤ) (j : Fin 107) : 0≤data p d y q j ∧ (data p d y q j=0 → signed k j=0) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := table
  obtain ⟨A,B,C,T,Z⟩ := h j
  constructor
  · unfold data
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by omega) A) (mul_nonneg (by omega) B))
      (mul_nonneg hy C)) (mul_nonneg hq T)
  · intro hz
    have e := (data_zero_iff margin lt hy hq j).mp hz
    obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp e).2
    obtain ⟨l,r⟩ := Z ha hb
    simp [signed,l,r]

def probes : Fin 7 → Fin 107 := ![coord 0 2,slack 47,coord 4 2,coord 3 0,coord 3 1,coord 3 2,slack 34]
private theorem probes_ok : ∀ i : Fin 7,
    (a (probes i),b (probes i),c (probes i),t (probes i))=
      (![(2,7,7,8),(1,8,8,4),(1,2,2,4),(1,4,3,5),(1,4,5,4),(1,4,4,3),(0,1,0,0)] :
        Fin 7 → ℤ × ℤ × ℤ × ℤ) i := by decide +kernel

theorem readout (p d y q : ℤ) : ∀ i : Fin 7, data p d y q (probes i)=
    (![2*p-d,p+4*d,p-2*d,p+q-y,p+y,p-q,d-y] : Fin 7 → ℤ) i := by
  intro i
  obtain ⟨ha,ha'⟩ := Prod.mk.inj (probes_ok i)
  obtain ⟨hb,hb'⟩ := Prod.mk.inj ha'
  obtain ⟨hc,ht⟩ := Prod.mk.inj hb'
  unfold data; rw [ha,hb,hc,ht]
  fin_cases i <;> dsimp [Fin.induction.go] <;> ring

theorem free_rest (p d y q : ℤ) (v : Vertex) (hv : v=8 ∨ v=7 ∨ v=10) (j : Color) :
    data p d y q (coord v j)=p := by
  have vals : ∀ v : Vertex, v=8 ∨ v=7 ∨ v=10 → ∀ j : Color,
      (a (coord v j),b (coord v j),c (coord v j),t (coord v j))=(1,4,4,4) := by decide +kernel
  obtain ⟨ha,h⟩ := Prod.mk.inj (vals v hv j)
  obtain ⟨hb,h⟩ := Prod.mk.inj h
  obtain ⟨hc,ht⟩ := Prod.mk.inj h
  unfold data; rw [ha,hb,hc,ht]; ring

theorem signed_ports (k : ℤ) :
    signed k (coord 0 2)=1-k ∧ signed k (slack 47)=4*k-1 ∧ signed k (coord 4 2)=1-2*k := by
  have facts : (z 0 (coord 0 2),z 1 (coord 0 2),z 0 (slack 47),z 1 (slack 47),
      z 0 (coord 4 2),z 1 (coord 4 2))=(1,0,-1,3,1,-1) := by decide +kernel
  simp only [Prod.mk.injEq] at facts
  obtain ⟨a,b,c,d,e,f⟩ := facts
  simp only [signed,a,b,c,d,e,f]
  refine ⟨?_,?_,?_⟩ <;> ring


/-- Moving one unit of the selected numerator changes no physical coordinate
by more than one unit, including every incident slack. -/
theorem unit_step (p d : ℤ) (j : Fin 107) : |data p d 1 0 j-data p d 0 0 j|≤1 := by
  have small : ∀ k : Fin 107, |c k-b k|≤1 := by decide +kernel
  have eq : data p d 1 0 j-data p d 0 0 j=c j-b j := by unfold data; ring
  rw [eq]; exact small j

end D5.S3.Geometry.AngularReadouts.KleinOctantMaskReader
