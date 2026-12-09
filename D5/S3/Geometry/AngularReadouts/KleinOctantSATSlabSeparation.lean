/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSlabSeparation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSlabSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: All finite prefixes of the translating construction have disjoint open tetrahedra. Closed cells in nonadjacent layers are disjoint and adjacent layers meet only in the intervening plane. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabFaces

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabSeparation
set_option autoImplicit false

open KleinOctantSATTranslatingSlab KleinOctantSATSlabFaces Finset

private theorem left_vertex : ∀ c : Fin 5, ∃ k ∈ verts c, k≠1 ∧ k≠6 ∧ k≠7 := by decide +kernel
private theorem right_vertex : ∀ c : Fin 5, (1 : Fin 8)∈verts c := by decide +kernel

def interior (V : Fin 8 → Pt ℝ) (c : Fin 5) (P : Pt ℝ) :=
  ∃ w, Weights V (verts c) P w ∧ ∀ k∈verts c,0<w k

private theorem horizontal (x p r s : ℝ) (k : Fin 8) (hr : 0<r) :
    x≤points x p r s k 0 ∧ points x p r s k 0≤x+r := by
  fin_cases k <;> simp [points,hr.le]

private theorem between {x p r s : ℝ} (hr : 0<r) {S P w} (h : Weights (points x p r s) S P w) :
    x≤P 0 ∧ P 0≤x+r := by
  have bound k := horizontal x p r s k hr
  have bot := Finset.sum_le_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_left (bound k).1 (h.nonneg k))
  have top := Finset.sum_le_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_left (bound k).2 (h.nonneg k))
  rw [←Finset.sum_mul,h.mass,one_mul,←h.point] at bot top
  exact ⟨bot,top⟩

theorem strict_between {x p r s : ℝ} (hr : 0<r) {c P} (h : interior (points x p r s) c P) :
    x<P 0 ∧ P 0<x+r := by
  obtain ⟨w,g,pos⟩ := h
  have bound k := horizontal x p r s k hr
  obtain ⟨j,hj,e1,e6,e7⟩ := left_vertex c
  have xj : points x p r s j 0=x := by fin_cases j <;> simp_all [points]
  have bot := Finset.sum_lt_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_left (bound k).1 (g.nonneg k))
    ⟨1,mem_univ _,mul_lt_mul_of_pos_left (by simpa [points] using hr : x<points x p r s 1 0) (pos 1 (right_vertex c))⟩
  have top := Finset.sum_lt_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_left (bound k).2 (g.nonneg k))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_left (by rw [xj]; linarith : points x p r s j 0<x+r) (pos j hj)⟩
  rw [←Finset.sum_mul,g.mass,one_mul,←g.point] at bot top
  exact ⟨bot,top⟩

theorem separated {r : ℕ → ℝ} (pos : ∀ n,0<r n) {n m : ℕ} (gap : n+1 < m) (i j : Fin 5) (P : Pt ℝ) :
    ¬ (hull (layer r n) (verts i) P ∧ hull (layer r m) (verts j) P) := by
  rintro ⟨⟨_,h⟩,⟨_,g⟩⟩
  have hi := (between (pos n) h).2
  have lo := (between (pos m) g).1
  have inc : StrictMono (base r) := strictMono_nat_of_lt_succ (fun k => by simp [base,pos])
  exact (not_le_of_gt (inc gap)) (lo.trans hi)

theorem touching_plane {r : ℕ → ℝ} (pos : ∀ n,0<r n) (n : ℕ) (i j : Fin 5) (P : Pt ℝ)
    (h : hull (layer r n) (verts i) P) (g : hull (layer r (n+1)) (verts j) P) :
    P 0=base r (n+1) := le_antisymm (between (pos n) h.choose_spec).2 (between (pos _) g.choose_spec).1

theorem different_layers {r : ℕ → ℝ} (pos : ∀ n,0<r n) {n m : ℕ} (lt : n < m) (i j : Fin 5) (P : Pt ℝ) :
    ¬ (interior (layer r n) i P ∧ interior (layer r m) j P) := by
  rintro ⟨h,g⟩
  have inc : StrictMono (base r) := strictMono_nat_of_lt_succ (fun k => by simp [base,pos])
  have hi := (strict_between (pos n) h).2
  have lo := (strict_between (pos m) g).1
  exact (not_lt_of_ge (inc.monotone lt)) (lo.trans hi)

theorem same_layer {x p r s : ℝ} (hp : 0<p) (hr : 0<r) (hs : s^2=1) {i j : Fin 5} (ij : i<j) (P : Pt ℝ) :
    ¬ (interior (points x p r s) i P ∧ interior (points x p r s) j P) := by
  rintro ⟨⟨w,h,pos⟩,⟨u,g,_⟩⟩
  obtain ⟨k,ki,kj⟩ := (by decide +kernel : ∀ a b : Fin 5, a<b → ∃ k∈verts a,k∉verts b) i j ij
  exact (pos k ki).ne' (intersection_support x p r s hp hr hs i j ij h g k (fun mem => kj (mem_inter.mp mem).2))


end D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabSeparation
