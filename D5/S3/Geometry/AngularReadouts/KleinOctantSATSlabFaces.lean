/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSlabFaces
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSlabFaces
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer affine separators prove that any two closed tetrahedra in a translating slab intersect exactly in the convex hull of their common vertices, for every pair of positive side lengths. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTranslatingSlab

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabFaces
set_option autoImplicit false

open KleinOctantSATTranslatingSlab Finset
def verts (i : Fin 5) := univ.image (cell i)

structure Weights (V : Fin 8 → Pt ℝ) (S : Finset (Fin 8)) (p : Pt ℝ) (w : Fin 8 → ℝ) : Prop where
  nonneg : ∀ k, 0≤w k
  support : ∀ k, k∉S → w k=0
  mass : ∑ k,w k=1
  point : ∀ i,p i=∑ k,w k*V k i

def hull (V : Fin 8 → Pt ℝ) (S : Finset (Fin 8)) (p : Pt ℝ) := ∃ w, Weights V S p w

theorem mono {V S T P} (h : S⊆T) : hull V S P → hull V T P := by
  rintro ⟨w,g⟩
  exact ⟨w,{g with support := fun i hi => g.support i (fun a => hi (h a))}⟩

def form (f : Pt ℝ) (t : ℝ) (P : Pt ℝ) := t+∑ i,f i*P i

theorem average {V S P w} (h : Weights V S P w) (f : Pt ℝ) (t : ℝ) :
    form f t P=∑ k,w k*form f t (V k) := by
  simp only [form,h.point,mul_add,Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_mul,h.mass,one_mul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem cut {V S P w} (h : Weights V S P w) (f : Pt ℝ) (t : ℝ) (side : ∀ i∈S,0≤form f t (V i)) :
    0≤form f t P ∧ (form f t P≤0 → ∀ i, 0<form f t (V i) → w i=0) := by
  have each i : 0≤w i*form f t (V i) := by
    by_cases hi : i∈S
    · exact mul_nonneg (h.nonneg i) (side _ hi)
    · simp [h.support i hi]
  rw [average h]
  refine ⟨sum_nonneg (fun i _ => each i),fun bound i pos => ?_⟩
  have single := single_le_sum (s:=univ) (fun j _ => each j) (mem_univ i)
  exact (mul_eq_zero.mp (le_antisymm (single.trans bound) (each i))).resolve_right pos.ne'

private def cert : Fin 5 → Fin 5 → Fin 3 → ℤ :=
  ![![![0,0,0],![0,0,1],![0,1,1],![1,2,2],![1,1,2]],
    ![![0,0,0],![0,0,0],![0,1,0],![1,2,1],![1,1,1]],
    ![![0,0,0],![0,0,0],![0,0,0],![1,1,1],![2,1,2]],
    ![![0,0,0],![0,0,0],![0,0,0],![0,0,0],![1,0,1]],
    ![![0,0,0],![0,0,0],![0,0,0],![0,0,0],![0,0,0]]]

private def coeffs (a b c : ℤ) : Fin 8 → ℤ × ℤ :=
  ![(a,0),(0,0),(a,b),(a,c),(a-b,0),(a-c,0),(-b,0),(-c,0)]

private def row (i j : Fin 5) := coeffs (cert i j 0) (cert i j 1) (cert i j 2)

private theorem checks : ∀ i j : Fin 5, i<j → ∀ k : Fin 8,
    (k∈verts i → 0≤(row i j k).1 ∧ 0≤(row i j k).2) ∧
    (k∈verts j → (row i j k).1≤0 ∧ (row i j k).2≤0) ∧
    (k∈verts i → k∉verts j → 0<(row i j k).1 ∨ 0<(row i j k).2) := by decide +kernel

private theorem evaluations (a b c : ℤ) (x p r s : ℝ) (hs : s^2=1) (k : Fin 8) :
    form ![-(a:ℝ),s*b,s*c] ((a:ℝ)*(x+r)) (points x p r s k)=
    (coeffs a b c k).1*r+(coeffs a b c k).2*p := by
  fin_cases k <;> simp [form,points,coeffs,Fin.sum_univ_three] <;> ring_nf <;> simp [hs]

theorem intersection_support (x p r s : ℝ) (hp : 0<p) (hr : 0<r) (hs : s^2=1) (i j : Fin 5) (ij : i<j)
    {P w u} (h : Weights (points x p r s) (verts i) P w) (g : Weights (points x p r s) (verts j) P u) :
    ∀ k, k∉verts i ∩ verts j → w k=0 := by
  let v := cert i j
  let f : Pt ℝ := ![-(v 0:ℝ),s*(v 1),s*(v 2)]
  let t := (v 0:ℝ)*(x+r)
  have ev k : form f t (points x p r s k)=(row i j k).1*r+(row i j k).2*p :=
    evaluations _ _ _ _ _ _ _ hs _
  have left k (hk : k∈verts i) : 0≤form f t (points x p r s k) := by
    rw [ev]; obtain ⟨a,b⟩ := (checks i j ij k).1 hk
    exact add_nonneg (mul_nonneg (by exact_mod_cast a) hr.le) (mul_nonneg (by exact_mod_cast b) hp.le)
  have right k (hk : k∈verts j) : form f t (points x p r s k)≤0 := by
    rw [ev]; obtain ⟨a,b⟩ := (checks i j ij k).2.1 hk
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast a) hr.le)
      (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast b) hp.le)
  have nonpos : form f t P≤0 := by
    rw [average g]; apply sum_nonpos
    intro k _
    by_cases mem : k∈verts j
    · exact mul_nonpos_of_nonneg_of_nonpos (g.nonneg _) (right _ mem)
    · simp [g.support k mem]

  intro k outside
  by_cases hk : k∈verts i
  · have miss : k∉verts j := fun mem => outside (mem_inter.mpr ⟨hk,mem⟩)
    apply (cut h f t left).2 nonpos
    rw [ev]
    obtain ⟨a,b⟩ := (checks i j ij k).1 hk
    rcases (checks i j ij k).2.2 hk miss with pos | pos
    · exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast pos) hr) (mul_nonneg (by exact_mod_cast b) hp.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by exact_mod_cast a) hr.le) (mul_pos (by exact_mod_cast pos) hp)
  · exact h.support k hk


theorem intersection (x p r s : ℝ) (hp : 0<p) (hr : 0<r) (hs : s^2=1) (i j : Fin 5) (ij : i<j) (P : Pt ℝ) :
    let V := points x p r s
    hull V (verts i) P ∧ hull V (verts j) P ↔ hull V (verts i ∩ verts j) P := by
  dsimp only
  constructor
  · rintro ⟨⟨w,h⟩,⟨u,g⟩⟩
    exact ⟨w,{h with support := intersection_support x p r s hp hr hs i j ij h g}⟩
  · intro h
    exact ⟨mono inter_subset_left h,mono inter_subset_right h⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabFaces
