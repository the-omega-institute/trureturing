/- GID: D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Geometry/OrderPolytopeCopies/Homothets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Distinct positive scaled translates and their unequal-scale intersections. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic

/-! Distinct positive scaled translates and their unequal-scale intersections. -/

namespace MouOrderPolytope

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × Plane × Plane

def chainVertex : Fin 3 ↪ Plane where
  toFun i := ![(0, 0), (0, 1), (1, 1)] i
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by norm_num at h)

abbrev VertexIndex := Fin 3 × Fin 3 × Fin 3

def vertex : VertexIndex ↪ Space :=
  chainVertex.prodMap (chainVertex.prodMap chainVertex)

def vertices : Finset Space := Finset.univ.map vertex

private theorem card_vertices : vertices.card = 27 := by
  simp [vertices, Fintype.card_prod]

/-- All six coordinates, in the order of the three paired chains. -/
def coordinate (i : Fin 6) (x : Space) : ℝ :=
  ![x.1.1, x.1.2, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2] i

private theorem coordinate_injective : Function.Injective (fun x i => coordinate i x) := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ ⟨⟨g, h⟩, ⟨i, j⟩, k, l⟩ eq
  have h0 := congrFun eq 0
  have h1 := congrFun eq 1
  have h2 := congrFun eq 2
  have h3 := congrFun eq 3
  have h4 := congrFun eq 4
  have h5 := congrFun eq 5
  change a = g at h0
  change b = h at h1
  change c = i at h2
  change d = j at h3
  change e = k at h4
  change f = l at h5
  simp_all

private theorem chainVertex_binary (i : Fin 3) :
    ((chainVertex i).1 = 0 ∨ (chainVertex i).1 = 1) ∧
    ((chainVertex i).2 = 0 ∨ (chainVertex i).2 = 1) := by
  fin_cases i <;> constructor <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem coordinate_binary (i : Fin 6) (v : VertexIndex) :
    coordinate i (vertex v) = 0 ∨ coordinate i (vertex v) = 1 := by
  rcases v with ⟨a, b, c⟩
  fin_cases i
  · exact (chainVertex_binary a).1
  · exact (chainVertex_binary a).2
  · exact (chainVertex_binary b).1
  · exact (chainVertex_binary b).2
  · exact (chainVertex_binary c).1
  · exact (chainVertex_binary c).2

structure Homothet where
  shift : Space
  scale : ℝ
  positive : 0 < scale

/-- Mou's scaled translate. The translation and the positive scale are both parameters. -/
def Homothet.point (p : Homothet) (x : Space) : Space :=
  p.shift + p.scale • x

private theorem Homothet.point_injective (p : Homothet) :
    Function.Injective p.point := by
  intro x y h
  exact (smul_right_injective Space p.positive.ne') (add_left_cancel h)

noncomputable def Homothet.copy (p : Homothet) : Finset Space :=
  vertices.map ⟨p.point, p.point_injective⟩

private theorem card_copy (p : Homothet) : p.copy.card = 27 := by
  simp [Homothet.copy, card_vertices]

theorem mem_copy {p : Homothet} {x : Space} :
    x ∈ p.copy ↔ ∃ v : VertexIndex, p.point (vertex v) = x := by
  rw [Homothet.copy, vertices, Finset.map_map]
  exact ⟨fun h => let ⟨v, _, hv⟩ := Finset.mem_map.mp h; ⟨v, hv⟩,
    fun ⟨v, hv⟩ => Finset.mem_map.mpr ⟨v, Finset.mem_univ _, hv⟩⟩

private theorem coordinate_point (p : Homothet) (i : Fin 6) (x : Space) :
    coordinate i (p.point x) = coordinate i p.shift + p.scale * coordinate i x := by
  fin_cases i <;> rfl

private theorem coord_diff (p : Homothet) {x y : Space}
    (hx : x ∈ p.copy) (hy : y ∈ p.copy) (i : Fin 6) :
    ∃ z : ℤ, (z = -1 ∨ z = 0 ∨ z = 1) ∧
      coordinate i x - coordinate i y = p.scale * (z : ℝ) := by
  obtain ⟨a, rfl⟩ := mem_copy.mp hx
  obtain ⟨b, rfl⟩ := mem_copy.mp hy
  rw [coordinate_point, coordinate_point]
  rcases coordinate_binary i a with h | h <;>
    rcases coordinate_binary i b with k | k <;> rw [h, k]
  · exact ⟨0, Or.inr (Or.inl rfl), by simp⟩
  · exact ⟨-1, Or.inl rfl, by push_cast; ring⟩
  · exact ⟨1, Or.inr (Or.inr rfl), by push_cast; ring⟩
  · exact ⟨0, Or.inr (Or.inl rfl), by simp⟩

private theorem scale_of_ne_coord (p : Homothet) {x y : Space}
    (hx : x ∈ p.copy) (hy : y ∈ p.copy) {i : Fin 6}
    (hne : coordinate i x ≠ coordinate i y) :
    |coordinate i x - coordinate i y| = p.scale := by
  obtain ⟨z, hz, he⟩ := coord_diff p hx hy i
  rcases hz with rfl | rfl | rfl
  · rw [he]
    simpa using abs_of_pos p.positive
  · exfalso
    apply hne
    apply sub_eq_zero.mp
    simpa using he
  · rw [he]
    simpa using abs_of_pos p.positive

private theorem eq_of_mem_copies_of_scale_ne {p q : Homothet} (hpq : p.scale ≠ q.scale)
    {x y : Space} (hx : x ∈ p.copy) (hx' : x ∈ q.copy)
    (hy : y ∈ p.copy) (hy' : y ∈ q.copy) : x = y := by
  apply coordinate_injective
  funext i
  by_contra hne
  exact hpq ((scale_of_ne_coord p hx hy hne).symm.trans (scale_of_ne_coord q hx' hy' hne))

open scoped Classical in
theorem card_inter_copy_le_one {p q : Homothet} (hpq : p.scale ≠ q.scale) :
    (p.copy ∩ q.copy).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_inter] at hx hy
  exact eq_of_mem_copies_of_scale_ne hpq hx.1 hx.2 hy.1 hy.2

private theorem coordinate_nonneg (p : Homothet) {x : Space} (hx : x ∈ p.copy)
    (i : Fin 6) : coordinate i p.shift ≤ coordinate i x := by
  obtain ⟨v, rfl⟩ := mem_copy.mp hx
  rw [coordinate_point]
  rcases coordinate_binary i v with hv | hv <;> rw [hv]
  · simp
  · simp [p.positive.le]

private theorem shift_mem (p : Homothet) : p.shift ∈ p.copy := by
  exact mem_copy.mpr ⟨(0, 0, 0), by
    have h : vertex (0, 0, 0) = 0 := rfl
    simp [Homothet.point, h]⟩

theorem copy_injective : Function.Injective Homothet.copy := by
  intro p q h
  have hp : p.shift ∈ q.copy := h ▸ shift_mem p
  have hq : q.shift ∈ p.copy := h.symm ▸ shift_mem q
  have he : p.shift = q.shift := coordinate_injective (funext fun i =>
    le_antisymm (coordinate_nonneg p hq i) (coordinate_nonneg q hp i))
  have hs : p.scale = q.scale := by
    by_contra hne
    classical
    have hle := card_inter_copy_le_one hne
    rw [← h, Finset.inter_self, card_copy] at hle
    omega
  cases p
  cases q
  congr

/-- At scale one all translated copies remain in the model, with arbitrary shift. -/
noncomputable def unitHomothet (a : Space) : Homothet := ⟨a, 1, by norm_num⟩

theorem point_unitHomothet (a x : Space) : (unitHomothet a).point x = a + x := by
  simp [unitHomothet, Homothet.point]

theorem chainVertex_spec (x : Plane) :
    x ∈ Finset.univ.map chainVertex ↔
    (x.1 = 0 ∨ x.1 = 1) ∧ (x.2 = 0 ∨ x.2 = 1) ∧ x.1 ≤ x.2 := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    refine ⟨(chainVertex_binary i).1, (chainVertex_binary i).2, ?_⟩
    fin_cases i
    · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
  · rintro ⟨ha, hb, hle⟩
    rcases x with ⟨a,b⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      dsimp at ha hb hle <;> subst a <;> subst b
    · exact ⟨0, Finset.mem_univ _, rfl⟩
    · exact ⟨1, Finset.mem_univ _, rfl⟩
    · norm_num at hle
    · exact ⟨2, Finset.mem_univ _, rfl⟩

end MouOrderPolytope
