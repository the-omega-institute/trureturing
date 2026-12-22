/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/Geometry
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/Geometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict planar drawings and noncrossing parabolic two-segment edge paths. -/

/- Source: Hazel Everett, Sylvain Lazard, Giuseppe Liotta and Stephen Wismath,
Small Universal Point Sets for Planar Graphs, DOI 10.1007/s00454-009-9149-3,
and the Lean4Human 84F0 target, frozen at 222c809fa7c5dc3337995337edeaf426aa7655e5.
The independently checked construction is credited to the authors and the public
Lean4Human issue 2 discussion; original Lean contributions also remain available
under CC BY 4.0 in the pinned 84F0 research checkpoint. -/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

namespace OneBendTarget

abbrev Pt45 := EuclideanSpace ℝ (Fin 2)

def Drawing45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45) : Prop :=
  Function.Injective p ∧
    ∀ u v x y, G.Adj u v → G.Adj x y → s(u,v) ≠ s(x,y) →
      segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆
        p '' (({u,v} : Set (Fin n)) ∩ {x,y})

def Strict45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45) : Prop :=
  Drawing45 G p ∧ ∀ u v, G.Adj u v → ∀ w, p w ∈ segment ℝ (p u) (p v) → w = u ∨ w = v

def planar45 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p, Strict45 G p

def path45 {n : ℕ} (p : Fin n → Pt45) (b : Sym2 (Fin n) → Pt45)
    (i j : Fin n) : Set Pt45 :=
  segment ℝ (p i) (b s(i,j)) ∪ segment ℝ (b s(i,j)) (p j)

def oneBend45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45)
    (b : Sym2 (Fin n) → Pt45) : Prop :=
  Function.Injective p ∧
  (∀ i j, G.Adj i j →
    segment ℝ (p i) (b s(i,j)) ∩ segment ℝ (b s(i,j)) (p j) = {b s(i,j)}) ∧
  (∀ i j, G.Adj i j → ∀ w, p w ∈ path45 p b i j → w = i ∨ w = j) ∧
  ∀ i j u v, G.Adj i j → G.Adj u v → s(i,j) ≠ s(u,v) →
    path45 p b i j ∩ path45 p b u v ⊆
      p '' (({i,j} : Set (Fin n)) ∩ {u,v})

def UniversalStatement : Prop :=
  ∀ n : ℕ, ∃ P : Finset Pt45, P.card = n ∧
    ∀ G : SimpleGraph (Fin n), planar45 G →
      ∃ p b, oneBend45 G p b ∧ ∀ i, p i ∈ P

end OneBendTarget

open OneBendTarget

namespace OneBendLines

def upper (a d x : ℝ) : ℝ := (a+d)*x-a*d
def lower (d b x : ℝ) : ℝ := b^2-4*d*(x-b)

/-- Formula for the intersection of the two affine parts of an edge. -/
theorem bend_between (a d b : ℝ)
    (had : a ≤ 16*d) (hdb : d/2 < b) (hb : b < 0) :
    ∃ z : ℝ, d < z ∧ z < d/2 ∧ upper a d z = lower d b z := by
  have hd : d < 0 := by linarith
  have ha : a < 0 := by linarith
  have hdb' : d < b := by linarith
  have hslope : a+5*d < 0 := by linarith
  have hleft : lower d b d < upper a d d := by
    have hp := mul_pos_of_neg_of_neg (show d-b < 0 by linarith)
      (show 5*d+b < 0 by linarith)
    unfold lower upper
    nlinarith only [hp]
  have hright : upper a d (d/2) < lower d b (d/2) := by
    have hap := mul_le_mul_of_nonpos_right had hd.le
    have hbd := mul_pos_of_neg_of_neg hd hb
    unfold lower upper
    nlinarith [sq_nonneg b]
  let z := (a*d+b^2+4*d*b)/(a+5*d)
  have hEq : (a+5*d)*z = a*d+b^2+4*d*b := by
    dsimp [z]
    rw [mul_comm, div_mul_cancel₀ _ hslope.ne]
  refine ⟨z,?_,?_,?_⟩
  · by_contra! hz
    have hm := mul_le_mul_of_nonpos_left hz hslope.le
    unfold lower upper at hleft
    nlinarith only [hm,hEq,hleft]
  · by_contra! hz
    have hm := mul_le_mul_of_nonpos_left hz hslope.le
    unfold lower upper at hright
    nlinarith only [hm,hEq,hright]
  · unfold lower upper
    nlinarith only [hEq]

theorem upper_above_parabola (a d x : ℝ) (hax : a < x) (hxd : x < d) :
    x^2 < upper a d x := by
  have hp := mul_pos (sub_pos.mpr hax) (sub_pos.mpr hxd)
  unfold upper
  nlinarith only [hp]

theorem lower_below_parabola (d b x : ℝ) (hd : d < 0)
    (hxb : x < b) (hb : b < 0) :
    lower d b x < x^2 := by
  have hp := mul_pos_of_neg_of_neg (show x-b < 0 by linarith)
    (show x+b+4*d < 0 by linarith only [hxb,hb,hd])
  unfold lower
  nlinarith only [hp]

/-- A line segment on the upper arc is lower than a nested upper arc
whenever the latter starts weakly earlier and ends strictly later. -/
theorem nested_upper (a d A D x : ℝ) (ha : A ≤ a) (hd : d < D)
    (hax : a < x) (hxd : x ≤ d) :
    upper a d x < upper A D x := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ d-x by linarith)
  have h₂ := mul_pos (show 0 < x-A by linarith) (sub_pos.mpr hd)
  unfold upper
  nlinarith only [h₁,h₂]

/-- Nested lower arcs are separated on their common interior, with the
rightmost endpoint and the earlier mark determining the lower arc. -/
theorem nested_lower (d b w B x : ℝ)
    (hd : d < w) (hdneg : d < 0) (hB : B ≤ b) (hBb : b < 0)
    (hx : x < B) :
    lower d b x < lower w B x := by
  have h₁ := mul_pos (sub_pos.mpr hd) (show 0 < B-x by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ -b-B-4*d by linarith only [hB,hBb,hdneg])
  unfold lower
  nlinarith only [h₁,h₂]

/-- At and after its bend, the upper affine line is below the lower
affine line. Before the bend it lies above the lower line. -/
theorem affine_order_at_bend (a d b z x : ℝ)
    (hneg : a+5*d < 0) (heq : upper a d z = lower d b z) :
    (x ≤ z → lower d b x ≤ upper a d x) ∧
    (z ≤ x → upper a d x ≤ lower d b x) := by
  unfold upper lower at *
  constructor
  · intro hx
    have hm := mul_le_mul_of_nonpos_left hx hneg.le
    nlinarith only [hm,heq]
  · intro hx
    have hm := mul_le_mul_of_nonpos_left hx hneg.le
    nlinarith only [hm,heq]

end OneBendLines

namespace OneBendLines

noncomputable def height (a d b z x : ℝ) : ℝ :=
  if x ≤ z then upper a d x else lower d b x

theorem upper_ge_parabola (a d x : ℝ) (ha : a ≤ x) (hd : x ≤ d) :
    x^2 ≤ upper a d x := by
  have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd)
  unfold upper
  nlinarith only [h]

theorem upper_le_parabola_after (a d x : ℝ) (ha : a ≤ x) (hd : d ≤ x) :
    upper a d x ≤ x^2 := by
  have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd)
  unfold upper
  nlinarith only [h]

theorem lower_le_parabola (d b x : ℝ) (hd : d < 0) (hb : b < 0) (hx : x ≤ b) :
    lower d b x ≤ x^2 := by
  have h := mul_nonneg_of_nonpos_of_nonpos (show x-b ≤ 0 by linarith)
    (show x+b+4*d ≤ 0 by linarith only [hx,hb,hd])
  unfold lower
  nlinarith only [h]

/-- Two edges with ordered separated marks and no alternating endpoints on
either page have strictly separated heights, except at shared endpoints.
The page order assumptions already include the exclusion of vertices
between a mark and half that mark. -/
theorem separated_heights
    (a d b z A w B Z x : ℝ)
    (had : a < d) (hzh : z < d/2) (hb : b < 0)
    (hAw : A < w) (hwZ : w < Z) (hZh : Z < w/2)
    (hsep : d/2 < w)
    (upperOrder : A ≤ a ∨ d/2 < A)
    (lowerOrder : B ≤ b ∨ b < w)
    (bend₂ : upper A w Z = lower w B Z)
    (ha : a ≤ x) (hbx : x ≤ b) (hA : A ≤ x) (hBx : x ≤ B)
    (notShared : ¬ ((x = a ∨ x = b) ∧ (x = A ∨ x = B))) :
    height a d b z x < height A w B Z x := by
  have hwneg : w < 0 := by linarith only [hwZ,hZh]
  have hdneg : d < 0 := by linarith only [hsep,hwneg]
  have hzw : z < w := hzh.trans hsep
  by_cases hxz : x ≤ z
  · have hxZ : x ≤ Z := hxz.trans (hzw.trans hwZ).le
    unfold height
    rw [ite_eq_left hxz, ite_eq_left hxZ]
    have hAa : A ≤ a := by
      rcases upperOrder with h | h
      · exact h
      · linarith
    by_cases hxd : x ≤ d
    · by_cases hax : a < x
      · exact nested_upper a d A w x hAa (by linarith) hax hxd
      · have hxa : x=a := by linarith
        have hAx : A < x := by
          by_contra! h
          have he : x=A := by linarith
          exact notShared ⟨Or.inl hxa,Or.inl he⟩
        have hh := upper_above_parabola A w x hAx (by linarith)
        have he : upper a d x = x^2 := by rw [hxa]; unfold upper; ring
        linarith only [hh,he]
    · have hlo := upper_le_parabola_after a d x ha (le_of_not_ge hxd)
      have hhi := upper_above_parabola A w x (by linarith) (by linarith)
      exact hlo.trans_lt hhi
  · have hxz' : z < x := lt_of_not_ge hxz
    have hfloor : height A w B Z x ≥ lower w B x := by
      unfold height
      by_cases hxZ : x ≤ Z
      · rw [ite_eq_left hxZ]
        exact (affine_order_at_bend A w B Z x (by linarith) bend₂).1 hxZ
      · rw [ite_eq_right hxZ]
    have hfirst : height a d b z x = lower d b x := by unfold height; rw [ite_eq_right hxz]
    rw [hfirst]
    by_cases hxw : x < w
    · have hxZ : x ≤ Z := (hxw.trans hwZ).le
      unfold height
      rw [ite_eq_left hxZ]
      have hupper := upper_ge_parabola A w x hA hxw.le
      by_cases hxb : x < b
      · exact (lower_below_parabola d b x hdneg hxb hb).trans_le hupper
      · have hxe : x=b := by linarith
        have hAx : A < x := by
          by_contra! h
          have he : x=A := by linarith
          exact notShared ⟨Or.inr hxe,Or.inl he⟩
        have hlow := lower_le_parabola d b x hdneg hb hbx
        exact hlow.trans_lt (upper_above_parabola A w x hAx hxw)
    · have hBB : B ≤ b := by
        rcases lowerOrder with h | h
        · exact h
        · linarith
      by_cases hxB : x < B
      · exact (nested_lower d b w B x (by linarith) hdneg hBB hb hxB).trans_le hfloor
      · have hxe : x=B := by linarith
        have hxb : x < b := by
          by_contra! h
          have he : x=b := by linarith
          exact notShared ⟨Or.inr he,Or.inr hxe⟩
        have hlow := lower_below_parabola d b x hdneg hxb hb
        have he : lower w B x = x^2 := by rw [hxe]; unfold lower; ring
        linarith only [hfloor,hlow,he]

end OneBendLines

namespace OneBendLines

open Set

noncomputable def xy (x y : ℝ) : Pt45 := WithLp.toLp 2 ![x,y]

@[simp] theorem xy_zero (x y : ℝ) : xy x y 0 = x := rfl
@[simp] theorem xy_one (x y : ℝ) : xy x y 1 = y := rfl


theorem point_eq_xy (p : Pt45) : p = xy (p 0) (p 1) := by
  ext i
  fin_cases i <;> rfl

theorem segment_on_affine {p q v : Pt45} (m k : ℝ)
    (hpq : p 0 ≤ q 0) (hp : p 1 = m*p 0+k) (hq : q 1 = m*q 0+k)
    (hv : v ∈ segment ℝ p q) :
    p 0 ≤ v 0 ∧ v 0 ≤ q 0 ∧ v 1 = m*v 0+k := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hv
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  refine ⟨?_,?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_left hpq hs
    nlinarith only [hm,congrArg (fun t : ℝ => t*(p 0)) hrs]
  · have hm := mul_le_mul_of_nonneg_left hpq hr
    nlinarith only [hm,congrArg (fun t : ℝ => t*(q 0)) hrs]
  · rw [hp,hq]
    linear_combination k*hrs

noncomputable def bendTrace (a d b z : ℝ) : Set Pt45 :=
  segment ℝ (xy a (a^2)) (xy z (upper a d z)) ∪
    segment ℝ (xy z (upper a d z)) (xy b (b^2))

private theorem upper_segment (a d z : ℝ) (haz : a ≤ z) {v : Pt45}
    (hv : v ∈ segment ℝ (xy a (a^2)) (xy z (upper a d z))) :
    a ≤ v 0 ∧ v 0 ≤ z ∧ v 1 = upper a d (v 0) := by
  have h := segment_on_affine (a+d) (-a*d) (by simpa using haz)
    (by simp; ring) (by simp [upper,sub_eq_add_neg]) hv
  refine ⟨by simpa using h.1,by simpa using h.2.1,?_⟩
  unfold upper
  linarith only [h.2.2]

private theorem lower_segment (a d b z : ℝ) (hzb : z ≤ b)
    (heq : upper a d z = lower d b z) {v : Pt45}
    (hv : v ∈ segment ℝ (xy z (upper a d z)) (xy b (b^2))) :
    z ≤ v 0 ∧ v 0 ≤ b ∧ v 1 = lower d b (v 0) := by
  have h := segment_on_affine (-4*d) (b^2+4*d*b) (by simpa using hzb)
    (by simp [heq,lower]; ring) (by simp) hv
  refine ⟨by simpa using h.1,by simpa using h.2.1,?_⟩
  unfold lower
  linarith only [h.2.2]

/-- Every point of a two-segment edge has the scalar height used by the
separation theorem. -/
theorem trace_graph (a d b z : ℝ) (haz : a ≤ z) (hzb : z ≤ b)
    (heq : upper a d z = lower d b z) {v : Pt45}
    (hv : v ∈ bendTrace a d b z) :
    a ≤ v 0 ∧ v 0 ≤ b ∧ v 1 = height a d b z (v 0) := by
  rcases hv with hv | hv
  · obtain ⟨h1,h2,h3⟩ := upper_segment a d z haz hv
    refine ⟨h1,h2.trans hzb,?_⟩
    rw [height, ite_eq_left h2]
    exact h3
  · obtain ⟨h1,h2,h3⟩ := lower_segment a d b z hzb heq hv
    refine ⟨haz.trans h1,h2,?_⟩
    by_cases h : v 0 ≤ z
    · have hx : v 0 = z := le_antisymm h h1
      rw [height,ite_eq_left h,hx,heq]
      simpa [hx] using h3
    · rwa [height,ite_eq_right h]

/-- The two segments meet only at the selected bend. -/
theorem trace_segments_inter (a d b z : ℝ) (haz : a ≤ z) (hzb : z ≤ b)
    (heq : upper a d z = lower d b z) :
    segment ℝ (xy a (a^2)) (xy z (upper a d z)) ∩
      segment ℝ (xy z (upper a d z)) (xy b (b^2)) =
    {xy z (upper a d z)} := by
  ext v
  constructor
  · rintro ⟨hv₁,hv₂⟩
    obtain ⟨_,hi,hy⟩ := upper_segment a d z haz hv₁
    obtain ⟨hj,_,_⟩ := lower_segment a d b z hzb heq hv₂
    have hx : v 0 = z := le_antisymm hi hj
    rw [mem_singleton_iff,point_eq_xy v,hx,hy,hx]
  · intro h
    rw [mem_singleton_iff] at h
    subst v
    exact ⟨right_mem_segment ℝ _ _,left_mem_segment ℝ _ _⟩

/-- A vertex on the parabola cannot lie inside an edge when its abscissa
avoids the mark-to-bend transition interval. -/
theorem no_interior_parabola_vertex (a d b z x : ℝ)
    (ha : a < x) (hb : x < b) (hd : d < z) (hz : z < d/2) (hbneg : b < 0)
    (hposition : x < d ∨ d/2 < x) (hEq : upper a d z = lower d b z)
    (haz : a ≤ z) (hzb : z ≤ b) :
    xy x (x^2) ∉ bendTrace a d b z := by
  intro h
  have hgraph := (trace_graph a d b z haz hzb hEq h).2.2
  simp only [xy_zero,xy_one] at hgraph
  rcases hposition with hx | hx
  · have hlo := upper_above_parabola a d x ha hx
    rw [height,ite_eq_left (hx.trans hd).le] at hgraph
    linarith
  · have hdneg : d < 0 := by linarith
    have hhi := lower_below_parabola d b x hdneg hb hbneg
    rw [height,ite_eq_right (show ¬ x ≤ z by linarith)] at hgraph
    linarith

theorem height_left_endpoint (a d b z : ℝ) (haz : a ≤ z) :
    height a d b z a = a^2 := by
  rw [height,ite_eq_left haz]
  unfold upper
  ring

theorem height_right_endpoint (a d b z : ℝ) (hzb : z < b) :
    height a d b z b = b^2 := by
  rw [height,ite_eq_right (not_le.mpr hzb)]
  unfold lower
  ring

/-- The scalar separation argument implies the actual Euclidean segment
traces intersect only in shared endpoint sites. -/
theorem trace_intersection_subset
    (a d b z A w B Z : ℝ)
    (had : a < d) (hzh : z < d/2) (hb : b < 0)
    (hAw : A < w) (hwZ : w < Z) (hZh : Z < w/2)
    (haz : a ≤ z) (hzb : z < b) (hAZ : A ≤ Z) (hZB : Z < B)
    (hsep : d/2 < w)
    (upperOrder : A ≤ a ∨ d/2 < A)
    (lowerOrder : B ≤ b ∨ b < w)
    (bend₁ : upper a d z = lower d b z)
    (bend₂ : upper A w Z = lower w B Z) :
    bendTrace a d b z ∩ bendTrace A w B Z ⊆
      ({xy a (a^2),xy b (b^2)} : Set Pt45) ∩ {xy A (A^2),xy B (B^2)} := by
  intro v hv
  obtain ⟨hva,hvb,hy1⟩ := trace_graph a d b z haz hzb.le bend₁ hv.1
  obtain ⟨hvA,hvB,hy2⟩ := trace_graph A w B Z hAZ hZB.le bend₂ hv.2
  have shared : (v 0 = a ∨ v 0 = b) ∧ (v 0 = A ∨ v 0 = B) := by
    by_contra h
    have ht := separated_heights a d b z A w B Z (v 0) had hzh hb hAw hwZ hZh
      hsep upperOrder lowerOrder bend₂ hva hvb hvA hvB h
    linarith only [ht,hy1,hy2]
  have hvpar : v = xy (v 0) ((v 0)^2) := by
    have hval : v 1 = (v 0)^2 := by
      rcases shared.1 with h | h
      · rw [h] at hy1 ⊢
        exact hy1.trans (height_left_endpoint a d b z haz)
      · rw [h] at hy1 ⊢
        exact hy1.trans (height_right_endpoint a d b z hzb)
    exact (point_eq_xy v).trans (by rw [hval])
  refine ⟨?_,?_⟩
  · rcases shared.1 with h | h
    · rw [hvpar,h]
      simp
    · rw [hvpar,h]
      simp
  · rcases shared.2 with h | h
    · rw [hvpar,h]
      simp
    · rw [hvpar,h]
      simp

end OneBendLines

namespace OneBendLines

open Set

noncomputable def bendX (a d b : ℝ) : ℝ := (a*d+b^2+4*d*b)/(a+5*d)

theorem bendX_valid (a d b : ℝ)
    (had : a ≤ 16*d) (hdb : d/2 < b) (hb : b < 0) :
    d < bendX a d b ∧ bendX a d b < d/2 ∧
      upper a d (bendX a d b) = lower d b (bendX a d b) := by
  obtain ⟨z,hz₁,hz₂,he⟩ := bend_between a d b had hdb hb
  have hd : d < 0 := by linarith
  have ha : a < 0 := by linarith
  have hs : a+5*d ≠ 0 := by linarith
  have heq : (a+5*d)*z = a*d+b^2+4*d*b := by
    unfold upper lower at he
    nlinarith only [he]
  have hz : bendX a d b = z := by
    unfold bendX
    rw [div_eq_iff hs]
    linarith only [heq]
  rw [hz]
  exact ⟨hz₁,hz₂,he⟩

noncomputable def graphSites {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Pt45 :=
  xy (x i) ((x i)^2)

noncomputable def edgeBends {n : ℕ} (x : Fin n → ℝ)
    (mark : Sym2 (Fin n) → ℝ) : Sym2 (Fin n) → Pt45 :=
  Sym2.lift ⟨fun i j =>
    let a := min (x i) (x j)
    let b := max (x i) (x j)
    let d := mark s(i,j)
    let z := bendX a d b
    xy z (upper a d z), fun i j => by
      simp [min_comm,max_comm,Sym2.eq_swap]⟩

private theorem edgeBends_value {n : ℕ} (x : Fin n → ℝ)
    (mark : Sym2 (Fin n) → ℝ) (i j : Fin n) :
    edgeBends x mark s(i,j) =
      let a := min (x i) (x j)
      let b := max (x i) (x j)
      let d := mark s(i,j)
      let z := bendX a d b
      xy z (upper a d z) := rfl

private theorem path_is_trace {n : ℕ} (x : Fin n → ℝ)
    (mark : Sym2 (Fin n) → ℝ) (i j : Fin n) :
    path45 (graphSites x) (edgeBends x mark) i j =
      bendTrace (min (x i) (x j)) (mark s(i,j)) (max (x i) (x j))
        (bendX (min (x i) (x j)) (mark s(i,j)) (max (x i) (x j))) := by
  unfold path45
  rw [edgeBends_value]
  by_cases hij : x i ≤ x j
  · simp only [min_eq_left hij,max_eq_right hij]
    rfl
  · have hji : x j ≤ x i := le_of_not_ge hij
    simp only [min_eq_right hji,max_eq_left hji]
    unfold bendTrace graphSites
    rw [segment_symm ℝ (xy (x i) (x i^2)), segment_symm ℝ _ (xy (x j) (x j^2)),
      union_comm]

/-- The one-bend drawing follows from distinct separated numeric spine
marks and the two nonalternating page orders. -/
theorem graph_one_bend {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (mark : Sym2 (Fin n) → ℝ) (hinj : Function.Injective x)
    (negative : ∀ i, x i < 0)
    (spacing : ∀ i j, G.Adj i j →
      min (x i) (x j) ≤ 16*mark s(i,j) ∧ mark s(i,j)/2 < max (x i) (x j))
    (vertices_avoid : ∀ i j, G.Adj i j →
      ∀ k, x k < mark s(i,j) ∨ mark s(i,j)/2 < x k)
    (mark_inj : ∀ i j u v, G.Adj i j → G.Adj u v → s(i,j) ≠ s(u,v) →
      mark s(i,j) ≠ mark s(u,v))
    (pageOrder : ∀ i j u v, G.Adj i j → G.Adj u v → s(i,j) ≠ s(u,v) →
      mark s(i,j) < mark s(u,v) →
      mark s(i,j)/2 < mark s(u,v) ∧
      (min (x u) (x v) ≤ min (x i) (x j) ∨ mark s(i,j)/2 < min (x u) (x v)) ∧
      (max (x u) (x v) ≤ max (x i) (x j) ∨ max (x i) (x j) < mark s(u,v))) :
    oneBend45 G (graphSites x) (edgeBends x mark) := by
  have bends (i j : Fin n) (hij : G.Adj i j) :
      let a := min (x i) (x j)
      let b := max (x i) (x j)
      let d := mark s(i,j)
      let z := bendX a d b
      a < d ∧ d < z ∧ z < d/2 ∧ z < b ∧ b < 0 ∧
        upper a d z = lower d b z := by
    dsimp
    have hb : max (x i) (x j) < 0 := max_lt (negative i) (negative j)
    have hs := spacing i j hij
    have hd : mark s(i,j) < 0 := by linarith only [hs.2,hb]
    obtain ⟨h1,h2,h3⟩ := bendX_valid _ _ _ hs.1 hs.2 hb
    exact ⟨by linarith only [hs.1,hd],h1,h2,h2.trans hs.2,hb,h3⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i j h
    apply hinj
    have he := congrArg (fun p : Pt45 => p 0) h
    exact he
  · intro i j hij
    have hh := bends i j hij
    rw [edgeBends_value]
    dsimp
    by_cases h : x i ≤ x j
    · simp only [min_eq_left h,max_eq_right h] at hh ⊢
      exact trace_segments_inter _ _ _ _ (hh.1.trans hh.2.1).le hh.2.2.2.1.le hh.2.2.2.2.2
    · have h' : x j ≤ x i := le_of_not_ge h
      simp only [min_eq_right h',max_eq_left h'] at hh ⊢
      unfold graphSites
      rw [segment_symm ℝ (xy (x i) (x i^2)),segment_symm ℝ _ (xy (x j) (x j^2)),inter_comm]
      exact trace_segments_inter _ _ _ _ (hh.1.trans hh.2.1).le hh.2.2.2.1.le hh.2.2.2.2.2
  · intro i j hij k hk
    have hh := bends i j hij
    rw [path_is_trace] at hk
    have hr := trace_graph _ _ _ _ (hh.1.trans hh.2.1).le hh.2.2.2.1.le hh.2.2.2.2.2 hk
    change min (x i) (x j) ≤ x k ∧ x k ≤ max (x i) (x j) ∧ _ at hr
    by_contra! hne
    have hl : min (x i) (x j) < x k := by
      by_contra! hc
      have he := le_antisymm hr.1 hc
      rcases min_choice (x i) (x j) with h | h
      · exact hne.1 (hinj (he.symm.trans h))
      · exact hne.2 (hinj (he.symm.trans h))
    have hu : x k < max (x i) (x j) := by
      by_contra! hc
      have he := le_antisymm hr.2.1 hc
      rcases max_choice (x i) (x j) with h | h
      · exact hne.1 (hinj (he.trans h))
      · exact hne.2 (hinj (he.trans h))
    exact no_interior_parabola_vertex _ _ _ _ _ hl hu hh.2.1 hh.2.2.1 hh.2.2.2.2.1
      (vertices_avoid i j hij k) hh.2.2.2.2.2 (hh.1.trans hh.2.1).le hh.2.2.2.1.le hk
  · intro i j u v hij huv hne
    have h1 := bends i j hij
    have h2 := bends u v huv
    have hsplit (i j : Fin n) :
        ({xy (min (x i) (x j)) ((min (x i) (x j))^2),
           xy (max (x i) (x j)) ((max (x i) (x j))^2)} : Set Pt45) =
          graphSites x '' {i,j} := by
      rw [image_insert_eq,image_singleton]
      rcases le_total (x i) (x j) with h | h
      · simp [min_eq_left h,max_eq_right h,graphSites]
      · simp [min_eq_right h,max_eq_left h,graphSites,pair_comm]
    have inj : Function.Injective (graphSites x) := by
      intro a b he
      exact hinj (congrArg (fun p : Pt45 => p 0) he)
    rw [image_inter inj]
    rcases lt_or_gt_of_ne (mark_inj i j u v hij huv hne) with h | h
    · have hh := pageOrder i j u v hij huv hne h
      rw [path_is_trace,path_is_trace,← hsplit i j,← hsplit u v]
      exact trace_intersection_subset _ _ _ _ _ _ _ _ h1.1 h1.2.2.1 h1.2.2.2.2.1
        h2.1 h2.2.1 h2.2.2.1 (h1.1.trans h1.2.1).le h1.2.2.2.1
        (h2.1.trans h2.2.1).le h2.2.2.2.1 hh.1 hh.2.1 hh.2.2
        h1.2.2.2.2.2 h2.2.2.2.2.2
    · have hh := pageOrder u v i j huv hij hne.symm h
      rw [path_is_trace,path_is_trace,inter_comm,← hsplit i j,← hsplit u v,
        inter_comm ({xy (min (x i) (x j)) ((min (x i) (x j))^2),
           xy (max (x i) (x j)) ((max (x i) (x j))^2)} : Set Pt45)]
      exact trace_intersection_subset _ _ _ _ _ _ _ _ h2.1 h2.2.2.1 h2.2.2.2.2.1
        h1.1 h1.2.1 h1.2.2.1 (h2.1.trans h2.2.1).le h2.2.2.2.1
        (h1.1.trans h1.2.1).le h1.2.2.2.1 hh.1 hh.2.1 hh.2.2
        h2.2.2.2.2.2 h1.2.2.2.2.2

end OneBendLines
