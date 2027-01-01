/- GID: D5/S3/Combinatorics/Geometry/ConvexPacking/KallrathMicroscopicSpherePacking
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/ConvexPacking/KallrathMicroscopicSpherePacking
   mirror-E: none(waiver:literal-euclidean-sphere-counterexample)
   anchors: [mathlib/module/Mathlib.Analysis.InnerProductSpace.PiL2]
   utility: none
   digest: Exact Euclidean gap cube, actual convex-hull containment and arbitrary-grid disjoint ball packing for the noncongruent sphere asymptotic counterexample. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
set_option autoImplicit false
namespace D5.S3.Combinatorics.Geometry.ConvexPacking.KallrathMicroscopicSpherePacking

abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def pt (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

theorem dist_sq (p q : Space) :
    dist p q ^ 2 = (p 0-q 0)^2+(p 1-q 1)^2+(p 2-q 2)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]

private theorem sq_upper (x r : ℝ) (h₁ : -r≤x) (h₂ : x≤r) : x^2≤r^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (show 0≤r+x by linarith)]

private theorem sq_lower (x r : ℝ) (hr : 0≤r) (h : r≤x) : r^2≤x^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤x+r by linarith)]

def gapCube : Set Space :=
  {p | 19/20≤p 0 ∧ p 0≤21/20 ∧ 9/20≤p 1 ∧ p 1≤11/20 ∧ -(1/20)≤p 2 ∧ p 2≤1/20}

noncomputable def largeCenterZero : Space := pt 0 0 0
noncomputable def largeCenterOne : Space := pt (7/4) 0 0
noncomputable def gapCenter : Space := pt 1 0 0

noncomputable def largeHull : Set Space :=
  convexHull ℝ (Metric.closedBall largeCenterZero 1 ∪ Metric.closedBall largeCenterOne (3/4))

theorem gap_squared_controls (p : Space) (hp : p∈gapCube) :
    dist p gapCenter^2≤123/400 ∧ 442/400≤dist p largeCenterZero^2 ∧
    277/400≤dist p largeCenterOne^2 := by
  rcases hp with ⟨hx₀,hx₁,hy₀,hy₁,hz₀,hz₁⟩
  have a := sq_upper (p 0-1) (1/20) (by linarith) (by linarith)
  have b := sq_upper (p 1) (11/20) (by linarith) hy₁
  have c := sq_upper (p 2) (1/20) hz₀ hz₁
  have d := sq_lower (p 0) (19/20) (by norm_num) hx₀
  have e := sq_lower (p 1) (9/20) (by norm_num) hy₀
  have f := sq_lower (7/4-p 0) (14/20) (by norm_num) (by linarith)
  rw [dist_sq,dist_sq,dist_sq]
  simp [gapCenter,largeCenterZero,largeCenterOne,pt]
  constructor
  · nlinarith only [a,b,c]
  constructor
  · nlinarith only [d,e,sq_nonneg (p 2)]
  · nlinarith only [f,e,sq_nonneg (p 2)]

theorem gap_cube_avoids_large (p : Space) (hp : p∈gapCube) :
    p∉Metric.closedBall largeCenterZero 1 ∧ p∉Metric.closedBall largeCenterOne (3/4) := by
  obtain ⟨_,h₀,h₁⟩ := gap_squared_controls p hp
  constructor
  · intro h
    have hg := Metric.mem_closedBall.mp h
    have hsq := sq_upper (dist p largeCenterZero) 1 (by linarith [dist_nonneg (x:=p) (y:=largeCenterZero)]) hg
    linarith
  · intro h
    have hg := Metric.mem_closedBall.mp h
    have hsq := sq_upper (dist p largeCenterOne) (3/4) (by linarith [dist_nonneg (x:=p) (y:=largeCenterOne)]) hg
    linarith

theorem gap_cube_inside_hull (p : Space) (hp : p∈gapCube) :
    p∈largeHull := by
  obtain ⟨hgap,_,_⟩ := gap_squared_controls p hp
  rw [dist_sq] at hgap
  simp [gapCenter,pt] at hgap
  let u := pt ((7/6)*(p 0-1)) ((7/6)*p 1) ((7/6)*p 2)
  let v := pt (7/4+(7/8)*(p 0-1)) ((7/8)*p 1) ((7/8)*p 2)
  have hu : u∈Metric.closedBall largeCenterZero 1 := by
    apply Metric.mem_closedBall.mpr
    have hs : dist u largeCenterZero^2≤1^2 := by
      rw [dist_sq]
      simp [u,largeCenterZero,pt]
      nlinarith only [hgap]
    exact (sq_le_sq₀ dist_nonneg (by norm_num)).mp hs
  have hv : v∈Metric.closedBall largeCenterOne (3/4) := by
    apply Metric.mem_closedBall.mpr
    have hs : dist v largeCenterOne^2≤(3/4)^2 := by
      rw [dist_sq]
      simp [v,largeCenterOne,pt]
      nlinarith only [hgap]
    exact (sq_le_sq₀ dist_nonneg (by norm_num)).mp hs
  have hcomb : (3/7:ℝ) • u + (4/7:ℝ) • v = p := by
    ext j
    fin_cases j <;> simp [u,v,pt] <;> ring
  rw [←hcomb]
  have hc : Convex ℝ largeHull := convex_convexHull ℝ _
  have hcu : u∈largeHull := subset_convexHull ℝ _ (Or.inl hu)
  have hcv : v∈largeHull := subset_convexHull ℝ _ (Or.inr hv)
  exact hc hcu hcv (a:=3/7) (b:=4/7) (by norm_num) (by norm_num) (by norm_num)

theorem coordinate_dist_le (p q : Space) (k : Fin 3) : |p k-q k|≤dist p q := by
  have h : (p k-q k)^2≤dist p q ^2 := by
    rw [dist_sq]
    fin_cases k
    · change (p 0-q 0)^2≤_ ; nlinarith [sq_nonneg (p 1-q 1),sq_nonneg (p 2-q 2)]
    · change (p 1-q 1)^2≤_ ; nlinarith [sq_nonneg (p 0-q 0),sq_nonneg (p 2-q 2)]
    · change (p 2-q 2)^2≤_ ; nlinarith [sq_nonneg (p 0-q 0),sq_nonneg (p 1-q 1)]
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  simpa only [sq_abs] using h

noncomputable def base (k : Fin 3) : ℝ := ![19/20,9/20,-1/20] k

noncomputable def gridCenter {m : ℕ} (i : Fin 3 → Fin m) : Space :=
  WithLp.toLp 2 (fun k => base k + ((i k : ℕ) + (1/2 : ℝ))/(10*(m:ℝ)))

theorem grid_coordinate {m : ℕ} (hm : 0<m) (i : Fin 3 → Fin m) (k : Fin 3) :
    base k + 1/(20*(m:ℝ))≤gridCenter i k ∧
    gridCenter i k≤base k+1/10-1/(20*(m:ℝ)) := by
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hi₀ : (0:ℝ)≤(i k : ℕ) := by positivity
  have hi₁ : (i k : ℕ)+1≤m := by omega
  have hi₁' : (i k : ℕ)+(1:ℝ)≤(m:ℝ) := by exact_mod_cast hi₁
  change base k + 1/(20*(m:ℝ))≤base k+((i k : ℕ)+(1/2:ℝ))/(10*(m:ℝ)) ∧
    base k+((i k : ℕ)+(1/2:ℝ))/(10*(m:ℝ))≤base k+1/10-1/(20*(m:ℝ))
  constructor
  · have h : (1/2:ℝ)/(10*(m:ℝ))≤((i k : ℕ)+(1/2:ℝ))/(10*(m:ℝ)) := by
      exact (div_le_div_iff_of_pos_right (show 0<10*(m:ℝ) by positivity)).mpr (by linarith)
    have he : (1/2:ℝ)/(10*(m:ℝ))=1/(20*(m:ℝ)) := by field_simp; ring
    linarith
  · have h : ((i k : ℕ)+(1/2:ℝ))/(10*(m:ℝ))≤((m:ℝ)-1/2)/(10*(m:ℝ)) := by
      exact (div_le_div_iff_of_pos_right (show 0<10*(m:ℝ) by positivity)).mpr (by linarith)
    have he : ((m:ℝ)-1/2)/(10*(m:ℝ))=1/10-1/(20*(m:ℝ)) := by field_simp; ring
    linarith

theorem grid_ball_in_cube {m : ℕ} (hm : 0<m) (i : Fin 3 → Fin m)
    (r : ℝ) (hr : r≤1/(25*(m:ℝ))) (p : Space) (hp : p∈Metric.closedBall (gridCenter i) r) :
    p∈gapCube := by
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hr' : r≤1/(20*(m:ℝ)) := hr.trans (by
    apply (div_le_div_iff₀ (show 0<25*(m:ℝ) by positivity) (show 0<20*(m:ℝ) by positivity)).mpr
    linarith)
  have H (k : Fin 3) : base k≤p k ∧ p k≤base k+1/10 := by
    obtain ⟨h₀,h₁⟩ := grid_coordinate hm i k
    have hh := (coordinate_dist_le p (gridCenter i) k).trans (Metric.mem_closedBall.mp hp)
    have hh' := abs_le.mp hh
    exact ⟨by linarith [hh'.1],by linarith [hh'.2]⟩
  have h₀ := H 0; have h₁ := H 1; have h₂ := H 2
  norm_num [base] at h₀ h₁ h₂
  exact ⟨h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2⟩

theorem distinct_grid_separated {m : ℕ} (hm : 0<m) (i j : Fin 3 → Fin m) (hij : i≠j) :
    1/(10*(m:ℝ))≤dist (gridCenter i) (gridCenter j) := by
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨k,hk⟩ : ∃ k, i k≠j k := by
    by_contra! h
    exact hij (funext h)
  have hne : (i k : ℕ)≠(j k : ℕ) := fun h => hk (Fin.ext h)
  have hi : (i k : ℕ)+1≤(j k : ℕ) ∨ (j k : ℕ)+1≤(i k : ℕ) := by omega
  have hcoord := coordinate_dist_le (gridCenter i) (gridCenter j) k
  change |(base k+((i k : ℕ)+(1/2:ℝ))/(10*(m:ℝ)))-(base k+((j k : ℕ)+(1/2:ℝ))/(10*(m:ℝ)))|≤_ at hcoord
  rw [show (base k+((i k : ℕ)+(1/2:ℝ))/(10*(m:ℝ)))-(base k+((j k : ℕ)+(1/2:ℝ))/(10*(m:ℝ))) =
    ((i k : ℕ)-(j k : ℕ):ℝ)/(10*(m:ℝ)) by ring] at hcoord
  rw [abs_div,abs_of_pos (show 0<10*(m:ℝ) by positivity)] at hcoord
  have hgap : (1:ℝ)≤|((i k : ℕ):ℝ)-((j k : ℕ):ℝ)| := by
    rcases hi with h|h
    · have h' : (i k : ℕ)+(1:ℝ)≤(j k : ℕ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (j k : ℕ)+(1:ℝ)≤(i k : ℕ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  exact ((div_le_div_iff_of_pos_right (show 0<10*(m:ℝ) by positivity)).mpr hgap).trans hcoord

theorem distinct_grid_balls_disjoint {m : ℕ} (hm : 0<m) (i j : Fin 3 → Fin m)
    (hij : i≠j) (r s : ℝ) (hr : r≤1/(25*(m:ℝ))) (hs : s≤1/(25*(m:ℝ))) :
    Disjoint (Metric.closedBall (gridCenter i) r) (Metric.closedBall (gridCenter j) s) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hd := distinct_grid_separated hm i j hij
  have h₀ : dist (gridCenter i) p≤r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hp
  have h₁ : dist p (gridCenter j)≤s := Metric.mem_closedBall.mp hq
  have hsum := (dist_triangle (gridCenter i) p (gridCenter j)).trans (add_le_add h₀ h₁)
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hlt : (1:ℝ)/(25*(m:ℝ))+1/(25*(m:ℝ))<1/(10*(m:ℝ)) := by
    rw [←add_div]
    exact (div_lt_div_iff₀ (show 0<25*(m:ℝ) by positivity) (show 0<10*(m:ℝ) by positivity)).mpr (by linarith)
  exact (not_lt_of_ge (hd.trans hsum)) ((add_le_add hr hs).trans_lt hlt)

/-- There are exactly m³ cells in the three-dimensional grid. -/
noncomputable def gridIndex (m : ℕ) : (Fin 3 → Fin m) ≃ Fin (m^3) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The actual distinct small radii of the explicit counterexample. -/
noncomputable def gridRadius {m : ℕ} (i : Fin 3 → Fin m) : ℝ :=
  ((m:ℝ)^3+1+((gridIndex m i).val:ℝ)+1)/(50*(m:ℝ)*((m:ℝ)^3+1))

theorem grid_radius_bounds {m : ℕ} (hm : 0<m) (i : Fin 3 → Fin m) :
    1/(50*(m:ℝ))<gridRadius i ∧ gridRadius i<1/(25*(m:ℝ)) := by
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hj : (gridIndex m i).val<m^3 := (gridIndex m i).isLt
  have hj' : ((gridIndex m i).val:ℝ)<(m:ℝ)^3 := by exact_mod_cast hj
  have hj₀ : (0:ℝ)≤((gridIndex m i).val:ℝ) := by positivity
  have hd : 0<50*(m:ℝ)*((m:ℝ)^3+1) := by positivity
  unfold gridRadius
  constructor
  · apply (div_lt_div_iff₀ (show 0<50*(m:ℝ) by positivity) hd).mpr
    have h := mul_pos (show 0<50*(m:ℝ) by positivity) (show 0<((gridIndex m i).val:ℝ)+1 by linarith)
    nlinarith only [h]
  · apply (div_lt_div_iff₀ hd (show 0<25*(m:ℝ) by positivity)).mpr
    have h := mul_pos (show 0<25*(m:ℝ) by positivity) (show 0<(m:ℝ)^3-((gridIndex m i).val:ℝ) by linarith)
    nlinarith only [h]

theorem grid_radius_injective {m : ℕ} (hm : 0<m) :
    Function.Injective (@gridRadius m) := by
  intro i j h
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hd : (50*(m:ℝ)*((m:ℝ)^3+1))≠0 := by positivity
  unfold gridRadius at h
  have h' := (div_left_inj' hd).mp h
  have hc : ((gridIndex m i).val:ℝ)=((gridIndex m j).val:ℝ) := by linarith
  exact (gridIndex m).injective (Fin.ext (by exact_mod_cast hc))

/-- All selected particles lie in the gap and are disjoint from the large ones. -/
theorem chosen_ball_in_gap {m : ℕ} (hm : 0<m) (i : Fin 3 → Fin m) :
    Metric.closedBall (gridCenter i) (gridRadius i) ⊆ gapCube :=
  fun p hp => grid_ball_in_cube hm i (gridRadius i) (grid_radius_bounds hm i).2.le p hp

theorem chosen_balls_disjoint {m : ℕ} (hm : 0<m) (i j : Fin 3 → Fin m) (hij : i≠j) :
    Disjoint (Metric.closedBall (gridCenter i) (gridRadius i))
      (Metric.closedBall (gridCenter j) (gridRadius j)) :=
  distinct_grid_balls_disjoint hm i j hij _ _ (grid_radius_bounds hm i).2.le (grid_radius_bounds hm j).2.le

theorem chosen_avoids_macroscopic {m : ℕ} (hm : 0<m) (i : Fin 3 → Fin m) :
    Disjoint (Metric.closedBall (gridCenter i) (gridRadius i)) (Metric.closedBall largeCenterZero 1) ∧
    Disjoint (Metric.closedBall (gridCenter i) (gridRadius i)) (Metric.closedBall largeCenterOne (3/4)) := by
  constructor <;> rw [Set.disjoint_left]
  · intro p hp h
    exact (gap_cube_avoids_large p (chosen_ball_in_gap hm i hp)).1 h
  · intro p hp h
    exact (gap_cube_avoids_large p (chosen_ball_in_gap hm i hp)).2 h

/-- Positive total small-particle cubed radius for every m; the new particles
do not disappear in the scale used by the counterexample. -/
theorem positive_small_volume {m : ℕ} (hm : 0<m) :
    (1:ℝ)/125000 < ∑ i : Fin 3 → Fin m, (gridRadius i)^3 := by
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hI : (Finset.univ : Finset (Fin 3 → Fin m)).Nonempty :=
    ⟨fun _ => ⟨0,hm⟩,Finset.mem_univ _⟩
  calc
    (1:ℝ)/125000 = ∑ _i : Fin 3 → Fin m, ((1:ℝ)/(50*(m:ℝ)))^3 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      field_simp
      ring
    _ < _ := Finset.sum_lt_sum_of_nonempty hI
      (fun i _ => pow_lt_pow_left₀ (grid_radius_bounds hm i).1 (by positivity) (by decide))

noncomputable def packedSet (m : ℕ) : Set Space :=
  (Metric.closedBall largeCenterZero 1 ∪ Metric.closedBall largeCenterOne (3/4)) ∪
    ⋃ i : Fin 3 → Fin m, Metric.closedBall (gridCenter i) (gridRadius i)

/-- The hull of the actual enlarged arrangement is exactly the original
two-ball hull, for every positive grid parameter. -/
theorem chosen_hull_eq (m : ℕ) (hm : 0<m) :
    convexHull ℝ (packedSet m)=largeHull := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro p hp
    rcases hp with h|h
    · exact subset_convexHull ℝ _ h
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact gap_cube_inside_hull p (chosen_ball_in_gap hm i hi)
  · apply convexHull_mono
    intro p hp
    exact Or.inl hp

theorem macroscopic_tangent :
    dist largeCenterZero largeCenterOne=7/4 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [dist_sq]
  norm_num [largeCenterZero,largeCenterOne,pt]

theorem macroscopic_open_disjoint :
    Disjoint (Metric.ball largeCenterZero 1) (Metric.ball largeCenterOne (3/4)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have h₀ : dist largeCenterZero p<1 := by rw [dist_comm]; exact Metric.mem_ball.mp hp
  have h₁ : dist p largeCenterOne<3/4 := Metric.mem_ball.mp hq
  have h := dist_triangle largeCenterZero p largeCenterOne
  rw [macroscopic_tangent] at h
  linarith

theorem grid_radius_lt_macroscopic {m : ℕ} (hm : 0<m) (i : Fin 3 → Fin m) :
    0<gridRadius i ∧ gridRadius i<3/4 ∧ gridRadius i<1 := by
  have hm' : (1:ℝ)≤(m:ℝ) := by exact_mod_cast (show 1≤m by omega)
  obtain ⟨h₀,h₁⟩ := grid_radius_bounds hm i
  have h₂ : 1/(25*(m:ℝ))≤1/25 := by
    apply (div_le_div_iff₀ (show 0<25*(m:ℝ) by positivity) (by norm_num)).mpr
    linarith
  exact ⟨(show 0<1/(50*(m:ℝ)) by positivity).trans h₀,by linarith,by linarith⟩

#print axioms macroscopic_tangent
#print axioms macroscopic_open_disjoint
#print axioms grid_radius_lt_macroscopic

#print axioms grid_radius_bounds
#print axioms grid_radius_injective
#print axioms chosen_ball_in_gap
#print axioms chosen_balls_disjoint
#print axioms chosen_avoids_macroscopic
#print axioms positive_small_volume
#print axioms chosen_hull_eq

#print axioms dist_sq
#print axioms gap_squared_controls
#print axioms gap_cube_avoids_large
#print axioms gap_cube_inside_hull
#print axioms coordinate_dist_le
#print axioms grid_coordinate
#print axioms grid_ball_in_cube
#print axioms distinct_grid_separated
#print axioms distinct_grid_balls_disjoint
end D5.S3.Combinatorics.Geometry.ConvexPacking.KallrathMicroscopicSpherePacking
