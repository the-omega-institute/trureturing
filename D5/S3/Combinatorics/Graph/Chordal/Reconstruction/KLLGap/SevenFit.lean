/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenFit
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A max-evaluation best fit is witnessed by a conserved finite signed frame field. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFace
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenOutgoing
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.WeightedCycles
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Duality
import D5.S3.Combinatorics.Graph.Chordal.ChordalScalarFit

/-! Duality and the reduction from scalar track deficit to a frame fit. -/

namespace KLLChordalGap

open SimpleGraph Finset
open scoped BigOperators

theorem dot_linear_coordinates {d : ℕ} (v x y : Fin d → ℝ) :
    dot v (x - y) = dot v x - dot v y := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

private noncomputable def evalFrame {d : ℕ} {J : Type*} (v : J → Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun x j := dot (v j) x
  map_add' x y := by ext j; simp [dot, mul_add, sum_add_distrib]
  map_smul' r x := by ext j; simp [dot, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_sum]

private theorem full_eval_coeff {J : Type*} [Fintype J] [DecidableEq J]
    (T : (J → ℝ) →L[ℝ] ℝ) (x : J → ℝ) :
    T x = ∑ j, T (Pi.single j 1) * x j := by
  calc
    _ = ∑ j, T ((ContinuousLinearMap.single ℝ (fun _ : J => ℝ) j) (x j)) :=
      (ContinuousLinearMap.sum_comp_single ℝ (fun _ : J => ℝ) T x).symm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      have hx : (ContinuousLinearMap.single ℝ (fun _ : J => ℝ) j) (x j) =
          (x j) • Pi.single j (1 : ℝ) := by
        ext k
        by_cases hk : k = j <;> simp [ContinuousLinearMap.single, hk]
      rw [hx, map_smul, smul_eq_mul, mul_comm]

private theorem sum_abs_full_eval_coeff {J : Type*} [Fintype J] [DecidableEq J]
    (T : (J → ℝ) →L[ℝ] ℝ) :
    (∑ j, |T (Pi.single j 1)|) ≤ ‖T‖ := by
  let c (j : J) := T (Pi.single j 1)
  let x (j : J) : ℝ := if 0 ≤ c j then 1 else -1
  have hx : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
    by_cases h : 0 ≤ c j <;> simp [x, h]
  have hsum : T x = ∑ j, |c j| := by
    rw [full_eval_coeff]
    apply sum_congr rfl
    intro j _
    change c j * x j = |c j|
    by_cases h : 0 ≤ c j <;> simp [x, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  rw [← hsum]
  exact (le_abs_self _).trans ((T.le_opNorm x).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (norm_nonneg T)))

/-- The finite-dimensional best fit in max-evaluation norm produces
linear coefficients on the chosen orientation of each edge. -/
theorem exists_frame_fit_dual {d : ℕ} {V J : Type*} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] {G : SimpleGraph V} [DecidableRel G.Adj]
    (ord : V → ℕ) (ho : Function.Injective ord)
    (v : J → Fin d → ℝ) (g : V → V → Fin d → ℝ)
    (hrev : ∀ a b, G.Adj a b → g b a = -g a b) :
    let E := {e : G.Dart // ord e.fst < ord e.snd}
    ∃ (u : V → Fin d → ℝ) (c : E → J → ℝ),
      (∑ e, ∑ j, |c e j|) ≤ 1 ∧
      (∀ a : V → Fin d → ℝ, ∑ e, ∑ j, c e j *
        dot (v j) (a e.val.snd - a e.val.fst) = 0) ∧
      (∀ j a b, G.Adj a b → |dot (v j) (g a b + u a - u b)| ≤
        ∑ e, ∑ k, c e k * dot (v k) (g e.val.fst e.val.snd)) := by
  classical
  dsimp only
  let E := {e : G.Dart // ord e.fst < ord e.snd}
  let A := evalFrame v
  let X := LinearMap.range A
  let lift : (Fin d → ℝ) →ₗ[ℝ] X := A.rangeRestrict
  let D : (V → Fin d → ℝ) →ₗ[ℝ] (E → X) :=
    { toFun := fun a e => lift (a e.val.snd - a e.val.fst)
      map_add' := fun a b => by
        ext e : 1
        change lift (a e.val.snd + b e.val.snd - (a e.val.fst + b e.val.fst)) = _
        rw [show a e.val.snd + b e.val.snd - (a e.val.fst + b e.val.fst) =
          (a e.val.snd - a e.val.fst) + (b e.val.snd - b e.val.fst) by abel, map_add]
        rfl
      map_smul' := fun r a => by ext e : 1; simp [smul_sub] }
  let data (e : E) := lift (g e.val.fst e.val.snd)
  obtain ⟨u, T, hm, hT, hnorm⟩ := exists_best_approximation_dual D data
  choose S hS hnormS using fun e : E => exists_extension_norm_eq X (T e)
  let c (e : E) (j : J) := S e (Pi.single j 1)
  have hcoord (e : E) (x : Fin d → ℝ) : T e (lift x) = ∑ j, c e j * dot (v j) x := by
    rw [← hS e (lift x), full_eval_coeff]
    rfl
  have hm' : (∑ e, ∑ j, |c e j|) ≤ 1 := by
    apply le_trans _ hm
    exact sum_le_sum fun e _ => (sum_abs_full_eval_coeff (S e)).trans_eq (hnormS e)
  have hbal (a : V → Fin d → ℝ) :
      (∑ e : E, ∑ j, c e j * dot (v j) (a e.val.snd - a e.val.fst)) = 0 := by
    have h := hT a
    change (∑ e : E, T e (lift (a e.val.snd - a e.val.fst))) = 0 at h
    simpa only [hcoord] using h
  have hnorm' : ‖data - D u‖ = ∑ e : E, ∑ j, c e j * dot (v j) (g e.val.fst e.val.snd) := by
    simpa only [data, hcoord] using hnorm
  have hfit (j : J) (e : E) :
      |dot (v j) (g e.val.fst e.val.snd + u e.val.fst - u e.val.snd)| ≤ ‖data - D u‖ := by
    have hx : |(((data - D u) e : X) : J → ℝ) j| ≤ ‖data - D u‖ :=
      (norm_le_pi_norm (((data - D u) e : X) : J → ℝ) j).trans
        (norm_le_pi_norm (data - D u) e)
    have heq : (((data - D u) e : X) : J → ℝ) j =
        dot (v j) (g e.val.fst e.val.snd - (u e.val.snd - u e.val.fst)) := by
      change dot (v j) (g e.val.fst e.val.snd) -
         dot (v j) (u e.val.snd - u e.val.fst) = _
      exact (dot_linear_coordinates ..).symm
    rw [heq] at hx
    convert hx using 2
    abel
  refine ⟨u, c, hm', hbal, ?_⟩
  intro j a b hab
  rw [← hnorm']
  rcases lt_or_gt_of_ne (fun h => hab.ne (ho h)) with h | h
  · exact hfit j ⟨⟨(a,b),hab⟩, h⟩
  · have hr := hfit j ⟨⟨(b,a),hab.symm⟩, h⟩
    change |dot (v j) (g b a + u b - u a)| ≤ _ at hr
    rw [hrev a b hab] at hr
    have heq : -g a b + u b - u a = -(g a b + u a - u b) := by abel
    rw [heq] at hr
    have hd (x : Fin d → ℝ) : dot (v j) (-x) = -dot (v j) x := by
      simp only [dot, Pi.neg_apply, mul_neg, sum_neg_distrib]
    simpa only [hd, abs_neg] using hr

#print axioms exists_frame_fit_dual

section FramePairing

open WeightedCycles

variable {V J I : Type*} [Fintype J] [Fintype I] {G : SimpleGraph V}

private theorem folded_scalar_pair (f : G.Dart → ℝ) (h : ∀ e, f e.symm = -f e)
    (e : G.Dart) (c : ℝ) :
    |c| * f (foldedDart e c) = c * f e := by
  by_cases hc : 0 ≤ c
  · simp [foldedDart, hc, abs_of_nonneg hc]
  · simp [foldedDart, hc, abs_of_neg (lt_of_not_ge hc), h]

/-- The weighted track deficit is the frame projection mass minus the dual
pairing. Conservation cancels the scalar potentials column by column. -/
theorem projected_flow_deficit_eq {d : ℕ} (v : J → Fin d → ℝ)
    (projection : J → J → ℝ) (R : ℝ) (hR : ∀ i, ∑ j, |projection j i| = R)
    (hframe : ∀ i x, (∑ j, projection j i * dot (v j) x) = dot (v i) x)
    (g : V → V → Fin d → ℝ) (q : J → V → ℝ) (f : J → G.Dart → ℝ)
    (hskew : ∀ j e, f j e.symm = -f j e)
    (hf : ∀ j e, f j e = dot (v j) (g e.fst e.snd) + q j e.fst - q j e.snd)
    (e : I → G.Dart) (line : I → J) (sgn mass : I → ℝ)
    (hs : ∀ i, |sgn i| = 1)
    (hbal : ∀ j, (∑ i, mass i * sgn i * projection j (line i) *
      (q j (e i).snd - q j (e i).fst)) = 0) :
    let a := fun j i => sgn i * projection j (line i)
    (∑ j, ∑ i, mass i * |a j i| * (1 - f j (foldedDart (e i) (a j i)))) =
      R * (∑ i, mass i) - ∑ i, mass i * sgn i * dot (v (line i)) (g (e i).fst (e i).snd) := by
  dsimp only
  let a (j : J) (i : I) := sgn i * projection j (line i)
  change (∑ j, ∑ i, mass i * |a j i| * (1 - f j (foldedDart (e i) (a j i)))) = _
  have hval (j : J) (i : I) :
      mass i * |a j i| * (1 - f j (foldedDart (e i) (a j i))) =
        mass i * |projection j (line i)| -
        (mass i * sgn i * projection j (line i) * dot (v j) (g (e i).fst (e i).snd)) +
        mass i * sgn i * projection j (line i) * (q j (e i).snd - q j (e i).fst) := by
    rw [mul_sub, mul_one, mul_assoc (mass i), folded_scalar_pair _ (hskew j), hf]
    dsimp only [a]
    rw [abs_mul, hs, one_mul]
    ring
  simp_rw [hval]
  simp only [sum_add_distrib, sum_sub_distrib, hbal, add_zero]
  congr 1
  · rw [sum_comm, mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_sum, hR, mul_comm]
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => by
      simp only [mul_assoc (mass i * sgn i), ← mul_sum, hframe]

#print axioms projected_flow_deficit_eq

end FramePairing

section SevenFit

open WeightedCycles

private theorem seven_projection_reconstruct (v : Fin 28 → Fin 7 → ℝ)
    (hframe : ∀ a b : Fin 7, (∑ j, v j a * v j b) = if a = b then 4 else 0)
    (l : Fin 28) (x : Fin 7 → ℝ) :
    (∑ j, (dot (v j) (v l) / 4) * dot (v j) x) = dot (v l) x := by
  have hvec : (∑ j, (dot (v j) (v l) / 4) • v j) = v l := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot, div_eq_mul_inv]
    simp_rw [sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ b : Fin 7, ((1 / 4 : ℝ) * v l b) * ∑ j, v j b * v j a := by
        apply sum_congr rfl
        intro b _
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by
        simp only [hframe, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
        ring
  calc
    _ = dot x (∑ j, (dot (v j) (v l) / 4) • v j) := by
      rw [dot_sum_right]
      exact sum_congr rfl fun j _ => by rw [dot_smul_right, dot_symm x]
    _ = _ := by rw [hvec, dot_symm]

theorem faceSign_of_abs (r : ℝ) : |r| * faceSign (decide (r < 0)) = r := by
  by_cases h : r < 0
  · simp [faceSign, h, abs_of_neg h]
  · simp [faceSign, h, abs_of_nonneg (le_of_not_gt h)]

theorem eval_vertex_coordinate {d : ℕ} {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (e : G.Dart) (x : V) (a : Fin d) (v : Fin d → ℝ) :
    let step (y : V) : Fin d → ℝ := if y = x then Pi.single a 1 else 0
    dot v (step e.snd - step e.fst) = signedIncidence e x * v a := by
  intro step
  have hv : dot v (Pi.single a 1) = v a := by
    simp only [dot, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have hz : dot v 0 = 0 := by simp [dot]
  rw [dot_linear_coordinates]
  change dot v (if e.snd = x then Pi.single a 1 else 0) -
    dot v (if e.fst = x then Pi.single a 1 else 0) = _
  by_cases hs : e.snd = x <;> by_cases ht : e.fst = x <;>
    simp [signedIncidence, hs, ht, hv, hz]

/-- A tight seven-dimensional equiangular frame has a uniformly improved
max-evaluation fit whenever its local contact inequalities hold for the
scalar residuals. -/
private theorem seven_coordinates_fit_of_rows {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsChordal)
    (ord : V → ℕ) (ho : Function.Injective ord)
    (v : Fin 28 → Fin 7 → ℝ) (hunit : ∀ j, dot (v j) (v j) = 1)
    (hpair : ∀ i j, i ≠ j → |dot (v i) (v j)| = 1 / 3)
    (hframe : ∀ a b : Fin 7, (∑ j, v j a * v j b) = if a = b then 4 else 0)
    (g : V → V → Fin 7 → ℝ) (hrev : ∀ a b, G.Adj a b → g b a = -g a b)
    (q : Fin 28 → V → ℝ) (f : Fin 28 → G.Dart → ℝ)
    (hf : ∀ j e, |f j e| ≤ 1) (hskew : ∀ j e, f j e.symm = -f j e)
    (hvalue : ∀ j e, f j e = dot (v j) (g e.fst e.snd) + q j e.fst - q j e.snd)
    (htri : ∀ j a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f j ⟨(a,b),hab⟩ + f j ⟨(b,c),hbc⟩ - f j ⟨(a,c),hac⟩ ≤ 1) :
    let projection := fun j l => dot (v j) (v l) / 4
    (∀ (e e' : G.Dart) (p p' : Fin 28 × Bool), e.fst = e'.fst →
      ord e.fst < ord e.snd → ord e'.fst < ord e'.snd → p ≠ p' →
      sevenTermLoss projection f e p.1 p.2 < 1 / 3 →
      sevenTermLoss projection f e' p'.1 p'.2 < 1 / 3 →
      dot (faceSign p.2 • v p.1) (faceSign p'.2 • v p'.1) = 1 / 3) →
    (∀ j (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      ∀ l, 18 ≤ foldedProfileLoss projection f j ⟨(a,b),hab⟩ l +
        foldedProfileLoss projection f j ⟨(b,c),hbc⟩ l) →
    (∀ j (assign : G.Dart → Fin 28) (S : StripPiece G), S.colored assign →
      (1 / 2 : ℝ) * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun d => foldedProfileLoss projection f j d (assign d)).sum / 4) →
    ∃ a : V → Fin 7 → ℝ, ∀ j x y, G.Adj x y →
      |dot (v j) (g x y + a x - a y)| ≤ (5 / 2 : ℝ) * (1 - 1 / 300) := by
  dsimp only
  intro hgood hear hstrip
  classical
  let E := {e : G.Dart // ord e.fst < ord e.snd}
  let I := E × Fin 28
  obtain ⟨u, c, hc, hbal, hfit⟩ := exists_frame_fit_dual ord ho v g hrev
  let e (i : I) : G.Dart := i.1.val
  let line (i : I) : Fin 28 := i.2
  let s (i : I) := decide (c i.1 i.2 < 0)
  let mass (i : I) := |c i.1 i.2|
  let projection (j l : Fin 28) := dot (v j) (v l) / 4
  have hm : (∑ i : I, mass i) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    exact hc
  have hcsgn (i : I) : mass i * faceSign (s i) = c i.1 i.2 := faceSign_of_abs _
  have hcons (x : V) (a : Fin 7) :
      ∑ i : I, mass i * faceSign (s i) * signedIncidence (e i) x * v (line i) a = 0 := by
    let step (y : V) : Fin 7 → ℝ := if y = x then Pi.single a 1 else 0
    have hh := hbal step
    rw [Fintype.sum_prod_type]
    convert hh using 1
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro j _
    have he := eval_vertex_coordinate d.val x a (v j)
    rw [hcsgn (d,j)]
    change c d j * signedIncidence d.val x * v j a =
      c d j * dot (v j) (step d.val.snd - step d.val.fst)
    rw [he]
    ring
  have hrow (l : Fin 28) : (∑ j, |projection j l|) = (5 / 2 : ℝ) := by
    have he (j : Fin 28) : |projection j l| = (1 / 12 : ℝ) + if j = l then 1 / 6 else 0 := by
      by_cases h : j = l
      · subst j
        norm_num [projection, hunit]
      · norm_num [projection, h, hpair j l h, abs_div]
    simp_rw [he]
    norm_num [sum_add_distrib]
  have hqb (j : Fin 28) : (∑ i : I, mass i * faceSign (s i) * projection j (line i) *
      (q j (e i).snd - q j (e i).fst)) = 0 := by
    let step (y : V) : Fin 7 → ℝ := (q j y / 4) • v j
    have hh := hbal step
    rw [Fintype.sum_prod_type]
    convert hh using 1
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro l _
    rw [hcsgn (d,l)]
    change c d l * projection j l * (q j d.val.snd - q j d.val.fst) =
      c d l * dot (v l) (step d.val.snd - step d.val.fst)
    rw [dot_linear_coordinates]
    simp only [step, dot_smul_right, projection]
    rw [dot_symm (v l) (v j)]
    ring
  have hD := projected_flow_deficit_eq v projection (5 / 2) hrow
    (seven_projection_reconstruct v hframe) g q f hskew hvalue e line (fun i => faceSign (s i)) mass
    (fun i => faceSign_abs (s i)) hqb
  dsimp only at hD
  have hD' : (∑ i : I, mass i * sevenTermLoss projection f (e i) (line i) (s i)) =
      (5 / 2 : ℝ) * (∑ i : I, mass i) -
        ∑ d : E, ∑ j, c d j * dot (v j) (g d.val.fst d.val.snd) := by
    rw [show (∑ i : I, mass i * sevenTermLoss projection f (e i) (line i) (s i)) =
      (∑ j, ∑ i : I, mass i * |faceSign (s i) * projection j (line i)| *
        (1 - f j (foldedDart (e i) (faceSign (s i) * projection j (line i))))) from by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by simp only [sevenTermLoss, mul_sum, mul_assoc]]
    rw [hD]
    congr 1
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro j _
    rw [hcsgn (d,j)]
  have hbound := seven_signed_flow_deficit_le hG v hunit hpair f hf hskew htri
    e line s mass (fun _ => abs_nonneg _) hcons
  dsimp only at hbound
  have h := hbound (fun i k htail hne hi hk =>
    hgood (e i) (e k) (line i, s i) (line k, s k) htail i.1.property k.1.property hne hi hk)
    hear hstrip
  rw [hD'] at h
  have hmass := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ (5 / 2) by norm_num)
  refine ⟨u, fun j a b hadj => (hfit j a b hadj).trans ?_⟩
  linarith only [h, hmass]

#print axioms seven_coordinates_fit_of_rows

end SevenFit

section SevenScalarFit

open WeightedCycles

private theorem seven_frame_operator (v : Fin 28 → Fin 7 → ℝ)
    (hframe : ∀ a b : Fin 7, (∑ k, v k a * v k b) = if a = b then 4 else 0)
    (x : Fin 7 → ℝ) : (∑ k, dot x (v k) • v k) = (4 : ℝ) • x := by
  ext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ b : Fin 7, x b * ∑ k, v k b * v k a := by
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by
      simp only [hframe, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      ring

theorem dot_add_coordinates {d : ℕ} (p x y : Fin d → ℝ) :
    dot p (x + y) = dot p x + dot p y := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

theorem dot_neg_coordinates {d : ℕ} (p x : Fin d → ℝ) : dot p (-x) = -dot p x := by
  simp only [dot, Pi.neg_apply, mul_neg, sum_neg_distrib]

/-- A family of unit scalar curl coordinates yields the seven-frame fit
through the contact and strip estimates for its scalar residual rows. -/
theorem exists_seven_frame_chordal_fit {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal)
    (v : Fin 28 → Fin 7 → ℝ) (hunit : ∀ j, dot (v j) (v j) = 1)
    (hpair : ∀ i j, i ≠ j → |dot (v i) (v j)| = 1 / 3)
    (hframe : ∀ a b : Fin 7, (∑ j, v j a * v j b) = if a = b then 4 else 0)
    (g : V → V → Fin 7 → ℝ) (hrev : ∀ a b, G.Adj a b → g b a = -g a b)
    (hcurl : ∀ j a b c, G.Adj a b → G.Adj b c → G.Adj a c →
      |dot (v j) (g a b + g b c - g a c)| ≤ 1) :
    ∃ a : V → Fin 7 → ℝ, ∀ j x y, G.Adj x y →
      |dot (v j) (g x y + a x - a y)| ≤ (5 / 2 : ℝ) * (1 - 1 / 300) := by
  classical
  letI := Fintype.ofFinite V
  obtain ⟨ord, ho⟩ := hG.exists_isPEO
  have hscalar (j : Fin 28) : ∃ q : V → ℝ, ∀ a b, G.Adj a b →
      |dot (v j) (g a b) - (q b - q a)| ≤ 1 := by
    apply CirclePowerPath.exists_scalar_fit hG (fun a b => dot (v j) (g a b))
    · intro a b hab
      rw [hrev a b hab, dot_neg_coordinates]
    · norm_num
    · intro a b c hab hbc hac
      simpa only [dot_linear_coordinates, dot_add_coordinates] using hcurl j a b c hab hbc hac
  choose q hq using hscalar
  let f (j : Fin 28) (e : G.Dart) := dot (v j) (g e.fst e.snd) + q j e.fst - q j e.snd
  have hf (j : Fin 28) (e : G.Dart) : |f j e| ≤ 1 := by
    have h := hq j e.fst e.snd e.adj
    convert h using 2
    simp only [f]
    ring
  have hskew (j : Fin 28) (e : G.Dart) : f j e.symm = -f j e := by
    change dot (v j) (g e.snd e.fst) + q j e.snd - q j e.fst = _
    rw [hrev e.fst e.snd e.adj, dot_neg_coordinates]
    simp only [f]
    ring
  let curl (a b c : V) := g a b + g b c - g a c
  have hrows (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) (j : Fin 28) :
      f j ⟨(a,b),hab⟩ + f j ⟨(b,c),hbc⟩ - f j ⟨(a,c),hac⟩ = dot (v j) (curl a b c) := by
    simp only [f, curl, dot_linear_coordinates, dot_add_coordinates]
    ring
  have htri (j : Fin 28) (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
      f j ⟨(a,b),hab⟩ + f j ⟨(b,c),hbc⟩ - f j ⟨(a,c),hac⟩ ≤ 1 := by
    rw [hrows a b c hab hbc hac j]
    exact (le_abs_self _).trans (hcurl j a b c hab hbc hac)
  have hc (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) (j : Fin 28) :
      |dot (v j) (curl a b c)| ≤ 1 := hcurl j a b c hab hbc hac
  have hframe' := seven_frame_operator v hframe
  exact (seven_coordinates_fit_of_rows hG ord ho.injective v hunit hpair hframe g hrev q f hf
    hskew (fun _ _ => rfl) htri)
    (fun e e' p p' hfst he he' hne hgood hgood' =>
      seven_good_outgoing v hunit hpair hframe' f hf hskew curl hrows hc
        ord ho e e' hfst he he' p p' hne hgood hgood')
    (fun j a b c hab hbc hac l =>
      seven_graph_ear v hunit hpair hframe' f hf curl hrows hc j a b c hab hbc hac l)
    (seven_graph_strip v hunit hpair hframe' f hf curl hrows hc)

#print axioms exists_seven_frame_chordal_fit

end SevenScalarFit

end KLLChordalGap
