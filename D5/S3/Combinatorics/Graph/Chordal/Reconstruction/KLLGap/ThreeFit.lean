/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/ThreeFit
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Chordal fits in the six-line icosahedral norm have a uniform strict margin. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeFace
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFit
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeAnchors

/-! # Chordal fitting for icosahedral frame norms -/

namespace KLLChordalGap

open Finset SimpleGraph WeightedCycles
open scoped BigOperators

local notation "φ" => Real.goldenRatio
private abbrev Vec := Fin 3 → ℝ

private theorem three_projection_row (v : Fin 6 → Vec)
    (hv : ∀ j, dot (v j) (v j) = φ+2)
    (hoff : ∀ j l, j ≠ l → |dot (v j) (v l)| = φ) (l : Fin 6) :
    (∑ j, |dot (v j) (v l) / (2*(φ+2))|) = φ := by
  have hden : 0 < 2*(φ+2) := by positivity
  have hp (j : Fin 6) : |dot (v j) (v l) / (2*(φ+2))| =
      φ / (2*(φ+2)) + if j = l then 1 / (φ+2) else 0 := by
    rw [abs_div, abs_of_pos hden]
    by_cases h : j = l
    · subst l
      rw [hv, abs_of_pos (by positivity : 0 < φ+2), ite_eq_left rfl]
      field_simp
    · rw [hoff j l h, ite_eq_right h, add_zero]
  simp only [hp, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    Nat.cast_ofNat, sum_ite_eq', mem_univ, ite_true]
  calc
    _ = (3*φ+1)/(φ+2) := by field_simp <;> ring
    _ = φ := (div_eq_iff (show φ+2 ≠ 0 by positivity)).mpr (by nlinarith [Real.goldenRatio_sq])

private theorem three_projection_reconstruct (v : Fin 6 → Vec)
    (hframe : ∀ x : Vec, (∑ j, dot x (v j) • v j) = (2*(φ+2)) • x)
    (l : Fin 6) (x : Vec) :
    (∑ j, dot (v j) (v l) / (2*(φ+2)) * dot (v j) x) = dot (v l) x := by
  have h := congrArg (dot x) (hframe (v l))
  simp only [dot_sum_right, dot_smul_right] at h
  calc
    _ = (∑ j, dot (v l) (v j) * dot x (v j)) / (2*(φ+2)) := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by
        rw [dot_symm (v j) (v l), dot_symm (v j) x]
        ring
    _ = _ := by
      rw [h, dot_symm x (v l)]
      field_simp

theorem three_coordinates_fit_of_rows {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsChordal)
    (ord : V → ℕ) (ho : Function.Injective ord)
    (v : Fin 6 → Fin 3 → ℝ) (hunit : ∀ j, dot (v j) (v j) = φ + 2)
    (hpair : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    (hframe : ∀ x : Fin 3 → ℝ, (∑ j, dot x (v j) • v j) = (2*(φ+2)) • x)
    (g : V → V → Fin 3 → ℝ) (hrev : ∀ a b, G.Adj a b → g b a = -g a b)
    (q : Fin 6 → V → ℝ) (f : Fin 6 → G.Dart → ℝ)
    (hf : ∀ j e, |f j e| ≤ 1) (hskew : ∀ j e, f j e.symm = -f j e)
    (hvalue : ∀ j e, f j e = dot (v j) (g e.fst e.snd) + q j e.fst - q j e.snd)
    (htri : ∀ j a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f j ⟨(a,b),hab⟩ + f j ⟨(b,c),hbc⟩ - f j ⟨(a,c),hac⟩ ≤ 1) :
    let projection := fun j l => dot (v j) (v l) / (2*(φ+2))
    (∀ (e e' : G.Dart) (p p' : Fin 6 × Bool), e.fst = e'.fst →
      ord e.fst < ord e.snd → ord e'.fst < ord e'.snd → p ≠ p' →
      threeTermLoss projection f e p.1 p.2 < 1 / 36 →
      threeTermLoss projection f e' p'.1 p'.2 < 1 / 36 →
      dot (faceSign p.2 • v p.1) (faceSign p'.2 • v p'.1) = φ) →
    (∀ j (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      ∀ l, (1 / 3 : ℝ) ≤ foldedProfileLoss projection f j ⟨(a,b),hab⟩ l +
        foldedProfileLoss projection f j ⟨(b,c),hbc⟩ l) →
    (∀ j (assign : G.Dart → Fin 6) (S : StripPiece G), S.colored assign →
      (1 / 3 : ℝ) * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun d => foldedProfileLoss projection f j d (assign d)).sum) →
    ∃ a : V → Fin 3 → ℝ, ∀ j x y, G.Adj x y →
      |dot (v j) (g x y + a x - a y)| ≤ φ * (1 - 1 / 100000) := by
  dsimp only
  intro hgood hear hstrip
  classical
  let E := {e : G.Dart // ord e.fst < ord e.snd}
  let I := E × Fin 6
  obtain ⟨u, c, hc, hbal, hfit⟩ := exists_frame_fit_dual ord ho v g hrev
  let e (i : I) : G.Dart := i.1.val
  let line (i : I) : Fin 6 := i.2
  let s (i : I) := decide (c i.1 i.2 < 0)
  let mass (i : I) := |c i.1 i.2|
  let projection (j l : Fin 6) := dot (v j) (v l) / (2*(φ+2))
  have hm : (∑ i : I, mass i) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    exact hc
  have hcsgn (i : I) : mass i * faceSign (s i) = c i.1 i.2 := faceSign_of_abs _
  have hcons (x : V) (a : Fin 3) :
      ∑ i : I, mass i * faceSign (s i) * signedIncidence (e i) x * v (line i) a = 0 := by
    let step (y : V) : Fin 3 → ℝ := if y = x then Pi.single a 1 else 0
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
  have hrow (l : Fin 6) : (∑ j, |projection j l|) = φ := three_projection_row v hunit hpair l
  have hqb (j : Fin 6) : (∑ i : I, mass i * faceSign (s i) * projection j (line i) *
      (q j (e i).snd - q j (e i).fst)) = 0 := by
    let step (y : V) : Fin 3 → ℝ := (q j y / (2*(φ+2))) • v j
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
  have hD := projected_flow_deficit_eq v projection φ hrow
    (three_projection_reconstruct v hframe) g q f hskew hvalue e line (fun i => faceSign (s i)) mass
    (fun i => faceSign_abs (s i)) hqb
  dsimp only at hD
  have hD' : (∑ i : I, mass i * threeTermLoss projection f (e i) (line i) (s i)) =
      φ * (∑ i : I, mass i) -
        ∑ d : E, ∑ j, c d j * dot (v j) (g d.val.fst d.val.snd) := by
    rw [show (∑ i : I, mass i * threeTermLoss projection f (e i) (line i) (s i)) =
      (∑ j, ∑ i : I, mass i * |faceSign (s i) * projection j (line i)| *
        (1 - f j (foldedDart (e i) (faceSign (s i) * projection j (line i))))) from by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by simp only [threeTermLoss, mul_sum, mul_assoc]]
    rw [hD]
    congr 1
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro j _
    rw [hcsgn (d,j)]
  have hbound := three_signed_flow_deficit_le hG v hunit hpair f hf hskew htri
    e line s mass (fun _ => abs_nonneg _) hcons
  dsimp only at hbound
  have h := hbound (fun i k htail hne hi hk =>
    hgood (e i) (e k) (line i, s i) (line k, s k) htail i.1.property k.1.property hne hi hk)
    hear hstrip
  rw [hD'] at h
  have hmass := mul_le_mul_of_nonneg_left hm Real.goldenRatio_pos.le
  refine ⟨u, fun j a b hadj => (hfit j a b hadj).trans ?_⟩
  linarith only [h, hmass]

/-- Every chordal gain in the exact icosahedral frame admits a uniform
strictly improved fit in its maximum-evaluation norm. -/
theorem three_raw_frame_fit {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal)
    (v : Fin 6 → Vec) (hv : ∀ j, dot (v j) (v j) = φ+2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    (hframe : ∀ x : Vec, (∑ j, dot x (v j) • v j) = (2*(φ+2)) • x)
    (g : V → V → Vec) (hrev : ∀ a b, G.Adj a b → g b a = -g a b)
    (hcurl : ∀ j a b c, G.Adj a b → G.Adj b c → G.Adj a c →
      |dot (v j) (g a b + g b c - g a c)| ≤ 1) :
    ∃ a : V → Vec, ∀ j x y, G.Adj x y →
      |dot (v j) (g x y + a x - a y)| ≤ φ * (1 - 1/100000) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  obtain ⟨ord,hord⟩ := hG.exists_isPEO
  have hscalar (j : Fin 6) : ∃ a : V → ℝ, ∀ x y, G.Adj x y →
      |dot (v j) (g x y) + a x - a y| ≤ 1 := by
    have hh (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
        |dot (v j) (g a b) + dot (v j) (g b c) - dot (v j) (g a c)| ≤ 1 := by
      simpa only [dot_linear_coordinates, dot_add_coordinates] using hcurl j a b c hab hbc hac
    obtain ⟨a,ha⟩ := CirclePowerPath.exists_scalar_fit hG (fun x y => dot (v j) (g x y))
      (fun x y hxy => by rw [hrev x y hxy,dot_neg_coordinates]) zero_le_one hh
    exact ⟨a,fun x y hxy => by convert ha x y hxy using 2; ring⟩
  choose q hq using hscalar
  let f (j : Fin 6) (e : G.Dart) := dot (v j) (g e.fst e.snd) + q j e.fst - q j e.snd
  have hf (j : Fin 6) (e : G.Dart) : |f j e| ≤ 1 := hq j _ _ e.adj
  have hskew (j : Fin 6) (e : G.Dart) : f j e.symm = -f j e := by
    change dot (v j) (g e.snd e.fst) + q j e.snd - q j e.fst =
      -(dot (v j) (g e.fst e.snd) + q j e.fst - q j e.snd)
    rw [hrev _ _ e.adj, dot_neg_coordinates]
    ring
  have htri (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
      ∃ t : Vec, (∀ j, |dot (v j) t| ≤ 1) ∧
        ∀ j, f j ⟨(x,y),hxy⟩ + f j ⟨(y,z),hyz⟩ - f j ⟨(x,z),hxz⟩ = dot (v j) t := by
    refine ⟨g x y + g y z - g x z,fun j => hcurl j x y z hxy hyz hxz,?_⟩
    intro j
    change (dot (v j) (g x y) + q j x - q j y) +
      (dot (v j) (g y z) + q j y - q j z) -
      (dot (v j) (g x z) + q j x - q j z) = _
    rw [dot_linear_coordinates, dot_add_coordinates]
    ring
  have htri' (j : Fin 6) (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
      f j ⟨(x,y),hxy⟩ + f j ⟨(y,z),hyz⟩ - f j ⟨(x,z),hxz⟩ ≤ 1 := by
    obtain ⟨t,ht,he⟩ := htri x y z hxy hyz hxz
    rw [he]
    exact (le_abs_self _).trans (ht j)
  have hβ : (1/3 : ℝ) ≤ 2-φ := by
    have h1 := Real.one_lt_goldenRatio
    have h2 := Real.goldenRatio_sq
    by_contra! h
    nlinarith only [h1,h2,h,mul_nonneg (show 0 ≤ φ-5/3 by linarith) (show 0 ≤ φ by linarith)]
  obtain ⟨hear,hstrip⟩ := three_frame_strip_estimates v hv hoff hframe f hf htri
    (show 0 < 2*(φ+2) by positivity)
  apply three_coordinates_fit_of_rows hG ord hord.injective v hv hoff hframe g hrev q f hf hskew
    (fun _ _ => rfl) htri'
  · intro e e' p p' hends hlt hlt' hne hl hl'
    have hlocal (hne' : e.snd ≠ e'.snd) : G.Adj e.snd e'.snd := by
      apply hord.isClique_later e.fst ⟨hlt,e.adj⟩
        ⟨by simpa only [hends] using hlt',by simpa only [hends] using e'.adj⟩ hne'
    exact three_outgoing_contact v hv hoff hframe f hf hskew htri e e' hends hlocal
      p.1 p'.1 p.2 p'.2 (fun h => hne (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))) hl hl'
  · intro j x y z hxy hyz hxz l
    exact hβ.trans (hear j x y z hxy hyz hxz l)
  · intro j assign S hS
    exact (mul_le_mul_of_nonneg_right hβ (by positivity)).trans (hstrip j assign S hS)

#print axioms three_raw_frame_fit

theorem three_unit_frame_fit {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal)
    (w : Fin 6 → Vec) (hw : ∀ j, dot (w j) (w j) = 1)
    (hoff : ∀ i j, i ≠ j → |dot (w i) (w j)| = kllS 3)
    (hframe : ∀ z : Vec, (∑ j, dot z (w j) • w j) = (2 : ℝ) • z)
    (g : V → V → Vec) (hrev : ∀ a b, G.Adj a b → g b a = -g a b)
    (hcurl : ∀ j a b c, G.Adj a b → G.Adj b c → G.Adj a c →
      |dot (w j) (g a b + g b c - g a c)| ≤ 1) :
    ∃ a : V → Vec, ∀ j x y, G.Adj x y →
      |dot (w j) (g x y + a x - a y)| ≤ φ * (1 - 1/100000) := by
  let c := Real.sqrt (φ+2)
  have hc : 0 < c := by positivity
  have hc₂ : c ^ 2 = φ+2 := Real.sq_sqrt (by positivity)
  have hmul (r : ℝ) (x y : Vec) : dot (r • x) y = r * dot x y := by
    rw [dot_symm, dot_smul_right, dot_symm y]
  let v (j : Fin 6) := c • w j
  have hv (j : Fin 6) : dot (v j) (v j) = φ+2 := by
    simp only [v, hmul, dot_smul_right, hw, mul_one, ← pow_two, hc₂]
  have hp (i j : Fin 6) (h : i ≠ j) : |dot (v i) (v j)| = φ := by
    simp only [v, hmul, dot_smul_right, ← mul_assoc, ← pow_two, hc₂, abs_mul,
      abs_of_pos (show 0 < φ+2 by positivity), hoff i j h, ← ico_scale_identity]
    field_simp
  have hf (x : Vec) : (∑ j, dot x (v j) • v j) = (2*(φ+2)) • x := by
    simp only [v, dot_smul_right, smul_smul]
    have he (j : Fin 6) : (c*dot x (w j))*c = c ^ 2 * dot x (w j) := by ring
    simp_rw [he, hc₂, mul_smul, ← smul_sum, hframe, smul_smul]
    ring_nf
  let g' (a b : V) := c⁻¹ • g a b
  have hscale (j : Fin 6) (x : Vec) : dot (v j) (c⁻¹ • x) = dot (w j) x := by
    simp only [v, hmul, dot_smul_right, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hrev' (a b : V) (h : G.Adj a b) : g' b a = -g' a b := by
    simp [g', hrev a b h]
  have hcurl' (j : Fin 6) (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z)
      (hxz : G.Adj x z) : |dot (v j) (g' x y + g' y z - g' x z)| ≤ 1 := by
    simpa only [g', ← smul_add, ← smul_sub, hscale] using hcurl j x y z hxy hyz hxz
  obtain ⟨a,ha⟩ := three_raw_frame_fit hG v hv hp hf g' hrev' hcurl'
  refine ⟨fun x => c • a x, fun j x y hxy => ?_⟩
  have he : g' x y + a x - a y = c⁻¹ • (g x y + c • a x - c • a y) := by
    simp [g', smul_add, smul_sub, smul_smul, hc.ne']
  simpa only [he,hscale] using ha j x y hxy

#print axioms three_unit_frame_fit

end KLLChordalGap
