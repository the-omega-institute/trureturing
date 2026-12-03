/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/ThreeContacts
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scalar evaluations of triangle strips in the six-line icosahedral frame. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.FrameContacts
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.WeightedCycles

/-! # Local strip estimates for the six-line frame -/

namespace KLLChordalGap

open Finset SimpleGraph
open scoped BigOperators

local notation "φ" => Real.goldenRatio
private abbrev Vec := Fin 3 → ℝ

theorem dot_symm₃ (x y : Vec) : dot x y = dot y x := by simp [dot, mul_comm]
theorem dot_neg_l₃ (x y : Vec) : dot (-x) y = -dot x y := by
  simp [dot, ← sum_neg_distrib]
theorem dot_neg_r₃ (x y : Vec) : dot x (-y) = -dot x y := by
  rw [dot_symm₃, dot_neg_l₃, dot_symm₃]

theorem signed_self {v : Fin 6 → Vec} (hv : ∀ i, dot (v i) (v i) = φ+2)
    {i : Fin 6} {p : Vec} (hp : p = v i ∨ p = -v i) : dot p p = φ + 2 := by
  rcases hp with rfl | rfl <;> simp [dot_neg_l₃, dot_neg_r₃, hv]

theorem signed_pair {v : Fin 6 → Vec}
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    {i j : Fin 6} {p q : Vec} (hp : p = v i ∨ p = -v i)
    (hq : q = v j ∨ q = -v j) (hij : i ≠ j) : dot p q = φ ∨ dot p q = -φ := by
  apply (abs_eq Real.goldenRatio_pos.le).mp
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    simp [dot_neg_l₃, dot_neg_r₃, hoff i j hij]

private theorem signedColumn_ne (v : Fin 6 → Vec) (hv : ∀ i, dot (v i) (v i) = φ+2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ) (i j : Fin 6) :
    v i ≠ -v j := by
  intro hh
  have hs := congrArg (dot (v i)) hh
  rw [hv, dot_neg_r₃] at hs
  by_cases hij : i = j
  · subst j
    rw [hv] at hs
    linarith [Real.goldenRatio_pos]
  · have hp := hoff i j hij
    rw [show dot (v i) (v j) = -(φ + 2) by linarith, abs_neg,
      abs_of_pos (by positivity : 0 < φ + 2)] at hp
    linarith

private theorem signedColumn_injective (v : Fin 6 → Vec) (hv : ∀ i, dot (v i) (v i) = φ+2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ) : Function.Injective v := by
  intro i j hvij
  by_contra! hij
  have hc := hoff i j hij
  rw [← hvij, hv, abs_of_pos (by positivity : 0 < φ + 2)] at hc
  linarith

private theorem signed_profile_odd (p x : Vec) (hne : dot p x ≠ 0) :
    signedProfile p (-x) = -signedProfile p x := by
  simp only [signedProfile, dot_neg_r₃]
  by_cases h : 0 < dot p x
  · rw [if_neg (by linarith), if_pos h]
  · rw [if_pos (by linarith [lt_of_le_of_ne (le_of_not_gt h) hne]), if_neg h]
    ring

theorem signed_profile_col_ne_zero {v : Fin 6 → Vec}
    (hv : ∀ i, dot (v i) (v i) = φ+2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    {i : Fin 6} {p : Vec} (hp : p = v i ∨ p = -v i) (j : Fin 6) :
    dot p (v j) ≠ 0 := by
  by_cases h : i = j
  · subst j
    rcases hp with rfl | rfl
    · rw [hv]; positivity
    · rw [dot_neg_l₃, hv]; linarith [Real.goldenRatio_pos]
  · rcases signed_pair hoff hp (Or.inl rfl) h with hh | hh <;>
      simp [hh, Real.goldenRatio_pos.ne']

theorem strip_form_coefficients (v : Fin 6 → Vec)
    (hv : ∀ i, dot (v i) (v i) = φ + 2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    (hframe : ∀ x : Vec, (∑ j, dot x (v j) • v j) = (2*(φ+2)) • x)
    {i k : Fin 6} (hik : i ≠ k) {p q : Vec} (hp : p = v i ∨ p = -v i)
    (hq : q = v k ∨ q = -v k) :
    ∃ (c : Fin 6 → ℝ) (a : ℝ), (∑ j, |c j|) ≤ 1 ∧
      (∀ x : Vec, (∀ j, |dot (v j) x| ≤ 1) → (∑ j, c j * dot (v j) x) ≤ a) ∧
      a + (2-φ) ≤ (∑ j, c j * signedProfile p (v j)) ∧
      a + (2-φ) ≤ (∑ j, c j * signedProfile q (v j)) ∧
      (dot p q = φ → a = φ - 1) := by
  classical
  obtain ⟨F, a, hF, hcurl, hpr, hqr, ha⟩ :=
    icosahedral_strip_form v hik p q hp hq (signed_pair hoff hp hq hik) hv
      (fun j hj hk => ⟨signed_pair hoff hp (Or.inl rfl) hj.symm,
        signed_pair hoff hq (Or.inl rfl) hk.symm⟩) hframe
  let b (j : Fin 6) (x : Vec) : ℝ := (if x = v j then 1 else 0) -
    (if x = -v j then 1 else 0)
  let c (j : Fin 6) := F (b j)
  have hpos (r : Fin 6 → ℝ) (j : Fin 6) : (∑ k, r k * b k (v j)) = r j := by
    simp only [b, signedColumn_ne v hv hoff, ite_false, sub_zero,
      (signedColumn_injective v hv hoff).eq_iff, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, ite_true]
  have hneg (r : Fin 6 → ℝ) (j : Fin 6) : (∑ k, r k * b k (-v j)) = -r j := by
    simp only [b, eq_comm (a := -v j), signedColumn_ne v hv hoff, ite_false, neg_inj,
      (signedColumn_injective v hv hoff).eq_iff, zero_sub, mul_neg, mul_ite, mul_one,
      mul_zero, sum_neg_distrib, sum_ite_eq', mem_univ, ite_true]
  have hrep (r : Vec → ℝ) (hr : ∀ j, r (-v j) = -r (v j)) :
      (∑ j, c j * r (v j)) = F r := by
    let z := ∑ j, r (v j) • b j
    have he (j : Fin 6) : z (v j) = r (v j) ∧ z (-v j) = r (-v j) := by
      simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨hpos _ j, (hneg _ j).trans (hr j).symm⟩
    have hz := hF (z-r) 0 (fun j => by simp [(he j).1, (he j).2])
    have hz' : F z = F r := by
      rw [map_sub] at hz
      have hzero := abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
      exact sub_eq_zero.mp hzero
    rw [← hz']
    simp [z, c, mul_comm]
  refine ⟨c,a,?_,?_,?_,?_,ha⟩
  · let ρ (j : Fin 6) : ℝ := if 0 ≤ c j then 1 else -1
    let z := ∑ j, ρ j • b j
    have hz := hF z 1 (fun j => by
      simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpos, hneg, abs_neg]
      unfold ρ
      split <;> norm_num)
    have hz' : F z = ∑ j, |c j| := by
      simp only [z, map_sum, map_smul, smul_eq_mul]
      change (∑ j, ρ j * c j) = _
      exact sum_congr rfl fun j _ => by
        unfold ρ
        split_ifs with h
        · simp [abs_of_nonneg h]
        · simp [abs_of_neg (lt_of_not_ge h)]
    rwa [hz', abs_of_nonneg (sum_nonneg (fun j _ => abs_nonneg (c j)))] at hz
  · intro x hx
    rw [hrep (fun x' => dot x' x) (fun j => dot_neg_l₃ _ _)]
    exact hcurl x hx
  · rw [hrep (signedProfile p) (fun j => signed_profile_odd p _ (signed_profile_col_ne_zero hv hoff hp j))]
    exact hpr
  · rw [hrep (signedProfile q) (fun j => signed_profile_odd q _ (signed_profile_col_ne_zero hv hoff hq j))]
    exact hqr

private theorem strip_form_compatible (v : Fin 6 → Vec)
    (hv : ∀ i, dot (v i) (v i) = φ + 2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    (hframe : ∀ x : Vec, (∑ j, dot x (v j) • v j) = (2*(φ+2)) • x)
    {i k : Fin 6} {p q : Vec} (hp : p = v i ∨ p = -v i) (hq : q = v k ∨ q = -v k)
    (hcompat : p = q ∨ i ≠ k) :
    ∃ (c : Fin 6 → ℝ) (a : ℝ), (∑ j, |c j|) ≤ 1 ∧
      (∀ x : Vec, (∀ j, |dot (v j) x| ≤ 1) → (∑ j, c j * dot (v j) x) ≤ a) ∧
      a + (2-φ) ≤ (∑ j, c j * signedProfile p (v j)) ∧
      a + (2-φ) ≤ (∑ j, c j * signedProfile q (v j)) := by
  rcases hcompat with rfl | hik
  · obtain ⟨l, hl⟩ := exists_ne i
    obtain ⟨c,a,hc,hcurl,hm,_,_⟩ := strip_form_coefficients v hv hoff hframe hl.symm hp
      (Or.inl (rfl : v l = v l))
    exact ⟨c,a,hc,hcurl,hm,hm⟩
  · obtain ⟨c,a,hc,hcurl,hp,hq,_⟩ := strip_form_coefficients v hv hoff hframe hik hp hq
    exact ⟨c,a,hc,hcurl,hp,hq⟩

theorem profile_linear_deficit {v : Fin 6 → Vec} (p : Vec) (f c : Fin 6 → ℝ)
    (hf : ∀ j, |f j| ≤ 1) (hc : (∑ j, |c j|) ≤ 1) :
    (∑ j, c j * signedProfile p (v j)) -
      (∑ j, (1 - signedProfile p (v j) * f j)) ≤ ∑ j, c j * f j := by
  have hc₀ (j : Fin 6) : |c j| ≤ 1 :=
    (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ j)).trans hc
  have hpt (j : Fin 6) : c j * signedProfile p (v j) - (1 - signedProfile p (v j) * f j) ≤
      c j * f j := by
    have hh := abs_le.mp (hf j)
    have hcj := abs_le.mp (hc₀ j)
    unfold signedProfile
    split
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hcj.2) (sub_nonneg.mpr hh.2)]
    · nlinarith only [mul_nonneg (by linarith only [hcj] : 0 ≤ 1 + c j)
        (by linarith only [hh] : 0 ≤ 1 + f j)]
  rw [← sum_sub_distrib]
  exact sum_le_sum fun j _ => hpt j

private theorem folded_profile_identity (v : Fin 6 → Vec)
    (hv : ∀ i, dot (v i) (v i) = φ + 2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ) {D : ℝ} (hD : 0 < D)
    (j l k : Fin 6) :
    let P := fun a b => dot (v a) (v b) / D
    let p := WeightedCycles.projectionSign (P j l) • v l
    signedProfile p (v k) =
      WeightedCycles.projectionSign (P j l) * WeightedCycles.projectionSign (P k l) := by
  dsimp only
  have hn := signed_profile_col_ne_zero hv hoff (Or.inl (rfl : v l = v l)) k
  rw [dot_symm₃ (v k) (v l)]
  simp only [WeightedCycles.projectionSign, le_div_iff₀ hD, zero_mul]
  split_ifs with hj hk
  · have hk' : 0 < dot (v l) (v k) := lt_of_le_of_ne hk (Ne.symm hn)
    simp [signedProfile,hk']
  · simp [signedProfile, show ¬ 0 < dot (v l) (v k) by linarith]
  · have hk' : ¬ 0 < -dot (v l) (v k) := by linarith
    norm_num [signedProfile, dot_neg_l₃, hk']
  · have hk' : 0 < -dot (v l) (v k) := by linarith
    norm_num [signedProfile, dot_neg_l₃, hk']

private theorem folded_profile_label (v : Fin 6 → Vec) {D : ℝ} (j l : Fin 6) :
    let p := WeightedCycles.projectionSign (dot (v j) (v l) / D) • v l
    p = v l ∨ p = -v l := by
  dsimp [WeightedCycles.projectionSign]
  split_ifs <;> simp

theorem three_frame_strip_estimates {V : Type*} {G : SimpleGraph V}
    (v : Fin 6 → Vec) (hv : ∀ i, dot (v i) (v i) = φ + 2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    (hframe : ∀ x : Vec, (∑ j, dot x (v j) • v j) = (2*(φ+2)) • x)
    (f : Fin 6 → G.Dart → ℝ) (hf : ∀ j d, |f j d| ≤ 1)
    (htri : ∀ x y z (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z),
      ∃ t : Vec, (∀ j, |dot (v j) t| ≤ 1) ∧
        ∀ j, f j ⟨(x,y),hxy⟩ + f j ⟨(y,z),hyz⟩ - f j ⟨(x,z),hxz⟩ = dot (v j) t)
    {D : ℝ} (hD : 0 < D) :
    let P := fun a b => dot (v a) (v b) / D
    let E := WeightedCycles.foldedProfileLoss P f
    (∀ j (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z), G.Adj x z →
      ∀ l, 2-φ ≤ E j ⟨(x,y),hxy⟩ l + E j ⟨(y,z),hyz⟩ l) ∧
    (∀ j (assign : G.Dart → Fin 6) (S : StripPiece G), S.colored assign →
      (2-φ) * (S.boundary.length : ℝ) ≤
        (S.chords : ℝ) + (S.boundary.map fun d => E j d (assign d)).sum) := by
  classical
  dsimp only
  let P := fun a b => dot (v a) (v b) / D
  let E := WeightedCycles.foldedProfileLoss P f
  let p (j l : Fin 6) := WeightedCycles.projectionSign (P j l) • v l
  have hp (j l : Fin 6) : p j l = v l ∨ p j l = -v l := folded_profile_label v j l
  have hforms (j l m : Fin 6) :
      ∃ (c : Fin 6 → ℝ) (a : ℝ), (∑ k, |c k|) ≤ 1 ∧
        (∀ w : Vec, (∀ k, |dot (v k) w| ≤ 1) → (∑ k, c k * dot (v k) w) ≤ a) ∧
        ∀ d l', (l' = l ∨ l' = m) → a+(2-φ) - E j d l' ≤ ∑ k, c k * f k d := by
    have hcomp : p j l = p j m ∨ l ≠ m := by
      by_cases h : l = m
      · exact Or.inl (congrArg (p j) h)
      · exact Or.inr h
    obtain ⟨c,a,hc,ha,hml,hmm⟩ := strip_form_compatible v hv hoff hframe (hp j l) (hp j m) hcomp
    refine ⟨c,a,hc,ha,?_⟩
    intro d l' hl'
    have hlow : a+(2-φ) ≤ ∑ k, c k * signedProfile (p j l') (v k) := by
      rcases hl' with rfl | rfl
      · exact hml
      · exact hmm
    have herror := profile_linear_deficit (v := v) (p j l') (fun k => f k d) c (fun k => hf k d) hc
    have identity (k : Fin 6) : signedProfile (p j l') (v k) =
        WeightedCycles.projectionSign (P j l') * WeightedCycles.projectionSign (P k l') :=
      folded_profile_identity v hv hoff hD j l' k
    simp only [identity] at hlow herror
    exact (sub_le_sub_right hlow _).trans herror
  have hevalcap (c : Fin 6 → ℝ) (hc : (∑ k, |c k|) ≤ 1) (d : G.Dart) :
      |∑ k, c k * f k d| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hc)
    exact sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf k d)
  have hcurl (c : Fin 6 → ℝ) (a : ℝ)
      (ha : ∀ w : Vec, (∀ k, |dot (v k) w| ≤ 1) → (∑ k, c k * dot (v k) w) ≤ a)
      (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
      (∑ k, c k * f k ⟨(x,y),hxy⟩) + (∑ k, c k * f k ⟨(y,z),hyz⟩) -
          (∑ k, c k * f k ⟨(x,z),hxz⟩) ≤ a := by
    obtain ⟨w,hw,ht⟩ := htri x y z hxy hyz hxz
    calc
      _ = ∑ k, c k * (f k ⟨(x,y),hxy⟩ + f k ⟨(y,z),hyz⟩ - f k ⟨(x,z),hxz⟩) := by
        simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
      _ ≤ a := by simp only [ht]; exact ha w hw
  constructor
  · intro j x y z hxy hyz hxz l
    obtain ⟨m, hm⟩ := exists_ne l
    have hcompanion : ∃ q, (q = v m ∨ q = -v m) ∧ dot (p j l) q = φ := by
      rcases signed_pair hoff (hp j l) (Or.inl (rfl : v m = v m)) hm.symm with h | h
      · exact ⟨v m, Or.inl rfl, h⟩
      · exact ⟨-v m, Or.inr rfl, by rw [dot_neg_r₃, h, neg_neg]⟩
    obtain ⟨q,hq,hpq⟩ := hcompanion
    obtain ⟨c,a,hc,ha,hnear,_,haeq⟩ := strip_form_coefficients v hv hoff hframe hm.symm
      (hp j l) hq
    have hnear' (d : G.Dart) : a+(2-φ) - E j d l ≤ ∑ k, c k * f k d := by
      have he := profile_linear_deficit (v := v) (p j l) (fun k => f k d) c (fun k => hf k d) hc
      have identity (k : Fin 6) : signedProfile (p j l) (v k) =
          WeightedCycles.projectionSign (P j l) * WeightedCycles.projectionSign (P k l) :=
        folded_profile_identity v hv hoff hD j l k
      simp only [identity] at hnear he
      exact (sub_le_sub_right hnear _).trans he
    have h₁ := hnear' ⟨(x,y),hxy⟩
    have h₂ := hnear' ⟨(y,z),hyz⟩
    have h₃ := (abs_le.mp (hevalcap c hc ⟨(x,z),hxz⟩)).2
    have h₄ := hcurl c a ha x y z hxy hyz hxz
    linarith only [h₁,h₂,h₃,h₄,haeq hpq]
  · intro j assign S hS
    have hmono (l : List G.Dart) (hl : uniformList (l.map assign)) :
        ∃ k, ∀ d ∈ l, assign d = k := by
      cases l with
      | nil => exact ⟨0, by simp⟩
      | cons d l =>
          refine ⟨assign d, fun e he => ?_⟩
          exact hl _ (List.mem_map.mpr ⟨e,he,rfl⟩) _
            (List.mem_map.mpr ⟨d,List.mem_cons_self,rfl⟩)
    obtain ⟨l,hl⟩ := hmono S.left hS.1
    obtain ⟨m,hm⟩ := hmono S.right hS.2
    obtain ⟨c,a,hc,ha,hnear⟩ := hforms j l m
    let F (x y : V) : ℝ := if h : G.Adj x y then ∑ k, c k * f k ⟨(x,y),h⟩ else 0
    have hF (x y : V) (h : G.Adj x y) : F x y = ∑ k, c k * f k ⟨(x,y),h⟩ := dite_eq_left h
    have hcap (x y : V) (hxy : G.Adj x y) : |F x y| ≤ 1 := by
      rw [hF x y hxy]
      exact hevalcap c hc _
    have hτ (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
        F x y + F y z - F x z ≤ a := by
      rw [hF x y hxy, hF y z hyz, hF x z hxz]
      exact hcurl c a ha x y z hxy hyz hxz
    have hδ (d : G.Dart) (hd : d ∈ S.left ++ S.right) :
        a+(2-φ) - E j d (assign d) ≤ F d.fst d.snd := by
      rw [hF _ _ d.adj]
      rcases List.mem_append.mp hd with hh | hh
      · exact hnear d (assign d) (Or.inl (hl d hh))
      · exact hnear d (assign d) (Or.inr (hm d hh))
    have ha₀ : 0 ≤ a := by simpa [dot] using ha 0 (by simp [dot])
    have bound := strip_length_bound S.strip F (a+(2-φ)) a ha₀ hτ hcap
      (fun d => E j d (assign d)) hδ
    rw [show a + (2 - φ) - a = 2 - φ by ring] at bound
    simpa only [StripPiece.boundary, StripPiece.chords, List.length_append, Nat.cast_add,
      Nat.cast_one] using bound

#print axioms three_frame_strip_estimates

end KLLChordalGap
