/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenStrip
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The dimension-seven frame contact forms bound the losses of colored chordal strips. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenContacts
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.WeightedCycles

/-! Colored strip and ear estimates for the seven-dimensional frame. -/

namespace KLLChordalGap

open Finset SimpleGraph WeightedCycles

theorem dot_ne_zero (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1) (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (i k : Fin 28) : dot (v i) (v k) ≠ 0 := by
  by_cases h : i = k
  · subst k
    rw [hv]
    norm_num
  · intro hz
    have hpair := hoff i k h
    rw [hz, abs_zero] at hpair
    norm_num at hpair

noncomputable def orientedLabel (v : Fin 28 → Fin 7 → ℝ) (j l : Fin 28) :
    Fin 7 → ℝ :=
  projectionSign (dot (v j) (v l) / 4) • v l

private theorem orientedLabel_signed (v : Fin 28 → Fin 7 → ℝ) (j l : Fin 28) :
    orientedLabel v j l = v l ∨ orientedLabel v j l = -v l := by
  unfold orientedLabel projectionSign
  split <;> simp

theorem oriented_profile (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1) (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (j l k : Fin 28) :
    sevenProfile (orientedLabel v j l) (v k) =
      projectionSign (dot (v j) (v l) / 4) * projectionSign (dot (v k) (v l) / 4) := by
  have hs : dot (v k) (v l) = dot (v l) (v k) := by simp only [dot, mul_comm]
  have hn := dot_ne_zero v hv hoff l k
  unfold orientedLabel projectionSign
  rw [hs]
  by_cases h : 0 ≤ dot (v j) (v l) / 4
  · rw [ite_eq_left h, one_smul, one_mul]
    by_cases h' : 0 < dot (v l) (v k)
    · simp [sevenProfile, h', (by linarith : 0 ≤ dot (v l) (v k) / 4)]
    · simp [sevenProfile, h', (by linarith [lt_of_le_of_ne (le_of_not_gt h') hn] :
        ¬ 0 ≤ dot (v l) (v k) / 4)]
  · rw [ite_eq_right h, neg_one_smul]
    have hdot : dot (-v l) (v k) = -dot (v l) (v k) := by
      simp [dot, ← sum_neg_distrib]
    rw [sevenProfile, hdot]
    by_cases h' : 0 < dot (v l) (v k)
    · simp [(by linarith : ¬ 0 < -dot (v l) (v k)),
        (by linarith : 0 ≤ dot (v l) (v k) / 4)]
    · have hneg := lt_of_le_of_ne (le_of_not_gt h') hn
      norm_num [(by linarith : 0 < -dot (v l) (v k)),
        (by linarith : ¬ 0 ≤ dot (v l) (v k) / 4)]

private theorem form_eval_ge (v : Fin 28 → Fin 7 → ℝ)
    (c r : Fin 28 → ℝ) (p : Fin 7 → ℝ) (A : ℝ) (hc : ∀ k, |c k| ≤ 1 / 4)
    (hr : ∀ k, |r k| ≤ 1) (hp : A ≤ ∑ k, c k * sevenProfile p (v k)) :
    A - (∑ k : Fin 28, (1 - sevenProfile p (v k) * r k)) / 4 ≤ ∑ k, c k * r k := by
  have hpoint (k : Fin 28) :
      c k * (sevenProfile p (v k) - r k) ≤ (1 - sevenProfile p (v k) * r k) / 4 := by
    let t := sevenProfile p (v k)
    have ht : |t| = 1 := profile_unit p (v k)
    have ht2 : t * t = 1 := by nlinarith only [sq_abs t, congrArg (fun x : ℝ => x ^ 2) ht]
    have htr : t * r k ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, ht, one_mul]
      exact hr k
    have hct : c k * t ≤ 1 / 4 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, ht, mul_one]
      exact hc k
    change c k * (t - r k) ≤ (1 - t * r k) / 4
    calc
      _ = (c k * t) * (1 - t * r k) := by
        linear_combination c k * r k * ht2
      _ ≤ (1 / 4) * (1 - t * r k) :=
        mul_le_mul_of_nonneg_right hct (sub_nonneg.mpr htr)
      _ = _ := by ring
  have hsum := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 28))) => hpoint k
  rw [← sum_div] at hsum
  simp only [mul_sub, sum_sub_distrib] at hsum ⊢
  linarith only [hp, hsum]

private theorem exists_uniform_label {D : Type*} (label : D → Fin 28) (xs : List D)
    (h : uniformList (xs.map label)) : ∃ l, ∀ e ∈ xs, label e = l := by
  cases xs with
  | nil => exact ⟨0, by simp⟩
  | cons e es =>
    exact ⟨label e, fun z hz =>
      h (label z) (List.mem_map_of_mem hz) (label e) (List.mem_map_of_mem (by simp))⟩

private theorem sum_map_div {D : Type*} (xs : List D) (f : D → ℝ) (r : ℝ) :
    (xs.map fun e => f e / r).sum = (xs.map f).sum / r := by
  induction xs with
  | nil => simp
  | cons e es ih => simp [ih, add_div]

variable {V : Type*} {G : SimpleGraph V}

/-- Each colored strip pays for half its exterior length in seam contributions
and one quarter of the signed coordinate loss. -/
theorem seven_graph_strip (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ k, dot x (v k) • v k) = (4 : ℝ) • x)
    (f : Fin 28 → G.Dart → ℝ) (hcap : ∀ k e, |f k e| ≤ 1)
    (curl : V → V → V → (Fin 7 → ℝ))
    (hrows : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) k,
      f k ⟨(a,b),hab⟩ + f k ⟨(b,c),hbc⟩ - f k ⟨(a,c),hac⟩ = dot (v k) (curl a b c))
    (hcurl : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → ∀ k, |dot (v k) (curl a b c)| ≤ 1)
    (j : Fin 28) (assign : G.Dart → Fin 28) (S : StripPiece G) (hS : S.colored assign) :
    (1 / 2 : ℝ) * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
      (S.boundary.map fun e =>
        foldedProfileLoss (fun k l => dot (v k) (v l) / 4) f j e (assign e)).sum / 4 := by
  classical
  obtain ⟨l, hl⟩ := exists_uniform_label assign S.left hS.1
  obtain ⟨r, hr⟩ := exists_uniform_label assign S.right hS.2
  let p := orientedLabel v j l
  let q := orientedLabel v j r
  have hp := orientedLabel_signed v j l
  have hq := orientedLabel_signed v j r
  have hcompat : p = q ∨ l ≠ r := by
    by_cases h : l = r
    · exact Or.inl (congrArg (orientedLabel v j) h)
    · exact Or.inr h
  obtain ⟨c, A, hnorm, hcoeff, hbody, hprofP, hprofQ⟩ :=
    seven_strip_form v hv hoff hframe p q hp hq hcompat
  let eval (a b : V) : ℝ :=
    if h : G.Adj a b then ∑ k, c k * f k ⟨(a,b),h⟩ else 0
  let err (e : G.Dart) :=
    foldedProfileLoss (fun k l => dot (v k) (v l) / 4) f j e (assign e) / 4
  have heval (e : G.Dart) : eval e.fst e.snd = ∑ k, c k * f k e := by
    cases e with
    | mk pair he =>
      rcases pair with ⟨a, b⟩
      change eval a b = _
      simp [eval, he]
  have hA : 0 ≤ A := by simpa [dot] using hbody 0 (by simp [dot])
  have htri (a b d : V) (hab : G.Adj a b) (hbd : G.Adj b d) (had : G.Adj a d) :
      eval a b + eval b d - eval a d ≤ A := by
    have h := hbody (curl a b d) (hcurl a b d hab hbd had)
    simp only [eval, dite_eq_left hab, dite_eq_left hbd, dite_eq_left had]
    rw [← sum_add_distrib, ← sum_sub_distrib]
    simpa only [← mul_add, ← mul_sub, hrows a b d hab hbd had] using h
  have hb (a b : V) (hab : G.Adj a b) : |eval a b| ≤ 1 := by
    simp only [eval, dite_eq_left hab]
    refine ((abs_sum_le_sum_abs _ _).trans ?_).trans hnorm
    exact sum_le_sum fun k _ => by
      rw [abs_mul]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hcap k ⟨(a,b),hab⟩) (abs_nonneg (c k))
  have herr (e : G.Dart) (he : e ∈ S.left ++ S.right) : (A + 1 / 2) - err e ≤ eval e.fst e.snd := by
    rw [heval]
    have trans (m : Fin 28) (hm : assign e = m)
        (hprof : A + 1 / 2 ≤ ∑ k, c k * sevenProfile (orientedLabel v j m) (v k)) :
        A + 1 / 2 - err e ≤ ∑ k, c k * f k e := by
      simpa only [err, foldedProfileLoss, hm, oriented_profile v hv hoff] using
        form_eval_ge v c (fun k => f k e) (orientedLabel v j m) (A + 1 / 2) hcoeff
          (fun k => hcap k e) hprof
    rcases List.mem_append.mp he with he | he
    · exact trans l (hl e he) hprofP
    · exact trans r (hr e he) hprofQ
  have bound := strip_length_bound S.strip eval (A + 1 / 2) A hA htri hb err herr
  rw [show A + 1 / 2 - A = 1 / 2 by ring] at bound
  simpa only [StripPiece.boundary, StripPiece.chords, List.length_append, Nat.cast_add, Nat.cast_one,
    err, sum_map_div] using bound

/-- A triangle with the same folded label along both exterior darts incurs at
least eighteen units of signed coordinate loss. -/
theorem seven_graph_ear (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ k, dot x (v k) • v k) = (4 : ℝ) • x)
    (f : Fin 28 → G.Dart → ℝ) (hcap : ∀ k e, |f k e| ≤ 1)
    (curl : V → V → V → (Fin 7 → ℝ))
    (hrows : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) k,
      f k ⟨(a,b),hab⟩ + f k ⟨(b,c),hbc⟩ - f k ⟨(a,c),hac⟩ = dot (v k) (curl a b c))
    (hcurl : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → ∀ k, |dot (v k) (curl a b c)| ≤ 1)
    (j : Fin 28) (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (l : Fin 28) :
    18 ≤ foldedProfileLoss (fun k l => dot (v k) (v l) / 4) f j ⟨(a,b),hab⟩ l +
      foldedProfileLoss (fun k l => dot (v k) (v l) / 4) f j ⟨(b,c),hbc⟩ l := by
  have hl := orientedLabel_signed v j l
  have bound := seven_equal_ear_loss v hv hoff hframe (orientedLabel v j l) hl
    (fun k => f k ⟨(a,b),hab⟩) (fun k => f k ⟨(b,c),hbc⟩) (fun k => f k ⟨(a,c),hac⟩)
    (curl a b c) (hrows a b c hab hbc hac) (fun k => hcap k _) (hcurl a b c hab hbc hac)
  simpa only [sum_add_distrib, oriented_profile v hv hoff, foldedProfileLoss] using bound

/-- Positive transit labels on distinct lines force at least eight units of
signed coordinate loss along a triangle. -/
theorem seven_graph_positive_contact (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ k, dot x (v k) • v k) = (4 : ℝ) • x)
    (f : Fin 28 → G.Dart → ℝ) (hcap : ∀ k e, |f k e| ≤ 1)
    (curl : V → V → V → (Fin 7 → ℝ))
    (hrows : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) k,
      f k ⟨(a,b),hab⟩ + f k ⟨(b,c),hbc⟩ - f k ⟨(a,c),hac⟩ = dot (v k) (curl a b c))
    (hcurl : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → ∀ k, |dot (v k) (curl a b c)| ≤ 1)
    (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    {i k : Fin 28} (hik : i ≠ k) (p q : Fin 7 → ℝ)
    (hp : p = v i ∨ p = -v i) (hq : q = v k ∨ q = -v k) (hpq : dot p q = 1 / 3) :
    8 ≤ (∑ j : Fin 28, (1 - sevenProfile p (v j) * f j ⟨(a,b),hab⟩)) +
      (∑ j : Fin 28, (1 - sevenProfile q (v j) * f j ⟨(b,c),hbc⟩)) := by
  have bound := seven_positive_contact_loss v hv hoff hframe hik p q hp hq hpq
    (fun j => f j ⟨(a,b),hab⟩) (fun j => f j ⟨(b,c),hbc⟩) (fun j => f j ⟨(a,c),hac⟩)
    (curl a b c) (hrows a b c hab hbc hac)
    (fun j => hcap j _) (fun j => hcap j _) (fun j => hcap j _) (hcurl a b c hab hbc hac)
  simpa only [sum_add_distrib] using bound

end KLLChordalGap
