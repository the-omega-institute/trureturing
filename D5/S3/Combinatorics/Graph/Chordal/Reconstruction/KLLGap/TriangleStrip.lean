/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/TriangleStrip
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exterior loss of a chordal triangle strip is bounded by its seam contributions. -/
import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.EuclideanChordalScalar
import Mathlib.Tactic

compile_only_with_mathlib

namespace KLLChordalGap

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A path of triangles between its start and its optional end seam. -/
inductive TriangleStrip (G : SimpleGraph V) : V → V → List G.Dart → List G.Dart →
    Option G.Dart → Type _
  | seam {a b : V} (h : G.Adj a b) : TriangleStrip G a b [] [] (some ⟨(a,b), h⟩)
  | ear {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
      TriangleStrip G a c [⟨(a,b),hab⟩] [⟨(b,c),hbc⟩] none
  | left {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) {l r e} :
      TriangleStrip G b c l r e → TriangleStrip G a c (⟨(a,b),hab⟩ :: l) r e
  | right {a b c : V} (hbc : G.Adj b c) (hac : G.Adj a c) {l r e} :
      TriangleStrip G a b l r e → TriangleStrip G a c l (r ++ [⟨(b,c),hbc⟩]) e

private theorem stroke {a c : V} {l r : List G.Dart} {e : Option G.Dart} :
    TriangleStrip G a c l r e → G.Adj a c
  | .seam h => h
  | .ear _ _ h => h
  | .left _ h _ => h
  | .right _ h _ => h

private theorem strip_telescope {a c : V} {l r : List G.Dart} {e : Option G.Dart}
    (S : TriangleStrip G a c l r e) (f : V → V → ℝ) (θ : ℝ)
    (htri : ∀ v w z, G.Adj v w → G.Adj w z → G.Adj v z → f v w + f w z - f v z ≤ θ) :
    ((l ++ r).map (fun z => f z.fst z.snd)).sum + (e.map (fun z => f z.fst z.snd)).getD 0 - f a c ≤
      θ * ((l.length + r.length : ℕ) + e.isSome.toNat - 1 : ℝ) := by
  induction S with
  | seam h => simp
  | @ear a b c hab hbc hac =>
    norm_num
    linarith only [htri a b c hab hbc hac]
  | @left a b c hab hac l r e T ih =>
    have hh := htri a b c hab (stroke T) hac
    simp only [List.cons_append, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at *
    linarith only [ih, hh]
  | @right a b c hbc hac l r e T ih =>
    have hh := htri a b c (stroke T) hbc hac
    simp only [← List.append_assoc, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, List.length_append, List.length_cons, List.length_nil,
      zero_add, Nat.cast_add, Nat.cast_one] at *
    linarith only [ih, hh]

/-- A common lower evaluation on the exterior edges forces an additive error budget
after charging each of the one or two seams its cap. -/
theorem strip_length_bound {a c : V} {l r : List G.Dart} {e : Option G.Dart}
    (S : TriangleStrip G a c l r e) (f : V → V → ℝ) (A θ : ℝ) (hθ : 0 ≤ θ)
    (htri : ∀ v w z, G.Adj v w → G.Adj w z → G.Adj v z → f v w + f w z - f v z ≤ θ)
    (hcap : ∀ v w, G.Adj v w → |f v w| ≤ 1)
    (err : G.Dart → ℝ) (herror : ∀ z ∈ l ++ r, A - err z ≤ f z.fst z.snd) :
    (A - θ) * ((l.length + r.length : ℕ) : ℝ) ≤
      1 + (e.isSome.toNat : ℝ) + ((l ++ r).map err).sum := by
  have htel := strip_telescope S f θ htri
  have hsum : A * ((l.length + r.length : ℕ) : ℝ) - ((l ++ r).map err).sum ≤
      ((l ++ r).map (fun z => f z.fst z.snd)).sum := by
    rw [← List.length_append]
    generalize he : l ++ r = z at herror ⊢
    clear he htel S l r
    induction z with
    | nil => simp
    | cons x xs ih =>
      have ht := ih (fun x hx => herror x (List.mem_cons_of_mem _ hx))
      have hh := herror x (List.mem_cons_self ..)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      linarith only [ht, hh]
  have hend : -(e.isSome.toNat : ℝ) ≤ (e.map fun z => f z.fst z.snd).getD 0 := by
    cases e with
    | none => norm_num
    | some z => simpa using (abs_le.mp (hcap _ _ z.adj)).1
  have hstart := (abs_le.mp (hcap _ _ (stroke S))).2
  have he : (e.isSome.toNat : ℝ) ≤ 1 := by cases e <;> norm_num
  have hθ' := mul_nonneg hθ (sub_nonneg.mpr he)
  simp only [Nat.cast_add] at *
  linarith only [htel, hsum, hend, hstart, hθ']

end KLLChordalGap
