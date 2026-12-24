/- GID: D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The four blow-up templates determine adjacency rank and second and fourth spectral moments. -/
import D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral.RankTwo

set_option autoImplicit false

namespace D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

open Matrix Finset

section General
variable {V : Type*} [Fintype V]

def classSize (f : V → Fin 6) (i : Fin 6) : ℕ := (univ.filter (fun x => f x = i)).card

noncomputable def blowAdj (s : Shape) (f : V → Fin 6) : Matrix V V ℝ :=
  fun a b => if s.adj (f a) (f b) then 1 else 0

noncomputable def leftFactor (f : V → Fin 6) : Matrix V (Fin 6) ℝ :=
  fun a i => if f a = i then 1 else 0

noncomputable def rightFactor (s : Shape) (f : V → Fin 6) : Matrix (Fin 6) V ℝ :=
  fun i a => if s.adj i (f a) then 1 else 0

noncomputable def quotientMatrix (s : Shape) (w : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => if s.adj i j then w j else 0

omit [Fintype V] in
lemma blow_factor (s : Shape) (f : V → Fin 6) :
    blowAdj s f = leftFactor f * rightFactor s f := by
  ext i j
  simp only [blowAdj,leftFactor,rightFactor,Matrix.mul_apply]
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro k _ hne
    simp [Ne.symm hne]
  · simp

lemma quotient_factor (s : Shape) (f : V → Fin 6) :
    rightFactor s f * leftFactor f = quotientMatrix s (fun j => classSize f j) := by
  ext i j
  simp only [Matrix.mul_apply,rightFactor,leftFactor,quotientMatrix,classSize]
  have hs : (∑ a : V, (if s.adj i (f a) then (1:ℝ) else 0) * (if f a = j then 1 else 0)) =
      ∑ a ∈ univ.filter (fun a : V => f a = j), (if s.adj i (f a) then (1:ℝ) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : f a = j <;> simp [h]
  rw [hs]
  have hconst : (∑ a ∈ univ.filter (fun a : V => f a = j), (if s.adj i (f a) then (1:ℝ) else 0)) =
      ∑ a ∈ univ.filter (fun a : V => f a = j), (if s.adj i j then (1:ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2]
  rw [hconst]
  by_cases h : s.adj i j = true <;> simp [h]

variable [DecidableEq V]

private lemma power_split (U : Matrix V (Fin 6) ℝ) (W : Matrix (Fin 6) V ℝ) (m : ℕ) :
    (U*W)^(m+1) = U*(W*U)^m*W := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,ih,pow_succ]; simp [Matrix.mul_assoc]

theorem trace_pow_quotient (s : Shape) (f : V → Fin 6) (m : ℕ) :
    (blowAdj s f ^ (m+1)).trace = (quotientMatrix s (fun j => classSize f j) ^ (m+1)).trace := by
  rw [blow_factor,power_split,Matrix.trace_mul_cycle,← pow_succ',quotient_factor]

end General

noncomputable def edgeMass (s : Shape) (w : Fin 6 → ℝ) : ℝ :=
  match s with
  | .single => w 0*w 1
  | .twoEdges => w 0*w 1+w 2*w 3
  | .path4 => w 0*w 1+w 1*w 2+w 2*w 3
  | .path5 => w 0*w 1+w 1*w 2+w 2*w 3+w 3*w 4

noncomputable def minorMass (s : Shape) (w : Fin 6 → ℝ) : ℝ :=
  match s with
  | .single => 0
  | .twoEdges | .path4 => w 0*w 1*w 2*w 3
  | .path5 => w 1*w 3*(w 0*w 2+w 0*w 4+w 2*w 4)

set_option maxHeartbeats 3000000 in
theorem quotient_trace_two (s : Shape) (w : Fin 6 → ℝ) :
    (quotientMatrix s w ^ 2).trace = 2 * edgeMass s w := by
  cases s <;> norm_num [quotientMatrix,Shape.adj,edgeMass,Matrix.trace,Matrix.diag_apply,
    pow_succ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

set_option maxHeartbeats 5000000 in
theorem quotient_trace_four (s : Shape) (w : Fin 6 → ℝ) :
    (quotientMatrix s w ^ 4).trace = 2 * ((edgeMass s w)^2 - 2*minorMass s w) := by
  cases s <;> norm_num [quotientMatrix,Shape.adj,edgeMass,minorMass,Matrix.trace,Matrix.diag_apply,
    pow_succ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

/-- Four path classes of the original double star: its four leaves, two
centres, and the remaining thirty-four leaves. -/
def starLabel (i : Fin 40) : Fin 6 :=
  if i.val = 0 then 1 else if i.val = 1 then 2 else if i.val < 6 then 0 else 3

private lemma star_rel_table : ∀ u v : Fin 40,
    (doubleStar 4 34).Adj u v ↔ Shape.path4.adj (starLabel u) (starLabel v) = true := by
  change ∀ u v : Fin 40, (u≠v ∧ (((u.val=0 ∧ v.val=1) ∨
    (u.val=0 ∧ 2≤v.val ∧ v.val<6) ∨ (u.val=1 ∧ 6≤v.val)) ∨
    ((v.val=0 ∧ u.val=1) ∨ (v.val=0 ∧ 2≤u.val ∧ u.val<6) ∨ (v.val=1 ∧ 6≤u.val)))) ↔
      Shape.path4.adj (starLabel u) (starLabel v) = true
  decide

lemma star_adj_eq : realAdj (doubleStar 4 34) = blowAdj .path4 starLabel := by
  classical
  rw [realAdj_eq]
  ext i j
  rw [SimpleGraph.adjMatrix_apply,blowAdj,star_rel_table]
  split_ifs <;> rfl

lemma star_class_sizes (i : Fin 6) : classSize starLabel i = (![4,1,1,34,0,0] : Fin 6 → ℕ) i := by
  have he : ∀ j : Fin 6, classSize starLabel j = (![4,1,1,34,0,0] : Fin 6 → ℕ) j := by decide
  exact he i

/-- Its real adjacency rank is at most four, using the four nonzero
rows of the rectangular right factor of this blow-up. -/
theorem star_rank_le : (realAdj (doubleStar 4 34)).rank ≤ 4 := by
  rw [star_adj_eq,blow_factor]
  refine (Matrix.rank_mul_le_right _ _).trans ?_
  let support : Finset (Fin 6) := univ.filter (fun i => i.val < 4)
  have hs : Function.support (rightFactor .path4 starLabel).row ⊆ (↑support : Set _) := by
    intro i hi
    by_contra hn
    have hge : ¬i.val < 4 := by simpa [support] using hn
    apply hi
    funext j
    simp [rightFactor,Shape.adj,hge,Matrix.row_apply]
  refine (Matrix.rank_le_card_of_support_subset _ support hs).trans ?_
  decide

theorem star_trace_two : (realAdj (doubleStar 4 34)^2).trace = 78 := by
  rw [star_adj_eq]
  change (blowAdj .path4 starLabel ^ (1+1)).trace = 78
  rw [trace_pow_quotient,quotient_trace_two]
  norm_num [edgeMass,star_class_sizes]

theorem star_trace_four : (realAdj (doubleStar 4 34)^4).trace = 2498 := by
  rw [star_adj_eq]
  change (blowAdj .path4 starLabel ^ (3+1)).trace = 2498
  rw [trace_pow_quotient,quotient_trace_four]
  norm_num [edgeMass,minorMass,star_class_sizes]

theorem cospectral_rank_le (G : SimpleGraph (Fin 40)) (h : AreCospectral G (doubleStar 4 34)) :
    (realAdj G).rank ≤ 4 := by rw [rank_eq_of_cospectral h]; exact star_rank_le


end D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

namespace D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

/-- A graph cospectral with the selected double star is a blow-up of one
of the four finite shapes. -/
theorem representation_of_cospectral (G : SimpleGraph (Fin 40))
    (hspec : AreCospectral G (doubleStar 4 34)) :
    ∃ s : Shape, ∃ f : Fin 40 → Fin 6,
      realAdj G = blowAdj s f ∧
      (∀ x, (f x).val < s.active ∨ f x = 5) ∧
      (∀ i : Fin 6, i.val < s.active → ∃ x, f x = i) := by
  classical
  obtain ⟨color,proper⟩ := cospectral_star_coloring G hspec
  have hminor := zeroThreeMinors_of_rank G color proper (cospectral_rank_le G hspec)
  have hedge : ∃ u v, G.Adj u v := by
    by_contra hnone
    push Not at hnone
    have hA : realAdj G = 0 := by
      ext i j
      simp [realAdj_eq,SimpleGraph.adjMatrix_apply,hnone]
    have htr := trace_pow_eq_of_cospectral hspec 2
    rw [hA,zero_pow (by decide : 2 ≠ 0),Matrix.trace_zero,star_trace_two] at htr
    norm_num at htr
  obtain ⟨u,v,huv⟩ := hedge
  have hb : ∃ x y, biBlock G color x y = true := by
    have hne := proper huv
    cases hu : color u <;> cases hv : color v
    · exact (hne (hu.trans hv.symm)).elim
    · exact ⟨⟨u,hu⟩,⟨v,hv⟩,by simp [biBlock,huv]⟩
    · exact ⟨⟨v,hv⟩,⟨u,hu⟩,by simp [biBlock,huv.symm]⟩
    · exact (hne (hu.trans hv.symm)).elim
  obtain ⟨s,f,g,hf,hg,hff,hgg,hcross,hcover⟩ := classify (biBlock G color) hminor hb
  have colorTrue (x : Fin 40) (h : ¬color x=false) : color x=true := by
    cases hx : color x <;> simp_all
  let F (x : Fin 40) : Fin 6 := if h : color x=false then f ⟨x,h⟩ else g ⟨x,colorTrue x h⟩
  have FL (x : Fin 40) (h : color x=false) : F x = f ⟨x,h⟩ := by simp [F,h]
  have FR (x : Fin 40) (h : color x=true) : F x = g ⟨x,h⟩ := by simp [F,h]
  refine ⟨s,F,?_,?_,?_⟩
  · ext i j
    have he : G.Adj i j ↔ s.adj (F i) (F j) = true := by
      cases hi : color i <;> cases hj : color j
      · rw [FL i hi,FL j hj,hff]
        have hn : ¬G.Adj i j := fun hh => proper hh (hi.trans hj.symm)
        simp [hn]
      · rw [FL i hi,FR j hj,← hcross]
        simp [biBlock]
      · rw [FR i hi,FL j hj,shape_comm,← hcross,G.adj_comm]
        simp [biBlock]
      · rw [FR i hi,FR j hj,hgg]
        have hn : ¬G.Adj i j := fun hh => proper hh (hi.trans hj.symm)
        simp [hn]
    rw [realAdj_eq,SimpleGraph.adjMatrix_apply,blowAdj,he]
    split_ifs <;> rfl
  · intro x
    cases hx : color x
    · rw [FL x hx]; exact hf _
    · rw [FR x hx]; exact hg _
  · intro i hi
    rcases hcover i hi with ⟨x,hx⟩ | ⟨y,hy⟩
    · exact ⟨x.val,(FL x.val x.property).trans hx⟩
    · exact ⟨y.val,(FR y.val y.property).trans hy⟩

lemma classSize_total (f : Fin 40 → Fin 6) : ∑ i, classSize f i = 40 := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma,Fintype.card_fin] at h
  simpa [classSize,Fintype.card_subtype] using h

lemma classSize_pos (f : Fin 40 → Fin 6) {i : Fin 6} (h : ∃ x, f x=i) :
    0 < classSize f i := by
  obtain ⟨x,hx⟩ := h
  exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩

lemma classSize_zero (f : Fin 40 → Fin 6) {i : Fin 6} (h : ∀ x, f x ≠ i) :
    classSize f i = 0 := by
  unfold classSize
  rw [Finset.card_eq_zero]
  ext x
  simp [h]

/-- The two integer invariants of a cospectral blow-up, expressed in its
small quotient matrix. -/
theorem mass_invariants (G : SimpleGraph (Fin 40))
    (hspec : AreCospectral G (doubleStar 4 34)) (s : Shape) (f : Fin 40 → Fin 6)
    (hr : realAdj G = blowAdj s f) :
    edgeMass s (fun i => classSize f i) = 39 ∧ minorMass s (fun i => classSize f i) = 136 := by
  have h2 := trace_pow_eq_of_cospectral hspec 2
  rw [hr,star_trace_two] at h2
  change (blowAdj s f ^ (1+1)).trace = 78 at h2
  rw [trace_pow_quotient,quotient_trace_two] at h2
  have hE : edgeMass s (fun i => classSize f i) = 39 := by linarith
  have h4 := trace_pow_eq_of_cospectral hspec 4
  rw [hr,star_trace_four] at h4
  change (blowAdj s f ^ (3+1)).trace = 2498 at h4
  rw [trace_pow_quotient,quotient_trace_four,hE] at h4
  exact ⟨hE,by linarith⟩


end D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral
