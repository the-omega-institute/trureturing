import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace ClockPair
variable {I : Type} (A B : I → ℝ)

theorem fit_iff (t : I) (ht : 0 < A t) (ha : ∀ i, 0 ≤ A i)
    (hb : ∀ i, 0 ≤ B i) (e : ℝ) (he : 0 ≤ e) :
    (∃ r : ℝ, 0 ≤ r ∧ ∀ i, |r*A i-B i| ≤ e) ↔
    ∀ i j, B i*A j-B j*A i ≤ e*(A i+A j) := by
  constructor
  · rintro ⟨r,_,h⟩ i j
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (h i)).1 (ha j),
      mul_le_mul_of_nonneg_right (abs_le.mp (h j)).2 (ha i)]
  intro h
  let L : Set ℝ := {x | x = 0 ∨ ∃ i, 0 < A i ∧ x = (B i-e)/A i}
  have hz : (0:ℝ) ∈ L := Or.inl rfl
  have ub (j : I) (hj : 0 < A j) : ∀ x ∈ L, x ≤ (B j+e)/A j := by
    rintro x (rfl|⟨i,hi,rfl⟩)
    · exact div_nonneg (add_nonneg (hb j) he) hj.le
    rw [div_le_div_iff₀ hi hj]
    linarith only [h i j]
  have bd : BddAbove L := ⟨_,ub t ht⟩
  refine ⟨sSup L,le_csSup bd hz,fun i => abs_le.mpr ?_⟩
  rcases (ha i).eq_or_lt with hi|hi
  · have h0 := h i t
    rw [← hi] at h0 ⊢
    constructor
    · apply le_of_mul_le_mul_right _ ht
      linarith
    · linarith [hb i]
  have lo : (B i-e)/A i ≤ sSup L := le_csSup bd (Or.inr ⟨i,hi,rfl⟩)
  have up : sSup L ≤ (B i+e)/A i := csSup_le ⟨0,hz⟩ (ub i hi)
  constructor <;> linarith only [(div_le_iff₀ hi).mp lo,(le_div_iff₀ hi).mp up]

theorem endpoint_bound (t : I) (ht : 0 < A t) (hm : B t = A t)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) (hmax : ∀ i, A i ≤ A t)
    (e : ℝ) (he : 0 ≤ e) (hf : ∃ r : ℝ, 0 ≤ r ∧ ∀ i, |r*A i-B i| ≤ e) :
    ∀ i, |B i-A i| ≤ 2*e := by
  have h := (fit_iff A B t ht ha hb e he).mp hf
  intro i
  have h₁ := h i t
  have h₂ := h t i
  rw [hm] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left (hmax i) he
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ ht <;> linarith only [h₁,h₂,h₃]

theorem exact_match (t : I) (ht : 0 < A t) (hm : B t = A t) :
    (∃ r : ℝ, 0 ≤ r ∧ ∀ i, |r*A i-B i| ≤ 0) ↔ A = B := by
  constructor
  · rintro ⟨r,_,h⟩
    have hx (i : I) := sub_eq_zero.mp (abs_nonpos_iff.mp (h i))
    have hr := mul_right_cancel₀ ht.ne' ((hx t).trans (hm.trans (one_mul _).symm))
    funext i
    simpa [hr] using hx i
  · rintro rfl
    exact ⟨1,zero_le_one,fun i => by simp⟩

theorem two_fixed [TopologicalSpace I] [CompactSpace I]
    (t : I) (ht : 0 < A t) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (ca : Continuous A) (cb : Continuous B) :
    ∃ i j, ∀ e : ℝ, 0 ≤ e →
      ((∃ r : ℝ, 0 ≤ r ∧ ∀ k, |r*A k-B k| ≤ e) ↔
       ∃ r : ℝ, 0 ≤ r ∧ |r*A i-B i| ≤ e ∧ |r*A j-B j| ≤ e) := by
  let K : Set (I × I × Set.Icc (0:ℝ) 1) :=
    {x | x.2.2.val*A x.1 = (1-x.2.2.val)*A x.2.1}
  let F : I × I × Set.Icc (0:ℝ) 1 → ℝ :=
    fun x => x.2.2.val*B x.1 - (1-x.2.2.val)*B x.2.1
  have ck : IsCompact K := by
    apply IsClosed.isCompact
    apply isClosed_eq <;> fun_prop
  have cf : Continuous F := by unfold F; fun_prop
  have ne : K.Nonempty := by
    refine ⟨(t,t,⟨1/2,by constructor <;> norm_num⟩),?_⟩
    simp only [K,Set.mem_ofPred_eq]
    ring
  obtain ⟨⟨i,j,w⟩,hw,hmax⟩ := ck.exists_isMaxOn ne cf.continuousOn
  refine ⟨i,j,fun e he => ⟨?_,?_⟩⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,h i,h j⟩
  rintro ⟨r,_,hi,hj⟩
  change w.val*A i = (1-w.val)*A j at hw
  have top : F (i,j,w) ≤ e := by
    dsimp [F]
    linarith only [congrArg (fun z => r*z) hw,
      mul_le_mul_of_nonneg_left (abs_le.mp hi).1 w.property.1,
      mul_le_mul_of_nonneg_left (abs_le.mp hj).2 (sub_nonneg.mpr w.property.2)]
  apply (fit_iff A B t ht ha hb e he).mpr
  intro a b
  rcases (add_nonneg (ha a) (ha b)).eq_or_lt with h|h
  · rw [show A a = 0 by linarith [ha a,ha b],show A b = 0 by linarith [ha a,ha b]]
    simp
  let u : Set.Icc (0:ℝ) 1 := ⟨A b/(A a+A b),div_nonneg (ha b) h.le,
    (div_le_one h).mpr (le_add_of_nonneg_left (ha a))⟩
  have hu : (a,b,u) ∈ K := by
    simp only [K,Set.mem_ofPred_eq,u]
    field_simp
    ring
  have bound : F (a,b,u) ≤ e := (hmax hu).trans top
  dsimp [F,u] at bound
  field_simp at bound
  linarith only [bound]

theorem best_pair [TopologicalSpace I] [CompactSpace I]
    (t : I) (ht : 0 < A t) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (ca : Continuous A) (cb : Continuous B) :
    ∃ i j, ∃ r d : ℝ, 0 ≤ r ∧ 0 ≤ d ∧ (∀ k, |r*A k-B k| ≤ d) ∧
      ∀ x : ℝ, 0 ≤ x → d ≤ max |x*A i-B i| |x*A j-B j| := by
  obtain ⟨i,j,h⟩ := two_fixed A B t ht ha hb ca cb
  let E : Set ℝ := {e | 0 ≤ e ∧ ∃ x : ℝ, 0 ≤ x ∧ ∀ k, |x*A k-B k| ≤ e}
  let d := sInf E
  have ne : E.Nonempty := by
    let v := max |0*A i-B i| |0*A j-B j|
    have hv : 0 ≤ v := le_max_of_le_left (abs_nonneg _)
    exact ⟨v,hv,(h v hv).mpr ⟨0,le_rfl,le_max_left _ _,le_max_right _ _⟩⟩
  have hd : 0 ≤ d := le_csInf ne (fun _ he => he.1)
  have fit : ∃ r : ℝ, 0 ≤ r ∧ ∀ k, |r*A k-B k| ≤ d := by
    apply (fit_iff A B t ht ha hb d hd).mpr
    intro a b
    rcases (add_nonneg (ha a) (ha b)).eq_or_lt with hz|hz
    · rw [show A a = 0 by linarith [ha a,ha b],show A b = 0 by linarith [ha a,ha b]]
      simp
    rw [← div_le_iff₀ hz]
    apply le_csInf ne
    intro e he
    exact (div_le_iff₀ hz).mpr ((fit_iff A B t ht ha hb e he.1).mp he.2 a b)
  obtain ⟨r,hr,hf⟩ := fit
  refine ⟨i,j,r,d,hr,hd,hf,fun x hx => ?_⟩
  have hv : 0 ≤ max |x*A i-B i| |x*A j-B j| := le_max_of_le_left (abs_nonneg _)
  exact csInf_le (show BddBelow E from ⟨0,fun _ he => he.1⟩)
    ⟨hv,(h _ hv).mpr ⟨x,hx,le_max_left _ _,le_max_right _ _⟩⟩

theorem balanced [TopologicalSpace I] [CompactSpace I]
    (t : I) (ht : 0 < A t) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (hz : ∀ i, A i = 0 → B i = 0) (ca : Continuous A) (cb : Continuous B) :
    ∃ i j, ∃ r d : ℝ, 0 ≤ r ∧ 0 ≤ d ∧ (∀ k, |r*A k-B k| ≤ d) ∧
      r*A i-B i = d ∧ r*A j-B j = -d := by
  obtain ⟨i,j,r,d,hr,hd,hf,hm⟩ := best_pair A B t ht ha hb ca cb
  rcases hd.eq_or_lt with h|h
  · subst d
    have he := abs_nonpos_iff.mp (hf t)
    exact ⟨t,t,r,0,hr,le_rfl,hf,he,by simpa using he⟩
  have pos (a b : I) (hp : ∀ x : ℝ, 0 ≤ x →
      d ≤ max |x*A a-B a| |x*A b-B b|) : 0 < A a := by
    by_contra! hn
    have he := le_antisymm hn (ha a)
    have v := hp (B b / A b) (div_nonneg (hb b) (ha b))
    have eq : B b / A b * A b = B b := by
      by_cases he' : A b = 0
      · simp [hz b he']
      exact div_mul_cancel₀ _ he'
    simp [he,hz a he,eq] at v
    exact h.not_ge v
  have hi := pos i j hm
  have hj := pos j i (fun x hx => by rw [max_comm]; exact hm x hx)
  let y := (B i+B j)/(A i+A j)
  have hy : 0 ≤ y := div_nonneg (add_nonneg (hb i) (hb j)) (by positivity)
  have he : y*A j-B j = -(y*A i-B i) := by
    have ha' : y*(A i+A j) = B i+B j := div_mul_cancel₀ _ (by positivity)
    linarith
  have hm' := hm y hy
  rw [he,abs_neg,max_self,le_abs] at hm'
  obtain ⟨li,ui⟩ := abs_le.mp (hf i)
  obtain ⟨lj,uj⟩ := abs_le.mp (hf j)
  rcases hm' with hp|hp
  · have eq : r = y := by
      apply le_antisymm
      · exact le_of_mul_le_mul_right (by linarith) hi
      · exact le_of_mul_le_mul_right (by linarith) hj
    rw [← eq] at hp he
    exact ⟨i,j,r,d,hr,hd,hf,by linarith,by linarith⟩
  · have eq : r = y := by
      apply le_antisymm
      · exact le_of_mul_le_mul_right (by linarith) hj
      · exact le_of_mul_le_mul_right (by linarith) hi
    rw [← eq] at hp he
    exact ⟨j,i,r,d,hr,hd,hf,by linarith,by linarith⟩

#print axioms balanced
theorem pair_lower (ha : ∀ i, 0 ≤ A i) (i j : I) (r d x : ℝ)
    (hi : r*A i-B i = d) (hj : r*A j-B j = -d) :
    d ≤ max |x*A i-B i| |x*A j-B j| := by
  rcases le_total r x with h|h
  · apply le_max_of_le_left
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right h (ha i)]) (le_abs_self _)
  · apply le_max_of_le_right
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right h (ha j)]) (neg_le_abs _)

theorem balance_all [TopologicalSpace I] [CompactSpace I]
    (t : I) (ht : 0 < A t) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (ca : Continuous A) (cb : Continuous B) :
    ∃ i j, ∃ r d : ℝ, 0 ≤ r ∧ 0 ≤ d ∧ (∀ k, |r*A k-B k| ≤ d) ∧
      r*A i-B i = d ∧ r*A j-B j = -d := by
  let F := fun (x : ℝ) (k : I) => x*A k-B k
  let U := fun x => sSup (F x '' Set.univ)
  let L := fun x => sInf (F x '' Set.univ)
  have cf : Continuous ↿F := by unfold F; fun_prop
  have cu : Continuous U := isCompact_univ.continuous_sSup cf
  have cl : Continuous L := isCompact_univ.continuous_sInf cf
  have ne : (Set.univ : Set I).Nonempty := ⟨t,Set.mem_univ _⟩
  have c (x : ℝ) : Continuous (F x) := by unfold F; fun_prop
  have up (x : ℝ) := isCompact_univ.exists_sSup_image_eq_and_ge ne (c x).continuousOn
  have low (x : ℝ) := isCompact_univ.exists_sInf_image_eq_and_le ne (c x).continuousOn
  obtain ⟨m,_,hm⟩ := isCompact_univ.exists_isMaxOn ne cb.continuousOn
  let R := (B t+B m)/A t
  have hR : 0 ≤ R := div_nonneg (add_nonneg (hb t) (hb m)) ht.le
  have h0 : U 0 + L 0 ≤ 0 := by
    obtain ⟨i,_,hi,_⟩ := up 0
    obtain ⟨j,_,hj,_⟩ := low 0
    unfold U L
    rw [hi,hj]
    unfold F
    linarith [hb i,hb j]
  have h1 : 0 ≤ U R + L R := by
    obtain ⟨i,_,hi,hi'⟩ := up R
    obtain ⟨j,_,hj,_⟩ := low R
    unfold U L
    rw [hi,hj]
    have hx : R*A t = B t+B m := div_mul_cancel₀ _ ht.ne'
    have hy : B j ≤ B m := hm (Set.mem_univ j)
    have hz := hi' t (Set.mem_univ _)
    unfold F at hz ⊢
    linarith [mul_nonneg hR (ha j)]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hR (cu.add cl).continuousOn
    (show (0:ℝ) ∈ Set.Icc (U 0 + L 0) (U R + L R) from ⟨h0,h1⟩)
  obtain ⟨i,_,hi,hi'⟩ := up r
  obtain ⟨j,_,hj,hj'⟩ := low r
  change U r + L r = 0 at he
  unfold U L at he
  rw [hi,hj] at he
  refine ⟨i,j,r,F r i,hr.1,by linarith [hi' j (Set.mem_univ _)],?_,rfl,?_⟩
  · intro k
    change |F r k| ≤ F r i
    exact abs_le.mpr ⟨by linarith [hj' k (Set.mem_univ _)],hi' k (Set.mem_univ _)⟩
  · change F r j = -F r i
    linarith

theorem reciprocal [TopologicalSpace I] [CompactSpace I]
    (t : I) (ht : 0 < A t) (hu : 0 < B t)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (ca : Continuous A) (cb : Continuous B) :
    ∃ i j, ∃ r d : ℝ, 0 < r ∧ 0 ≤ d ∧
      (∀ k, |r*A k-B k| ≤ d ∧ |r⁻¹*B k-A k| ≤ d/r) ∧
      ∀ x : ℝ, d ≤ max |x*A i-B i| |x*A j-B j| ∧
        d/r ≤ max |x*B i-A i| |x*B j-A j| := by
  obtain ⟨i,j,r,d,hr,hd,hf,hi,hj⟩ := balance_all A B t ht ha hb ca cb
  have hp : 0 < r := by
    rcases hr.eq_or_lt with h|h
    · subst r
      linarith [hb i,(abs_le.mp (hf t)).1]
    exact h
  have eq (k : I) : r⁻¹*B k-A k = -(r*A k-B k)/r := by
    field_simp
    ring
  refine ⟨i,j,r,d,hp,hd,fun k => ⟨hf k,?_⟩,fun x =>
    ⟨pair_lower A B ha i j r d x hi hj,?_⟩⟩
  · rw [eq,abs_div,abs_neg,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hf k) hr
  · rw [max_comm]
    apply pair_lower B A hb j i r⁻¹
    · rw [eq,hj,neg_neg]
    · rw [eq,hi,neg_div]

#print axioms balance_all
#print axioms reciprocal
theorem chord_slope (t m : I) (r d D : ℝ)
    (hr : 1 < r) (hd : 0 < d) (hg : d < D)
    (ht : A t = B t) (hm : B m ≤ B t) (hD : B m-A m = D)
    (hf : ∀ k, |r*A k-B k| ≤ d) :
    r^2 < (r*D-d)/(D-d) := by
  have h₁ := (abs_le.mp (hf t)).2
  rw [ht] at h₁
  have h₂ := (abs_le.mp (hf m)).1
  have h₃ : r*D ≤ 2*d := by
    rw [← hD]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hr.le)]
  have h₄ : r*D < (r+1)*d := by linarith [mul_lt_mul_of_pos_right hr hd]
  rw [lt_div_iff₀ (sub_pos.mpr hg)]
  linarith only [mul_lt_mul_of_pos_left h₄ (sub_pos.mpr hr)]

theorem chord_fit (r d D y : ℝ) (hr : 1 < r) (hg : d < D)
    (hy : 1 ≤ D*y) (hy' : d*y ≤ 1)
    (hD : ∀ k, |A k-B k| ≤ D) (hf : ∀ k, |r*A k-B k| ≤ d) :
    let x := ((r*D-d)*y-(r-1))/(D-d)
    y ≤ x ∧ x ≤ r*y ∧ ∀ k, |x*A k-y*B k| ≤ 1 := by
  have h := sub_pos.mpr hg
  have h₁ := mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hy)
  have h₂ := mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hy')
  dsimp only
  refine ⟨(le_div_iff₀ h).mpr (by linarith only [h₁]),
    (div_le_iff₀ h).mpr (by linarith only [h₂]),fun k => ?_⟩
  obtain ⟨a,b⟩ := abs_le.mp (hD k)
  obtain ⟨c,f⟩ := abs_le.mp (hf k)
  rw [abs_le]
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hy'),
      mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hy)]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hy'),
      mul_le_mul_of_nonneg_left f (sub_nonneg.mpr hy)]

theorem chord_density (x y r a : ℝ) (hy : 0 < y) (hx : y ≤ x)
    (hu : x ≤ r*y) (hr : 1 < r) (hs : r^2 < a) :
    1 / Real.sqrt (y^3) < a / Real.sqrt (x^3) := by
  have hp : 0 < x := hy.trans_le hx
  have hr' : 0 < r := by linarith
  have ha : 0 < a := lt_trans (by positivity) hs
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  calc
    x^3 ≤ (r*y)^3 := pow_le_pow_left₀ hp.le hu _
    _ = r^3*y^3 := mul_pow _ _ _
    _ < a^2*y^3 := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      have he := pow_lt_pow_left₀ hs (sq_nonneg _) (by decide : (2:ℕ) ≠ 0)
      linarith only [he,mul_lt_mul_of_pos_right hr (by positivity : 0 < r^3)]

#print axioms chord_density
#print axioms chord_fit
#print axioms chord_slope
theorem affine_transport (t m : I) (r d D : ℝ)
    (hd : 0 < d) (hg : d < D) (ha : 0 ≤ A m)
    (ht : A t = B t) (hm : B m ≤ B t) (hD : B m-A m = D)
    (hb : ∀ k, |A k-B k| ≤ D) (hf : ∀ k, |r*A k-B k| ≤ d) :
    let a := (r*D-d)/(D-d)
    r^2 < a ∧ ∀ y : ℝ, 1 ≤ D*y → d*y ≤ 1 →
      let x := a*y-(r-1)/(D-d)
      y ≤ x ∧ x ≤ r*y ∧ (∀ k, |x*A k-y*B k| ≤ 1) ∧
        1 / Real.sqrt (y^3) < a / Real.sqrt (x^3) := by
  have hr : 1 < r := by
    by_contra! h
    linarith [(abs_le.mp (hf m)).1,mul_le_mul_of_nonneg_right h ha]
  have hs := chord_slope A B t m r d D hr hd hg ht hm hD hf
  refine ⟨hs,fun y hy hy' => ?_⟩
  have hp : 0 < y := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (hd.trans hg).le h]
  dsimp only
  rw [div_mul_eq_mul_div,← sub_div]
  obtain ⟨h₁,h₂,h₃⟩ := chord_fit A B r d D y hr hg hy hy' hb hf
  exact ⟨h₁,h₂,h₃,chord_density _ _ _ _ hp h₁ h₂ hr hs⟩

noncomputable def intensity (y : ℝ) := 1 / Real.sqrt (y^3)

theorem interval_capacity (a b u v : ℝ) (hu : 0 < u) (hv : u < v)
    (hp : ∀ y ∈ Set.Icc u v, 0 < a*y-b)
    (hs : ∀ y ∈ Set.Icc u v, intensity y < a * intensity (a*y-b)) :
    (∫ y in u..v, intensity y) < ∫ x in a*u-b..a*v-b, intensity x := by
  have hc : ContinuousOn intensity (Set.Icc u v) := by
    apply continuousOn_const.div (by fun_prop)
    intro y hy
    have := hu.trans_le hy.1
    positivity
  have hg : ContinuousOn (fun y => a * intensity (a*y-b)) (Set.Icc u v) := by
    apply continuousOn_const.mul
    apply continuousOn_const.div (by fun_prop)
    intro y hy
    have := hp y hy
    positivity
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hv hc hg (fun y hy => (hs y ⟨hy.1.le,hy.2⟩).le)
    ⟨u,⟨le_rfl,hv.le⟩,hs u ⟨le_rfl,hv.le⟩⟩
  rw [intervalIntegral.integral_const_mul,← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_sub] at h
  exact h

#print axioms interval_capacity
#print axioms affine_transport
theorem clock_capacity (t m : I) (r d D u v : ℝ)
    (hd : 0 < d) (hg : d < D) (ha : 0 ≤ A m)
    (ht : A t = B t) (hm : B m ≤ B t) (hD : B m-A m = D)
    (hb : ∀ k, |A k-B k| ≤ D) (hf : ∀ k, |r*A k-B k| ≤ d)
    (hu : 1 ≤ D*u) (hv : d*v ≤ 1) (huv : u < v) :
    let a := (r*D-d)/(D-d)
    let b := (r-1)/(D-d)
    (∫ y in u..v, intensity y) < ∫ x in a*u-b..a*v-b, intensity x := by
  have hpos := hd.trans hg
  have hp : 0 < u := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le h]
  have h (y : ℝ) (hy : y ∈ Set.Icc u v) :=
    (affine_transport A B t m r d D hd hg ha ht hm hD hb hf).2 y
      (hu.trans (mul_le_mul_of_nonneg_left hy.1 hpos.le))
      ((mul_le_mul_of_nonneg_left hy.2 hd.le).trans hv)
  apply interval_capacity _ _ _ _ hp huv
  · exact fun y hy => (hp.trans_le hy.1).trans_le (h y hy).1
  · intro y hy
    simpa only [intensity,mul_one_div] using (h y hy).2.2.2

#print axioms clock_capacity
theorem slack_chord (r d D τ y : ℝ) (hr : 1 < r) (hg : d < D)
    (hτ : 0 < τ) (hy : τ ≤ D*y) (hy' : d*y ≤ τ)
    (hD : ∀ k, |A k-B k| ≤ D) (hf : ∀ k, |r*A k-B k| ≤ d) :
    let x := (r*D-d)/(D-d)*y-τ*(r-1)/(D-d)
    y ≤ x ∧ x ≤ r*y ∧ ∀ k, |x*A k-y*B k| ≤ τ := by
  have h1 : 1 ≤ D*(y/τ) := by rw [← mul_div_assoc,le_div_iff₀ hτ,one_mul]; exact hy
  have h2 : d*(y/τ) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ hτ,one_mul]; exact hy'
  obtain ⟨a,b,c⟩ := chord_fit A B r d D (y/τ) hr hg h1 h2 hD hf
  let x := (r*D-d)/(D-d)*y-τ*(r-1)/(D-d)
  have he : ((r*D-d)*(y/τ)-(r-1))/(D-d) = x/τ := by
    unfold x
    have hp := sub_pos.mpr hg
    field_simp
  rw [he] at a b
  rw [← mul_div_assoc] at b
  refine ⟨(div_le_div_iff_of_pos_right hτ).mp a,
    (div_le_div_iff_of_pos_right hτ).mp b,fun k => ?_⟩
  have hk := c k
  rw [he,div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos hτ,
    div_le_iff₀ hτ,one_mul] at hk
  exact hk

theorem cross_box (f : ℝ → ℝ) (τ M u v : ℝ) (hm : ∀ k, |B k| ≤ M)
    (hw : τ + (v-u)*M < 1)
    (hf : ∀ z ∈ Set.Icc u v, ∀ k, |f z*A k-z*B k| ≤ τ) :
    ∀ z ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, ∀ k,
      |f z*A k-y*B k| ≤ τ + (v-u)*M ∧ |f z*A k-y*B k| < 1 := by
  intro z hz y hy k
  have h : |z-y| ≤ v-u := abs_le.mpr ⟨by linarith [hz.1,hy.2],by linarith [hz.2,hy.1]⟩
  have he : |f z*A k-y*B k| ≤ τ + (v-u)*M := by
    rw [show f z*A k-y*B k = (f z*A k-z*B k)+(z-y)*B k by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hf z hz k) (mul_le_mul h (hm k) (abs_nonneg _) (by linarith [hz.1,hz.2]))
  exact ⟨he,he.trans_lt hw⟩

#print axioms cross_box
#print axioms slack_chord
theorem match_box (t m : I) (r d D τ M u v : ℝ)
    (hd : 0 < d) (hg : d < D) (ha : 0 ≤ A m)
    (ht : A t = B t) (hm : B m ≤ B t) (hD : B m-A m = D)
    (hb : ∀ k, |A k-B k| ≤ D) (hf : ∀ k, |r*A k-B k| ≤ d)
    (hM : ∀ k, |B k| ≤ M) (hτ : 0 < τ)
    (hu : τ ≤ D*u) (hv : d*v ≤ τ) (huv : u < v) (hw : τ + (v-u)*M < 1) :
    let a := (r*D-d)/(D-d)
    let b := τ*(r-1)/(D-d)
    ((∫ y in u..v, intensity y) < ∫ x in a*u-b..a*v-b, intensity x) ∧
    ∀ z ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, ∀ k,
      |(a*z-b)*A k-y*B k| ≤ τ + (v-u)*M ∧ |(a*z-b)*A k-y*B k| < 1 := by
  have hr : 1 < r := by
    by_contra! h
    linarith [(abs_le.mp (hf m)).1,mul_le_mul_of_nonneg_right h ha]
  have hs := chord_slope A B t m r d D hr hd hg ht hm hD hf
  have hp : 0 < u := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (hd.trans hg).le h]
  have H (y : ℝ) (hy : y ∈ Set.Icc u v) :=
    slack_chord A B r d D τ y hr hg hτ
      (hu.trans (mul_le_mul_of_nonneg_left hy.1 (hd.trans hg).le))
      ((mul_le_mul_of_nonneg_left hy.2 hd.le).trans hv) hb hf
  dsimp only
  constructor
  · apply interval_capacity _ _ _ _ hp huv
    · exact fun y hy => (hp.trans_le hy.1).trans_le (H y hy).1
    · intro y hy
      simpa only [intensity,mul_one_div] using
        chord_density _ y r _ (hp.trans_le hy.1) (H y hy).1 (H y hy).2.1 hr hs
  · exact cross_box A B (fun z => (r*D-d)/(D-d)*z-τ*(r-1)/(D-d)) τ M u v hM hw
      (fun z hz => (H z hz).2.2)

#print axioms match_box
theorem mesh (u v τ M : ℝ) (huv : u < v) (ht : τ < 1) :
    ∃ N : ℕ, ∃ g : ℕ → ℝ, 0 < N ∧ StrictMono g ∧ g 0 = u ∧ g N = v ∧
      ∃ ε : ℝ, ε < 1 ∧ ∀ i, τ + (g (i+1)-g i)*M = ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((v-u)*M/(1-τ))
  let N := n+1
  have hn' : 0 < N := Nat.succ_pos _
  have hp : 0 < (N:ℝ) := by positivity
  let w := (v-u)/(N:ℝ)
  have hw : 0 < w := div_pos (sub_pos.mpr huv) hp
  refine ⟨N,fun i => u + i*w,hn',?_,by simp,?_,τ+w*M,?_,?_⟩
  · intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hw) _
  · dsimp [w]
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  · have h : (v-u)*M/(1-τ) < (N:ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
    rw [div_lt_iff₀ (sub_pos.mpr ht)] at h
    unfold w
    rw [div_mul_eq_mul_div,← lt_sub_iff_add_lt',div_lt_iff₀ hp]
    linarith
  · intro i
    push_cast
    ring

#print axioms mesh
theorem partition_match (t m : I) (r d D τ M u v : ℝ)
    (hd : 0 < d) (hg : d < D) (ha : 0 ≤ A m)
    (ht : A t = B t) (hm : B m ≤ B t) (hD : B m-A m = D)
    (hb : ∀ k, |A k-B k| ≤ D) (hf : ∀ k, |r*A k-B k| ≤ d)
    (hM : ∀ k, |B k| ≤ M) (hτ : 0 < τ) (hτ' : τ < 1)
    (hu : τ ≤ D*u) (hv : d*v ≤ τ) (huv : u < v) :
    let f := fun z : ℝ => (r*D-d)/(D-d)*z-τ*(r-1)/(D-d)
    ∃ N : ℕ, ∃ g : ℕ → ℝ, ∃ ε : ℝ, 0 < N ∧ ε < 1 ∧
      StrictMono g ∧ StrictMono f ∧ g 0 = u ∧ g N = v ∧
      ∀ i < N, ((∫ y in g i..g (i+1), intensity y) <
        ∫ x in f (g i)..f (g (i+1)), intensity x) ∧
        ∀ z ∈ Set.Icc (g i) (g (i+1)), ∀ y ∈ Set.Icc (g i) (g (i+1)),
          ∀ k, |f z*A k-y*B k| ≤ ε := by
  obtain ⟨N,g,hn,hs,h0,hN,ε,he,hw⟩ := mesh u v τ M huv hτ'
  have hr : 1 < r := by
    by_contra! h
    linarith [(abs_le.mp (hf m)).1,mul_le_mul_of_nonneg_right h ha]
  have hp := lt_of_le_of_lt (sq_nonneg r) (chord_slope A B t m r d D hr hd hg ht hm hD hf)
  refine ⟨N,g,ε,hn,he,hs,?_,h0,hN,?_⟩
  · intro x y hxy
    dsimp only
    linarith only [mul_lt_mul_of_pos_left hxy hp]
  intro i hi
  have hl : u ≤ g i := h0 ▸ hs.monotone (Nat.zero_le i)
  have hh : g (i+1) ≤ v := hN ▸ hs.monotone (Nat.succ_le_of_lt hi)
  have h := match_box A B t m r d D τ M (g i) (g (i+1)) hd hg ha ht hm hD hb hf hM hτ
    (hu.trans (mul_le_mul_of_nonneg_left hl (hd.trans hg).le))
    ((mul_le_mul_of_nonneg_left hh hd.le).trans hv) (hs (Nat.lt_succ_self i))
    ((hw i).trans_lt he)
  exact ⟨h.1,fun z hz y hy k => (h.2 z hz y hy k).1.trans_eq (hw i)⟩

#print axioms partition_match
open Filter
open scoped Topology

theorem finite_transfer {J : Type} (l : Filter J) (N : ℕ) (g : ℕ → ℝ) (f : ℝ → ℝ)
    (mass : J → ℝ → ℝ → ℝ) (c ε : ℝ) (hc : 0 < c) (he : ε < 1)
    (E : J → ℝ → ℝ → I → ℝ)
    (hl : ∀ i : Fin N, Tendsto (fun n => mass n (g i.val) (g (i.val+1))) l
      (𝓝 (c * ∫ y in g i.val..g (i.val+1), intensity y)))
    (hr : ∀ i : Fin N, Tendsto (fun n => mass n (f (g i.val)) (f (g (i.val+1)))) l
      (𝓝 (c * ∫ x in f (g i.val)..f (g (i.val+1)), intensity x)))
    (hb : ∀ i : Fin N, ((∫ y in g i.val..g (i.val+1), intensity y) <
      ∫ x in f (g i.val)..f (g (i.val+1)), intensity x) ∧
      ∀ z ∈ Set.Icc (g i.val) (g (i.val+1)), ∀ y ∈ Set.Icc (g i.val) (g (i.val+1)),
        ∀ k, |f z*A k-y*B k| ≤ ε)
    (herr : ∀ i : Fin N, ∀ᶠ n in l,
      ∀ z ∈ Set.Icc (g i.val) (g (i.val+1)), ∀ y ∈ Set.Icc (g i.val) (g (i.val+1)),
        ∀ k, |E n (f z) y k - (f z*A k-y*B k)| ≤ (1-ε)/2) :
    ∀ᶠ n in l, ∀ i : Fin N,
      mass n (g i.val) (g (i.val+1)) < mass n (f (g i.val)) (f (g (i.val+1))) ∧
      ∀ z ∈ Set.Icc (g i.val) (g (i.val+1)), ∀ y ∈ Set.Icc (g i.val) (g (i.val+1)),
        ∀ k, |E n (f z) y k| < 1 := by
  rw [eventually_all]
  intro i
  have hs := tendsto_order.1 (hr i)
  have hlt := mul_lt_mul_of_pos_left (hb i).1 hc
  obtain ⟨w,hw,hw'⟩ := exists_between hlt
  filter_upwards [(tendsto_order.1 (hl i)).2 w hw,hs.1 w hw',herr i] with n hn hn' hn''
  refine ⟨hn.trans hn',fun z hz y hy k => ?_⟩
  obtain ⟨a,b⟩ := abs_le.mp ((hb i).2 z hz y hy k)
  obtain ⟨d,e⟩ := abs_le.mp (hn'' z hz y hy k)
  rw [abs_lt]
  constructor <;> linarith

#print axioms finite_transfer
theorem cos_error (x σ M : ℝ) (hs : 0 < σ) (hx : x^2 ≤ 2*σ*M)
    (hm : 2*σ*M ≤ 1) :
    |(1-Real.cos x)/σ - x^2/(2*σ)| ≤ 5*σ*M^2/24 := by
  have h : |x| ≤ 1 := by
    have h1 := hx.trans hm
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x+1),sq_nonneg (x-1)]
  have ht := Real.cos_bound h
  rw [show |x|^4 = (x^2)^2 by rw [← sq_abs x]; ring] at ht
  have hb := pow_le_pow_left₀ (sq_nonneg x) hx 2
  rw [show (1-Real.cos x)/σ - x^2/(2*σ) =
    -(Real.cos x - (1-x^2/2))/σ by field_simp; ring,
    abs_div,abs_neg,abs_of_pos hs,div_le_iff₀ hs]
  linarith only [ht,hb]

#print axioms cos_error
theorem cosine_budget (x y σ M U V δ ε : ℝ) (hs : 0 < σ)
    (hx : x^2 ≤ 2*σ*M) (hy : y^2 ≤ 2*σ*M) (hm : 2*σ*M ≤ 1)
    (hu : |x^2/(2*σ)-U| ≤ δ) (hv : |y^2/(2*σ)-V| ≤ δ)
    (hbudget : 2*δ + 5*σ*M^2/12 ≤ (1-ε)/2) :
    |(Real.cos y-Real.cos x)/σ - (U-V)| ≤ (1-ε)/2 := by
  obtain ⟨a,b⟩ := abs_le.mp (cos_error x σ M hs hx hm)
  obtain ⟨c,d⟩ := abs_le.mp (cos_error y σ M hs hy hm)
  obtain ⟨e,f⟩ := abs_le.mp hu
  obtain ⟨g,h⟩ := abs_le.mp hv
  rw [show (Real.cos y-Real.cos x)/σ =
    (1-Real.cos x)/σ - (1-Real.cos y)/σ by ring,abs_le]
  constructor <;> linarith only [a,b,c,d,e,f,g,h,hbudget]

#print axioms cosine_budget
theorem phase_square (s x a b σ K R η : ℝ) (hs : 0 < σ)
    (hx : x^2 = σ*s*a^2) (hr : |s| ≤ R)
    (ha : |a| ≤ K) (hb : |b| ≤ K) (he : |a-b| ≤ η) :
    x^2 ≤ 2*σ*(R*K^2/2) ∧ |x^2/(2*σ)-s*b^2/2| ≤ R*K*η := by
  have hp := (abs_nonneg s).trans hr
  have hq := (abs_nonneg a).trans ha
  have hn := (abs_nonneg (a-b)).trans he
  constructor
  · have h := mul_le_mul ((le_abs_self s).trans hr)
      (show a^2 ≤ K^2 by simpa using pow_le_pow_left₀ (abs_nonneg a) ha 2)
      (sq_nonneg a) hp
    rw [hx]
    linarith only [mul_le_mul_of_nonneg_left h hs.le]
  · rw [hx,show σ*s*a^2/(2*σ)-s*b^2/2 = s*(a+b)*(a-b)/2 by field_simp; ring,
      abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hu : |a+b| ≤ 2*K := (abs_add_le a b).trans (by linarith)
    have h := mul_le_mul (mul_le_mul hr hu (abs_nonneg _) hp) he
      (abs_nonneg _) (by positivity)
    linarith only [h]

#print axioms phase_square
theorem uniform_phase {J : Type} (l : Filter J) (σ η : J → ℝ)
    (K R ε : ℝ) (he : ε < 1) (hs : Tendsto σ l (𝓝 0)) (hn : Tendsto η l (𝓝 0))
    (hp : ∀ᶠ n in l, 0 < σ n) :
    ∀ᶠ n in l, ∀ x y s t a b u v : ℝ,
      x^2 = σ n*s*a^2 → y^2 = σ n*t*b^2 →
      |s| ≤ R → |t| ≤ R → |a| ≤ K → |b| ≤ K → |u| ≤ K → |v| ≤ K →
      |a-u| ≤ η n → |b-v| ≤ η n →
      |(Real.cos y-Real.cos x)/σ n - (s*u^2/2-t*v^2/2)| ≤ (1-ε)/2 := by
  let M := R*K^2/2
  have small : Tendsto (fun n => 2*σ n*M) l (𝓝 0) := by
    simpa using (hs.const_mul 2).mul_const M
  have budget : Tendsto (fun n => 2*(R*K*η n)+5*σ n*M^2/12) l (𝓝 0) := by
    simpa using ((hn.const_mul (R*K)).const_mul 2).add
      (((hs.const_mul 5).mul_const (M^2)).div_const 12)
  filter_upwards [hp,(tendsto_order.mp small).2 1 zero_lt_one,
    (tendsto_order.mp budget).2 ((1-ε)/2) (by linarith)] with n hpos hm hd
  intro x y s t a b u v hx hy hr ht ha hb hu hv h₁ h₂
  obtain ⟨p,q⟩ := phase_square s x a u _ K R _ hpos hx hr ha hu h₁
  obtain ⟨p',q'⟩ := phase_square t y b v _ K R _ hpos hy ht hb hv h₂
  exact cosine_budget x y _ M _ _ _ ε hpos p p' hm.le q q' hd.le

#print axioms uniform_phase
noncomputable def progress (s a b : ℝ) := max (s-a) 0 - max (s-b) 0

theorem clip_error (s a b : ℝ) :
    |max (s-a) 0 - max (s-b) 0| ≤ |a-b| := by
  have h := abs_nonneg (a-b)
  have h₁ := le_abs_self (a-b)
  have h₂ := neg_le_abs (a-b)
  rcases le_total (s-a) 0 with ha|ha <;> rcases le_total (s-b) 0 with hb|hb <;>
    simp only [max_eq_left, max_eq_right,ha,hb,abs_le] <;> constructor <;> linarith

theorem progress_bound (s a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |progress s a b| ≤ 1 := by
  apply (clip_error s a b).trans
  rw [abs_le]
  constructor <;> linarith

theorem progress_error (s a b c d : ℝ) :
    |progress s a b-progress s c d| ≤ |a-c|+|b-d| := by
  unfold progress
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (clip_error s a c) (clip_error s b d))

#print axioms progress_error
theorem leg_error (s a b c d p q e : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    |p*(progress s a b)^2 + e - q*(progress s c d)^2| ≤
      |p-q| + |q| * (2*(|a-c|+|b-d|)) + |e| := by
  let x := progress s a b
  let y := progress s c d
  have hx : |x| ≤ 1 := progress_bound s a b ha hab hb
  have hy : |y| ≤ 1 := progress_bound s c d hc hcd hd
  have h : |x+y| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have hh : |x^2| ≤ 1 := by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  change |p*x^2+e-q*y^2| ≤ _
  rw [show p*x^2+e-q*y^2 = (p-q)*x^2 + q*((x+y)*(x-y)) + e by ring]
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hh)
    (mul_le_mul_of_nonneg_left (mul_le_mul h (progress_error s a b c d)
      (abs_nonneg _) (by norm_num)) (abs_nonneg _))

#print axioms leg_error
theorem prefix_limit {J H : Type} (l : Filter J) (S : Finset H)
    (a b p E : J → H → ℝ) (c d q : H → ℝ) (e : J → H → ℝ → ℝ)
    (ha : ∀ i ∈ S, Tendsto (fun n => a n i) l (𝓝 (c i)))
    (hb : ∀ i ∈ S, Tendsto (fun n => b n i) l (𝓝 (d i)))
    (hp : ∀ i ∈ S, Tendsto (fun n => p n i) l (𝓝 (q i)))
    (he : ∀ i ∈ S, Tendsto (fun n => E n i) l (𝓝 0))
    (hlim : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ d i ∧ d i ≤ 1)
    (h : ∀ᶠ n in l, ∀ i ∈ S, 0 ≤ a n i ∧ a n i ≤ b n i ∧ b n i ≤ 1 ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, |e n i s| ≤ E n i) :
    ∃ η : J → ℝ, Tendsto η l (𝓝 0) ∧ ∀ᶠ n in l, ∀ s ∈ Set.Icc (0:ℝ) 1,
      |(∑ i ∈ S, (p n i * progress s (a n i) (b n i)^2 + e n i s)) -
        ∑ i ∈ S, q i * progress s (c i) (d i)^2| ≤ η n := by
  let err := fun i n => |p n i-q i| + |q i| *
    (2*(|a n i-c i|+|b n i-d i|)) + E n i
  have hzero (i : H) (hi : i ∈ S) : Tendsto (err i) l (𝓝 0) := by
    have h₁ := ((ha i hi).sub_const (c i)).abs
    have h₂ := ((hb i hi).sub_const (d i)).abs
    have h₃ := ((hp i hi).sub_const (q i)).abs
    simpa [err] using (h₃.add (((h₁.add h₂).const_mul 2).const_mul |q i|)).add (he i hi)
  refine ⟨fun n => ∑ i ∈ S, err i n,by simpa using tendsto_finsetSum S hzero,?_⟩
  filter_upwards [h] with n hn
  intro s hs
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hn i hi
  obtain ⟨h₅,h₆,h₇⟩ := hlim i hi
  exact (leg_error s _ _ _ _ _ _ _ h₁ h₂ h₃ h₅ h₆ h₇).trans
    (add_le_add le_rfl (h₄ s hs))

#print axioms prefix_limit
theorem log_overlap (z : ℝ) (hz : z ≤ 1/2) :
    |-Real.log (1-z)-z| ≤ 2*z^2 := by
  have hp : 0 < 1-z := by linarith
  have lo := Real.log_le_sub_one_of_pos hp
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  have h : (1-z)⁻¹-1-z ≤ 2*z^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg z)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg z]

theorem normalized_overlap (L z M q η : ℝ) (hl : 0 < L)
    (hz : |z| ≤ M*L^2) (hm : M*L^2 ≤ 1/2)
    (hq : |z/L^2-q| ≤ η) :
    |-Real.log (1-z)/L^2-q| ≤ 2*M^2*L^2+η := by
  have h := log_overlap z ((le_abs_self _).trans (hz.trans hm))
  have hs := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at hs
  rw [show -Real.log (1-z)/L^2-q =
    (-Real.log (1-z)-z)/L^2+(z/L^2-q) by ring]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ hq
  rw [abs_div,abs_of_pos (by positivity : 0 < L^2),div_le_iff₀ (by positivity)]
  linarith only [h,hs]

#print axioms normalized_overlap
#print axioms log_overlap
theorem chord_overlap (L w v K η : ℝ) (hl : 0 < L)
    (hw : |w/L| ≤ K) (hv : |v| ≤ K) (he : |w/L-v| ≤ η)
    (hs : K^2/2*L^2 ≤ 1/2) :
    |-Real.log (1-w^2/2)/L^2-v^2/2| ≤ 2*(K^2/2)^2*L^2+K*η := by
  have hk := (abs_nonneg _).trans hw
  refine normalized_overlap L (w^2/2) (K^2/2) _ _ hl ?_ hs ?_
  · have hp : (w/L)^2 ≤ K^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [div_pow,div_le_iff₀ (by positivity)] at hp
    rw [abs_of_nonneg (by positivity : 0 ≤ w^2/2)]
    linarith
  · have h : |w/L+v| ≤ 2*K := (abs_add_le _ _).trans (by linarith)
    have h' := mul_le_mul h he (abs_nonneg _) (by positivity)
    rw [show w^2/2/L^2-v^2/2 = (w/L+v)*(w/L-v)/2 by ring,
      abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h']

#print axioms chord_overlap
theorem normal_chord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N V : ℝ → E) (v : E) (L s η : ℝ) (hl : 0 < L)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ η)
    (hN : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt N (V x) (Set.Icc 0 L) x)
    (hV : ∀ x ∈ Set.Ico 0 L, ‖V x - v‖ ≤ η) :
    |‖N (L*s)-N 0‖/L - s*‖v‖| ≤ η := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
      HasDerivWithinAt (fun y => N y - y • v) (V x - v) (Set.Icc 0 L) x := by
    simpa [Pi.sub_def] using (hN x hx).sub (((hasDerivAt_id' x).smul_const v).hasDerivWithinAt)
  have hx : L*s ∈ Set.Icc (0:ℝ) L :=
    ⟨mul_nonneg hl.le hs.1,mul_le_of_le_one_right hl.le hs.2⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hV _ hx
  simp only [zero_smul,sub_zero] at h
  rw [sub_right_comm] at h
  have hh := (abs_norm_sub_norm_le (N (L*s)-N 0) ((L*s) • v)).trans h
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx.1] at hh
  rw [show ‖N (L*s)-N 0‖/L - s*‖v‖ =
    (‖N (L*s)-N 0‖-L*s*‖v‖)/L by field_simp,
    abs_div,abs_of_pos hl,div_le_iff₀ hl]
  exact hh.trans (mul_le_mul_of_nonneg_left hx.2 he)

#print axioms normal_chord
theorem normal_clock {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N V : ℝ → E) (v : E) (L s η K : ℝ) (hl : 0 < L)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ η) (hk : ‖v‖+η ≤ K)
    (hm : K^2/2*L^2 ≤ 1/2)
    (hu : ∀ x ∈ Set.Icc 0 L, ‖N x‖ = 1)
    (hN : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt N (V x) (Set.Icc 0 L) x)
    (hV : ∀ x ∈ Set.Ico 0 L, ‖V x - v‖ ≤ η) :
    1/2 ≤ inner ℝ (N (L*s)) (N 0) ∧
    |-Real.log (inner ℝ (N (L*s)) (N 0)) / L^2 - (s*‖v‖)^2/2| ≤ 2*(K^2/2)^2*L^2+K*η := by
  have ha := normal_chord N V v L s η hl hs he hN hV
  have hx : L*s ∈ Set.Icc (0:ℝ) L :=
    ⟨mul_nonneg hl.le hs.1,mul_le_of_le_one_right hl.le hs.2⟩
  have hv : |s*‖v‖| ≤ K := by
    rw [abs_of_nonneg (mul_nonneg hs.1 (norm_nonneg _))]
    linarith [mul_le_of_le_one_left (norm_nonneg v) hs.2]
  have hw : |‖N (L*s)-N 0‖/L| ≤ K := by
    rw [abs_of_nonneg (by positivity)]
    linarith [(abs_le.mp ha).2,mul_le_of_le_one_left (norm_nonneg v) hs.2]
  have eq : inner ℝ (N (L*s)) (N 0) = 1-‖N (L*s)-N 0‖^2/2 := by
    rw [norm_sub_sq_real,hu _ hx,hu 0 ⟨le_rfl,hl.le⟩]
    ring
  rw [eq]
  refine ⟨?_,chord_overlap _ _ _ _ _ hl hw hv ha hm⟩
  have hp := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs,div_pow,div_le_iff₀ (by positivity)] at hp
  linarith

#print axioms normal_clock
theorem family_clock {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N V : ℝ → ℝ → E) (hc : ContinuousAt (fun z : ℝ × ℝ => V z.1 z.2) (0,0))
    (hu : ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ x ∈ Set.Icc 0 L, ‖N L x‖ = 1)
    (hn : ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ x ∈ Set.Icc 0 L,
      HasDerivWithinAt (N L) (V L x) (Set.Icc 0 L) x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      1/2 ≤ inner ℝ (N L (L*s)) (N L 0) ∧
      |-Real.log (inner ℝ (N L (L*s)) (N L 0))/L^2 - (s*‖V 0 0‖)^2/2| < ε := by
  intro ε hε
  let K := ‖V 0 0‖ + 1
  have hK : 0 < K := by unfold K; positivity
  let η := min 1 (ε/(2*K))
  have he : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨δ,hδ,hv⟩ := Metric.continuousAt_iff.mp hc η he
  have ht : Tendsto (fun L : ℝ => L^2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.pow 2
  have h₁ : Tendsto (fun L : ℝ => K^2/2*L^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul (K^2/2)
  have h₂ : Tendsto (fun L : ℝ => 2*(K^2/2)^2*L^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul (2*(K^2/2)^2)
  filter_upwards [hu,hn,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    (tendsto_order.mp h₁).2 (1/2) (by norm_num),
    (tendsto_order.mp h₂).2 (ε/2) (by positivity)] with L hU hN hL hD hm hb
  change 0 < L at hL
  change L < δ at hD
  have hV (x : ℝ) (hx : x ∈ Set.Ico 0 L) : ‖V L x - V 0 0‖ ≤ η := by
    rw [← dist_eq_norm]
    apply le_of_lt
    apply hv (x := (L,x))
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hL,abs_of_nonneg hx.1]
    exact max_lt hD (hx.2.trans hD)
  intro s hs
  have hk : ‖V 0 0‖ + η ≤ K := add_le_add le_rfl (min_le_left _ _)
  obtain ⟨a,b⟩ := normal_clock _ _ _ _ _ _ _ hL hs he.le hk hm.le hU hN hV
  refine ⟨a,b.trans_lt ?_⟩
  have hy := (le_div_iff₀ (by positivity : 0 < 2*K)).mp
    (show η ≤ ε/(2*K) from min_le_right _ _)
  linarith only [hy,hb]

#print axioms family_clock
theorem surface_clock {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : X → E) (D : X → X →L[ℝ] E) (P W : ℝ → ℝ → X)
    (hd : ContinuousAt D (P 0 0))
    (hp : ContinuousAt (fun z : ℝ × ℝ => P z.1 z.2) (0,0))
    (hw : ContinuousAt (fun z : ℝ × ℝ => W z.1 z.2) (0,0))
    (h : ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ x ∈ Set.Icc 0 L,
      ‖N (P L x)‖ = 1 ∧ HasFDerivAt N (D (P L x)) (P L x) ∧
      HasDerivWithinAt (P L) (W L x) (Set.Icc 0 L) x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      1/2 ≤ inner ℝ (N (P L (L*s))) (N (P L 0)) ∧
      |-Real.log (inner ℝ (N (P L (L*s))) (N (P L 0)))/L^2 -
        (s*‖D (P 0 0) (W 0 0)‖)^2/2| < ε := by
  apply family_clock (fun L => N ∘ P L) (fun L x => D (P L x) (W L x))
  · have hcomp : ContinuousAt (fun z : ℝ × ℝ => D (P z.1 z.2)) (0,0) :=
      Tendsto.comp hd hp
    exact hcomp.clm_apply hw
  · exact h.mono fun _ hL x hx => (hL x hx).1
  · filter_upwards [h] with L hL
    intro x hx
    exact (hL x hx).2.1.comp_hasDerivWithinAt x (hL x hx).2.2

#print axioms surface_clock
theorem smooth_clock {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : ℝ × ℝ → E) (hc : ContDiffAt ℝ 1 F (0,0))
    (hu : ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ x ∈ Set.Icc 0 L, ‖F (L,x)‖ = 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      1/2 ≤ inner ℝ (F (L,L*s)) (F (L,0)) ∧
      |-Real.log (inner ℝ (F (L,L*s)) (F (L,0)))/L^2 -
        (s*‖fderiv ℝ F (0,0) (0,1)‖)^2/2| < ε := by
  apply family_clock (fun L x => F (L,x)) (fun L x => fderiv ℝ F (L,x) (0,1)) _ hu
  · obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hc.eventually (by simp))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with L hl hd
    change 0 < L at hl
    change L < δ at hd
    intro x hx
    have h : ContDiffAt ℝ 1 F (L,x) := by
      apply hball
      rw [Metric.mem_ball,Prod.dist_eq]
      simp only [Real.dist_eq,sub_zero,abs_of_pos hl,abs_of_nonneg hx.1]
      exact max_lt hd (hx.2.trans_lt hd)
    have hp : HasDerivAt (fun y : ℝ => (L,y)) (0,1) x :=
      (hasDerivAt_const x L).prodMk (hasDerivAt_id' x)
    exact (h.differentiableAt_one.hasFDerivAt.comp_hasDerivAt x hp).hasDerivWithinAt
  · exact (hc.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

#print axioms smooth_clock
noncomputable def resetLeg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : ℝ × ℝ → E) (L s a b : ℝ) :=
  -Real.log (inner ℝ (F (L,L*progress s a b)) (F (L,0)))/L^2

theorem moving_leg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : ℝ × ℝ → E) (hc : ContDiffAt ℝ 1 F (0,0))
    (hu : ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ x ∈ Set.Icc 0 L, ‖F (L,x)‖ = 1)
    (a b : ℝ → ℝ) (c d : ℝ)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 c)) (hb : Tendsto b (𝓝[>] 0) (𝓝 d))
    (h : ∀ᶠ L in 𝓝[>] (0:ℝ), 0 ≤ a L ∧ a L ≤ b L ∧ b L ≤ 1)
    (hl : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ s : ℝ,
      |resetLeg F L s (a L) (b L) -
        ‖fderiv ℝ F (0,0) (0,1)‖^2/2 * progress s c d^2| < ε := by
  intro ε he
  let q := ‖fderiv ℝ F (0,0) (0,1)‖^2/2
  have ht : Tendsto (fun L => |q| * (2*(|a L-c|+|b L-d|))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((ha.sub_const c).abs.add (hb.sub_const d).abs).const_mul 2).const_mul |q|)
  filter_upwards [h,smooth_clock F hc hu (ε/2) (by positivity),
    (tendsto_order.mp ht).2 (ε/2) (by positivity)] with L hL hf ht'
  intro s
  have hp : progress s (a L) (b L) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (max_le_max (sub_le_sub_left hL.2.1 s) le_rfl),
      (le_abs_self _).trans (progress_bound s _ _ hL.1 hL.2.1 hL.2.2)⟩
  have h₁ : |resetLeg F L s (a L) (b L) - q*progress s (a L) (b L)^2| < ε/2 := by
    unfold resetLeg q
    convert (hf _ hp).2 using 3
    ring
  have h₂ := leg_error s _ _ _ _ q q 0 hL.1 hL.2.1 hL.2.2 hl.1 hl.2.1 hl.2.2
  simp only [sub_self,abs_zero,zero_add,add_zero] at h₂
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h₁ (h₂.trans_lt ht')).trans_eq
    (by ring))

#print axioms moving_leg
theorem moving_path {H E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset H) (F : H → ℝ × ℝ → E)
    (a b : H → ℝ → ℝ) (c d : H → ℝ)
    (hc : ∀ i ∈ S, ContDiffAt ℝ 1 (F i) (0,0))
    (hu : ∀ i ∈ S, ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ x ∈ Set.Icc 0 L, ‖F i (L,x)‖ = 1)
    (ha : ∀ i ∈ S, Tendsto (a i) (𝓝[>] 0) (𝓝 (c i)))
    (hb : ∀ i ∈ S, Tendsto (b i) (𝓝[>] 0) (𝓝 (d i)))
    (h : ∀ i ∈ S, ∀ᶠ L in 𝓝[>] (0:ℝ), 0 ≤ a i L ∧ a i L ≤ b i L ∧ b i L ≤ 1)
    (hl : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ d i ∧ d i ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ s : ℝ,
      |(∑ i ∈ S, resetLeg (F i) L s (a i L) (b i L)) -
        ∑ i ∈ S, ‖fderiv ℝ (F i) (0,0) (0,1)‖^2/2 * progress s (c i) (d i)^2| < ε := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε he
    simp [he]
  | @insert i S hi ih =>
    simp only [Finset.forall_mem_insert] at hc hu ha hb h hl
    intro ε he
    have hh : 0 < ε/2 := by positivity
    have one := moving_leg (F i) hc.1 hu.1 (a i) (b i) (c i) (d i) ha.1 hb.1 h.1 hl.1 _ hh
    have rest := ih hc.2 hu.2 ha.2 hb.2 h.2 hl.2 _ hh
    filter_upwards [one,rest] with L h₁ h₂
    intro s
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt ((add_lt_add (h₁ s) (h₂ s)).trans_eq (by ring))

#print axioms moving_path
#print axioms best_pair
#print axioms two_fixed
#print axioms endpoint_bound
#print axioms exact_match
#print axioms fit_iff
end ClockPair
