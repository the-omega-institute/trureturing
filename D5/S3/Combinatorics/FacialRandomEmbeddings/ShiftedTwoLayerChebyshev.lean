/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/ShiftedTwoLayerChebyshev
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/ShiftedTwoLayerChebyshev
   mirror-E: none(waiver:shifted-two-layer-finite-risk)
   anchors: []
   utility: none
   digest: Actual adjacent-cardinality normalization and constrained scalar Möbius Chebyshev optima. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.TwoLayerMarkovRisk
import Mathlib.Data.Finset.Lattice.Fold

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.ShiftedTwoLayerChebyshev
open TwoLayerMarkovRisk
noncomputable section
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]

/-- Literal raw per-subset weights A and k+1; their normalization uses
the two actual cardinal classes, including the boundary where the
upper class is empty. -/
def adjacentNormalizer (k : ℕ) (A : ℝ) (S : Finset α) : ℝ :=
  A * (S.card.choose k : ℝ) + ((k : ℝ)+1) * (S.card.choose (k+1) : ℝ)

def adjacentKernel (k : ℕ) (A : ℝ) (S U : Finset α) : ℝ :=
  if U ⊆ S then
    if U.card = k then A / adjacentNormalizer k A S
    else if U.card = k+1 then ((k : ℝ)+1) / adjacentNormalizer k A S
    else 0
  else 0

/-- Exact count normalization on the actual labelled lower and upper
cardinality classes of the shifted weighted subset experiment. -/
theorem actual_adjacent_label_masses (k : ℕ) (A : ℝ) (hA : 0 < A)
    (S : Finset α) (hk : k ≤ S.card) :
    (∑ U ∈ S.powersetCard k, adjacentKernel k A S U) =
      1-pairWeight A ((S.card : ℝ)-k) ∧
    (∑ U ∈ S.powersetCard (k+1), adjacentKernel k A S U) =
      pairWeight A ((S.card : ℝ)-k) := by
  classical
  have hc : 0 < (S.card.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hx : 0 ≤ (S.card : ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hk)
  have hd : 0 < (S.card : ℝ)-k+A := by linarith
  have hn : S.card.choose (k+1)*(k+1)=S.card.choose k*(S.card-k) := by
    have hk1 : k+1-k=1 := by omega
    simpa only [Nat.choose_succ_self_right, hk1, Nat.choose_one_right]
      using (Nat.choose_mul (n:=S.card) (k:=k+1) (s:=k) (by omega))
  have hnr : (S.card.choose (k+1) : ℝ)*(k+1) =
      (S.card.choose k : ℝ)*((S.card : ℝ)-k) := by
    have hnr0 : (S.card.choose (k+1) : ℝ)*(k+1) =
        (S.card.choose k : ℝ)*((S.card-k:ℕ):ℝ) := by exact_mod_cast hn
    rw [Nat.cast_sub hk] at hnr0
    exact hnr0
  have hZ : adjacentNormalizer k A S =
      (S.card.choose k : ℝ)*((S.card : ℝ)-k+A) := by
    unfold adjacentNormalizer
    rw [mul_comm (k+1:ℝ),hnr]
    ring
  have hl : (∑ U ∈ S.powersetCard k, adjacentKernel k A S U) =
      (S.card.choose k : ℝ)*(A/adjacentNormalizer k A S) := by
    calc
      _ = ∑ _U ∈ S.powersetCard k, A/adjacentNormalizer k A S := by
        apply Finset.sum_congr rfl
        intro U hU
        have hu := Finset.mem_powersetCard.mp hU
        simp [adjacentKernel,hu.1,hu.2]
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have hh : (∑ U ∈ S.powersetCard (k+1), adjacentKernel k A S U) =
      (S.card.choose (k+1) : ℝ)*((k+1)/adjacentNormalizer k A S) := by
    calc
      _ = ∑ _U ∈ S.powersetCard (k+1), (k+1)/adjacentNormalizer k A S := by
        apply Finset.sum_congr rfl
        intro U hU
        have hu := Finset.mem_powersetCard.mp hU
        have hne : U.card ≠ k := by omega
        simp [adjacentKernel,hu.1,hu.2,hne]
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  rw [hl,hh,hZ]
  unfold pairWeight
  constructor
  · field_simp [hc.ne',hd.ne'] <;> ring
  · rw [←mul_div_assoc,hnr]
    field_simp [hc.ne',hd.ne'] <;> ring

/-- The actual scalar top-mass functions on the common shifted latent
size x. Source lower size exceeds target lower size by delta. -/
def sourceTop (A x : ℝ) : ℝ := pairWeight A x
def targetTop (B delta x : ℝ) : ℝ := pairWeight B (x+delta)
def cutoff (B delta : ℝ) : ℝ := delta+B

def scalarFit (A B delta : ℝ) (M : ℕ) (r0 r1 e : ℝ) : Prop :=
  0≤r0 ∧ r0≤1 ∧ 0≤r1 ∧ r1≤1 ∧
  ∀ x : Fin (M+1),
    |targetTop B delta x.val-
      ((1-sourceTop A x.val)*r0+sourceTop A x.val*r1)|≤e

def gridMax (M : ℕ) (f : Fin (M+1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

private theorem grid_le (M : ℕ) (f : Fin (M+1) → ℝ) (x : Fin (M+1)) :
    f x≤gridMax M f := Finset.le_sup' f (Finset.mem_univ x)

private theorem gridMax_le (M : ℕ) (f : Fin (M+1) → ℝ) {e : ℝ}
    (h : ∀ x,f x≤e) : gridMax M f≤e := by
  apply Finset.sup'_le
  intro x _
  exact h x

private theorem source_bounds (A x M : ℝ)
    (hA : 0<A) (hx : 0≤x) (hxM : x≤M) :
    0≤sourceTop A x ∧ sourceTop A x≤sourceTop A M ∧ sourceTop A M<1 := by
  have ha : 0<x+A := by positivity
  have hb : 0<M+A := by linarith
  unfold sourceTop pairWeight
  refine ⟨div_nonneg hx ha.le,?_,(div_lt_one hb).2 (by linarith)⟩
  apply (div_le_div_iff₀ ha hb).2
  nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hxM)]

private theorem target_bounds (B delta x M : ℝ)
    (hB : 0<B) (hd : 0<delta) (hx : 0≤x) (hxM : x≤M) :
    0<targetTop B delta 0 ∧ targetTop B delta 0≤targetTop B delta x ∧
      targetTop B delta x≤targetTop B delta M ∧ targetTop B delta M<1 := by
  have h0 : 0<0+delta+B := by positivity
  have h1 : 0<x+delta+B := by positivity
  have h2 : 0<M+delta+B := by linarith
  unfold targetTop pairWeight
  refine ⟨div_pos (by linarith) h0,?_,?_,(div_lt_one h2).2 (by linarith)⟩
  · apply (div_le_div_iff₀ h0 h1).2
    nlinarith only [mul_nonneg hB.le hx]
  · apply (div_le_div_iff₀ h1 h2).2
    nlinarith only [mul_nonneg hB.le (sub_nonneg.mpr hxM)]

/-- Actual top masses related by a Möbius function on the source mass.
The sign parameter A-(delta+B) is not assumed positive. -/
theorem actual_shifted_mobius (A B delta x : ℝ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hx : 0≤x) :
    targetTop B delta x =
    (delta+(A-delta)*sourceTop A x)/
      (delta+B+(A-delta-B)*sourceTop A x) := by
  have h1 : 0<x+A := by positivity
  have h2 : 0<x+delta+B := by positivity
  have he : delta+B+(A-delta-B)*sourceTop A x =
      A*(x+delta+B)/(x+A) := by
    unfold sourceTop pairWeight
    field_simp [h1.ne'] <;> ring
  have hn : delta+(A-delta)*sourceTop A x =
      A*(x+delta)/(x+A) := by
    unfold sourceTop pairWeight
    field_simp [h1.ne'] <;> ring
  rw [he,hn]
  unfold targetTop pairWeight
  field_simp [h1.ne',h2.ne',hA.ne'] <;> ring

/-- Actual labelled top-count masses for a common latent satisfy
the shifted Möbius relation. This composes the literal cardinal count
normalization with the scalar curve, rather than assuming the curve as
a model axiom. -/
theorem actual_shifted_label_mobius (u v : ℕ) (A B : ℝ)
    (hA : 0<A) (hB : 0<B) (huv : v+1≤u) (S : Finset α) (hS : u≤S.card) :
    let p := ∑ U ∈ S.powersetCard (u+1), adjacentKernel u A S U
    let delta := (u:ℝ)-v
    (∑ V ∈ S.powersetCard (v+1), adjacentKernel v B S V) =
      (delta+(A-delta)*p)/(delta+B+(A-delta-B)*p) := by
  dsimp only
  rw [(actual_adjacent_label_masses u A hA S hS).2,
    (actual_adjacent_label_masses v B hB S (by omega)).2]
  have hd : 0<(u:ℝ)-v := sub_pos.mpr (by exact_mod_cast (show v<u by omega))
  have hx : 0≤(S.card:ℝ)-u := sub_nonneg.mpr (by exact_mod_cast hS)
  have he := actual_shifted_mobius A B ((u:ℝ)-v) ((S.card:ℝ)-u) hA hB hd hx
  unfold sourceTop targetTop at he
  rw [show ((S.card:ℝ)-u)+((u:ℝ)-v)=(S.card:ℝ)-v by ring] at he
  exact he

/-- One-switch score for the saturated-high route. -/
def highScore (A B delta x : ℝ) : ℝ :=
  B*(A-delta-B)*x/((delta+B)*(x+delta+B)*(x+2*A))

/-- Twice the unconstrained convex Chebyshev tolerance, pointwise
chord excess. -/
def chordScore (A B delta M x : ℝ) : ℝ :=
  B*(delta+B-A)*x*(M-x)/
    ((delta+B)*(x+A)*(x+delta+B)*(M+delta+B))

private theorem highScore_identity (A B delta x : ℝ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hx : 0≤x) :
    targetTop B delta x -
      (sourceTop A x+(1-sourceTop A x)*targetTop B delta 0) =
      (2-sourceTop A x)*highScore A B delta x := by
  have h1 : 0<x+A := by positivity
  have h2 : 0<x+delta+B := by positivity
  have h3 : 0<delta+B := by positivity
  have h4 : 0<x+2*A := by positivity
  unfold sourceTop targetTop pairWeight highScore
  field_simp [h1.ne',h2.ne',h3.ne',h4.ne'] <;> ring

private theorem slope_identity (A B delta M : ℝ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hM : 0<M) :
    (targetTop B delta M-targetTop B delta 0)/sourceTop A M =
      B*(M+A)/((delta+B)*(M+delta+B)) := by
  have h1 : 0<M+A := by positivity
  have h2 : 0<M+delta+B := by positivity
  have h3 : 0<delta+B := by positivity
  unfold sourceTop targetTop pairWeight
  field_simp [h1.ne',h2.ne',h3.ne',hM.ne'] <;> ring

private theorem chordScore_identity (A B delta M x : ℝ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hM : 0<M) (hx : 0≤x) :
    targetTop B delta 0 +
      sourceTop A x*((targetTop B delta M-targetTop B delta 0)/sourceTop A M) -
      targetTop B delta x = chordScore A B delta M x := by
  rw [slope_identity A B delta M hA hB hd hM]
  have h1 : 0<x+A := by positivity
  have h2 : 0<x+delta+B := by positivity
  have h3 : 0<delta+B := by positivity
  have h4 : 0<M+delta+B := by positivity
  unfold sourceTop targetTop pairWeight chordScore
  field_simp [h1.ne',h2.ne',h3.ne',h4.ne'] <;> ring

/-- Exact single-switch signs of the two analytic scalar envelopes.
The positive sign means that the next integer size is at least as bad. -/
theorem shifted_envelope_adjacent_switches (A B delta M x : ℝ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hx : 0≤x) (hM : 0<M) :
    (delta+B<A →
       (highScore A B delta x≤highScore A B delta (x+1) ↔
         0≤2*A*(delta+B)-x*(x+1))) ∧
    (A<delta+B →
       (chordScore A B delta M x≤chordScore A B delta M (x+1) ↔
         0≤A*(delta+B)*(M-1-2*x)-(M+A+delta+B)*x*(x+1))) := by
  have hx1 : 0≤x+1 := by linarith
  constructor
  · intro hC
    have hCp : 0<A-delta-B := by linarith
    unfold highScore
    have h1 : 0<(delta+B)*(x+delta+B)*(x+2*A) := by positivity
    have h2 : 0<(delta+B)*(x+1+delta+B)*(x+1+2*A) := by positivity
    rw [div_le_div_iff₀ h1 h2]
    have he :
       B*(A-delta-B)*(x+1)*((delta+B)*(x+delta+B)*(x+2*A)) -
       B*(A-delta-B)*x*((delta+B)*(x+1+delta+B)*(x+1+2*A)) =
       (B*(A-delta-B)*(delta+B))*(2*A*(delta+B)-x*(x+1)) := by ring
    rw [←sub_nonneg,he]
    exact mul_nonneg_iff_of_pos_left (by positivity : 0<B*(A-delta-B)*(delta+B))
  · intro hC
    have hCp : 0<delta+B-A := sub_pos.mpr hC
    unfold chordScore
    have h1 : 0<(delta+B)*(x+A)*(x+delta+B)*(M+delta+B) := by positivity
    have h2 : 0<(delta+B)*(x+1+A)*(x+1+delta+B)*(M+delta+B) := by positivity
    rw [div_le_div_iff₀ h1 h2]
    have he :
       B*(delta+B-A)*(x+1)*(M-(x+1))*((delta+B)*(x+A)*(x+delta+B)*(M+delta+B)) -
       B*(delta+B-A)*x*(M-x)*((delta+B)*(x+1+A)*(x+1+delta+B)*(M+delta+B)) =
       (B*(delta+B-A)*(delta+B)*(M+delta+B))*
        (A*(delta+B)*(M-1-2*x)-(M+A+delta+B)*x*(x+1)) := by ring
    rw [←sub_nonneg,he]
    exact mul_nonneg_iff_of_pos_left
      (by positivity : 0<B*(delta+B-A)*(delta+B)*(M+delta+B))

/-- The exact constrained concave scalar optimum, with a saturated
upper source route and a finite maximum of the single-switch risk. -/
theorem shifted_concave_optimum (A B delta : ℝ) (M : ℕ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hC : delta+B<A) :
    let e := gridMax M (fun x => highScore A B delta x.val)
    scalarFit A B delta M (targetTop B delta 0+e) 1 e ∧
      ∀ r0 r1 ε, scalarFit A B delta M r0 r1 ε → e≤ε := by
  dsimp only
  let e := gridMax M (fun x => highScore A B delta x.val)
  let f0 := targetTop B delta 0
  have hCp : 0<A-delta-B := by linarith
  have he0 : 0≤e := by
    have h := grid_le M (fun x => highScore A B delta x.val) (0:Fin (M+1))
    simpa [e,highScore] using h
  have hf := target_bounds B delta 0 0 hB hd le_rfl le_rfl
  have heTop : e≤1-f0 := by
    apply gridMax_le
    intro x
    have hx : 0≤(x.val:ℝ) := by positivity
    obtain ⟨hp0,hpM,hp1⟩ := source_bounds A x.val x.val hA hx le_rfl
    obtain ⟨_,_,_,ht1⟩ := target_bounds B delta x.val x.val hB hd hx le_rfl
    have heq := highScore_identity A B delta x.val hA hB hd hx
    have hpos : 0≤highScore A B delta x.val := by
      unfold highScore
      positivity
    have hprod := mul_nonneg (show 0≤1-sourceTop A x.val by linarith) hpos
    nlinarith only [heq,hprod,ht1,show 0≤sourceTop A x.val*(1-f0) by
      exact mul_nonneg hp0 (sub_nonneg.mpr hf.2.2.2.le)]
  refine ⟨⟨by linarith [hf.1],by linarith,by norm_num,by norm_num,?_⟩,?_⟩
  · intro x
    have hx : 0≤(x.val:ℝ) := by positivity
    obtain ⟨hp0,_,hp1⟩ := source_bounds A x.val x.val hA hx le_rfl
    have hpos : 0≤highScore A B delta x.val := by unfold highScore; positivity
    have hle : highScore A B delta x.val≤e :=
      grid_le M (fun z => highScore A B delta z.val) x
    have heq := highScore_identity A B delta x.val hA hB hd hx
    change |targetTop B delta x.val -
      ((1-sourceTop A x.val)*(f0+e)+sourceTop A x.val*1)|≤e
    apply abs_le.mpr
    constructor
    · have h1 := mul_nonneg hp0 he0
      have h2 := mul_nonneg (show 0≤2-sourceTop A x.val by linarith) hpos
      nlinarith only [heq,h1,h2]
    · have h2 := mul_le_mul_of_nonneg_left hle
        (show 0≤2-sourceTop A x.val by linarith)
      nlinarith only [heq,h2]
  · intro r0 r1 ε hfit
    obtain ⟨_,_,_,hr1,herr⟩ := hfit
    have hzero := (abs_le.mp (herr (0:Fin (M+1)))).1
    have hr0 : r0≤f0+ε := by
      simp [sourceTop,pairWeight,f0] at hzero
      linarith
    apply gridMax_le
    intro x
    have hx : 0≤(x.val:ℝ) := by positivity
    obtain ⟨hp0,_,hp1⟩ := source_bounds A x.val x.val hA hx le_rfl
    have hbound := (abs_le.mp (herr x)).2
    have h1 := mul_le_mul_of_nonneg_left hr0
      (show 0≤1-sourceTop A x.val by linarith)
    have h2 := mul_le_mul_of_nonneg_left hr1 hp0
    have heq := highScore_identity A B delta x.val hA hB hd hx
    have h3 : 0<2-sourceTop A x.val := by linarith
    apply (mul_le_mul_iff_right₀ h3).mp
    -- The actual needed product has common positive LEFT factor; commute.
    nlinarith only [hbound,h1,h2,heq]

private theorem convex_slope_bound (A B delta M : ℝ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hC : A<delta+B) (hM : 0<M) :
    (targetTop B delta M-targetTop B delta 0)/sourceTop A M≤
      1-targetTop B delta 0 := by
  rw [slope_identity A B delta M hA hB hd hM]
  have h1 : 0<delta+B := by positivity
  have h2 : 0<(M:ℝ)+delta+B := by positivity
  unfold targetTop pairWeight
  have hh : B*(M+A)/((delta+B)*(M+delta+B))≤B/(delta+B) := by
    apply (div_le_div_iff₀ (mul_pos h1 h2) h1).2
    nlinarith only [mul_nonneg (show 0≤B*(delta+B) by positivity)
      (sub_nonneg.mpr hC.le)]
  have heq : 1-(0+delta)/(0+delta+B)=B/(delta+B) := by
    field_simp [h1.ne'] <;> ring
  rw [heq]
  exact hh

private theorem chord_fit_lower (A B delta : ℝ) (M : ℕ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hM : 0<M)
    (r0 r1 ε : ℝ) (hfit : scalarFit A B delta M r0 r1 ε) :
    gridMax M (fun x => chordScore A B delta M x.val)/2≤ε := by
  let e := gridMax M (fun x => chordScore A B delta M x.val)/2
  let f0 := targetTop B delta 0
  let F := targetTop B delta M
  let P := sourceTop A M
  let slope := (F-f0)/P
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hP : 0<P := by
    unfold P sourceTop pairWeight
    positivity
  have heq (x : Fin (M+1)) :
      f0+sourceTop A x.val*slope-targetTop B delta x.val =
        chordScore A B delta M x.val :=
    chordScore_identity A B delta M x.val hA hB hd hm (by positivity)
  obtain ⟨_,_,_,_,herr⟩ := hfit
  let last : Fin (M+1) := ⟨M,by omega⟩
  have h0 : f0-ε≤r0 := by
    have h := (abs_le.mp (herr (0:Fin (M+1)))).2
    simp [sourceTop,pairWeight,f0] at h
    linarith
  have hlast : F-ε≤(1-P)*r0+P*r1 := by
    have h := (abs_le.mp (herr last)).2
    change F-((1-P)*r0+P*r1)≤ε at h
    linarith
  have hmax : gridMax M (fun x => chordScore A B delta M x.val)≤2*ε := by
    apply gridMax_le
    intro x
    let p := sourceTop A x.val
    have hx : 0≤(x.val:ℝ) := by positivity
    have hxM : (x.val:ℝ)≤M := by exact_mod_cast Nat.le_of_lt_succ x.isLt
    obtain ⟨hp0,hpP,_⟩ := source_bounds A x.val M hA hx hxM
    have hp : 0≤p/P := div_nonneg hp0 hP.le
    have hp1 : p/P≤1 := (div_le_one hP).2 hpP
    have hmul1 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp1)
    have hmul2 := mul_le_mul_of_nonneg_left hlast hp
    have hi : (1-p)*r0+p*r1 =
        (1-p/P)*r0+(p/P)*((1-P)*r0+P*r1) := by
      field_simp [hP.ne'] <;> ring
    have hc : f0+p*slope = (1-p/P)*f0+(p/P)*F := by
      dsimp [slope]
      ring
    have hfitx := (abs_le.mp (herr x)).1
    change -ε≤targetTop B delta x.val-((1-p)*r0+p*r1) at hfitx
    have heqx := heq x
    change f0+p*slope-targetTop B delta x.val=chordScore A B delta M x.val at heqx
    nlinarith only [hmul1,hmul2,hi,hc,hfitx,heqx]
  linarith only [hmax]

/-- The constrained convex scalar envelope in the case where the
shifted-down chord remains within the two source-route budgets. -/
theorem shifted_convex_chord_optimum (A B delta : ℝ) (M : ℕ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hC : A<delta+B)
    (hM : 0<M) :
    let e := gridMax M (fun x => chordScore A B delta M x.val)/2
    let f0 := targetTop B delta 0
    let slope := (targetTop B delta M-f0)/sourceTop A M
    e≤f0 →
    scalarFit A B delta M (f0-e) (f0-e+slope) e ∧
      ∀ r0 r1 ε, scalarFit A B delta M r0 r1 ε → e≤ε := by
  dsimp only
  intro hclip
  let e := gridMax M (fun x => chordScore A B delta M x.val)/2
  let f0 := targetTop B delta 0
  let F := targetTop B delta M
  let P := sourceTop A M
  let slope := (F-f0)/P
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hP : 0<P := by
    unfold P sourceTop pairWeight
    positivity
  have hP1 : P<1 := (source_bounds A M M hA hm.le le_rfl).2.2
  have hF := target_bounds B delta M M hB hd hm.le le_rfl
  have hf0 : 0<f0 := hF.1
  have hslope : 0≤slope := div_nonneg (sub_nonneg.mpr hF.2.1) hP.le
  have hslope' : slope≤1-f0 := convex_slope_bound A B delta M hA hB hd hC hm
  have he0 : 0≤e := by
    have h := grid_le M (fun x => chordScore A B delta M x.val) (0:Fin (M+1))
    have h' : 0≤gridMax M (fun x => chordScore A B delta M x.val) := by
      simpa [chordScore] using h
    exact div_nonneg h' (by norm_num)
  have heq (x : Fin (M+1)) :
      f0+sourceTop A x.val*slope-targetTop B delta x.val =
        chordScore A B delta M x.val :=
    chordScore_identity A B delta M x.val hA hB hd hm (by positivity)
  have hnon (x : Fin (M+1)) : 0≤chordScore A B delta M x.val := by
    have hxM : (x.val:ℝ)≤M := by exact_mod_cast Nat.le_of_lt_succ x.isLt
    have hCp : 0<delta+B-A := sub_pos.mpr hC
    have hx0 : 0≤(x.val:ℝ) := by positivity
    have hxrest : 0≤(M:ℝ)-(x.val:ℝ) := by linarith only [hxM]
    unfold chordScore
    positivity
  have hupper (x : Fin (M+1)) :
      chordScore A B delta M x.val≤2*e := by
    have h := grid_le M (fun x => chordScore A B delta M x.val) x
    dsimp [e]
    linarith
  have hf01 : f0<1 := lt_of_le_of_lt hF.2.1 hF.2.2.2
  refine ⟨⟨sub_nonneg.mpr hclip,by change f0-e≤1; linarith only [hf01,he0],
    add_nonneg (sub_nonneg.mpr hclip) hslope,
    by change f0-e+slope≤1; linarith only [hslope',he0],?_⟩,
    chord_fit_lower A B delta M hA hB hd hM⟩
  intro x
  have heqx := heq x
  have h1 := hnon x
  have h2 := hupper x
  change |targetTop B delta x.val-
    ((1-sourceTop A x.val)*(f0-e)+sourceTop A x.val*(f0-e+slope))|≤e
  apply abs_le.mpr
  constructor <;> nlinarith only [heqx,h1,h2]

/-- The clipped convex scalar score after the lower source route is
forced to the zero boundary. -/
def clippedScore (A B delta M x : ℝ) : ℝ :=
  (targetTop B delta M*sourceTop A x-sourceTop A M*targetTop B delta x)/
    (sourceTop A x+sourceTop A M)

/-- Exact finite adjacent difference of the clipped score expressed
through the actual Möbius divided difference. -/
theorem shifted_clipped_adjacent_identity (A B delta M x : ℝ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hM : 0<M) (hx : 0≤x) :
    let p := sourceTop A x
    let p' := sourceTop A (x+1)
    let P := sourceTop A M
    let F := targetTop B delta M
    let C := A-delta-B
    clippedScore A B delta M (x+1)-clippedScore A B delta M x =
      (P*(p'-p)/((p+P)*(p'+P)))*
      (F+targetTop B delta x-(p+P)*A*B/
        ((delta+B+C*p)*(delta+B+C*p'))) := by
  dsimp only
  let p := sourceTop A x
  let p' := sourceTop A (x+1)
  let P := sourceTop A M
  let F := targetTop B delta M
  let C := A-delta-B
  have hx1 : 0≤x+1 := by linarith
  have hp : 0≤p := (source_bounds A x x hA hx le_rfl).1
  have hp' : 0≤p' := (source_bounds A (x+1) (x+1) hA hx1 le_rfl).1
  have hP : 0<P := by dsimp [P,sourceTop,pairWeight]; positivity
  have hd1 : 0<p+P := add_pos_of_nonneg_of_pos hp hP
  have hd2 : 0<p'+P := add_pos_of_nonneg_of_pos hp' hP
  have hden (y : ℝ) (hy : 0≤y) :
      delta+B+C*sourceTop A y=A*(y+delta+B)/(y+A) := by
    have h : 0<y+A := by positivity
    dsimp [C,sourceTop,pairWeight]
    field_simp [h.ne'] <;> ring
  have hy1 : 0<x+A := by positivity
  have hy2 : 0<x+1+A := by positivity
  have ht1 : 0<x+delta+B := by positivity
  have ht2 : 0<x+1+delta+B := by positivity
  have hdd : targetTop B delta (x+1)-targetTop B delta x =
      A*B*(p'-p)/((delta+B+C*p)*(delta+B+C*p')) := by
    dsimp [p,p']
    rw [hden x hx,hden (x+1) hx1]
    unfold sourceTop targetTop pairWeight
    field_simp [hA.ne',hy1.ne',hy2.ne',ht1.ne',ht2.ne'] <;> ring
  have hpos1 : 0<delta+B+C*p := by
    dsimp [p]
    rw [hden x hx]
    positivity
  have hpos2 : 0<delta+B+C*p' := by
    dsimp [p']
    rw [hden (x+1) hx1]
    positivity
  unfold clippedScore
  change (F*p'-P*targetTop B delta (x+1))/(p'+P) -
    (F*p-P*targetTop B delta x)/(p+P) =
      (P*(p'-p)/((p+P)*(p'+P)))*
      (F+targetTop B delta x-(p+P)*A*B/((delta+B+C*p)*(delta+B+C*p')))
  have hh : targetTop B delta (x+1)=targetTop B delta x+
      A*B*(p'-p)/((delta+B+C*p)*(delta+B+C*p')) := by
    linarith only [hdd]
  rw [hh]
  field_simp [hd1.ne',hd2.ne',hpos1.ne',hpos2.ne'] <;> ring

/-- The exact clipped convex scalar optimum. The proof uses every
finite-grid event inequality; it does not posit a minimizer or require
differentiability in grid size. -/
theorem shifted_convex_clipped_optimum (A B delta : ℝ) (M : ℕ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hC : A<delta+B)
    (hM : 0<M)
    (hclip : targetTop B delta 0 <
        gridMax M (fun x => chordScore A B delta M x.val)/2) :
    let F := targetTop B delta M
    let P := sourceTop A M
    let e := max (targetTop B delta 0)
       (max (F-P) (gridMax M (fun x => clippedScore A B delta M x.val)))
    scalarFit A B delta M 0 ((F-e)/P) e ∧
      ∀ r0 r1 ε, scalarFit A B delta M r0 r1 ε → e≤ε := by
  dsimp only
  let f0 := targetTop B delta 0
  let F := targetTop B delta M
  let P := sourceTop A M
  let e := max f0 (max (F-P) (gridMax M (fun x => clippedScore A B delta M x.val)))
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hP : 0<P := by unfold P sourceTop pairWeight; positivity
  have hP1 : P<1 := (source_bounds A M M hA hm.le le_rfl).2.2
  have hF := target_bounds B delta M M hB hd hm.le le_rfl
  have hf0 : 0<f0 := hF.1
  have hF0 : 0<F := lt_of_lt_of_le hf0 hF.2.1
  have hfF : f0<F := by
    have h1 : 0<delta+B := by positivity
    have h2 : 0<(M:ℝ)+delta+B := by positivity
    dsimp [f0,F,targetTop,pairWeight]
    simp only [zero_add]
    apply (div_lt_div_iff₀ h1 h2).2
    nlinarith only [mul_pos hB hm]
  have hfe : f0≤e := le_max_left _ _
  have hFPe : F-P≤e := le_trans (le_max_left _ _) (le_max_right _ _)
  have hJe (x : Fin (M+1)) : clippedScore A B delta M x.val≤e := by
    calc
      _ ≤ gridMax M (fun x => clippedScore A B delta M x.val) := grid_le M _ x
      _ ≤ e := le_trans (le_max_right _ _) (le_max_right _ _)
  have hJhalf : gridMax M (fun x => clippedScore A B delta M x.val)≤F/2 := by
    apply gridMax_le
    intro x
    have hx : 0≤(x.val:ℝ) := by positivity
    have hxM : (x.val:ℝ)≤M := by exact_mod_cast Nat.le_of_lt_succ x.isLt
    obtain ⟨hp0,hpP,_⟩ := source_bounds A x.val M hA hx hxM
    obtain ⟨_,hfx,_,_⟩ := target_bounds B delta x.val M hB hd hx hxM
    have hfp : 0≤targetTop B delta x.val := (lt_of_lt_of_le hf0 hfx).le
    unfold clippedScore
    change (F*sourceTop A x.val-P*targetTop B delta x.val)/
      (sourceTop A x.val+P)≤F/2
    apply (div_le_iff₀ (add_pos_of_nonneg_of_pos hp0 hP)).2
    nlinarith only [mul_nonneg hP.le hfp,mul_nonneg hF0.le (sub_nonneg.mpr hpP)]
  have heF : e<F := by
    dsimp [e]
    exact max_lt hfF (max_lt (by linarith) (lt_of_le_of_lt hJhalf (by linarith)))
  have hr1pos : 0<(F-e)/P := div_pos (sub_pos.mpr heF) hP
  have hr1one : (F-e)/P≤1 := (div_le_one hP).2 (by linarith)
  have hslope : (F-f0)/P≤1-f0 := convex_slope_bound A B delta M hA hB hd hC hm
  have hFP : F-P≤f0 := by
    have hh := (div_le_iff₀ hP).mp hslope
    nlinarith only [hh,mul_nonneg hf0.le hP.le]
  refine ⟨⟨by norm_num,by norm_num,hr1pos.le,hr1one,?_⟩,?_⟩
  · intro x
    let p := sourceTop A x.val
    have hx : 0≤(x.val:ℝ) := by positivity
    have hxM : (x.val:ℝ)≤M := by exact_mod_cast Nat.le_of_lt_succ x.isLt
    obtain ⟨hp0,hpP,_⟩ := source_bounds A x.val M hA hx hxM
    have hp1 : p/P≤1 := (div_le_one hP).2 hpP
    have hp : 0≤p/P := div_nonneg hp0 hP.le
    have hnon : 0≤chordScore A B delta M x.val := by
      have hCp : 0<delta+B-A := sub_pos.mpr hC
      have hxrest : 0≤(M:ℝ)-(x.val:ℝ) := by linarith only [hxM]
      unfold chordScore
      positivity
    have hchord := chordScore_identity A B delta M x.val hA hB hd hm hx
    change f0+p*((F-f0)/P)-targetTop B delta x.val=
      chordScore A B delta M x.val at hchord
    have hJ := hJe x
    change (F*p-P*targetTop B delta x.val)/(p+P)≤e at hJ
    have hJ' := (div_le_iff₀ (add_pos_of_nonneg_of_pos hp0 hP)).mp hJ
    change |targetTop B delta x.val-((1-p)*0+p*((F-e)/P))|≤e
    apply abs_le.mpr
    constructor
    · have hprod : p*((F-e)/P)-targetTop B delta x.val≤e := by
        have hh : (p*((F-e)/P)-targetTop B delta x.val)*P≤e*P := by
          have heq : (p*((F-e)/P)-targetTop B delta x.val)*P=
              p*(F-e)-targetTop B delta x.val*P := by
            field_simp [hP.ne'] <;> ring
          rw [heq]
          nlinarith only [hJ']
        exact (mul_le_mul_iff_right₀ hP).mp (by simpa [mul_comm] using hh)
      linarith
    · have hprod := mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hfe)
      have heq : f0+p*((F-f0)/P)-p*((F-e)/P)=e-(1-p/P)*(e-f0) := by ring
      nlinarith only [hchord,hnon,hprod,heq]
  · intro r0 r1 ε hfit
    have hlow := chord_fit_lower A B delta M hA hB hd hM r0 r1 ε hfit
    have h0e : f0≤ε := le_of_lt (lt_of_lt_of_le hclip hlow)
    obtain ⟨hr0,_,_,_,herr⟩ := hfit
    let last : Fin (M+1) := ⟨M,by omega⟩
    have hlast : F-ε≤(1-P)*r0+P*r1 := by
      have h := (abs_le.mp (herr last)).2
      change F-((1-P)*r0+P*r1)≤ε at h
      linarith
    apply max_le h0e
    apply max_le (le_trans hFP h0e)
    apply gridMax_le
    intro x
    let p := sourceTop A x.val
    have hx : 0≤(x.val:ℝ) := by positivity
    have hxM : (x.val:ℝ)≤M := by exact_mod_cast Nat.le_of_lt_succ x.isLt
    obtain ⟨hp0,hpP,_⟩ := source_bounds A x.val M hA hx hxM
    have hp1 : p/P≤1 := (div_le_one hP).2 hpP
    have hp : 0≤p/P := div_nonneg hp0 hP.le
    have hlast' := mul_le_mul_of_nonneg_left hlast hp
    have hmul := mul_nonneg (sub_nonneg.mpr hp1) hr0
    have hi : (1-p)*r0+p*r1 =
        (1-p/P)*r0+(p/P)*((1-P)*r0+P*r1) := by
      field_simp [hP.ne'] <;> ring
    have herrx := (abs_le.mp (herr x)).1
    change -ε≤targetTop B delta x.val-((1-p)*r0+p*r1) at herrx
    have H : (p/P)*(F-ε)≤targetTop B delta x.val+ε := by
      linarith only [hlast',hmul,hi,herrx]
    have HH := mul_le_mul_of_nonneg_right H hP.le
    have hcancel : (p/P)*(F-ε)*P=p*(F-ε) := by
      field_simp [hP.ne'] <;> ring
    rw [hcancel] at HH
    unfold clippedScore
    change (F*p-P*targetTop B delta x.val)/(p+P)≤ε
    apply (div_le_iff₀ (add_pos_of_nonneg_of_pos hp0 hP)).2
    nlinarith only [HH]

/-- In the affine parameter case the actual scalar route reconstructs
every shifted latent cardinal law exactly. -/
theorem shifted_affine_exact (A B delta : ℝ) (M : ℕ)
    (hA : 0<A) (hB : 0<B) (hd : 0<delta) (hC : A=delta+B) :
    scalarFit A B delta M (targetTop B delta 0) 1 0 := by
  have hf := target_bounds B delta 0 0 hB hd le_rfl le_rfl
  refine ⟨hf.1.le,hf.2.2.2.le,by norm_num,by norm_num,?_⟩
  intro x
  have he := highScore_identity A B delta x.val hA hB hd (by positivity)
  have hz : highScore A B delta x.val=0 := by
    unfold highScore
    rw [show A-delta-B=0 by linarith]
    simp
  rw [hz,mul_zero] at he
  have hh : targetTop B delta x.val-
      ((1-sourceTop A x.val)*targetTop B delta 0+sourceTop A x.val*1)=0 := by
    linarith only [he]
  rw [hh,abs_zero]

#print axioms actual_adjacent_label_masses
#print axioms actual_shifted_mobius
#print axioms actual_shifted_label_mobius
#print axioms shifted_envelope_adjacent_switches
#print axioms shifted_concave_optimum
#print axioms shifted_convex_chord_optimum
#print axioms shifted_clipped_adjacent_identity
#print axioms shifted_convex_clipped_optimum
#print axioms shifted_affine_exact
section LabelledRoutes
variable [Fintype α]
open EqualExcessBudgetDecision

/-- Exact labelled containment route for the shifted experiment.
Unobservable small input rows retain themselves so the full alphabet
kernel is stochastic. -/
def shiftedContainmentRoute (u v : ℕ) (r0 r1 : ℝ) (U V : Finset α) : ℝ :=
  if v+1≤U.card then
    let r := if U.card=u then r0 else r1
    (if V⊆U ∧ V.card=v then (1-r)/(U.card.choose v : ℝ) else 0) +
    (if V⊆U ∧ V.card=v+1 then r/(U.card.choose (v+1) : ℝ) else 0)
  else if V=U then 1 else 0

/-- Every candidate scalar route lifts to a stochastic actual labelled
kernel on the full subset alphabet. For true input contained in latent
S, the target top-size event has exactly the corresponding row mass. -/
theorem actual_shifted_containment_row
    (u v : ℕ) (r0 r1 : ℝ)
    (hr00 : 0≤r0) (hr01 : r0≤1) (hr10 : 0≤r1) (hr11 : r1≤1) :
    garbling (shiftedContainmentRoute u v r0 r1 : Finset α→Finset α→ℝ) ∧
    ∀ U S : Finset α, U⊆S → v+1≤U.card →
      (∑ V ∈ S.powersetCard (v+1), shiftedContainmentRoute u v r0 r1 U V) =
        if U.card=u then r0 else r1 := by
  classical
  have hr (U : Finset α) :
      0≤(if U.card=u then r0 else r1) ∧
        (if U.card=u then r0 else r1)≤1 := by
    by_cases hU : U.card=u
    · simpa [hU] using And.intro hr00 hr01
    · simpa [hU] using And.intro hr10 hr11
  have hsum (U : Finset α) (k : ℕ) (hk : k≤U.card) (c : ℝ) :
      (∑ V : Finset α,if V⊆U ∧ V.card=k then c/(U.card.choose k : ℝ) else 0)=c := by
    have he :
        Finset.univ.filter (fun V : Finset α=>V⊆U ∧ V.card=k)=
          U.powersetCard k := by
      ext V
      simp [Finset.mem_powersetCard]
    have hp : 0<(U.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    rw [←Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard]
    field_simp [hp.ne']
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro U V
    have hr0 := (hr U).1
    have hr1 := (hr U).2
    unfold shiftedContainmentRoute
    split_ifs <;> positivity
  · intro U
    by_cases hU : v+1≤U.card
    · let r := if U.card=u then r0 else r1
      simp only [shiftedContainmentRoute,hU,if_true,Finset.sum_add_distrib]
      rw [hsum U v (by omega) (1-r),hsum U (v+1) hU r]
      ring
    · simp [shiftedContainmentRoute,hU]
  · intro U S hUS hU
    let r := if U.card=u then r0 else r1
    have he :
        (S.powersetCard (v+1)).filter (fun V=>V⊆U)=U.powersetCard (v+1) := by
      ext V
      constructor
      · intro h
        have h1 := Finset.mem_filter.mp h
        exact Finset.mem_powersetCard.mpr ⟨h1.2,(Finset.mem_powersetCard.mp h1.1).2⟩
      · intro h
        have h1 := Finset.mem_powersetCard.mp h
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨h1.1.trans hUS,h1.2⟩,h1.1⟩
    have hp : 0<(U.card.choose (v+1) : ℝ) := by
      exact_mod_cast Nat.choose_pos hU
    calc
      _ = ∑ V ∈ S.powersetCard (v+1),
          if V⊆U then r/(U.card.choose (v+1) : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro V hV
        have hv := (Finset.mem_powersetCard.mp hV).2
        have hv0 : V.card≠v := by omega
        simp [shiftedContainmentRoute,hU,hv,hv0,r]
      _ = r := by
        rw [←Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard]
        field_simp [hp.ne']
      _ = _ := rfl

#print axioms actual_shifted_containment_row
end LabelledRoutes
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.ShiftedTwoLayerChebyshev
