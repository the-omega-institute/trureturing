import NativeZeroWindow
import NativeClockPair
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace NativeClockMass
open NativeZeroWindow ClockPair Real Filter
open scoped Topology

theorem density_integral (u v : ℝ) (hu : 0 < u) (hv : u < v) :
    (∫ y in u..v, intensity y) = -2 / √v - -2 / √u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -2 / √y)
  · intro y hy
    rw [Set.uIcc_of_le hv.le] at hy
    have hp := hu.trans_le hy.1
    have h := (hasDerivAt_const y (-2:ℝ)).div (Real.hasDerivAt_sqrt hp.ne') (by positivity)
    convert h using 1
    unfold intensity
    rw [pow_succ,pow_two,Real.sqrt_mul (by positivity),Real.sqrt_mul hp.le]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable_of_Icc hv.le
    unfold intensity
    apply continuousOn_const.div (by fun_prop)
    intro y hy
    have := hu.trans_le hy.1
    positivity

noncomputable def squareMass (Z T u v : ℝ) :=
  mass (√u*T) (√v*T) * (T / log (T^2)) / Z

theorem square_limit (Z u v : ℝ) (hu : 0 < u) (hv : u < v) :
    Tendsto (fun T => squareMass Z T u v) atTop
      (𝓝 (1/(8*π*Z) * ∫ y in u..v, intensity y)) := by
  have h := (mass_limit (√u) (√v) (by positivity) (Real.sqrt_lt_sqrt hu.le hv)).div_const (2*Z)
  rw [density_integral u v hu hv,
    show 1/(8*π*Z) * (-2 / √v - -2 / √u) = target (√u) (√v)/(2*Z) by
      unfold target
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring]
  apply h.congr'
  exact Eventually.of_forall fun T => by
    simp only [scaledMass,squareMass,Real.log_pow,Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev]
    ring

theorem clock_transfer {I : Type} (A B : I → ℝ) (N : ℕ) (g : ℕ → ℝ) (f : ℝ → ℝ)
    (Z ε : ℝ) (hZ : 0 < Z) (he : ε < 1)
    (hg : StrictMono g) (hf : StrictMono f) (hu : 0 < g 0) (hv : 0 < f (g 0))
    (E : ℝ → ℝ → ℝ → I → ℝ)
    (hb : ∀ i : Fin N, ((∫ y in g i.val..g (i.val+1), intensity y) <
      ∫ x in f (g i.val)..f (g (i.val+1)), intensity x) ∧
      ∀ z ∈ Set.Icc (g i.val) (g (i.val+1)), ∀ y ∈ Set.Icc (g i.val) (g (i.val+1)),
        ∀ k, |f z*A k-y*B k| ≤ ε)
    (herr : ∀ i : Fin N, ∀ᶠ T in atTop,
      ∀ z ∈ Set.Icc (g i.val) (g (i.val+1)), ∀ y ∈ Set.Icc (g i.val) (g (i.val+1)),
        ∀ k, |E T (f z) y k - (f z*A k-y*B k)| ≤ (1-ε)/2) :
    ∀ᶠ T in atTop, ∀ i : Fin N,
      squareMass Z T (g i.val) (g (i.val+1)) <
        squareMass Z T (f (g i.val)) (f (g (i.val+1))) ∧
      ∀ z ∈ Set.Icc (g i.val) (g (i.val+1)), ∀ y ∈ Set.Icc (g i.val) (g (i.val+1)),
        ∀ k, |E T (f z) y k| < 1 := by
  refine finite_transfer A B atTop N g f (squareMass Z) (1/(8*π*Z)) ε
    (by positivity) he E ?_ ?_ hb herr
  · intro i
    exact square_limit Z _ _ (hu.trans_le (hg.monotone (Nat.zero_le _)))
      (hg (Nat.lt_succ_self _))
  · intro i
    exact square_limit Z _ _ (hv.trans_le (hf.monotone (hg.monotone (Nat.zero_le _))))
      (hf (hg (Nat.lt_succ_self _)))

noncomputable def reading (σ x a : ℝ) := Real.cos (√(σ*x)*a)

theorem cosine_transfer {I : Type} (A B : I → ℝ) (N : ℕ) (g : ℕ → ℝ) (f : ℝ → ℝ)
    (Z ε K : ℝ) (hZ : 0 < Z) (he : ε < 1)
    (hg : StrictMono g) (hf : StrictMono f) (hu : 0 < g 0) (hv : 0 < f (g 0))
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T)
    (hb : ∀ i : Fin N, ((∫ y in g i.val..g (i.val+1), intensity y) <
      ∫ x in f (g i.val)..f (g (i.val+1)), intensity x) ∧
      ∀ z ∈ Set.Icc (g i.val) (g (i.val+1)), ∀ y ∈ Set.Icc (g i.val) (g (i.val+1)),
        ∀ k, |f z*(A k^2/2)-y*(B k^2/2)| ≤ ε) :
    ∀ᶠ T in atTop, ∀ i : Fin N,
      squareMass Z T (g i.val) (g (i.val+1)) <
        squareMass Z T (f (g i.val)) (f (g (i.val+1))) ∧
      ∀ z ∈ Set.Icc (g i.val) (g (i.val+1)), ∀ y ∈ Set.Icc (g i.val) (g (i.val+1)),
        ∀ k, |reading (σ T) y (Q T k) - reading (σ T) (f z) (P T k)| < σ T := by
  let R := max (f (g N)) (g N)
  let E := fun T x y k => (reading (σ T) y (Q T k) - reading (σ T) x (P T k))/σ T
  have aux := uniform_phase atTop σ η K R ε he hs hn hp
  have h := clock_transfer (fun k => A k^2/2) (fun k => B k^2/2)
    N g f Z ε hZ he hg hf hu hv E hb
  suffices herr : ∀ i : Fin N, ∀ᶠ T in atTop,
      ∀ z ∈ Set.Icc (g i.val) (g (i.val+1)), ∀ y ∈ Set.Icc (g i.val) (g (i.val+1)),
        ∀ k, |E T (f z) y k - (f z*(A k^2/2)-y*(B k^2/2))| ≤ (1-ε)/2 by
    filter_upwards [h herr,hp] with T hT hpos
    intro i
    refine ⟨(hT i).1,fun z hz y hy k => ?_⟩
    have ht := (hT i).2 z hz y hy k
    unfold E at ht
    rwa [abs_div,abs_of_pos hpos,div_lt_iff₀ hpos,one_mul] at ht
  intro i
  filter_upwards [aux,hc,hp] with T hT hK hpos
  intro z hz y hy k
  have lo := hg.monotone (Nat.zero_le i.val)
  have hi := hg.monotone (Nat.succ_le_of_lt i.isLt)
  have hx := hv.trans_le (hf.monotone (lo.trans hz.1))
  have hY := hu.trans_le (lo.trans hy.1)
  have hxR : |f z| ≤ R := by
    rw [abs_of_pos hx]
    exact le_max_of_le_left (hf.monotone (hz.2.trans hi))
  have hyR : |y| ≤ R := by
    rw [abs_of_pos hY]
    exact le_max_of_le_right (hy.2.trans hi)
  obtain ⟨a,b,c,d,e,j⟩ := hK k
  unfold E reading
  rw [← mul_div_assoc,← mul_div_assoc]
  exact hT _ _ _ _ _ _ _ _ (by rw [mul_pow,Real.sq_sqrt (by positivity)])
    (by rw [mul_pow,Real.sq_sqrt (by positivity)]) hxR hyR a b c d e j

theorem matched_windows {I : Type} (A B : I → ℝ) (t m : I)
    (r d D τ M u v Z K : ℝ)
    (hd : 0 < d) (hg : d < D) (ht : A t^2/2 = B t^2/2)
    (hm : B m^2/2 ≤ B t^2/2) (hD : B m^2/2-A m^2/2 = D)
    (hb : ∀ k, |A k^2/2-B k^2/2| ≤ D) (hr : ∀ k, |r*(A k^2/2)-B k^2/2| ≤ d)
    (hM : ∀ k, |B k^2/2| ≤ M) (hτ : 0 < τ) (hτ' : τ < 1)
    (hu : τ ≤ D*u) (hv : d*v ≤ τ) (huv : u < v) (hZ : 0 < Z)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T) :
    let f := fun z : ℝ => (r*D-d)/(D-d)*z-τ*(r-1)/(D-d)
    ∃ N : ℕ, ∃ g : ℕ → ℝ, 0 < N ∧ StrictMono g ∧ StrictMono f ∧
      g 0 = u ∧ g N = v ∧ u ≤ f u ∧
      ∀ᶠ T in atTop, ∀ i : Fin N,
        squareMass Z T (g i.val) (g (i.val+1)) <
          squareMass Z T (f (g i.val)) (f (g (i.val+1))) ∧
        ∀ z ∈ Set.Icc (g i.val) (g (i.val+1)), ∀ y ∈ Set.Icc (g i.val) (g (i.val+1)),
          ∀ k, |reading (σ T) y (Q T k) - reading (σ T) (f z) (P T k)| < σ T := by
  let X := fun k => A k^2/2
  let Y := fun k => B k^2/2
  have ha : 0 ≤ X m := by unfold X; positivity
  obtain ⟨N,g,ε,hN,he,hg',hf,h0,hv',hbox⟩ :=
    partition_match X Y t m r d D τ M u v hd hg ha ht hm hD hb hr hM hτ hτ' hu hv huv
  have h₁ : 1 < r := by
    by_contra! h
    have h₂ := mul_le_mul_of_nonneg_right h ha
    unfold X at h₂
    linarith [(abs_le.mp (hr m)).1]
  have h₂ := (slack_chord X Y r d D τ u h₁ hg hτ hu
    ((mul_le_mul_of_nonneg_left huv.le hd.le).trans hv) hb hr).1
  have h₃ : 0 < u := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (hd.trans hg).le h]
  refine ⟨N,g,hN,hg',hf,h0,hv',h₂,?_⟩
  exact cosine_transfer A B N g _ Z ε K hZ he hg' hf (by rwa [h0])
    (by rw [h0]; exact h₃.trans_le h₂) σ η P Q hs hn hp hc (fun i => hbox i.val i.isLt)

open D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness

noncomputable def atom (z : ℂ) := (Zeta23.zetaZeroConfig.mult z : ℝ)/(1/4+z.im^2)

theorem window_flow (Z T u v a b : ℝ) (hZ : 0 < Z) (ht : 1 < T)
    (h : squareMass Z T u v < squareMass Z T a b) :
    let S := points (√u*T) (√v*T)
    let D := points (√a*T) (√b*T)
    ∃ w : ℂ → ℂ → ℝ, (∀ x y, 0 ≤ w x y) ∧
      (∀ x ∈ S, ∑ y ∈ D, w x y = atom x) ∧
      (∀ y ∈ D, ∑ x ∈ S, w x y ≤ atom y) := by
  let S := points (√u*T) (√v*T)
  let D := points (√a*T) (√b*T)
  have ha (x : ℂ) : 0 ≤ atom x := by unfold atom; positivity
  have hl := Real.log_pos (show 1 < T^2 by nlinarith)
  have hp : 0 < T := by linarith
  unfold squareMass at h
  have hsum : ∑ x ∈ S, atom x < ∑ y ∈ D, atom y :=
    (mul_lt_mul_iff_left₀ (show 0 < T/log (T^2) by positivity)).mp
      ((div_lt_div_iff_of_pos_right hZ).mp h)
  have hd : 0 < ∑ y ∈ D, atom y :=
    lt_of_le_of_lt (Finset.sum_nonneg (fun x _ => ha x)) hsum
  refine ⟨fun x y => (atom x / (∑ z ∈ D, atom z))*atom y,
    fun x y => mul_nonneg (div_nonneg (ha x) hd.le) (ha y),?_,?_⟩
  · intro x _
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hd.ne'
  · intro y _
    rw [← Finset.sum_mul]
    apply mul_le_of_le_one_left (ha y)
    simpa only [div_eq_mul_inv,Finset.sum_mul] using
      (div_le_one hd).mpr hsum.le

def Flow (S D : Finset ℂ) (R : ℂ → ℂ → Prop) : Prop :=
  ∃ w : ℂ → ℂ → ℝ, (∀ x y, 0 ≤ w x y) ∧
    (∀ x ∈ S, ∑ y ∈ D, w x y = atom x) ∧
    (∀ y ∈ D, ∑ x ∈ S, w x y ≤ atom y) ∧
    ∀ x ∈ S, ∀ y ∈ D, 0 < w x y → R x y

theorem in_points (a b : ℝ) (x : ℂ) : x ∈ points a b ↔
    x ∈ Zeta23.zetaZeroConfig.carrier ∧ a < x.im ∧ x.im ≤ b :=
  (Zeta23.zetaZeroConfig.finite_window a b).mem_toFinset

theorem join_flow {a b c u v w : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (huv : u ≤ v) (hvw : v ≤ w) {R : ℂ → ℂ → Prop}
    (h : Flow (points a b) (points u v) R) (k : Flow (points b c) (points v w) R) :
    Flow (points a c) (points u w) R := by
  obtain ⟨p,hp,pr,pc,ps⟩ := h
  obtain ⟨q,hq,qr,qc,qs⟩ := k
  let W := fun x y : ℂ => if x.im ≤ b then (if y.im ≤ v then p x y else 0)
    else (if y.im ≤ v then 0 else q x y)
  have lp (x : ℂ) (hx : x.im ≤ b) :
      (∑ y ∈ points u w, W x y) = ∑ y ∈ points u v, p x y := by
    rw [split_sum u v w huv hvw]
    have hz : (∑ y ∈ points v w, W x y) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      simp [W,hx,not_le.mpr ((in_points _ _ _).mp hy).2.1]
    rw [hz,add_zero]
    exact Finset.sum_congr rfl fun y hy => by simp [W,hx,((in_points _ _ _).mp hy).2.2]
  have lq (x : ℂ) (hx : b < x.im) :
      (∑ y ∈ points u w, W x y) = ∑ y ∈ points v w, q x y := by
    rw [split_sum u v w huv hvw]
    have hz : (∑ y ∈ points u v, W x y) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      simp [W,not_le.mpr hx,((in_points _ _ _).mp hy).2.2]
    rw [hz,zero_add]
    exact Finset.sum_congr rfl fun y hy => by
      simp [W,not_le.mpr hx,not_le.mpr ((in_points _ _ _).mp hy).2.1]
  refine ⟨W,?_,?_,?_,?_⟩
  · intro x y
    unfold W
    split_ifs <;> first | exact hp _ _ | exact hq _ _ | exact le_rfl
  · intro x hx
    obtain ⟨h₀,h₁,h₂⟩ := (in_points _ _ _).mp hx
    rcases le_or_gt x.im b with hl|hr
    · exact (lp x hl).trans (pr x ((in_points _ _ _).mpr ⟨h₀,h₁,hl⟩))
    · exact (lq x hr).trans (qr x ((in_points _ _ _).mpr ⟨h₀,hr,h₂⟩))
  · intro y hy
    obtain ⟨h₀,h₁,h₂⟩ := (in_points _ _ _).mp hy
    rw [split_sum a b c hab hbc]
    rcases le_or_gt y.im v with hl|hr
    · have hz : (∑ x ∈ points b c, W x y) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp [W,hl,not_le.mpr ((in_points _ _ _).mp hx).2.1]
      rw [hz,add_zero]
      apply le_trans _ (pc y ((in_points _ _ _).mpr ⟨h₀,h₁,hl⟩))
      exact le_of_eq (Finset.sum_congr rfl fun x hx => by simp [W,hl,((in_points _ _ _).mp hx).2.2])
    · have hz : (∑ x ∈ points a b, W x y) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp [W,not_le.mpr hr,((in_points _ _ _).mp hx).2.2]
      rw [hz,zero_add]
      apply le_trans _ (qc y ((in_points _ _ _).mpr ⟨h₀,hr,h₂⟩))
      exact le_of_eq (Finset.sum_congr rfl fun x hx => by
        simp [W,not_le.mpr hr,not_le.mpr ((in_points _ _ _).mp hx).2.1])
  · intro x hx y hy hxy
    obtain ⟨h₀,h₁,h₂⟩ := (in_points _ _ _).mp hx
    obtain ⟨k₀,k₁,k₂⟩ := (in_points _ _ _).mp hy
    unfold W at hxy
    split_ifs at hxy with hx' hy' hy'
    · exact ps x ((in_points _ _ _).mpr ⟨h₀,h₁,hx'⟩) y ((in_points _ _ _).mpr ⟨k₀,k₁,hy'⟩) hxy
    · exact (lt_irrefl _ hxy).elim
    · exact (lt_irrefl _ hxy).elim
    · exact qs x ((in_points _ _ _).mpr ⟨h₀,lt_of_not_ge hx',h₂⟩)
        y ((in_points _ _ _).mpr ⟨k₀,lt_of_not_ge hy',k₂⟩) hxy

#print axioms join_flow
theorem partition_flow (Z T : ℝ) (hZ : 0 < Z) (ht : 1 < T)
    (g f : ℕ → ℝ) (hg : Monotone g) (hf : Monotone f) (N : ℕ)
    (R : ℂ → ℂ → Prop)
    (h : ∀ i < N, squareMass Z T (g i) (g (i+1)) < squareMass Z T (f i) (f (i+1)) ∧
      ∀ x ∈ points (√(g i)*T) (√(g (i+1))*T),
      ∀ y ∈ points (√(f i)*T) (√(f (i+1))*T), R x y) :
    Flow (points (√(g 0)*T) (√(g N)*T)) (points (√(f 0)*T) (√(f N)*T)) R := by
  have hm (a : ℕ → ℝ) (ha : Monotone a) : Monotone (fun n => √(a n)*T) :=
    fun _ _ hij => mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (ha hij)) (by linarith)
  induction N with
  | zero =>
    have he (a : ℝ) : points a a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,l,r⟩ := (in_points _ _ _).mp hx
      exact l.not_ge r
    rw [he,he]
    exact ⟨fun _ _ => 0,fun _ _ => le_rfl,by simp,by simp,by simp⟩
  | succ n ih =>
    apply join_flow (hm g hg (Nat.zero_le n)) (hm g hg (Nat.le_succ n))
      (hm f hf (Nat.zero_le n)) (hm f hf (Nat.le_succ n))
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
    obtain ⟨hcap,hrel⟩ := h n (Nat.lt_succ_self n)
    obtain ⟨w,hw,hr,hc⟩ := window_flow _ _ _ _ _ _ hZ ht hcap
    exact ⟨w,hw,hr,hc,fun x hx y hy _ => hrel x hx y hy⟩

#print axioms partition_flow
theorem square_coord {u v T : ℝ} (hu : 0 ≤ u) (ht : 0 < T) {z : ℂ}
    (hz : z ∈ points (√u*T) (√v*T)) :
    (z.im/T)^2 ∈ Set.Icc u v := by
  obtain ⟨_,hl,hr⟩ := (in_points _ _ _).mp hz
  have h₁ := (lt_div_iff₀ ht).mpr hl
  have h₂ := (div_le_iff₀ ht).mpr hr
  have hv : 0 ≤ v := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h.le] at h₂
    exact (Real.sqrt_nonneg u).not_gt (h₁.trans_le h₂)
  constructor
  · simpa only [Real.sq_sqrt hu] using pow_le_pow_left₀ (Real.sqrt_nonneg u) h₁.le 2
  · simpa only [Real.sq_sqrt hv] using
      pow_le_pow_left₀ ((Real.sqrt_nonneg u).trans h₁.le) h₂ 2

theorem readout_flow {I : Type} (Z T σ : ℝ) (hZ : 0 < Z) (ht : 1 < T)
    (g : ℕ → ℝ) (f : ℝ → ℝ) (hg : StrictMono g) (hf : StrictMono f)
    (hc : Continuous f) (hu : 0 < g 0) (hv : 0 < f (g 0))
    (N : ℕ) (P Q : I → ℝ)
    (h : ∀ i : Fin N,
      squareMass Z T (g i.val) (g (i.val+1)) <
        squareMass Z T (f (g i.val)) (f (g (i.val+1))) ∧
      ∀ z ∈ Set.Icc (g i.val) (g (i.val+1)), ∀ y ∈ Set.Icc (g i.val) (g (i.val+1)),
        ∀ k, |reading σ y (Q k) - reading σ (f z) (P k)| < σ) :
    Flow (points (√(g 0)*T) (√(g N)*T)) (points (√(f (g 0))*T) (√(f (g N))*T))
      (fun x y => ∀ k, |reading σ ((x.im/T)^2) (Q k) - reading σ ((y.im/T)^2) (P k)| < σ) := by
  apply partition_flow Z T hZ ht g (f ∘ g) hg.monotone (hf.monotone.comp hg.monotone) N
  intro i hi
  obtain ⟨hcap,hr⟩ := h ⟨i,hi⟩
  refine ⟨hcap,?_⟩
  intro x hx y hy k
  have hp : 0 < T := by linarith
  have h₁ := hg.monotone (Nat.zero_le i)
  have hy' := square_coord (hv.le.trans (hf.monotone h₁)) hp hy
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (hg.monotone (Nat.le_succ i)) hc.continuousOn hy'
  change |reading σ ((x.im/T)^2) (Q k) - reading σ ((y.im/T)^2) (P k)| < σ
  rw [← he]
  exact hr z hz _ (square_coord (hu.le.trans h₁) hp hx) k

#print axioms readout_flow
theorem diagonal_flow (S : Finset ℂ) (R : ℂ → ℂ → Prop)
    (h : ∀ x ∈ S, R x x) : Flow S S R := by
  classical
  refine ⟨fun x y => if x = y then atom x else 0,?_,?_,?_,?_⟩
  · intro x y
    dsimp only [atom]
    split <;> positivity
  · intro x hx
    simp [hx]
  · intro y hy
    simp [hy]
  · intro x hx y _ hp
    dsimp only at hp
    split at hp
    · subst y
      exact h x hx
    · exact (lt_irrefl _ hp).elim

def closeReadings {I : Type} (T σ : ℝ) (P Q : I → ℝ) (x y : ℂ) :=
  ∀ k, |reading σ ((x.im/T)^2) (Q k) - reading σ ((y.im/T)^2) (P k)| < σ

theorem low_flow {I : Type} (A B : I → ℝ) (u D K : ℝ)
    (hb : ∀ k, |A k^2/2-B k^2/2| ≤ D) (hu : 0 < u) (hd : u*D < 1)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T) :
    ∀ᶠ T in atTop, Flow (points 0 (√u*T)) (points 0 (√u*T))
      (closeReadings T (σ T) (P T) (Q T)) := by
  filter_upwards [uniform_phase atTop σ η K u (u*D) hd hs hn hp,hp,hc,
    eventually_gt_atTop (0:ℝ)] with T h hσ hK ht
  apply diagonal_flow
  intro x hx k
  let z := (x.im/T)^2
  have hz : z ∈ Set.Icc (0:ℝ) u := square_coord le_rfl ht (by simpa using hx)
  have hr : |z| ≤ u := by rw [abs_of_nonneg hz.1]; exact hz.2
  obtain ⟨a,b,c,d,e,j⟩ := hK k
  have he (w : ℝ) : (√(σ T*z)*w)^2 = σ T*z*w^2 := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hσ.le hz.1)]
  have err := h _ _ _ _ _ _ _ _ (he (P T k)) (he (Q T k)) hr hr a b c d e j
  have hi : |z*A k^2/2-z*B k^2/2| ≤ u*D := by
    rw [mul_div_assoc,mul_div_assoc,← mul_sub,abs_mul]
    exact mul_le_mul hr (hb k) (abs_nonneg _) hu.le
  unfold reading
  rw [← div_lt_one hσ,← abs_of_pos hσ,← abs_div,abs_of_pos hσ]
  obtain ⟨l,r⟩ := abs_le.mp err
  obtain ⟨p,q⟩ := abs_le.mp hi
  unfold z at *
  rw [abs_lt]
  constructor <;> linarith only [l,r,p,q,hd]

#print axioms low_flow
theorem full_flow {I : Type} (A B : I → ℝ) (t m : I)
    (r d D τ M u v Z K : ℝ)
    (hd : 0 < d) (hg : d < D) (ht : A t^2/2 = B t^2/2)
    (hm : B m^2/2 ≤ B t^2/2) (hD : B m^2/2-A m^2/2 = D)
    (hb : ∀ k, |A k^2/2-B k^2/2| ≤ D) (hr : ∀ k, |r*(A k^2/2)-B k^2/2| ≤ d)
    (hM : ∀ k, |B k^2/2| ≤ M) (hτ : 0 < τ) (hτ' : τ < 1)
    (hu : τ = D*u) (hv : d*v ≤ τ) (huv : u < v) (hZ : 0 < Z)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T) :
    let f := fun z : ℝ => (r*D-d)/(D-d)*z-τ*(r-1)/(D-d)
    ∀ᶠ T in atTop, Flow (points 0 (√v*T)) (points 0 (√(f v)*T))
      (closeReadings T (σ T) (P T) (Q T)) := by
  let f := fun z : ℝ => (r*D-d)/(D-d)*z-τ*(r-1)/(D-d)
  obtain ⟨N,g,_,hmono,hf,h₀,hN,_,hwin⟩ :=
    matched_windows A B t m r d D τ M u v Z K hd hg ht hm hD hb hr hM hτ hτ'
      hu.le hv huv hZ σ η P Q hs hn hp hc
  have hpos : 0 < u := pos_of_mul_pos_right (hτ.trans_eq hu) (hd.trans hg).le
  have hfix : f u = u := by
    unfold f
    rw [hu]
    have h := sub_pos.mpr hg
    field_simp
    ring
  have hlow := low_flow A B u D K hb hpos (by rw [mul_comm,← hu]; exact hτ') σ η P Q hs hn hp hc
  filter_upwards [hlow,hwin,eventually_gt_atTop (1:ℝ)] with T hlo hhi hT
  have hT' : 0 < T := by linarith
  have hu₀ : 0 < g 0 := by rwa [h₀]
  have hf₀ : 0 < f (g 0) := by rwa [h₀,hfix]
  have high := readout_flow Z T (σ T) hZ hT g f hmono hf (by unfold f; fun_prop)
    hu₀ hf₀ N (P T) (Q T) hhi
  rw [h₀,hN,hfix] at high
  exact join_flow (by positivity) (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt huv.le) hT'.le)
    (by positivity) (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (hfix.symm.trans_le (hf huv).le)) hT'.le) hlo high

#print axioms full_flow
theorem flow_bound {S D : Finset ℂ} {R : ℂ → ℂ → Prop} (h : Flow S D R)
    (c : ℝ) (p q : ℂ → ℝ) (hq : ∀ y ∈ D, 0 ≤ q y)
    (hr : ∀ x ∈ S, ∀ y ∈ D, R x y → c ≤ p x + q y) :
    (∑ x ∈ S, atom x) * c ≤ (∑ x ∈ S, atom x * p x) + ∑ y ∈ D, atom y * q y := by
  obtain ⟨w,hw,hrow,hcol,hs⟩ := h
  have row (x : ℂ) (hx : x ∈ S) :
      atom x * c ≤ atom x * p x + ∑ y ∈ D, w x y * q y := by
    rw [← hrow x hx,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y hy
    rcases (hw x y).eq_or_lt with he|hp
    · simp [← he]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hr x hx y hy (hs x hx y hy hp)) hp.le
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum row).trans
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := S) (t := D)]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro y hy
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hcol y hy) (hq y hy)

theorem flow_risk {S D : Finset ℂ} {R : ℂ → ℂ → Prop} (h : Flow S D R)
    (p q : ℂ → ℝ) (hq : ∀ y ∈ D, 0 ≤ q y)
    (hr : ∀ x ∈ S, ∀ y ∈ D, R x y → 1 ≤ p x + q y) :
    ∑ x ∈ S, atom x ≤ (∑ x ∈ S, atom x * p x) + ∑ y ∈ D, atom y * q y := by
  simpa using flow_bound h 1 p q hq hr

#print axioms flow_risk
noncomputable def worst {I : Type} (test : (I → ℝ) → ℝ) (σ : ℝ) (a : I → ℝ) :=
  sSup {p | ∃ z : I → ℝ, (∀ k, |z k-a k| ≤ σ/2) ∧ p = test z}

theorem worst_ge {I : Type} (test : (I → ℝ) → ℝ) (ht : ∀ z, test z ≤ 1)
    (σ : ℝ) (a z : I → ℝ) (hz : ∀ k, |z k-a k| ≤ σ/2) :
    test z ≤ worst test σ a := by
  unfold worst
  apply le_csSup _ (show test z ∈ {p | ∃ w : I → ℝ, (∀ k, |w k-a k| ≤ σ/2) ∧ p = test w}
    from ⟨z,hz,rfl⟩)
  refine ⟨1,?_⟩
  rintro _ ⟨w,_,rfl⟩
  exact ht w

noncomputable def traceAt {I : Type} (T σ : ℝ) (A : I → ℝ) (x : ℂ) :=
  fun k => reading σ ((x.im/T)^2) (A k)

theorem randomized_risk {I : Type} {S D : Finset ℂ} (T σ : ℝ) (P Q : I → ℝ)
    (hσ : 0 < σ) (h : Flow S D (closeReadings T σ P Q))
    (test : (I → ℝ) → ℝ) (ht : ∀ z, test z ∈ Set.Icc (0:ℝ) 1) :
    ∑ x ∈ S, atom x ≤
      (∑ x ∈ S, atom x * worst test σ (traceAt T σ Q x)) +
      ∑ y ∈ D, atom y * worst (fun z => 1-test z) σ (traceAt T σ P y) := by
  have hc (z : I → ℝ) : 1-test z ≤ 1 := by linarith [(ht z).1]
  apply flow_risk h
  · intro y _
    let b := traceAt T σ P y
    exact (sub_nonneg.mpr (ht b).2).trans
      (worst_ge _ hc σ b b (fun k => by simp; positivity))
  intro x _ y _ hr
  let a := traceAt T σ Q x
  let b := traceAt T σ P y
  let z := fun k => (a k+b k)/2
  have hm (k : I) : |z k-a k| ≤ σ/2 ∧ |z k-b k| ≤ σ/2 := by
    have hk : |a k-b k| < σ := hr k
    obtain ⟨l,r⟩ := abs_lt.mp hk
    unfold z
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith
  have ha := worst_ge test (fun w => (ht w).2) σ a z (fun k => (hm k).1)
  have hb := worst_ge (fun w => 1-test w) hc σ b z (fun k => (hm k).2)
  exact (show 1 ≤ test z + (1-test z) by linarith).trans (add_le_add ha hb)

#print axioms randomized_risk
theorem tail_exact (U Z : ℝ) (hu : 0 ≤ U)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z) :
    NativeZeroWindow.tail U = Z - mass 0 U := by
  let S := {x | ∃ t : ℝ, U ≤ t ∧ x = mass U t}
  have hbd : BddAbove S := by
    refine ⟨Z - mass 0 U,?_⟩
    rintro _ ⟨t,ht',rfl⟩
    have hm : mass 0 t = mass 0 U + mass U t := split_sum _ _ _ hu ht' _
    have hl : mass 0 t ≤ Z := hz.1 ⟨t,hu.trans ht',rfl⟩
    linarith
  have htot : Z ≤ mass 0 U + NativeZeroWindow.tail U := by
    apply hz.2
    rintro _ ⟨t,ht',rfl⟩
    let v := max U t
    have hv : U ≤ v := le_max_left _ _
    have hm : mass 0 v = mass 0 U + mass U v := split_sum _ _ _ hu hv _
    apply (mass_mono 0 t v ht' (le_max_right _ _)).trans
    rw [hm]
    exact add_le_add le_rfl (le_csSup hbd ⟨v,hv,rfl⟩)
  refine le_antisymm ?_ (by linarith)
  apply csSup_le (show S.Nonempty from ⟨_,U,le_rfl,rfl⟩)
  rintro _ ⟨t,ht',rfl⟩
  have hm : mass 0 t = mass 0 U + mass U t := split_sum _ _ _ hu ht' _
  have hl : mass 0 t ≤ Z := hz.1 ⟨t,hu.trans ht',rfl⟩
  linarith

#print axioms tail_exact
theorem tail_risk {I : Type} (T σ Z U : ℝ) (D : Finset ℂ) (P Q : I → ℝ)
    (hZ : 0 < Z) (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z)
    (hu : 0 ≤ U) (hσ : 0 < σ) (h : Flow (points 0 U) D (closeReadings T σ P Q))
    (test : (I → ℝ) → ℝ) (ht : ∀ z, test z ∈ Set.Icc (0:ℝ) 1) :
    1/2 - ((∑ x ∈ points 0 U, atom x * worst test σ (traceAt T σ Q x)) +
      ∑ y ∈ D, atom y * worst (fun z => 1-test z) σ (traceAt T σ P y))/(2*Z)
      ≤ NativeZeroWindow.tail U / (2*Z) := by
  have htot := tail_exact U Z hu hz
  have hr := randomized_risk T σ P Q hσ h test ht
  change mass 0 U ≤ _ at hr
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
  linarith only [hr,htot]

#print axioms tail_risk
theorem scaled_risk {I : Type} (Z v : ℝ) (hZ : 0 < Z) (hv : 0 < v)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z)
    (σ : ℝ → ℝ) (P Q : ℝ → I → ℝ) (D : ℝ → Finset ℂ)
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hf : ∀ᶠ T in atTop, Flow (points 0 (√v*T)) (D T) (closeReadings T (σ T) (P T) (Q T)))
    (c : ℝ) (hc : 1/(8*π*Z*√v) < c) :
    ∀ᶠ T in atTop, ∀ test : (I → ℝ) → ℝ, (∀ z, test z ∈ Set.Icc (0:ℝ) 1) →
      (1/2 - ((∑ x ∈ points 0 (√v*T), atom x * worst test (σ T) (traceAt T (σ T) (Q T) x)) +
        ∑ y ∈ D T, atom y * worst (fun z => 1-test z) (σ T) (traceAt T (σ T) (P T) y))/(2*Z))
        * (T/log (T^2)) < c := by
  have h := scaled_tail (√v) (2*Z) (by positivity) (by positivity)
  rw [show 4*π*(2*Z)*√v = 8*π*Z*√v by ring] at h
  filter_upwards [hp,hf,(tendsto_order.mp h).2 c hc,eventually_gt_atTop (1:ℝ)]
    with T hσ hF ht hT
  intro test htest
  have ht' : 0 < T := by linarith
  have hl := log_pos (show 1 < T^2 by nlinarith)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (tail_risk T (σ T) Z (√v*T) (D T) (P T) (Q T) hZ hz (by positivity) hσ hF test htest)
    (by positivity)) ht

#print axioms scaled_risk
noncomputable def totalError {I : Type} (T σ : ℝ) (A : I → ℝ) (test : (I → ℝ) → ℝ) :=
  sSup {x | ∃ u : ℝ, 0 ≤ u ∧ x =
    ∑ z ∈ points 0 u, atom z * worst test σ (traceAt T σ A z)}

theorem error_le_total {I : Type} (T σ Z u : ℝ) (A : I → ℝ) (test : (I → ℝ) → ℝ)
    (ht : ∀ z, test z ≤ 1) (hs : 0 < σ) (hu : 0 ≤ u)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z) :
    (∑ z ∈ points 0 u, atom z * worst test σ (traceAt T σ A z)) ≤ totalError T σ A test := by
  unfold totalError
  apply le_csSup _ (by exact ⟨u,hu,rfl⟩)
  refine ⟨Z,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  refine le_trans ?_ (show mass 0 v ≤ Z from hz.1 ⟨v,hv,rfl⟩)
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_of_le_one_right (show 0 ≤ atom z by unfold atom; positivity)
  unfold worst
  apply csSup_le
  · exact ⟨_,traceAt T σ A z,fun k => by simp; positivity,rfl⟩
  · rintro _ ⟨w,_,rfl⟩
    exact ht w

noncomputable def risk {I : Type} (T σ Z : ℝ) (P Q : I → ℝ) (test : (I → ℝ) → ℝ) :=
  (totalError T σ Q test + totalError T σ P (fun z => 1-test z))/(2*Z)

theorem critical_window (d Z c : ℝ) (hd : 0 < d) (hz : 0 < Z)
    (hc : √d/(8*π*Z) < c) : ∃ v : ℝ, 0 < v ∧ v*d < 1 ∧ 1/(8*π*Z*√v) < c := by
  have h : 0 < 1/d := by positivity
  have he : 1/(8*π*Z*√(1/d)) < c := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    convert hc using 1
    field_simp
  have ht : ContinuousAt (fun v : ℝ => 1/(8*π*Z*√v)) (1/d) :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id.sqrt) (by positivity)
  have hleft : ∀ᶠ v in 𝓝[<] (1/d), v < 1/d := self_mem_nhdsWithin
  have hnear : ∀ᶠ v in 𝓝 (1/d), 0 < v ∧ 1/(8*π*Z*√v) < c :=
    (eventually_gt_nhds h).and (ht.eventually (gt_mem_nhds he))
  obtain ⟨v,hv,hp,hl⟩ := (hleft.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨v,hp,(lt_div_iff₀ hd).mp hv,hl⟩

#print axioms critical_window
#print axioms error_le_total
theorem subcritical_flow {I : Type} (A B : I → ℝ) (t m : I)
    (r d D M Z K : ℝ)
    (hd : 0 < d) (hg : d ≤ D) (ht : A t^2/2 = B t^2/2)
    (hm : B m^2/2 ≤ B t^2/2) (hD : B m^2/2-A m^2/2 = D)
    (hb : ∀ k, |A k^2/2-B k^2/2| ≤ D) (hr : ∀ k, |r*(A k^2/2)-B k^2/2| ≤ d)
    (hM : ∀ k, |B k^2/2| ≤ M) (hZ : 0 < Z)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T)
    (v : ℝ) (hv : 0 < v) (hvd : v*d < 1) :
    ∃ w : ℝ, ∀ᶠ T in atTop, Flow (points 0 (√v*T)) (points 0 (√w*T))
    (closeReadings T (σ T) (P T) (Q T)) := by
  rcases hg.eq_or_lt with he | hg'
  · exact ⟨v,low_flow A B v D K hb hv (by rwa [← he]) σ η P Q hs hn hp hc⟩
  have hpos := hd.trans hg'
  refine ⟨(r*D-d)/(D-d)*v-v*d*(r-1)/(D-d),?_⟩
  exact full_flow A B t m r d D (v*d) M (v*d/D) v Z K hd hg' ht hm hD hb hr hM
    (by positivity) hvd (by field_simp) (by rw [mul_comm])
    ((div_lt_iff₀ hpos).mpr (mul_lt_mul_of_pos_left hg' hv)) hZ σ η P Q hs hn hp hc

theorem critical_risk {I : Type} (A B : I → ℝ) (t m : I)
    (r d D M Z K : ℝ)
    (hd : 0 < d) (hg : d ≤ D) (ht : A t^2/2 = B t^2/2)
    (hm : B m^2/2 ≤ B t^2/2) (hD : B m^2/2-A m^2/2 = D)
    (hb : ∀ k, |A k^2/2-B k^2/2| ≤ D) (hr : ∀ k, |r*(A k^2/2)-B k^2/2| ≤ d)
    (hM : ∀ k, |B k^2/2| ≤ M) (hZ : 0 < Z)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T) 
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z)
    (c : ℝ) (hcrit : √d/(8*π*Z) < c) :
    ∀ᶠ T in atTop, ∀ test : (I → ℝ) → ℝ, (∀ z, test z ∈ Set.Icc (0:ℝ) 1) →
      (1/2 - risk T (σ T) Z (P T) (Q T) test) * (T/log (T^2)) < c := by
  obtain ⟨v,hv,hvd,hv'⟩ := critical_window d Z c hd hZ hcrit
  have hex := subcritical_flow A B t m r d D M Z K hd hg ht hm hD hb hr hM hZ σ η P Q hs hn hp hc v hv hvd
  obtain ⟨w,hw⟩ := hex
  filter_upwards [scaled_risk Z v hZ hv hz σ P Q (fun T => points 0 (√w*T)) hp hw c hv',
    hp,eventually_gt_atTop (1:ℝ)] with T h hσ hT
  intro test htest
  have hT' : 0 < T := by linarith
  have hl := log_pos (show 1 < T^2 by nlinarith)
  refine lt_of_le_of_lt ?_ (h test htest)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sub_le_sub_left
  unfold risk
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (error_le_total T (σ T) Z (√v*T) (Q T) test
    (fun z => (htest z).2) hσ (by positivity) hz)
    (error_le_total T (σ T) Z (√w*T) (P T) (fun z => 1-test z)
      (fun z => sub_le_self _ (htest z).1) hσ (by positivity) hz)

#print axioms critical_risk
theorem saved_window {I : Type} (T σ Z u v : ℝ) (A : I → ℝ) (test : (I → ℝ) → ℝ)
    (ht : ∀ z, test z ∈ Set.Icc (0:ℝ) 1) (hs : 0 < σ) (hu : 0 ≤ u) (hv : u ≤ v)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z)
    (hok : ∀ x ∈ points u v, ∀ z : I → ℝ,
      (∀ k, |z k-traceAt T σ A x k| ≤ σ/2) → test z = 0) :
    totalError T σ A test ≤ Z - mass u v := by
  let f := fun x => atom x * worst test σ (traceAt T σ A x)
  have ha (x : ℂ) : 0 ≤ atom x := by unfold atom; positivity
  have hb (a b : ℝ) : (∑ x ∈ points a b, f x) ≤ mass a b := by
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_of_le_one_right (ha x)
    unfold worst
    apply csSup_le
    · exact ⟨_,traceAt T σ A x,fun k => by simp; positivity,rfl⟩
    · rintro _ ⟨w,_,rfl⟩
      exact (ht w).2
  have he : (∑ x ∈ points u v, f x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    apply mul_nonpos_of_nonneg_of_nonpos (ha x)
    unfold worst
    apply csSup_le
    · exact ⟨_,traceAt T σ A x,fun k => by simp; positivity,rfl⟩
    · rintro _ ⟨w,hw,rfl⟩
      exact (hok x hx w hw).le
  unfold totalError
  apply csSup_le
  · exact ⟨_,0,le_rfl,rfl⟩
  rintro _ ⟨t,ht',rfl⟩
  let b := max t v
  have htb : t ≤ b := le_max_left _ _
  have hvb : v ≤ b := le_max_right _ _
  have hm : mass 0 b ≤ Z := hz.1 ⟨b,ht'.trans htb,rfl⟩
  unfold mass at hm
  rw [split_sum 0 u b hu (hv.trans hvb),split_sum u v b hv hvb] at hm
  change mass 0 u + (mass u v + mass v b) ≤ Z at hm
  refine le_trans (b := ∑ x ∈ points 0 b, f x) ?_ ?_
  · rw [split_sum 0 t b ht' htb f]
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg (ha x)
    exact (ht _).1.trans (worst_ge test (fun w => (ht w).2) σ _ (traceAt T σ A x)
      (fun k => by simp; positivity))
  · rw [split_sum 0 u b hu (hv.trans hvb),split_sum u v b hv hvb]
    linarith [hb 0 u,hb v b]

#print axioms saved_window
theorem separated_test {I : Type} (T σ Z u v : ℝ) (P Q : I → ℝ)
    (hs : 0 < σ) (hZ : 0 < Z) (hu : 0 ≤ u) (hv : u ≤ v)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z)
    (hsep : ∀ x ∈ points u v, ∀ y ∈ points 0 v, ∃ k,
      σ < |traceAt T σ Q x k-traceAt T σ P y k|) :
    ∃ test : (I → ℝ) → ℝ, (∀ z, test z = 0 ∨ test z = 1) ∧
      (mass u v - (Z - mass 0 v))/(2*Z) ≤ 1/2 - risk T σ Z P Q test := by
  classical
  let fits := fun z : I → ℝ => ∃ y ∈ points 0 v, ∀ k, |z k-traceAt T σ P y k| ≤ σ/2
  let test := fun z => if fits z then (1:ℝ) else 0
  have ht (z) : test z = 0 ∨ test z = 1 := by unfold test; split <;> simp
  have hb (z) : test z ∈ Set.Icc (0:ℝ) 1 := by
    rcases ht z with h | h <;> simp [h]
  refine ⟨test,ht,?_⟩
  have hq := saved_window T σ Z u v Q test hb hs hu hv hz (by
    intro x hx z hzx
    apply ite_eq_right
    rintro ⟨y,hy,hzy⟩
    obtain ⟨k,hk⟩ := hsep x hx y hy
    rw [lt_abs] at hk
    have h₁ := abs_le.mp (hzx k)
    have h₂ := abs_le.mp (hzy k)
    rcases hk with h | h <;> linarith)
  have hp := saved_window T σ Z 0 v P (fun z => 1-test z)
    (fun z => ⟨sub_nonneg.mpr (hb z).2,sub_le_self _ (hb z).1⟩) hs le_rfl (hu.trans hv) hz
    (by
      intro y hy z hzy
      have h : test z = 1 := ite_eq_left (show fits z from ⟨y,hy,hzy⟩)
      rw [h,sub_self])
  unfold risk
  apply le_sub_iff_add_le.mpr
  rw [← add_div,div_le_iff₀ (by positivity)]
  linarith

#print axioms separated_test
theorem pair_separation {I : Type} (A B : I → ℝ) (i j : I) (r d K u v : ℝ)
    (hi : r*(A i^2/2)-B i^2/2 = d) (hj : r*(A j^2/2)-B j^2/2 = -d)
    (hd : 0 < d) (hu : 0 < u) (hg : 1 < u*d)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T) :
    ∀ᶠ T in atTop, ∀ x ∈ points (√u*T) (√v*T), ∀ y ∈ points 0 (√v*T),
      ∃ k, (k = i ∨ k = j) ∧ σ T < |traceAt T (σ T) (Q T) x k-traceAt T (σ T) (P T) y k| := by
  filter_upwards [uniform_phase atTop σ η K v (2-u*d) (by linarith) hs hn hp,
    hp,hc,eventually_gt_atTop (0:ℝ)] with T h hσ hK ht
  intro x hx y hy
  let s := (y.im/T)^2
  let t := (x.im/T)^2
  have hY : s ∈ Set.Icc (0:ℝ) v := square_coord le_rfl ht (by simpa using hy)
  have hX : t ∈ Set.Icc u v := square_coord hu.le ht hx
  have ht' := hu.le.trans hX.1
  have hb (k : I) :
      |(traceAt T (σ T) (Q T) x k-traceAt T (σ T) (P T) y k)/σ T -
        (s*A k^2/2-t*B k^2/2)| ≤ (1-(2-u*d))/2 := by
    obtain ⟨a,b,c,e,f,g⟩ := hK k
    exact h (√(σ T*s)*P T k) (√(σ T*t)*Q T k) s t _ _ _ _
      (by rw [mul_pow,Real.sq_sqrt (mul_nonneg hσ.le hY.1)])
      (by rw [mul_pow,Real.sq_sqrt (mul_nonneg hσ.le ht')])
      (by rw [abs_of_nonneg hY.1]; exact hY.2)
      (by rw [abs_of_nonneg ht']; exact hX.2) a b c e f g
  have hd' := mul_le_mul_of_nonneg_right hX.1 hd.le
  rcases le_total (t*r) s with hh | hh
  · refine ⟨i,Or.inl rfl,lt_of_lt_of_le ?_ (le_abs_self _)⟩
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (A i))
    apply (one_lt_div hσ).mp
    linarith only [(abs_le.mp (hb i)).1,hh',congrArg (t * ·) hi,hd',hg]
  · refine ⟨j,Or.inr rfl,lt_of_lt_of_le ?_ (neg_le_abs _)⟩
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (A j))
    apply (one_lt_div hσ).mp
    rw [neg_div]
    linarith only [(abs_le.mp (hb j)).2,hh',congrArg (t * ·) hj,hd',hg]

#print axioms pair_separation
theorem two_reading_test {I : Type} (A B : I → ℝ) (i j : I) (r d K u v : ℝ)
    (hi : r*(A i^2/2)-B i^2/2 = d) (hj : r*(A j^2/2)-B j^2/2 = -d)
    (hd : 0 < d) (hu : 0 < u) (hg : 1 < u*d)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T)
    (Z : ℝ) (hZ : 0 < Z) (hv : u ≤ v)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z) :
    let pick : Bool → I := fun b => if b then i else j
    ∀ᶠ T in atTop, ∃ test : (Bool → ℝ) → ℝ, (∀ z, test z = 0 ∨ test z = 1) ∧
      (mass (√u*T) (√v*T) - (Z - mass 0 (√v*T)))/(2*Z) ≤
        1/2 - risk T (σ T) Z (P T ∘ pick) (Q T ∘ pick) test := by
  intro pick
  filter_upwards [pair_separation A B i j r d K u v hi hj hd hu hg σ η P Q hs hn hp hc,
    hp,eventually_gt_atTop (0:ℝ)] with T h hσ ht
  apply separated_test T (σ T) Z (√u*T) (√v*T) (P T ∘ pick) (Q T ∘ pick) hσ hZ
    (by positivity) (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv) ht.le) hz
  intro x hx y hy
  obtain ⟨k,hk,hl⟩ := h x hx y hy
  rcases hk with rfl | rfl
  · exact ⟨true,hl⟩
  · exact ⟨false,hl⟩

#print axioms two_reading_test
theorem lower_windows (d Z c : ℝ) (hd : 0 < d) (hZ : 0 < Z)
    (hc : c < √d/(8*π*Z)) :
    ∃ u v : ℝ, 0 < u ∧ 1 < u*d ∧ u ≤ v ∧
      c < 1/(4*π*(2*Z)*√u) - 1/(4*π*Z*√v) := by
  have h : 0 < 1/d := by positivity
  have he : c < 1/(4*π*(2*Z)*√(1/d)) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    convert hc using 1
    field_simp
    ring
  have ht : ContinuousAt (fun v : ℝ => 1/(4*π*(2*Z)*√v)) (1/d) :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id.sqrt) (by positivity)
  have hr : ∀ᶠ u in 𝓝[>] (1/d), 1/d < u := self_mem_nhdsWithin
  obtain ⟨u,hu,hc'⟩ := (hr.and ((ht.eventually (lt_mem_nhds he)).filter_mono
    nhdsWithin_le_nhds)).exists
  have hu' := h.trans hu
  have hb : Tendsto (fun b : ℝ => 1/(4*π*Z*b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
  obtain ⟨b,hb',hle⟩ := ((eventually_gt_atTop (√u)).and
    ((tendsto_order.mp hb).2 _ (sub_pos.mpr hc'))).exists
  have bp := (Real.sqrt_nonneg u).trans hb'.le
  refine ⟨u,b^2,hu',(div_lt_iff₀ hd).mp hu,?_,?_⟩
  · exact (Real.sq_sqrt hu'.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg u) hb'.le 2)
  · rw [Real.sqrt_sq bp]
    linarith

#print axioms lower_windows
theorem critical_two_readings {I : Type} (A B : I → ℝ) (i j : I) (r d K : ℝ)
    (hi : r*(A i^2/2)-B i^2/2 = d) (hj : r*(A j^2/2)-B j^2/2 = -d)
    (hd : 0 < d)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T)
    (Z : ℝ) (hZ : 0 < Z)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z)
    (c : ℝ) (hcrit : c < √d/(8*π*Z)) :
    let pick : Bool → I := fun b => if b then i else j
    ∀ᶠ T in atTop, ∃ test : (Bool → ℝ) → ℝ, (∀ z, test z = 0 ∨ test z = 1) ∧
      c < (1/2 - risk T (σ T) Z (P T ∘ pick) (Q T ∘ pick) test) * (T/log (T^2)) := by
  intro pick
  obtain ⟨u,v,hu,hg,hv,hl⟩ := lower_windows d Z c hd hZ hcrit
  have hv' := hu.trans_le hv
  have hlim := (scaled_tail (√u) (2*Z) (by positivity) (by positivity)).sub
    (scaled_tail (√v) Z (by positivity) hZ)
  filter_upwards [two_reading_test A B i j r d K u v hi hj hd hu hg σ η P Q hs hn hp hc Z hZ hv hz,
    (tendsto_order.mp hlim).1 c hl,eventually_gt_atTop (1:ℝ)] with T h hlow hT
  obtain ⟨test,hb,he⟩ := h
  have ht : 0 < T := by linarith
  have hlog := log_pos (show 1 < T^2 by nlinarith)
  refine ⟨test,hb,lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right he (by positivity))⟩
  have hm : mass 0 (√v*T) = mass 0 (√u*T) + mass (√u*T) (√v*T) :=
    split_sum _ _ _ (by positivity) (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv) ht.le) _
  rw [tail_exact _ Z (by positivity) hz,tail_exact _ Z (by positivity) hz] at hlow
  convert hlow using 1
  rw [hm]
  ring

#print axioms critical_two_readings
theorem restrict_error {I J : Type} (pick : J → I) (T σ Z : ℝ) (A : I → ℝ)
    (test : (J → ℝ) → ℝ) (ht : ∀ z, test z ≤ 1) (hs : 0 < σ)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z) :
    totalError T σ A (fun z => test (z ∘ pick)) ≤ totalError T σ (A ∘ pick) test := by
  unfold totalError at *
  apply csSup_le
  · exact ⟨_,0,le_rfl,rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  refine le_trans ?_ (error_le_total T σ Z u (A ∘ pick) test ht hs hu hz)
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ atom x by unfold atom; positivity)
  unfold worst
  apply csSup_le
  · exact ⟨_,traceAt T σ A x,fun k => by simp; positivity,rfl⟩
  · rintro _ ⟨z,hz',rfl⟩
    exact worst_ge test ht σ _ (z ∘ pick) (fun k => hz' (pick k))

theorem sup_limit (S : ℝ → Set ℝ) (L : ℝ)
    (lo : ∀ c < L, ∀ᶠ T in atTop, ∃ x ∈ S T, c < x)
    (hi : ∀ c > L, ∀ᶠ T in atTop, ∀ x ∈ S T, x < c) :
    Tendsto (fun T => sSup (S T)) atTop (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [lo c hc,hi (L+1) (by linarith)] with T h g
    obtain ⟨x,hx,hcx⟩ := h
    exact hcx.trans_le (le_csSup ⟨L+1,fun y hy => (g y hy).le⟩ hx)
  · intro c hc
    obtain ⟨b,hb,hbc⟩ := exists_between hc
    filter_upwards [lo (L-1) (by linarith),hi b hb] with T h g
    obtain ⟨x,hx,_⟩ := h
    exact lt_of_le_of_lt (csSup_le ⟨x,hx⟩ (fun y hy => (g y hy).le)) hbc

#print axioms restrict_error
#print axioms sup_limit
noncomputable def scores {I : Type} (T σ Z : ℝ) (P Q : I → ℝ) : Set ℝ :=
  {x | ∃ test : (I → ℝ) → ℝ, (∀ z, test z ∈ Set.Icc (0:ℝ) 1) ∧
    x = (1/2 - risk T σ Z P Q test) * (T/log (T^2))}

theorem lift_score {I J : Type} (pick : J → I) (P Q : I → ℝ) (T σ Z : ℝ)
    (ht : 1 < T) (hs : 0 < σ) (hZ : 0 < Z)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z)
    (x : ℝ) (hx : x ∈ scores T σ Z (P ∘ pick) (Q ∘ pick)) :
    ∃ y ∈ scores T σ Z P Q, x ≤ y := by
  obtain ⟨test,hb,rfl⟩ := hx
  have hp : 0 < T := by linarith
  have hl := log_pos (show 1 < T^2 by nlinarith)
  refine ⟨_,⟨fun z => test (z ∘ pick),fun _ => hb _,rfl⟩,?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sub_le_sub_left
  unfold risk
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (restrict_error pick T σ Z Q test (fun z => (hb z).2) hs hz)
    (restrict_error pick T σ Z P (fun z => 1-test z) (fun z => sub_le_self _ (hb z).1) hs hz)

theorem joint_limit {I : Type} (A B : I → ℝ) (t m i j : I)
    (r d D M Z K : ℝ)
    (hi : r*(A i^2/2)-B i^2/2 = d) (hj : r*(A j^2/2)-B j^2/2 = -d)
    (hd : 0 < d) (hg : d ≤ D) (ht : A t^2/2 = B t^2/2)
    (hm : B m^2/2 ≤ B t^2/2) (hD : B m^2/2-A m^2/2 = D)
    (hb : ∀ k, |A k^2/2-B k^2/2| ≤ D) (hr : ∀ k, |r*(A k^2/2)-B k^2/2| ≤ d)
    (hM : ∀ k, |B k^2/2| ≤ M) (hZ : 0 < Z)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z) :
    let pick : Bool → I := fun b => if b then i else j
    Tendsto (fun T => sSup (scores T (σ T) Z (P T) (Q T))) atTop (𝓝 (√d/(8*π*Z))) ∧
    Tendsto (fun T => sSup (scores T (σ T) Z (P T ∘ pick) (Q T ∘ pick))) atTop
      (𝓝 (√d/(8*π*Z))) := by
  intro pick
  have lo : ∀ c < √d/(8*π*Z), ∀ᶠ T in atTop,
      ∃ x ∈ scores T (σ T) Z (P T ∘ pick) (Q T ∘ pick), c < x := by
    intro c h
    filter_upwards [critical_two_readings A B i j r d K hi hj hd σ η P Q hs hn hp hc Z hZ hz c h]
      with T hT
    obtain ⟨test,hb,he⟩ := hT
    refine ⟨_,⟨test,?_,rfl⟩,he⟩
    intro z
    rcases hb z with e | e <;> simp [e]
  have up : ∀ c > √d/(8*π*Z), ∀ᶠ T in atTop,
      ∀ x ∈ scores T (σ T) Z (P T) (Q T), x < c := by
    intro c h
    filter_upwards [critical_risk A B t m r d D M Z K hd hg ht hm hD hb hr hM hZ
      σ η P Q hs hn hp hc hz c h] with T hT
    rintro _ ⟨test,hb',rfl⟩
    exact hT test hb'
  constructor
  · refine sup_limit _ _ ?_ up
    intro c h
    filter_upwards [lo c h,hp,eventually_gt_atTop (1:ℝ)] with T hl hσ hT
    obtain ⟨x,hx,hcx⟩ := hl
    obtain ⟨y,hy,hxy⟩ := lift_score pick (P T) (Q T) T (σ T) Z hT hσ hZ hz x hx
    exact ⟨y,hy,hcx.trans_le hxy⟩
  · refine sup_limit _ _ lo ?_
    intro c h
    filter_upwards [up c h,hp,eventually_gt_atTop (1:ℝ)] with T hu hσ hT
    intro x hx
    obtain ⟨y,hy,hxy⟩ := lift_score pick (P T) (Q T) T (σ T) Z hT hσ hZ hz x hx
    exact hxy.trans_lt (hu y hy)

#print axioms lift_score
#print axioms joint_limit
theorem survival_limit (q : ℝ → ℝ) (n : ℝ → ℕ) (t : ℝ)
    (hq : Tendsto q atTop (𝓝 0))
    (hn : Tendsto (fun T => (n T : ℝ)*q T) atTop (𝓝 t)) :
    Tendsto (fun T => (1-q T)^n T) atTop (𝓝 (exp (-t))) := by
  have hsmall := (tendsto_order.mp hq).2 (1/2) (by norm_num)
  have hb : Tendsto (fun T => 2*((n T : ℝ)*q T)*q T) atTop (𝓝 0) := by
    simpa using (hn.const_mul 2).mul hq
  have he : Tendsto (fun T => (n T : ℝ)*(-log (1-q T)-q T)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun T => abs_nonneg _) ?_
    filter_upwards [hsmall] with T hT
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (log_overlap _ hT.le)
      (Nat.cast_nonneg (n T) : (0:ℝ) ≤ n T)).trans_eq (by ring)
  have h := Real.continuous_exp.continuousAt.tendsto.comp (he.add hn).neg
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hsmall] with T hT
  change exp (-((n T : ℝ)*(-log (1-q T)-q T) + (n T : ℝ)*q T)) = _
  rw [show -((n T : ℝ)*(-log (1-q T)-q T) + (n T : ℝ)*q T) =
    (n T : ℝ)*log (1-q T) by ring, Real.exp_nat_mul,Real.exp_log (by linarith)]

#print axioms survival_limit
theorem cumulative_limit (Z : ℝ)
    (hz : IsLUB {x | ∃ u : ℝ, 0 ≤ u ∧ x = mass 0 u} Z) :
    Tendsto (fun u => mass 0 u) atTop (𝓝 Z) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_,⟨v,hv,rfl⟩,hl⟩ := hz.exists_between ha
    filter_upwards [eventually_ge_atTop v] with u hu
    exact hl.1.trans_le (mass_mono _ _ _ hv hu)
  · intro b hb
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact lt_of_le_of_lt (hz.1 ⟨u,hu,rfl⟩) hb

theorem zero_survival (d Z t : ℝ) (hd : 0 < d) (n : ℝ → ℕ)
    (hz : IsLUB {x | ∃ u : ℝ, 0 ≤ u ∧ x = mass 0 u} Z)
    (hn : Tendsto (fun B => (n B : ℝ)*(NativeZeroWindow.tail (√(B/d))/Z)) atTop (𝓝 t)) :
    Tendsto (fun B => (1-NativeZeroWindow.tail (√(B/d))/Z)^n B / 2)
      atTop (𝓝 (exp (-t)/2)) := by
  have ht : Tendsto (fun B : ℝ => √(B/d)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hd)
  have hm := cumulative_limit Z hz
  have hq : Tendsto (fun B => NativeZeroWindow.tail (√(B/d))/Z) atTop (𝓝 0) := by
    have h := ((hm.comp ht).const_sub Z).div_const Z
    rw [sub_self,zero_div] at h
    apply h.congr'
    exact Eventually.of_forall fun B => by
      exact congrArg (fun x : ℝ => x/Z) (tail_exact _ Z (Real.sqrt_nonneg (B/d)) hz).symm
  exact (survival_limit _ n t hq hn).div_const 2

#print axioms zero_survival
noncomputable def iidSum (S : Finset ℂ) : (n : ℕ) → ((Fin n → ℂ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n+1, f => ∑ x ∈ S, atom x * iidSum S n (fun xs => f (Fin.cons x xs))

theorem iid_nonneg (S : Finset ℂ) (n : ℕ) (f : (Fin n → ℂ) → ℝ)
    (hf : ∀ xs, 0 ≤ f xs) : 0 ≤ iidSum S n f := by
  induction n with
  | zero => exact hf _
  | succ n ih =>
    rw [iidSum]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (by unfold atom; positivity)
      (ih _ (fun _ => hf _))

theorem iid_flow {S D : Finset ℂ} {R : ℂ → ℂ → Prop} (h : Flow S D R)
    (n : ℕ) (p q : (Fin n → ℂ) → ℝ) (hq : ∀ ys, 0 ≤ q ys)
    (hr : ∀ xs ys, (∀ k, R (xs k) (ys k)) → 1 ≤ p xs + q ys) :
    (∑ x ∈ S, atom x)^n ≤ iidSum S n p + iidSum D n q := by
  induction n with
  | zero =>
    rw [pow_zero,iidSum,iidSum]
    exact hr _ _ (fun k => Fin.elim0 k)
  | succ n ih =>
    rw [pow_succ',iidSum,iidSum]
    apply flow_bound h
    · exact fun _ _ => iid_nonneg _ _ _ (fun _ => hq _)
    · intro x _ y _ hxy
      apply ih
      · exact fun _ => hq _
      · intro xs ys hrest
        apply hr
        intro k
        cases k using Fin.cases with
        | zero => simpa using hxy
        | succ k => simpa using hrest k

#print axioms flow_bound
#print axioms iid_nonneg
#print axioms iid_flow
noncomputable def iidTrace {I : Type} {n : ℕ} (T σ : ℝ) (A : I → ℝ)
    (xs : Fin n → ℂ) (k : Fin n × I) := traceAt T σ A (xs k.1) k.2

theorem iid_randomized {I : Type} {S D : Finset ℂ} (T σ : ℝ) (P Q : I → ℝ)
    (hσ : 0 < σ) (h : Flow S D (closeReadings T σ P Q)) (n : ℕ)
    (test : (Fin n × I → ℝ) → ℝ) (ht : ∀ z, test z ∈ Set.Icc (0:ℝ) 1) :
    (∑ x ∈ S, atom x)^n ≤
      iidSum S n (fun xs => worst test σ (iidTrace T σ Q xs)) +
      iidSum D n (fun ys => worst (fun z => 1-test z) σ (iidTrace T σ P ys)) := by
  have hc (z) : 1-test z ≤ 1 := sub_le_self _ (ht z).1
  apply iid_flow h
  · intro ys
    let b := iidTrace T σ P ys
    exact (sub_nonneg.mpr (ht b).2).trans
      (worst_ge _ hc σ b b (fun k => by simp; positivity))
  intro xs ys hr
  let a := iidTrace T σ Q xs
  let b := iidTrace T σ P ys
  let z := fun k => (a k+b k)/2
  have hm (k : Fin n × I) : |z k-a k| ≤ σ/2 ∧ |z k-b k| ≤ σ/2 := by
    have hk : |a k-b k| < σ := hr k.1 k.2
    obtain ⟨l,r⟩ := abs_lt.mp hk
    unfold z
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith
  have ha := worst_ge test (fun w => (ht w).2) σ a z (fun k => (hm k).1)
  have hb := worst_ge (fun w => 1-test w) hc σ b z (fun k => (hm k).2)
  exact (show 1 ≤ test z + (1-test z) by linarith).trans (add_le_add ha hb)

#print axioms iid_randomized
theorem iid_cap (S : Finset ℂ) (n : ℕ) (f : (Fin n → ℂ) → ℝ)
    (hf : ∀ xs, f xs ≤ 1) : iidSum S n f ≤ (∑ x ∈ S, atom x)^n := by
  induction n with
  | zero => rw [pow_zero]; exact hf _
  | succ n ih =>
    rw [iidSum,pow_succ',Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (ih _ (fun _ => hf _)) (by unfold atom; positivity)

noncomputable def iidError {I : Type} (T σ : ℝ) (A : I → ℝ) (n : ℕ)
    (test : (Fin n × I → ℝ) → ℝ) :=
  sSup {x | ∃ u : ℝ, 0 ≤ u ∧ x = iidSum (points 0 u) n
    (fun xs => worst test σ (iidTrace T σ A xs))}

theorem iid_window_le {I : Type} (T σ Z u : ℝ) (A : I → ℝ) (n : ℕ)
    (test : (Fin n × I → ℝ) → ℝ) (ht : ∀ z, test z ≤ 1) (hs : 0 < σ) (hu : 0 ≤ u)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z) :
    iidSum (points 0 u) n (fun xs => worst test σ (iidTrace T σ A xs)) ≤
      iidError T σ A n test := by
  unfold iidError
  apply le_csSup _ (by exact ⟨u,hu,rfl⟩)
  refine ⟨Z^n,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have hm : mass 0 v ≤ Z := hz.1 ⟨v,hv,rfl⟩
  refine le_trans (iid_cap _ _ _ ?_) (pow_le_pow_left₀ ?_ hm n)
  · intro xs
    unfold worst
    apply csSup_le
    · exact ⟨_,iidTrace T σ A xs,fun k => by simp; positivity,rfl⟩
    · rintro _ ⟨w,_,rfl⟩
      exact ht w
  · exact Finset.sum_nonneg fun x _ => by positivity

noncomputable def iidRisk {I : Type} (T σ Z : ℝ) (P Q : I → ℝ) (n : ℕ)
    (test : (Fin n × I → ℝ) → ℝ) :=
  (iidError T σ Q n test + iidError T σ P n (fun z => 1-test z))/(2*Z^n)

#print axioms iid_cap
#print axioms iid_window_le
theorem iid_tail_lower {I : Type} (T σ Z U V : ℝ) (P Q : I → ℝ)
    (hs : 0 < σ) (hZ : 0 < Z) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z)
    (h : Flow (points 0 U) (points 0 V) (closeReadings T σ P Q))
    (n : ℕ) (test : (Fin n × I → ℝ) → ℝ) (ht : ∀ z, test z ∈ Set.Icc (0:ℝ) 1) :
    (1-NativeZeroWindow.tail U/Z)^n/2 ≤ iidRisk T σ Z P Q n test := by
  have hq := iid_window_le T σ Z U Q n test (fun z => (ht z).2) hs hu hz
  have hp := iid_window_le T σ Z V P n (fun z => 1-test z)
    (fun z => sub_le_self _ (ht z).1) hs hv hz
  have hr := (iid_randomized T σ P Q hs h n test ht).trans (add_le_add hq hp)
  change (mass 0 U)^n ≤ _ at hr
  rw [tail_exact U Z hu hz,show 1-(Z-mass 0 U)/Z = mass 0 U/Z by field_simp; ring,
    div_pow]
  unfold iidRisk
  convert div_le_div_of_nonneg_right hr (show 0 ≤ 2*Z^n by positivity) using 1
  ring

#print axioms iid_tail_lower
theorem window_rates (a b Z t : ℝ) (ha : 0 < a) (hb : 0 < b) (hZ : 0 < Z)
    (n : ℝ → ℕ) (hz : IsLUB {x | ∃ u : ℝ, 0 ≤ u ∧ x = mass 0 u} Z)
    (hn : Tendsto (fun T => (n T : ℝ)*(NativeZeroWindow.tail (a*T)/Z)) atTop (𝓝 t)) :
    Tendsto (fun T => NativeZeroWindow.tail (b*T)/Z) atTop (𝓝 0) ∧
    Tendsto (fun T => (n T : ℝ)*(NativeZeroWindow.tail (b*T)/Z)) atTop (𝓝 (t*(a/b))) := by
  have hq : Tendsto (fun T => NativeZeroWindow.tail (b*T)/Z) atTop (𝓝 0) := by
    have h := (((cumulative_limit Z hz).comp (tendsto_id.const_mul_atTop hb)).const_sub Z).div_const Z
    rw [sub_self,zero_div] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact congrArg (fun x : ℝ => x/Z) (tail_exact (b*T) Z (by positivity) hz).symm
  have h₁ := scaled_tail a Z ha hZ
  have h₂ := scaled_tail b Z hb hZ
  have hp : 0 < 1/(4*π*Z*a) := by positivity
  have h := hn.mul (h₂.div h₁ hp.ne')
  rw [show 1/(4*π*Z*b)/(1/(4*π*Z*a)) = a/b by field_simp] at h
  refine ⟨hq,?_⟩
  apply h.congr'
  filter_upwards [(tendsto_order.mp h₁).1 0 hp] with T hT
  change (n T : ℝ)*(NativeZeroWindow.tail (a*T)/Z) *
    ((NativeZeroWindow.tail (b*T)/Z*(T/log (T^2))) /
      (NativeZeroWindow.tail (a*T)/Z*(T/log (T^2)))) = (n T : ℝ)*(NativeZeroWindow.tail (b*T)/Z)
  obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp hT.ne'
  rw [mul_div_mul_right _ _ h₄, mul_assoc,mul_div_cancel₀ _ h₃]

theorem window_survival (a b Z t : ℝ) (ha : 0 < a) (hb : 0 < b) (hZ : 0 < Z)
    (n : ℝ → ℕ) (hz : IsLUB {x | ∃ u : ℝ, 0 ≤ u ∧ x = mass 0 u} Z)
    (hn : Tendsto (fun T => (n T : ℝ)*(NativeZeroWindow.tail (a*T)/Z)) atTop (𝓝 t)) :
    Tendsto (fun T => (1-NativeZeroWindow.tail (b*T)/Z)^n T / 2)
      atTop (𝓝 (exp (-(t*(a/b)))/2)) := by
  obtain ⟨hq,hr⟩ := window_rates a b Z t ha hb hZ n hz hn
  exact (survival_limit _ n _ hq hr).div_const 2

#print axioms subcritical_flow
#print axioms cumulative_limit
#print axioms window_survival
theorem iid_critical_lower {I : Type} (A B : I → ℝ) (t m : I)
    (r d D M Z K : ℝ)
    (hd : 0 < d) (hg : d ≤ D) (ht : A t^2/2 = B t^2/2)
    (hm : B m^2/2 ≤ B t^2/2) (hD : B m^2/2-A m^2/2 = D)
    (hb : ∀ k, |A k^2/2-B k^2/2| ≤ D) (hr : ∀ k, |r*(A k^2/2)-B k^2/2| ≤ d)
    (hM : ∀ k, |B k^2/2| ≤ M) (hZ : 0 < Z)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T)
    (hz : IsLUB {x | ∃ u : ℝ, 0 ≤ u ∧ x = mass 0 u} Z)
    (n : ℝ → ℕ) (τ c : ℝ)
    (hcount : Tendsto (fun T => (n T : ℝ)*(NativeZeroWindow.tail (√(1/d)*T)/Z)) atTop (𝓝 τ))
    (hcrit : c < exp (-τ)/2) :
    ∀ᶠ T in atTop, ∀ test : (Fin (n T) × I → ℝ) → ℝ, (∀ z, test z ∈ Set.Icc (0:ℝ) 1) →
      c < iidRisk T (σ T) Z (P T) (Q T) (n T) test := by
  have ha : 0 < 1/d := by positivity
  have hroot : √(1/d) ≠ 0 := by positivity
  let f := fun v : ℝ => exp (-(τ*(√(1/d)/√v)))/2
  have hf : ContinuousAt f (1/d) := by unfold f; fun_prop (disch := positivity)
  have hval : c < f (1/d) := by simpa only [f,div_self hroot,mul_one] using hcrit
  have hleft : ∀ᶠ v in 𝓝[<] (1/d), v < 1/d := self_mem_nhdsWithin
  obtain ⟨v,hvd',hv,hl⟩ := (hleft.and (((eventually_gt_nhds ha).and
    (hf.eventually (lt_mem_nhds hval))).filter_mono nhdsWithin_le_nhds)).exists
  have hvd := (lt_div_iff₀ hd).mp hvd'
  obtain ⟨w,hw⟩ := subcritical_flow A B t m r d D M Z K hd hg ht hm hD hb hr hM hZ σ η P Q hs hn hp hc v hv hvd
  have hlim := window_survival (√(1/d)) (√v) Z τ (by positivity) (by positivity) hZ n hz hcount
  filter_upwards [hw,hp,(tendsto_order.mp hlim).1 c hl,eventually_gt_atTop (0:ℝ)]
    with T h hσ hlow hT
  intro test htest
  exact hlow.trans_le (iid_tail_lower T (σ T) Z (√v*T) (√w*T) (P T) (Q T)
    hσ hZ (by positivity) (by positivity) hz h (n T) test htest)

#print axioms iid_critical_lower
theorem iid_affine (S : Finset ℂ) (g : ℂ → ℝ) (n : ℕ) (a b : ℝ)
    (f : (Fin n → ℂ) → ℝ) (hf : ∀ xs, f xs ≤ a+b*(∏ k, g (xs k))) :
    iidSum S n f ≤ a*(∑ x ∈ S, atom x)^n + b*(∑ x ∈ S, atom x*g x)^n := by
  induction n generalizing b with
  | zero => simpa [iidSum] using hf Fin.elim0
  | succ n ih =>
    rw [iidSum]
    have h (x : ℂ) := ih (b*g x) (fun xs => f (Fin.cons x xs)) (by
      intro xs
      simpa [Fin.prod_univ_succ,mul_assoc] using hf (Fin.cons x xs))
    refine le_trans (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (h x) (show 0 ≤ atom x by unfold atom; positivity)) ?_
    rw [pow_succ',pow_succ' (∑ x ∈ S, atom x*g x)]
    simp only [mul_add,Finset.sum_add_distrib]
    apply le_of_eq
    congr 1
    · rw [← Finset.sum_mul]; ring
    · rw [← mul_assoc,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring

theorem iid_mono {S D : Finset ℂ} (h : S ⊆ D) (n : ℕ) (f : (Fin n → ℂ) → ℝ)
    (hf : ∀ xs, 0 ≤ f xs) : iidSum S n f ≤ iidSum D n f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iidSum,iidSum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h ?_)
    · exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (ih _ (fun _ => hf _)) (by unfold atom; positivity)
    · exact fun x _ _ => mul_nonneg (by unfold atom; positivity)
        (iid_nonneg _ _ _ (fun _ => hf _))

#print axioms iid_affine
#print axioms iid_mono
theorem iid_majorant {I : Type} (T σ v C a b : ℝ) (A : I → ℝ) (n : ℕ)
    (test : (Fin n × I → ℝ) → ℝ) (ht : ∀ z, test z ∈ Set.Icc (0:ℝ) 1)
    (hs : 0 < σ) (g : ℂ → ℝ)
    (h : ∀ xs z, (∀ k, |z k-iidTrace T σ A xs k| ≤ σ/2) →
      test z ≤ a+b*(∏ k, g (xs k)))
    (hb : ∀ u : ℝ, 0 ≤ u → v ≤ u →
      a*(mass 0 u)^n + b*(∑ x ∈ points 0 u, atom x*g x)^n ≤ C) :
    iidError T σ A n test ≤ C := by
  unfold iidError
  apply csSup_le
  · exact ⟨_,0,le_rfl,rfl⟩
  rintro _ ⟨t,ht',rfl⟩
  let u := max v t
  have hu : t ≤ u := le_max_right _ _
  have hsub : points 0 t ⊆ points 0 u := by
    intro x hx
    obtain ⟨hx',hl,hr⟩ := (in_points _ _ _).mp hx
    exact (in_points _ _ _).mpr ⟨hx',hl,hr.trans hu⟩
  refine le_trans (iid_mono hsub n _ ?_) ?_
  · intro xs
    let z := iidTrace T σ A xs
    exact (ht z).1.trans (worst_ge _ (fun w => (ht w).2) σ z z (fun k => by simp; positivity))
  refine le_trans (iid_affine _ g n a b _ ?_) (hb u (ht'.trans hu) (le_max_left _ _))
  intro xs
  unfold worst
  apply csSup_le
  · exact ⟨_,iidTrace T σ A xs,fun k => by simp; positivity,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact h xs z hz

#print axioms iid_majorant
theorem window_indicator (u v w : ℝ) (hu : 0 ≤ u) (hv : v ≤ w) :
    (∑ x ∈ points 0 w, atom x * (if x ∈ points u v then (1:ℝ) else 0)) = mass u v := by
  have he : (points 0 w).filter (fun x => x ∈ points u v) = points u v := by
    ext x
    rw [Finset.mem_filter]
    apply and_iff_right_of_imp
    intro hx
    obtain ⟨hx',hl,hr⟩ := (in_points _ _ _).mp hx
    exact (in_points _ _ _).mpr ⟨hx',hu.trans_lt hl,hr.trans hv⟩
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter,he]
  rfl

theorem iid_separated {I : Type} (T σ Z u v : ℝ) (P Q : I → ℝ) (n : ℕ)
    (hs : 0 < σ) (hZ : 0 < Z) (hu : 0 ≤ u)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z)
    (hsep : ∀ x ∈ points u v, ∀ y ∈ points 0 v, ∃ k,
      σ < |traceAt T σ Q x k-traceAt T σ P y k|) :
    ∃ test : (Fin n × I → ℝ) → ℝ, (∀ z, test z = 0 ∨ test z = 1) ∧
      iidRisk T σ Z P Q n test ≤ ((Z-mass u v)^n+(Z^n-(mass 0 v)^n))/(2*Z^n) := by
  classical
  let fits := fun z : Fin n × I → ℝ => ∀ l, ∃ y ∈ points 0 v,
    ∀ k, |z (l,k)-traceAt T σ P y k| ≤ σ/2
  let test := fun z => if fits z then (1:ℝ) else 0
  have ht (z) : test z = 0 ∨ test z = 1 := by unfold test; split <;> simp
  have hb (z) : test z ∈ Set.Icc (0:ℝ) 1 := by
    rcases ht z with h | h <;> simp [h]
  refine ⟨test,ht,?_⟩
  unfold iidRisk
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add
  · let g := fun x => 1 - (if x ∈ points u v then (1:ℝ) else 0)
    have hg (x) : 0 ≤ g x := by unfold g; split <;> norm_num
    apply iid_majorant T σ v _ 0 1 Q n test hb hs g
    · intro xs z hzx
      simp only [zero_add,one_mul]
      unfold test
      split
      next hf =>
        have he (l : Fin n) : g (xs l) = 1 := by
          have hx : xs l ∉ points u v := by
            intro hxl
            obtain ⟨y,hy,hzy⟩ := hf l
            obtain ⟨k,hk⟩ := hsep _ hxl _ hy
            have h₁ := abs_le.mp (hzx (l,k))
            change -(σ/2) ≤ z (l,k)-traceAt T σ Q (xs l) k ∧
              z (l,k)-traceAt T σ Q (xs l) k ≤ σ/2 at h₁
            have h₂ := abs_le.mp (hzy k)
            rcases lt_abs.mp hk with h | h <;> linarith
          simp [g,hx]
        simp [he]
      next => exact Finset.prod_nonneg fun _ _ => hg _
    · intro w hw hvw
      simp only [zero_mul,zero_add,one_mul]
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun x _ =>
        mul_nonneg (show 0 ≤ atom x by unfold atom; positivity) (hg x))
      unfold g
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,window_indicator u v w hu hvw]
      exact sub_le_sub (show mass 0 w ≤ Z from hz.1 ⟨w,hw,rfl⟩) le_rfl
  · let g := fun x => if x ∈ points 0 v then (1:ℝ) else 0
    apply iid_majorant T σ v _ 1 (-1) P n (fun z => 1-test z)
      (fun z => ⟨sub_nonneg.mpr (hb z).2,sub_le_self _ (hb z).1⟩) hs g
    · intro ys z hzy
      by_cases h : ∀ l, ys l ∈ points 0 v
      · have hf : fits z := fun l => ⟨ys l,h l,fun k => hzy (l,k)⟩
        simp [test,hf,g,h]
      · obtain ⟨l,hl⟩ := not_forall.mp h
        have he : (∏ k, g (ys k)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ l) (by simp [g,hl])
        rw [he,mul_zero,add_zero]
        exact sub_le_self _ (hb z).1
    · intro w hw hvw
      unfold g
      rw [window_indicator 0 v w le_rfl hvw,one_mul,neg_one_mul,← sub_eq_add_neg]
      exact sub_le_sub (pow_le_pow_left₀ (by unfold mass; positivity) (show mass 0 w ≤ Z from hz.1 ⟨w,hw,rfl⟩) n) le_rfl

#print axioms window_indicator
#print axioms iid_separated
theorem iid_two_readings {I : Type} (A B : I → ℝ) (i j : I) (r d K u v : ℝ)
    (hi : r*(A i^2/2)-B i^2/2 = d) (hj : r*(A j^2/2)-B j^2/2 = -d)
    (hd : 0 < d) (hu : 0 < u) (hg : 1 < u*d)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T)
    (Z : ℝ) (hZ : 0 < Z)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z) :
    let pick : Bool → I := fun b => if b then i else j
    ∀ᶠ T in atTop, ∀ n : ℕ, ∃ test : (Fin n × Bool → ℝ) → ℝ,
      (∀ z, test z = 0 ∨ test z = 1) ∧
      iidRisk T (σ T) Z (P T ∘ pick) (Q T ∘ pick) n test ≤
        ((Z-mass (√u*T) (√v*T))^n+(Z^n-(mass 0 (√v*T))^n))/(2*Z^n) := by
  intro pick
  filter_upwards [pair_separation A B i j r d K u v hi hj hd hu hg σ η P Q hs hn hp hc,
    hp,eventually_gt_atTop (0:ℝ)] with T h hσ ht
  intro n
  apply iid_separated T (σ T) Z (√u*T) (√v*T) (P T ∘ pick) (Q T ∘ pick) n hσ hZ
    (by positivity) hz
  intro x hx y hy
  obtain ⟨k,hk,hl⟩ := h x hx y hy
  rcases hk with rfl | rfl
  · exact ⟨true,hl⟩
  · exact ⟨false,hl⟩

#print axioms iid_two_readings
theorem iid_bound_limit (a b c Z t : ℝ) (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c)
    (hZ : 0 < Z) (n : ℝ → ℕ) (hz : IsLUB {x | ∃ u : ℝ, 0 ≤ u ∧ x = mass 0 u} Z)
    (hn : Tendsto (fun T => (n T : ℝ)*(NativeZeroWindow.tail (a*T)/Z)) atTop (𝓝 t)) :
    Tendsto (fun T => ((Z-mass (b*T) (c*T))^n T+(Z^n T-(mass 0 (c*T))^n T))/(2*Z^n T))
      atTop (𝓝 ((exp (-(t*(a/b)-t*(a/c)))+(1-exp (-(t*(a/c)))))/2)) := by
  obtain ⟨h₁,h₂⟩ := window_rates a b Z t ha hb hZ n hz hn
  obtain ⟨h₃,h₄⟩ := window_rates a c Z t ha (hb.trans_le hbc) hZ n hz hn
  have hq := h₁.sub h₃
  rw [sub_zero] at hq
  have hr := h₂.sub h₄
  simp only [← mul_sub] at hr
  rw [mul_sub t] at hr
  have h := ((survival_limit _ n _ hq hr).add ((survival_limit _ n _ h₃ h₄).const_sub 1)).div_const 2
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hu : 0 ≤ b*T := by positivity
  have hv := mul_le_mul_of_nonneg_right hbc hT.le
  have hm : mass 0 (c*T) = mass 0 (b*T) + mass (b*T) (c*T) := split_sum _ _ _ hu hv _
  have e₁ : 1-(NativeZeroWindow.tail (b*T)/Z-NativeZeroWindow.tail (c*T)/Z) =
      (Z-mass (b*T) (c*T))/Z := by
    rw [tail_exact _ Z hu hz,tail_exact _ Z (hu.trans hv) hz,hm]
    field_simp
    ring
  have e₂ : 1-NativeZeroWindow.tail (c*T)/Z = mass 0 (c*T)/Z := by
    rw [tail_exact _ Z (hu.trans hv) hz]
    field_simp
    ring
  simp only [e₁,e₂,div_pow]
  field_simp

#print axioms window_rates
#print axioms iid_bound_limit
theorem outer_windows (a t L : ℝ) (ha : 0 < a) (hl : exp (-t)/2 < L) :
    ∃ b c : ℝ, a < b ∧ b ≤ c ∧
      (exp (-(t*(a/b)-t*(a/c)))+(1-exp (-(t*(a/c)))))/2 < L := by
  let f := fun x : ℝ => exp (-(t*(a/x)))/2
  have hf : ContinuousAt f a := by unfold f; fun_prop (disch := positivity)
  have hval : f a < L := by simpa only [f,div_self ha.ne',mul_one] using hl
  have hr : ∀ᶠ b in 𝓝[>] a, a < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hb'⟩ := (hr.and ((hf.eventually (gt_mem_nhds hval)).filter_mono
    nhdsWithin_le_nhds)).exists
  let g := fun x : ℝ => (exp (-(t*(a/b)-t*x))+(1-exp (-(t*x))))/2
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have hzero : g 0 < L := by simpa [g,f] using hb'
  have ht : Tendsto (fun c : ℝ => a/c) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨c,hc,hc'⟩ := ((eventually_ge_atTop b).and
    ((tendsto_order.mp (hg.tendsto.comp ht)).2 L hzero)).exists
  exact ⟨b,c,hb,hc,hc'⟩

#print axioms outer_windows
theorem iid_critical_upper {I : Type} (A B : I → ℝ) (i j : I) (r d K : ℝ)
    (hi : r*(A i^2/2)-B i^2/2 = d) (hj : r*(A j^2/2)-B j^2/2 = -d)
    (hd : 0 < d)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T)
    (Z : ℝ) (hZ : 0 < Z)
    (hz : IsLUB {x | ∃ u : ℝ, 0 ≤ u ∧ x = mass 0 u} Z)
    (n : ℝ → ℕ) (τ L : ℝ)
    (hcount : Tendsto (fun T => (n T : ℝ)*(NativeZeroWindow.tail (√(1/d)*T)/Z)) atTop (𝓝 τ))
    (hcrit : exp (-τ)/2 < L) :
    let pick : Bool → I := fun b => if b then i else j
    ∀ᶠ T in atTop, ∃ test : (Fin (n T) × Bool → ℝ) → ℝ,
      (∀ z, test z = 0 ∨ test z = 1) ∧
      iidRisk T (σ T) Z (P T ∘ pick) (Q T ∘ pick) (n T) test < L := by
  intro pick
  have ha : 0 < √(1/d) := by positivity
  obtain ⟨b,c,hb,hbc,hl⟩ := outer_windows _ τ L ha hcrit
  have hb' := ha.trans hb
  have hc' := hb'.trans_le hbc
  have hg : 1 < b^2*d := by
    apply (div_lt_iff₀ hd).mp
    nlinarith [Real.sq_sqrt (show 0 ≤ 1/d by positivity)]
  have hlim := iid_bound_limit _ b c Z τ ha hb' hbc hZ n hz hcount
  have h := iid_two_readings A B i j r d K (b^2) (c^2) hi hj hd (by positivity) hg
    σ η P Q hs hn hp hc Z hZ hz
  filter_upwards [h,(tendsto_order.mp hlim).2 L hl] with T hT hbound
  obtain ⟨test,ht,he⟩ := hT (n T)
  rw [Real.sqrt_sq hb'.le,Real.sqrt_sq hc'.le] at he
  exact ⟨test,ht,he.trans_lt hbound⟩

#print axioms iid_critical_upper
theorem iid_compare (S : Finset ℂ) (n : ℕ) (p q : (Fin n → ℂ) → ℝ)
    (h : ∀ xs, p xs ≤ q xs) : iidSum S n p ≤ iidSum S n q := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [iidSum,iidSum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (ih _ _ (fun _ => h _)) (by unfold atom; positivity)

theorem iid_project {I J : Type} (pick : J → I) (T σ Z : ℝ) (A : I → ℝ) (n : ℕ)
    (test : (Fin n × J → ℝ) → ℝ) (ht : ∀ z, test z ≤ 1) (hs : 0 < σ)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z) :
    iidError T σ A n (fun z => test (fun k => z (k.1,pick k.2))) ≤
      iidError T σ (A ∘ pick) n test := by
  unfold iidError
  apply csSup_le
  · exact ⟨_,0,le_rfl,rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  refine le_trans ?_ (iid_window_le T σ Z u (A ∘ pick) n test ht hs hu hz)
  apply iid_compare
  intro xs
  unfold worst
  apply csSup_le
  · exact ⟨_,iidTrace T σ A xs,fun k => by simp; positivity,rfl⟩
  · rintro _ ⟨z,hz',rfl⟩
    exact worst_ge test ht σ _ (fun k => z (k.1,pick k.2)) (fun k => hz' (k.1,pick k.2))

#print axioms iid_project
noncomputable def risks {I : Type} (T σ Z : ℝ) (P Q : I → ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ test : (Fin n × I → ℝ) → ℝ, (∀ z, test z ∈ Set.Icc (0:ℝ) 1) ∧
    x = iidRisk T σ Z P Q n test}

theorem inf_limit (S : ℝ → Set ℝ) (L : ℝ)
    (lo : ∀ c < L, ∀ᶠ T in atTop, ∀ x ∈ S T, c < x)
    (hi : ∀ c > L, ∀ᶠ T in atTop, ∃ x ∈ S T, x < c) :
    Tendsto (fun T => sInf (S T)) atTop (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨b,hb,hbc⟩ := exists_between hc
    filter_upwards [hi (L+1) (by linarith),lo b hbc] with T h g
    obtain ⟨x,hx,_⟩ := h
    exact hb.trans_le (le_csInf ⟨x,hx⟩ (fun y hy => (g y hy).le))
  · intro c hc
    filter_upwards [hi c hc,lo (L-1) (by linarith)] with T h g
    obtain ⟨x,hx,hcx⟩ := h
    exact lt_of_le_of_lt (csInf_le ⟨L-1,fun y hy => (g y hy).le⟩ hx) hcx

#print axioms inf_limit
theorem iid_joint_limit {I : Type} (A B : I → ℝ) (t m i j : I)
    (r d D M Z K : ℝ)
    (hi : r*(A i^2/2)-B i^2/2 = d) (hj : r*(A j^2/2)-B j^2/2 = -d)
    (hd : 0 < d) (hg : d ≤ D) (ht : A t^2/2 = B t^2/2)
    (hm : B m^2/2 ≤ B t^2/2) (hD : B m^2/2-A m^2/2 = D)
    (hb : ∀ k, |A k^2/2-B k^2/2| ≤ D) (hr : ∀ k, |r*(A k^2/2)-B k^2/2| ≤ d)
    (hM : ∀ k, |B k^2/2| ≤ M) (hZ : 0 < Z)
    (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ)
    (hs : Tendsto σ atTop (𝓝 0)) (hn : Tendsto η atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < σ T)
    (hc : ∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T)
    (hz : IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z)
    (n : ℝ → ℕ) (τ : ℝ)
    (hcount : Tendsto (fun T => (n T : ℝ)*(NativeZeroWindow.tail (√(1/d)*T)/Z)) atTop (𝓝 τ)) :
    let pick : Bool → I := fun b => if b then i else j
    Tendsto (fun T => sInf (risks T (σ T) Z (P T) (Q T) (n T))) atTop (𝓝 (exp (-τ)/2)) ∧
    Tendsto (fun T => sInf (risks T (σ T) Z (P T ∘ pick) (Q T ∘ pick) (n T))) atTop
      (𝓝 (exp (-τ)/2)) := by
  intro pick
  let F := fun T => risks T (σ T) Z (P T) (Q T) (n T)
  let G := fun T => risks T (σ T) Z (P T ∘ pick) (Q T ∘ pick) (n T)
  have proj : ∀ᶠ T in atTop, ∀ x ∈ G T, ∃ y ∈ F T, y ≤ x := by
    filter_upwards [hp] with T hσ
    rintro _ ⟨test,hb',rfl⟩
    refine ⟨_,⟨fun z => test (fun k => z (k.1,pick k.2)),fun _ => hb' _,rfl⟩,?_⟩
    unfold iidRisk
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add (iid_project pick T (σ T) Z (Q T) (n T) test (fun z => (hb' z).2) hσ hz)
      (iid_project pick T (σ T) Z (P T) (n T) (fun z => 1-test z)
        (fun z => sub_le_self _ (hb' z).1) hσ hz)
  have lo : ∀ c < exp (-τ)/2, ∀ᶠ T in atTop, ∀ x ∈ F T, c < x := by
    intro c h
    filter_upwards [iid_critical_lower A B t m r d D M Z K hd hg ht hm hD hb hr hM hZ
      σ η P Q hs hn hp hc hz n τ c hcount h] with T hT
    rintro _ ⟨test,hb',rfl⟩
    exact hT test hb'
  have up : ∀ c > exp (-τ)/2, ∀ᶠ T in atTop, ∃ x ∈ G T, x < c := by
    intro c h
    filter_upwards [iid_critical_upper A B i j r d K hi hj hd σ η P Q hs hn hp hc Z hZ hz
      n τ c hcount h] with T hT
    obtain ⟨test,hb',he⟩ := hT
    refine ⟨_,⟨test,?_,rfl⟩,he⟩
    intro z
    rcases hb' z with e | e <;> simp [e]
  constructor
  · refine inf_limit F _ lo ?_
    intro c h
    filter_upwards [up c h,proj] with T hu hproj
    obtain ⟨x,hx,hxc⟩ := hu
    obtain ⟨y,hy,hyx⟩ := hproj x hx
    exact ⟨y,hy,hyx.trans_lt hxc⟩
  · refine inf_limit G _ ?_ up
    intro c h
    filter_upwards [lo c h,proj] with T hl hproj
    intro x hx
    obtain ⟨y,hy,hyx⟩ := hproj x hx
    exact (hl y hy).trans_le hyx

#print axioms iid_joint_limit
theorem compact_pair {I : Type} [TopologicalSpace I] [CompactSpace I]
    (A B : I → ℝ) (t m : I) (D : ℝ)
    (ca : Continuous (fun k => A k^2/2)) (cb : Continuous (fun k => B k^2/2))
    (hp : 0 < A t^2/2) (ht : A t^2/2 = B t^2/2)
    (hD : B m^2/2-A m^2/2 = D) (hpos : 0 < D)
    (hb : ∀ k, |A k^2/2-B k^2/2| ≤ D) :
    ∃ i j : I, ∃ r d : ℝ, i ≠ j ∧ 0 ≤ r ∧ 0 < d ∧ d ≤ D ∧
      (∀ k, |r*(A k^2/2)-B k^2/2| ≤ d) ∧
      r*(A i^2/2)-B i^2/2 = d ∧ r*(A j^2/2)-B j^2/2 = -d ∧
      ∀ x : ℝ, d ≤ max |x*(A i^2/2)-B i^2/2| |x*(A j^2/2)-B j^2/2| := by
  have ha (k : I) : 0 ≤ A k^2/2 := by positivity
  obtain ⟨i,j,r,d,hr,hd,he,hi,hj⟩ := balance_all (fun k => A k^2/2)
    (fun k => B k^2/2) t hp ha (fun k => by positivity) ca cb
  have hd' : 0 < d := by
    by_contra! h
    have e (k : I) : r*(A k^2/2)-B k^2/2 = 0 :=
      abs_nonpos_iff.mp ((he k).trans h)
    have hr' : r = 1 := mul_right_cancel₀ hp.ne' (by linarith [e t])
    rw [hr'] at e
    linarith [e m]
  have hne : i ≠ j := by
    rintro rfl
    linarith
  have hmin := fun x => pair_lower (fun k => A k^2/2) (fun k => B k^2/2) ha i j r d x hi hj
  have hle : d ≤ D := by
    have h := hmin 1
    simp only [one_mul] at h
    exact h.trans (max_le (hb i) (hb j))
  exact ⟨i,j,r,d,hne,hr,hd',hle,he,hi,hj,hmin⟩

#print axioms compact_pair
theorem compact_limits {I : Type} [TopologicalSpace I] [CompactSpace I]
    (A B : I → ℝ) (t m : I) (D : ℝ)
    (ca : Continuous (fun k => A k^2/2)) (cb : Continuous (fun k => B k^2/2))
    (hp0 : 0 < A t^2/2) (ht : A t^2/2 = B t^2/2)
    (hD : B m^2/2-A m^2/2 = D) (hpos : 0 < D)
    (hb : ∀ k, |A k^2/2-B k^2/2| ≤ D) (hmax : ∀ k, B k^2/2 ≤ B t^2/2) :
    ∃ i j : I, ∃ r d : ℝ, i ≠ j ∧ 0 ≤ r ∧ 0 < d ∧
      (∀ k, |r*(A k^2/2)-B k^2/2| ≤ d) ∧
      (∀ x : ℝ, d ≤ max |x*(A i^2/2)-B i^2/2| |x*(A j^2/2)-B j^2/2|) ∧
    ∀ (Z K : ℝ) (_hZ : 0 < Z) (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ),
    Tendsto σ atTop (𝓝 0) → Tendsto η atTop (𝓝 0) → (∀ᶠ T in atTop, 0 < σ T) →
    (∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T) →
    IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} Z →
    let pick : Bool → I := fun b => if b then i else j
    Tendsto (fun T => sSup (scores T (σ T) Z (P T) (Q T))) atTop (𝓝 (√d/(8*π*Z))) ∧
    Tendsto (fun T => sSup (scores T (σ T) Z (P T ∘ pick) (Q T ∘ pick))) atTop
      (𝓝 (√d/(8*π*Z))) ∧
    ∀ (n : ℝ → ℕ) (τ : ℝ),
    Tendsto (fun T => (n T : ℝ)*(NativeZeroWindow.tail (√(1/d)*T)/Z)) atTop (𝓝 τ) →
    Tendsto (fun T => sInf (risks T (σ T) Z (P T) (Q T) (n T))) atTop (𝓝 (exp (-τ)/2)) ∧
    Tendsto (fun T => sInf (risks T (σ T) Z (P T ∘ pick) (Q T ∘ pick) (n T))) atTop
      (𝓝 (exp (-τ)/2)) := by
  obtain ⟨i,j,r,d,hne,hr,hd,hg,he,hi,hj,hmin⟩ :=
    compact_pair A B t m D ca cb hp0 ht hD hpos hb
  refine ⟨i,j,r,d,hne,hr,hd,he,hmin,?_⟩
  intro Z K hZ σ η P Q hs hn hp hc hz
  have hM (k : I) : |B k^2/2| ≤ B t^2/2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ B k^2/2)]
    exact hmax k
  have H := joint_limit A B t m i j r d D (B t^2/2) Z K hi hj hd hg ht (hmax m)
    hD hb he hM hZ σ η P Q hs hn hp hc hz
  exact ⟨H.1,H.2,iid_joint_limit A B t m i j r d D (B t^2/2) Z K hi hj hd hg ht
    (hmax m) hD hb he hM hZ σ η P Q hs hn hp hc hz⟩

#print axioms compact_limits
theorem native_normalization :
    0 < NativeZeroWindow.tail 0 ∧
    IsLUB {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} (NativeZeroWindow.tail 0) := by
  have hp : 0 < 1/(2*π) := by positivity
  obtain ⟨T,hT,ht,hpos⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((tail_upper (1/(2*π)+1) (by linarith)).and
      ((tendsto_order.mp tail_limit).1 0 hp))).exists
  have hu : 0 < T := by linarith
  have hlog := Real.log_pos hT
  have htail : 0 < NativeZeroWindow.tail T :=
    pos_of_mul_pos_left hpos (div_nonneg hu.le hlog.le)
  have hbd : BddAbove {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t} := by
    refine ⟨mass 0 T + NativeZeroWindow.tail T,?_⟩
    rintro _ ⟨u,h0,rfl⟩
    rcases le_total u T with h | h
    · exact (mass_mono 0 u T h0 h).trans (le_add_of_nonneg_right htail.le)
    have he : mass 0 u = mass 0 T + mass T u := split_sum _ _ _ hu.le h _
    rw [he]
    exact add_le_add le_rfl (ht.2 u h)
  have hz := isLUB_csSup (show {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t}.Nonempty
    from ⟨_,0,le_rfl,rfl⟩) hbd
  refine ⟨?_,hz⟩
  rw [tail_exact T (NativeZeroWindow.tail 0) hu.le hz] at htail
  exact lt_of_le_of_lt (show 0 ≤ mass 0 T by unfold mass; positivity) (sub_pos.mp htail)

#print axioms native_normalization
theorem native_limits {I : Type} [TopologicalSpace I] [CompactSpace I]
    (A B : I → ℝ) (t m : I) (D : ℝ)
    (ca : Continuous (fun k => A k^2/2)) (cb : Continuous (fun k => B k^2/2))
    (hp0 : 0 < A t^2/2) (ht : A t^2/2 = B t^2/2)
    (hD : B m^2/2-A m^2/2 = D) (hpos : 0 < D)
    (hb : ∀ k, |A k^2/2-B k^2/2| ≤ D) (hmax : ∀ k, B k^2/2 ≤ B t^2/2) :
    ∃ i j : I, ∃ r d : ℝ, i ≠ j ∧ 0 ≤ r ∧ 0 < d ∧
      (∀ k, |r*(A k^2/2)-B k^2/2| ≤ d) ∧
      (∀ x : ℝ, d ≤ max |x*(A i^2/2)-B i^2/2| |x*(A j^2/2)-B j^2/2|) ∧
    ∀ (K : ℝ) (σ η : ℝ → ℝ) (P Q : ℝ → I → ℝ),
    Tendsto σ atTop (𝓝 0) → Tendsto η atTop (𝓝 0) → (∀ᶠ T in atTop, 0 < σ T) →
    (∀ᶠ T in atTop, ∀ k, |P T k| ≤ K ∧ |Q T k| ≤ K ∧
      |A k| ≤ K ∧ |B k| ≤ K ∧ |P T k-A k| ≤ η T ∧ |Q T k-B k| ≤ η T) →
    let Z := NativeZeroWindow.tail 0
    let pick : Bool → I := fun b => if b then i else j
    Tendsto (fun T => sSup (scores T (σ T) Z (P T) (Q T))) atTop (𝓝 (√d/(8*π*Z))) ∧
    Tendsto (fun T => sSup (scores T (σ T) Z (P T ∘ pick) (Q T ∘ pick))) atTop
      (𝓝 (√d/(8*π*Z))) ∧
    ∀ (n : ℝ → ℕ) (τ : ℝ),
    Tendsto (fun T => (n T : ℝ)*(NativeZeroWindow.tail (√(1/d)*T)/Z)) atTop (𝓝 τ) →
    Tendsto (fun T => sInf (risks T (σ T) Z (P T) (Q T) (n T))) atTop (𝓝 (exp (-τ)/2)) ∧
    Tendsto (fun T => sInf (risks T (σ T) Z (P T ∘ pick) (Q T ∘ pick) (n T))) atTop
      (𝓝 (exp (-τ)/2)) := by
  obtain ⟨i,j,r,d,hne,hr,hd,he,hmin,hlim⟩ :=
    compact_limits A B t m D ca cb hp0 ht hD hpos hb hmax
  refine ⟨i,j,r,d,hne,hr,hd,he,hmin,?_⟩
  intro K σ η P Q hs hn hp hc
  exact hlim _ K native_normalization.1 σ η P Q hs hn hp hc native_normalization.2

#print axioms native_limits
#print axioms window_flow
#print axioms matched_windows
#print axioms cosine_transfer
#print axioms clock_transfer
#print axioms square_limit
#print axioms density_integral
end NativeClockMass
