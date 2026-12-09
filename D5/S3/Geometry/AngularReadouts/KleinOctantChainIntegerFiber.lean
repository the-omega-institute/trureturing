/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantChainIntegerFiber
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantChainIntegerFiber
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed rational grid witness has infinitely many signed lifts. The least possible absolute value of the final edge-47 integer coordinate is exactly (4^(m+1)-1)/3, also on every feasible grid. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantChainSpectrum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantChainIntegerFiber
set_option autoImplicit false

open ColorSameLayerWire KleinOctantThirdsLink KleinOctantFoldedInterval KleinOctantFoldedChain
open ColorSameLayerExpansion (grid)
def lastInteger {m : ℕ} (f : Chain m) := (f (Fin.last m) (slack 47)).2
def limit (m : ℕ) : ℤ := ((4:ℤ)^(m+1)-1)/3

private theorem snd_iter (x : A) (i : ℕ) : (iter x i).2=iter x.2 i := by
  induction i with
  | zero => rfl
  | succ i ih => change 4*(iter x i).2-1=4*iter x.2 i-1; rw [ih]

private theorem last_eq {m : ℕ} {f : Chain m} (h : fits f) :
    3*lastInteger f-1=4^(m+1)*(3*(mass (f 0)).2-1) := by
  have eq := congrArg Prod.snd (ports (h.1 (Fin.last m))).2.2.2
  change lastInteger f=4*(mass (f (Fin.last m))).2-1 at eq
  rw [roots h,snd_iter,Fin.val_last] at eq
  rw [eq]; exact drift _ (m+1)

theorem forced {m : ℕ} {f : Chain m} (h : fits f) : limit m≤|lastInteger f| := by
  let P : ℤ := 4^(m+1)
  have pos : 0<P := by dsimp [P]; positivity
  have eq : 3*lastInteger f-1=P*(3*(mass (f 0)).2-1) := last_eq h
  by_cases nonpos : (mass (f 0)).2≤0
  · have hq := mul_le_mul_of_nonneg_left (show 3*(mass (f 0)).2-1≤ -1 by omega) pos.le
    change (P-1)/3≤_
    have habs := neg_le_abs (lastInteger f)
    rw [←eq,mul_neg_one] at hq; omega
  · have hq := mul_le_mul_of_nonneg_left (show 2≤3*(mass (f 0)).2-1 by omega) pos.le
    change (P-1)/3≤_
    have habs := le_abs_self (lastInteger f)
    rw [←eq] at hq; omega

theorem attained {m D : ℕ} (h : admits m D) : ∃ f : Chain m, fits f ∧ onGrid D f ∧ |lastInteger f|=limit m := by
  obtain ⟨g,hg,gg⟩ := h
  let x : A := ((mass (g 0)).1,0)
  have yes := build_spec m x (root_window hg)
  have eq := last_eq yes.1
  rw [yes.2] at eq
  change 3*lastInteger (build m x)-1=(4:ℤ)^(m+1)*(3*0-1) at eq
  have pos : (0:ℤ)<4^(m+1) := by positivity
  refine ⟨_,yes.1,build_grid (x:=x) (KleinOctantChainSpectrum.root_grid gg),?_⟩
  norm_num only [mul_zero,zero_sub,mul_neg_one] at eq
  unfold limit
  rw [abs_of_nonpos (by linarith : lastInteger (build m x)≤0)]
  omega

theorem infinite_lifts {m D : ℕ} (h : admits m D) :
    ∃ F : ℤ → Chain m, Function.Injective F ∧ (∀ z, fits (F z) ∧ onGrid D (F z)) ∧
      ∀ u v i k, (F u i k).1=(F v i k).1 := by
  obtain ⟨g,hg,gg⟩ := h
  let x (z : ℤ) : A := ((mass (g 0)).1,z)
  let F (z : ℤ) := build m (x z)
  have ok (z : ℤ) := build_spec m (x z) (root_window hg)
  refine ⟨F,?_,fun z => ⟨(ok z).1,build_grid (x:=x z) (KleinOctantChainSpectrum.root_grid gg)⟩,?_⟩
  · intro u v eq
    have hj := congrArg (fun f : Chain m => mass (f 0)) eq
    change mass (build m (x u) 0)=mass (build m (x v) 0) at hj
    rw [(ok u).2,(ok v).2] at hj
    exact congrArg Prod.snd hj
  · intro u v i k
    have independence (j : ℕ) : (iter (x u) j).1=(iter (x v) j).1 := by
      induction j with
      | zero => rfl
      | succ j ih => change 4*(iter (x u) j).1-1=4*(iter (x v) j).1-1; rw [ih]
    exact KleinOctantFoldedSpectrum.lift_fst _ _ (independence i.val) k


end D5.S3.Geometry.AngularReadouts.KleinOctantChainIntegerFiber
