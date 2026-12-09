/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFoldedChain
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFoldedChain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gluing the slack of edge 47 to the next root yields an affine recurrence simultaneously on rational and signed integral coordinates. The chain admits exactly an explicit open interval of roots, on every common grid. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFoldedSpectrum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFoldedChain
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedInterval ColorSameLayerWire
open ColorSameLayerExpansion (grid)
abbrev Block := Fin 107 → A
abbrev Chain (m : ℕ) := Fin (m+1) → Block

def tip (f : Block) := 1-f (coord 0 2)-f (coord 4 2)
def fits {m : ℕ} (f : Chain m) := (∀ i, model (f i)) ∧
  (∀ i : Fin m, f i.castSucc (slack 47)+f i.succ (coord 0 2)=1) ∧ good (tip (f (Fin.last m)))
def onGrid {m : ℕ} (D : ℕ) (f : Chain m) := ∀ i j, grid D (f i j)
def admits (m D : ℕ) := ∃ f : Chain m, fits f ∧ onGrid D f

def iter {R : Type*} [Ring R] (x : R) : ℕ → R
  | 0 => x
  | i+1 => 4*iter x i-1

theorem drift {R : Type*} [CommRing R] (x : R) (i : ℕ) :
    3*iter x i-1=4^i*(3*x-1) := by
  induction i with
  | zero => simp [iter]
  | succ i ih => rw [iter,pow_succ]; linear_combination 4*ih

private theorem tip_eq {f : Block} (h : model f) : tip f=3*mass f-1 := by
  unfold tip
  rw [(ports h).2.2.1]
  unfold mass; ring

theorem roots {m : ℕ} {f : Chain m} (h : fits f) (i : Fin (m+1)) :
    mass (f i)=iter (mass (f 0)) i.val := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have glue := h.2.1 j
    rw [(ports (h.1 _)).2.2.2] at glue
    rw [Fin.val_succ,iter,←show mass (f j.castSucc)=iter (mass (f 0)) j.val from ih]
    change 1-f j.succ (coord 0 2)=_
    linear_combination -glue

private theorem iter_fst (x : A) (i : ℕ) : (iter x i).1=iter x.1 i := by
  induction i with
  | zero => rfl
  | succ i ih => change 4*(iter x i).1-1=4*iter x.1 i-1; rw [ih]

def window (m : ℕ) (q : ℚ) := 0<3*q-1 ∧ 2*4^m*(3*q-1)<1

theorem root_window {m : ℕ} {f : Chain m} (h : fits f) : window m (mass (f 0)).1 := by
  let v := mass (f (Fin.last m))
  have terminal := h.2.2
  rw [tip_eq (h.1 _)] at terminal
  obtain ⟨nonneg,zero⟩ := terminal
  change 0≤3*v.1-1 at nonneg
  change 3*v.1-1=0 → 3*v.2-1=0 at zero
  have positive : 0<3*v.1-1 := by
    apply lt_of_le_of_ne nonneg
    intro eq
    have := zero eq.symm; omega
  have hi : v.1<1/2 := (interval (h.1 _)).2
  have id : 3*v.1-1=(4:ℚ)^m*(3*(mass (f 0)).1-1) := by
    dsimp only [v]; rw [roots h,iter_fst,Fin.val_last,drift]
  rw [id] at positive
  have pos : (0:ℚ)<4^m := by positivity
  exact ⟨(mul_pos_iff_of_pos_left pos).mp positive,by linarith only [hi,id]⟩

private theorem iter_grid {D : ℕ} {x : A} (hx : grid D x) (i : ℕ) : grid D (iter x i) := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨4*k-D,?_⟩
    change (D:ℚ)*(4*(iter x i).1-1)=_
    push_cast; linarith only [hk]

def build (m : ℕ) (x : A) : Chain m := fun i => KleinOctantFoldedSpectrum.lift (iter x i.val)

theorem build_spec (m : ℕ) (x : A) (win : window m x.1) : fits (build m x) ∧ mass (build m x 0)=x := by
  have bounds (i : Fin (m+1)) : 0<3*(iter x i.val).1-1 ∧ (iter x i.val).1<1/2 := by
    rw [iter_fst]
    have cap : (4:ℚ)^i.val≤4^m := pow_le_pow_right₀ (by norm_num) (by omega)
    have up := mul_le_mul_of_nonneg_right cap win.1.le
    have lo := mul_pos (show (0:ℚ)<4^i.val by positivity) win.1
    have eq := drift x.1 i.val
    exact ⟨by linarith only [eq,lo],by linarith only [eq,up,win.2]⟩
  have block (i : Fin (m+1)) := KleinOctantFoldedSpectrum.lift_spec (iter x i.val)
    (by linarith only [(bounds i).1]) (bounds i).2
  refine ⟨⟨fun i => (block i).1,?_,?_⟩,(block 0).2⟩
  · intro i
    have h0 := (ports (block i.castSucc).1).2.2.2
    have h1 := (block i.succ).2
    rw [(block i.castSucc).2] at h0
    change 1-build m x i.succ (coord 0 2)=4*iter x i.val-1 at h1
    change build m x i.castSucc (slack 47)=4*iter x i.val-1 at h0
    rw [h0]; linear_combination -h1
  · unfold build; rw [tip_eq (block _).1,(block _).2]
    have pos := (bounds (Fin.last m)).1
    exact ⟨pos.le,fun eq => (pos.ne' eq).elim⟩

theorem build_grid {m D : ℕ} {x : A} (hx : grid D x) : onGrid D (build m x) :=
  fun i j => KleinOctantFoldedSpectrum.lift_grid D _ (iter_grid hx i.val) j


end D5.S3.Geometry.AngularReadouts.KleinOctantFoldedChain
