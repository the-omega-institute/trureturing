/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPortCuts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPortCuts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Any cut separating the complete adjacent port words exposes all feasible roots, even if every other coordinate is interleaved. Every nonconstant whole-block partition has such a cut. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantOrderSpectrum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPortCuts
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedChain KleinOctantFoldedInterval KleinOctantEndpointLifts
open KleinOctantBlockCut
variable {m : ℕ}

open scoped Classical in
private theorem root_width {h w : ℕ} (join : Chain m → Chain m → Arrays m)
    (same : ∀ f, join f f=read f)
    (collision : ∀ f g, fits f → fits g → projects (join f g) → (mass (f 0)).1=(mass (g 0)).1)
    (L : Chain m → Fin w → ℚ) (R : Fin w → Chain m → ℚ)
    (fac : ∀ f g, fits f → onGrid (KleinOctantOrderSpectrum.denominator m h) f →
      fits g → onGrid (KleinOctantOrderSpectrum.denominator m h) g →
      (if projects (join f g) then (1:ℚ) else 0)=∑ s, L f s*R s g) :
    KleinOctantOrderSpectrum.count h≤w := by
  let N := KleinOctantOrderSpectrum.count h
  let k := KleinOctantOrderSpectrum.sample m h
  have yes (i : Fin N) : KleinOctantChainSpectrum.rootAt m (KleinOctantOrderSpectrum.denominator m h) (k i) :=
    (KleinOctantOrderSpectrum.spectrum m h _).2 ⟨i,rfl⟩
  choose f hf gr root using yes
  have accept (i j : Fin N) : projects (join (f i) (f j)) ↔ i=j := by
    constructor
    · intro ok
      have e := collision (f i) (f j) (hf i) (hf j) ok
      have sameK : (k i:ℚ)=(k j:ℚ) := by rw [←root,←root,e]
      have si : k i=k j := by exact_mod_cast sameK
      apply Fin.ext
      unfold k KleinOctantOrderSpectrum.sample at si
      omega
    · rintro rfl
      rw [same]; exact ⟨f i,hf i,fun _ _ => rfl⟩
  let a : Matrix (Fin N) (Fin w) ℚ := Matrix.of fun i s => L (f i) s
  let b : Matrix (Fin w) (Fin N) ℚ := Matrix.of fun s j => R s (f j)
  have eq : (1 : Matrix (Fin N) (Fin N) ℚ)=a*b := by
    ext i j
    simpa only [accept,Matrix.one_apply,Matrix.mul_apply,a,b,Matrix.of_apply]
      using fac (f i) (f j) (hf i) (gr i) (hf j) (gr j)
  simpa only [←eq,Matrix.rank_one,Fintype.card_fin,N] using
    ((Matrix.rank_mul_le_left a b).trans a.rank_le_card_width)

open scoped Classical in
/-- Other coordinates of a mixed input can come from any interleaving. -/
theorem port_width {h w : ℕ} (c : Fin m) (join : Chain m → Chain m → Arrays m)
    (same : ∀ f, join f f=read f)
    (left : ∀ f g, join f g c.castSucc (slack 47)=(f c.castSucc (slack 47)).1)
    (right : ∀ f g, join f g c.succ (coord 0 2)=(g c.succ (coord 0 2)).1)
    (L : Chain m → Fin w → ℚ) (R : Fin w → Chain m → ℚ)
    (fac : ∀ f g, fits f → onGrid (KleinOctantOrderSpectrum.denominator m h) f →
      fits g → onGrid (KleinOctantOrderSpectrum.denominator m h) g →
      (if projects (join f g) then (1:ℚ) else 0)=∑ s, L f s*R s g) :
    KleinOctantOrderSpectrum.count h≤w := by
  apply root_width join same _ L R fac
  rintro f g hf hg ⟨q,ok,eq⟩
  have pair := congrArg Prod.fst (ok.2.1 c)
  change (q c.castSucc (slack 47)).1+(q c.succ (coord 0 2)).1=1 at pair
  rw [eq,eq,left,right] at pair
  exact glue_collision c hf hg pair

open scoped Classical in
/-- Two physical color words of vertex four both equal the same freely
varying root. Splitting those words detects all roots within the first block. -/
theorem repeated_word_width {h w : ℕ} (join : Chain m → Chain m → Arrays m)
    (same : ∀ f, join f f=read f)
    (left : ∀ f g, join f g 0 (coord 4 0)=(f 0 (coord 4 0)).1)
    (right : ∀ f g, join f g 0 (coord 4 1)=(g 0 (coord 4 1)).1)
    (L : Chain m → Fin w → ℚ) (R : Fin w → Chain m → ℚ)
    (fac : ∀ f g, fits f → onGrid (KleinOctantOrderSpectrum.denominator m h) f →
      fits g → onGrid (KleinOctantOrderSpectrum.denominator m h) g →
      (if projects (join f g) then (1:ℚ) else 0)=∑ s, L f s*R s g) :
    KleinOctantOrderSpectrum.count h≤w := by
  apply root_width join same _ L R fac
  rintro f g hf hg ⟨q,ok,eq⟩
  have a := congrArg Prod.fst (KleinOctantFoldedInterval.ports (ok.1 0)).1
  have b := congrArg Prod.fst (KleinOctantFoldedInterval.ports (ok.1 0)).2.1
  change (q 0 (coord 4 0)).1=_ at a
  change (q 0 (coord 4 1)).1=_ at b
  rw [eq,left] at a
  rw [eq,right] at b
  exact (congrArg Prod.fst (KleinOctantFoldedInterval.ports (hf.1 0)).1).symm.trans
    ((a.trans b.symm).trans (congrArg Prod.fst (KleinOctantFoldedInterval.ports (hg.1 0)).2.1))

/-- Every nontrivial partition of the path crosses at least one link. -/
theorem adjacent (side : Fin (m+1) → Bool) (nonconst : ∃ i j, side i≠side j) :
    ∃ c : Fin m, side c.castSucc≠side c.succ := by
  by_contra! no
  have all (i : Fin (m+1)) : side i=side 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact (no j).symm.trans ih
  obtain ⟨i,j,neq⟩ := nonconst
  exact neq ((all i).trans (all j).symm)


end D5.S3.Geometry.AngularReadouts.KleinOctantPortCuts
