/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantBlockCut
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantBlockCut
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Splicing the rational halves of two projected grid chains at a block boundary forces equality of their initial roots. Distinct feasible roots therefore give an identity minor in the physical block order. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantEndpointLifts
import Mathlib.LinearAlgebra.Matrix.Rank

namespace D5.S3.Geometry.AngularReadouts.KleinOctantBlockCut
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedInterval KleinOctantFoldedChain
open KleinOctantEndpointLifts KleinOctantChainSpectrum ColorSameLayerWire

abbrev Arrays (m : ℕ) := Fin (m+1) → Array107 ℚ
def read {m : ℕ} (f : Chain m) : Arrays m := fun i j => (f i j).1
def splice {m : ℕ} (c : Fin m) (a b : Arrays m) : Arrays m :=
  fun i => if i.val≤c.val then a i else b i

private theorem iter_inj (i : ℕ) : Function.Injective (fun x : ℚ => iter x i) := by
  induction i with
  | zero => exact fun _ _ e => e
  | succ i ih =>
    intro x y e
    apply ih
    change 4*iter x i-1=4*iter y i-1 at e
    linarith

private theorem first (x : A) (i : ℕ) : (iter x i).1=iter x.1 i := by
  induction i with
  | zero => rfl
  | succ i ih => change 4*(iter x i).1-1=4*iter x.1 i-1; rw [ih]

theorem glue_collision {m : ℕ} {f g : Chain m} (c : Fin m) (hf : fits f) (hg : fits g)
    (link : (f c.castSucc (slack 47)).1+(g c.succ (coord 0 2)).1=1) :
    (mass (f 0)).1=(mass (g 0)).1 := by
  have right := congrArg Prod.fst (hg.2.1 c)
  change (g c.castSucc (slack 47)).1+(g c.succ (coord 0 2)).1=1 at right
  have p := congrArg Prod.fst (ports (hf.1 c.castSucc)).2.2.2
  have q := congrArg Prod.fst (ports (hg.1 c.castSucc)).2.2.2
  change (f c.castSucc (slack 47)).1=4*(mass (f c.castSucc)).1-1 at p
  change (g c.castSucc (slack 47)).1=4*(mass (g c.castSucc)).1-1 at q
  rw [roots hf,first] at p
  rw [roots hg,first] at q
  apply iter_inj c.val
  change iter (mass (f 0)).1 c.val=iter (mass (g 0)).1 c.val
  simp only [Fin.val_castSucc] at p q
  linarith only [link,right,p,q]

theorem collision {m : ℕ} {f g : Chain m} (c : Fin m) (hf : fits f) (hg : fits g)
    (ok : projects (splice c (read f) (read g))) : (mass (f 0)).1=(mass (g 0)).1 := by
  obtain ⟨q,hq,eq⟩ := ok
  apply glue_collision c hf hg
  have link := congrArg Prod.fst (hq.2.1 c)
  change (q c.castSucc (slack 47)).1+(q c.succ (coord 0 2)).1=1 at link
  rw [eq,eq] at link
  simpa [splice,read] using link

open scoped Classical in
theorem identity_minor {m D N : ℕ} (c : Fin m) (k : Fin N → ℤ)
    (inj : Function.Injective k) (yes : ∀ i, rootAt m D (k i)) :
    ∃ f : Fin N → Chain m, (∀ i, fits (f i) ∧ onGrid D (f i)) ∧
    ∀ i j, projects (splice c (read (f i)) (read (f j))) ↔ i=j := by
  choose f hf hg hroot using yes
  refine ⟨f,fun i => ⟨hf i,hg i⟩,fun i j => ⟨fun h => ?_,?_⟩⟩
  · have eq := collision c (hf i) (hf j) h
    exact inj (by exact_mod_cast (show (k i:ℚ)=(k j:ℚ) by rw [←hroot,←hroot,eq]))
  · rintro rfl
    exact ⟨f i,hf i,fun u j => by simp [splice,read]⟩

open scoped Classical in
/-- A factorization at the cut may use arbitrary rational-valued functions
of the corresponding halves. Restricting to the sampled halves already
forces at least one summand per distinct feasible root. -/
theorem factor_width {m D N w : ℕ} (c : Fin m) (k : Fin N → ℤ)
    (inj : Function.Injective k) (yes : ∀ i, rootAt m D (k i))
    (L : Chain m → Fin w → ℚ) (R : Fin w → Chain m → ℚ)
    (fac : ∀ f g : Chain m, fits f → onGrid D f → fits g → onGrid D g →
      (if projects (splice c (read f) (read g)) then (1:ℚ) else 0)=∑ s, L f s*R s g) : N≤w := by
  obtain ⟨f,good,test⟩ := identity_minor c k inj yes
  let l : Matrix (Fin N) (Fin w) ℚ := Matrix.of fun i s => L (f i) s
  let r : Matrix (Fin w) (Fin N) ℚ := Matrix.of fun s j => R s (f j)
  have eq : (1 : Matrix (Fin N) (Fin N) ℚ)=l*r := by
    ext i j
    have e := fac (f i) (f j) (good i).1 (good i).2 (good j).1 (good j).2
    simpa only [test i j,Matrix.one_apply,Matrix.mul_apply,l,r,Matrix.of_apply] using e
  have h := (Matrix.rank_mul_le_left l r).trans l.rank_le_card_width
  simpa only [←eq,Matrix.rank_one,Fintype.card_fin] using h

/-- Two blocks already have 2^n feasible roots with a denominator of n+O(1) bits. -/
def denominator (n : ℕ) := 24*(2^n+1)
def sample (n : ℕ) (i : Fin (2^n)) : ℤ := 8*((2:ℤ)^n+1)+1+i.val

theorem sample_exact (n : ℕ) (k : ℤ) : rootAt 1 (denominator n) k ↔ ∃ i, sample n i=k := by
  have pos : 0<denominator n := by unfold denominator; positivity
  rw [root_iff _ _ _ pos]
  have cast : ((denominator n:ℕ):ℤ)=24*((2:ℤ)^n+1) := by simp [denominator]
  rw [cast]
  norm_num only [pow_one]
  constructor
  · rintro ⟨lo,hi⟩
    let j := k-(8*((2:ℤ)^n+1)+1)
    have hj : 0≤j := by dsimp [j]; omega
    have cap : j<(2:ℤ)^n := by dsimp [j]; omega
    have le : j.toNat<2^n := by exact_mod_cast (show (j.toNat:ℤ)<(2:ℤ)^n by rwa [Int.toNat_of_nonneg hj])
    exact ⟨⟨j.toNat,le⟩,by simp [sample,Int.toNat_of_nonneg hj,j]⟩
  · rintro ⟨i,rfl⟩
    have hi : (i.val:ℤ)<(2:ℤ)^n := by exact_mod_cast i.isLt
    unfold sample; constructor <;> omega

open scoped Classical in
theorem exponential {n w : ℕ} (L : Chain 1 → Fin w → ℚ) (R : Fin w → Chain 1 → ℚ)
    (fac : ∀ f g : Chain 1, fits f → onGrid (denominator n) f → fits g → onGrid (denominator n) g →
      (if projects (splice 0 (read f) (read g)) then (1:ℚ) else 0)=∑ s, L f s*R s g) : 2^n≤w := by
  apply factor_width 0 (sample n) _ (fun i => (sample_exact n _).2 ⟨i,rfl⟩) L R fac
  intro i j same
  apply Fin.ext
  unfold sample at same
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantBlockCut
