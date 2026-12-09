/- GID: D5/S3/Geometry/LineAllEvenTenPoint/SpatialLiftDeficit
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Spatial Lift Deficit). -/
import D5.S3.Geometry.LineAllEvenTenPoint.QuotientSweep
import D5.S3.Geometry.LineAllEvenTenPoint.LiftSweepDeficit
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-! Fiber weights and simultaneous lift deficits for an actual spatial configuration. -/

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section
open scoped Classical BigOperators

def fiberWeights {A B : Type*} (S : Finset A) (q : A → B) (p : ℕ → B) : Weights :=
  List.ofFn fun i : Fin 6 => (S.filter fun a => q a = p i).card

theorem fiberWeights_mem_tenWeights {A B : Type*} {S : Finset A} (q : A → B)
    (p : ℕ → B) (hCard : S.card = 10)
    (hcover : ∀ b, b ∈ S.image q ↔ ∃ i < 6, p i = b)
    (hinj : Function.Injective (fun i : Fin 6 => p i)) :
    fiberWeights S q p ∈ tenWeights := by
  apply mem_positiveCompositions.mpr
  refine ⟨by simp [fiberWeights], ?_, ?_⟩
  · rw [fiberWeights, List.sum_ofFn, ← hCard, Finset.card_eq_sum_card_image q S]
    have himage : (Finset.univ : Finset (Fin 6)).image (fun i : Fin 6 => p i) = S.image q := by
      ext b
      simp only [Finset.mem_image, Finset.mem_univ, true_and, hcover]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩
    rw [← himage, Finset.sum_image (fun i _ j _ h => hinj h)]
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    obtain ⟨a, ha, hq⟩ := Finset.mem_image.mp ((hcover (p i)).mpr ⟨i, i.isLt, rfl⟩)
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hq⟩⟩

theorem getElem?_fiberWeights {A B : Type*} (S : Finset A) (q : A → B) (p : ℕ → B)
    {i : ℕ} (hi : i < 6) :
    (fiberWeights S q p)[i]?.getD 0 = (S.filter fun a => q a = p i).card := by
  simp only [fiberWeights, List.getElem?_ofFn, dite_eq_left hi, Option.getD_some]

section Spatial

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev QuotientPlane (d : V) := V ⧸ Submodule.span ℝ {d}

def baseCoordinates {d : V} (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) : V →ₗ[ℝ] ℝ × ℝ :=
  e.toLinearMap.comp (directionProjection d)

def baseScore {d : V} (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (s : ℝ) (a : V) : ℝ :=
  (baseCoordinates e a).2 - s * (baseCoordinates e a).1

def spatialLiftScore {d : V} (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ)
    (height : V →ₗ[ℝ] ℝ) (t : ℝ) (a : V) : ℝ :=
  height a - t * (baseCoordinates e a).1

theorem exists_spatialLiftDirection {d : V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (height : V →ₗ[ℝ] ℝ) (hh : height d = 1)
    (s t : ℝ) : ∃ w : V, baseCoordinates e w = (1, s) ∧ height w = t := by
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective (Submodule.span ℝ {d}) (e.symm (1, s))
  have he : baseCoordinates e v = (1, s) := by
    change e (directionProjection d v) = (1, s)
    rw [show directionProjection d v = e.symm (1, s) from hv, e.apply_symm_apply]
  have hzero : baseCoordinates e d = 0 := by
    change e ((Submodule.span ℝ {d}).mkQ d) = 0
    have hq : directionProjection d d = directionProjection d 0 :=
      directionProjection_eq_iff.mpr ⟨-1, by simp⟩
    change e (directionProjection d d) = 0
    rw [hq, map_zero, map_zero]
  refine ⟨v + (t - height v) • d, ?_, ?_⟩
  · rw [map_add, map_smul, he, hzero, smul_zero, add_zero]
  · rw [map_add, map_smul, hh, smul_eq_mul, mul_one, add_sub_cancel]

theorem eq_of_baseCoordinates_eq_height_eq {d : V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (height : V →ₗ[ℝ] ℝ) (hh : height d = 1)
    {a b : V} (hbase : baseCoordinates e a = baseCoordinates e b)
    (hheight : height a = height b) : a = b := by
  have hq : directionProjection d a = directionProjection d b := e.injective hbase
  obtain ⟨c, hc⟩ := directionProjection_eq_iff.mp hq
  have hz := congrArg height hc
  rw [map_sub, map_smul, hh, smul_eq_mul, mul_one, hheight, sub_self] at hz
  rw [← hz, zero_smul] at hc
  exact (sub_eq_zero.mp hc).symm

theorem spatialScores_eq_iff_projection {d : V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (height : V →ₗ[ℝ] ℝ) (hh : height d = 1)
    {s t : ℝ} {w : V} (hw : baseCoordinates e w = (1, s)) (ht : height w = t)
    {a b : V} :
    (baseScore e s a, spatialLiftScore e height t a) =
      (baseScore e s b, spatialLiftScore e height t b) ↔
      directionProjection w a = directionProjection w b := by
  rw [directionProjection_eq_iff]
  constructor
  · intro h
    have hs := congrArg Prod.fst h
    have hz := congrArg Prod.snd h
    change (baseCoordinates e a).2 - s * (baseCoordinates e a).1 =
      (baseCoordinates e b).2 - s * (baseCoordinates e b).1 at hs
    change height a - t * (baseCoordinates e a).1 =
      height b - t * (baseCoordinates e b).1 at hz
    let c := (baseCoordinates e b).1 - (baseCoordinates e a).1
    refine ⟨c, eq_of_baseCoordinates_eq_height_eq e height hh ?_ ?_⟩
    · rw [map_sub, map_smul, hw]
      apply Prod.ext
      · change c = c * 1
        rw [mul_one]
      · change (baseCoordinates e b).2 - (baseCoordinates e a).2 = c * s
        dsimp [c]
        linarith only [hs, show ((baseCoordinates e b).1 - (baseCoordinates e a).1) * s =
          s * (baseCoordinates e b).1 - s * (baseCoordinates e a).1 by ring]
    · rw [map_sub, map_smul, ht, smul_eq_mul]
      dsimp [c]
      linarith only [hz, show ((baseCoordinates e b).1 - (baseCoordinates e a).1) * t =
          t * (baseCoordinates e b).1 - t * (baseCoordinates e a).1 by ring]
  · rintro ⟨c, hc⟩
    have hb := congrArg (baseCoordinates e) hc
    have hz := congrArg height hc
    rw [map_sub, map_smul, hw] at hb
    rw [map_sub, map_smul, ht, smul_eq_mul] at hz
    have hx : (baseCoordinates e b).1 - (baseCoordinates e a).1 = c := by
      simpa using congrArg Prod.fst hb
    have hy : (baseCoordinates e b).2 - (baseCoordinates e a).2 = c * s := by
      simpa using congrArg Prod.snd hb
    apply Prod.ext
    · change (baseCoordinates e a).2 - s * (baseCoordinates e a).1 =
        (baseCoordinates e b).2 - s * (baseCoordinates e b).1
      rw [← hx] at hy
      linarith only [hy, show ((baseCoordinates e b).1 - (baseCoordinates e a).1) * s =
        s * (baseCoordinates e b).1 - s * (baseCoordinates e a).1 by ring]
    · change height a - t * (baseCoordinates e a).1 =
        height b - t * (baseCoordinates e b).1
      rw [← hx] at hz
      linarith only [hz, show ((baseCoordinates e b).1 - (baseCoordinates e a).1) * t =
        t * (baseCoordinates e b).1 - t * (baseCoordinates e a).1 by ring]

private theorem card_image_eq_of_eq_iff {A B C : Type*} [DecidableEq B] [DecidableEq C] (S : Finset A) (f : A → B) (g : A → C)
    (h : ∀ a ∈ S, ∀ b ∈ S, f a = f b ↔ g a = g b) :
    (S.image f).card = (S.image g).card := by
  choose a ha using fun x (hx : x ∈ S.image f) => Finset.mem_image.mp hx
  refine Finset.card_bij (fun x hx => g (a x hx)) (fun x hx => Finset.mem_image_of_mem g (ha x hx).1)
    ?_ ?_
  · intro x hx y hy he
    rw [← (ha x hx).2, ← (ha y hy).2]
    exact (h _ (ha x hx).1 _ (ha y hy).1).mpr he
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨f b, Finset.mem_image_of_mem f hb, ?_⟩
    exact (h _ (ha _ _).1 _ hb).mp (ha _ _).2

theorem card_spatialScores {d : V} (S : Finset V)
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (height : V →ₗ[ℝ] ℝ) (hh : height d = 1)
    {s t : ℝ} {w : V} (hw : baseCoordinates e w = (1, s)) (ht : height w = t) :
    (S.image fun a => (baseScore e s a, spatialLiftScore e height t a)).card =
      (S.image (directionProjection w)).card :=
  card_image_eq_of_eq_iff S (fun a => (baseScore e s a, spatialLiftScore e height t a))
    (directionProjection w) fun _ _ _ _ => spatialScores_eq_iff_projection e height hh hw ht

theorem spatialLiftScore_injective_on_same_abscissa {d : V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (height : V →ₗ[ℝ] ℝ) (hh : height d = 1)
    {s t : ℝ} {a b : V} (hbase : baseScore e s a = baseScore e s b)
    (hx : (baseCoordinates e a).1 = (baseCoordinates e b).1)
    (hscore : spatialLiftScore e height t a = spatialLiftScore e height t b) : a = b := by
  unfold baseScore at hbase
  unfold spatialLiftScore at hscore
  rw [hx, sub_left_inj] at hbase hscore
  exact eq_of_baseCoordinates_eq_height_eq e height hh (Prod.ext hx hbase) hscore

end Spatial
end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.fiberWeights_mem_tenWeights
#print axioms LineAllEven42059.Sweep.RealSweep.getElem?_fiberWeights
#print axioms LineAllEven42059.Sweep.RealSweep.exists_spatialLiftDirection
#print axioms LineAllEven42059.Sweep.RealSweep.eq_of_baseCoordinates_eq_height_eq
#print axioms LineAllEven42059.Sweep.RealSweep.spatialScores_eq_iff_projection
#print axioms LineAllEven42059.Sweep.RealSweep.card_spatialScores
#print axioms LineAllEven42059.Sweep.RealSweep.spatialLiftScore_injective_on_same_abscissa

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section
open scoped Classical BigOperators

section Cardinality

variable {A : Type*}

def scoreFiber (S : Finset A) (base : A → ℝ) (l : ℝ) : Finset A :=
  S.filter fun a => base a = l

def scoreDeficit (S : Finset A) (base lift : A → ℝ) (l : ℝ) : ℕ :=
  (scoreFiber S base l).card - ((scoreFiber S base l).image lift).card

theorem card_scorePair_fiber (S : Finset A) (base lift : A → ℝ) (l : ℝ) :
    (((S.image fun a => (base a, lift a)).filter fun z => z.1 = l).card) =
      ((scoreFiber S base l).image lift).card := by
  have he : ((S.image fun a => (base a, lift a)).filter fun z => z.1 = l) =
      ((scoreFiber S base l).image lift).image (Prod.mk l) := by
    ext ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨hm, hl⟩ := Finset.mem_filter.mp h
      obtain ⟨a, ha, hxy⟩ := Finset.mem_image.mp hm
      refine Finset.mem_image.mpr ⟨y, Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨ha, (congrArg Prod.fst hxy).trans hl⟩, congrArg Prod.snd hxy⟩, Prod.ext hl.symm rfl⟩
    · intro h
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
      cases he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ha, hl⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, Prod.ext hl rfl⟩, rfl⟩
  rw [he, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

theorem sum_scoreDeficit (S : Finset A) (base lift : A → ℝ) :
    ∑ l ∈ S.image base, scoreDeficit S base lift l =
      S.card - (S.image fun a => (base a, lift a)).card := by
  simp only [scoreDeficit]
  rw [Finset.sum_tsub_distrib _ (fun _ _ => Finset.card_image_le)]
  have hS := Finset.card_eq_sum_card_image base S
  have hPairs := Finset.card_eq_sum_card_image Prod.fst (S.image fun a => (base a, lift a))
  rw [Finset.image_image] at hPairs
  change (S.image fun a => (base a, lift a)).card =
    ∑ l ∈ S.image base, ((S.image fun a => (base a, lift a)).filter fun z => z.1 = l).card
    at hPairs
  rw [hS, hPairs]
  simp only [scoreFiber, card_scorePair_fiber]

theorem sum_scoreDeficit_on_active (S : Finset A) (base lift : A → ℝ)
    (active : Finset ℝ) (hactive : active ⊆ S.image base)
    (hinactive : ∀ l ∈ S.image base, l ∉ active → Set.InjOn lift (scoreFiber S base l)) :
    ∑ l ∈ active, scoreDeficit S base lift l =
      S.card - (S.image fun a => (base a, lift a)).card := by
  rw [← sum_scoreDeficit]
  apply Finset.sum_subset hactive
  intro l hl hnot
  rw [scoreDeficit, Finset.card_image_of_injOn (hinactive l hl hnot), Nat.sub_self]

theorem lineDeficit_eq_scoreDeficit [LinearOrder A] (S : Finset A) (base lift : A → ℝ)
    (index : A → ℕ) (l : ℝ) :
    lineDeficit ((blocks (scoreFiber S base l).sort lift).map (List.map index)) =
      scoreDeficit S base lift l := by
  rw [lineDeficit_of_blocks _ _ _ (Finset.sort_nodup _ _)]
  simp [scoreDeficit, values]

theorem liftDeficit_eq_sum_scoreDeficit [LinearOrder A] (S : Finset A) (base lift : A → ℝ)
    (index : A → ℕ) (active : Finset ℝ) :
    liftDeficit (active.sort.map fun l =>
      (blocks (scoreFiber S base l).sort lift).map (List.map index)) =
      ∑ l ∈ active, scoreDeficit S base lift l := by
  simp only [liftDeficit, List.map_map, Function.comp_def, lineDeficit_eq_scoreDeficit]
  change ((active.sort : Multiset ℝ).map (scoreDeficit S base lift)).sum =
    (active.val.map (scoreDeficit S base lift)).sum
  rw [Finset.sort_eq]

end Cardinality

section Spatial

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A parallel quotient line is active when it contains two distinct
quotient points of the configuration. -/
def activeBaseScores {d : V} (S : Finset V) (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (s : ℝ) :
    Finset ℝ :=
  (S.image (baseScore e s)).filter fun l =>
    1 < ((scoreFiber S (baseScore e s) l).image (directionProjection d)).card

theorem liftScore_injective_on_inactive {d : V} (S : Finset V)
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (height : V →ₗ[ℝ] ℝ) (hh : height d = 1)
    {s t l : ℝ} (hl : l ∈ S.image (baseScore e s)) (hna : l ∉ activeBaseScores S e s) :
    Set.InjOn (spatialLiftScore e height t) (scoreFiber S (baseScore e s) l) := by
  have hc : ((scoreFiber S (baseScore e s) l).image (directionProjection d)).card ≤ 1 := by
    by_contra! h
    exact hna (Finset.mem_filter.mpr ⟨hl, h⟩)
  intro a ha b hb he
  obtain ⟨_, ha'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
  obtain ⟨_, hb'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
  have hq := Finset.card_le_one.mp hc _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha))
    _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hb))
  exact spatialLiftScore_injective_on_same_abscissa e height hh (ha'.trans hb'.symm)
    (congrArg (fun x => (e x).1) hq) he

/-- The exact aggregate deficit for all active parallel lines is the
deficit of the spatial quotient in the lift direction. -/
theorem sum_active_spatialLiftDeficit {d : V} (S : Finset V)
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (height : V →ₗ[ℝ] ℝ) (hh : height d = 1)
    {s t : ℝ} {w : V} (hw : baseCoordinates e w = (1, s)) (ht : height w = t) :
    ∑ l ∈ activeBaseScores S e s, scoreDeficit S (baseScore e s) (spatialLiftScore e height t) l =
      S.card - (S.image (directionProjection w)).card := by
  have hsub : activeBaseScores S e s ⊆ S.image (baseScore e s) := Finset.filter_subset _ _
  rw [sum_scoreDeficit_on_active S _ _ _ hsub
    (fun _ hl hna => liftScore_injective_on_inactive S e height hh hl hna)]
  rw [card_spatialScores S e height hh hw ht]

theorem sum_active_spatialLiftDeficit_pos_even {d : V} {S : Finset V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (height : V →ₗ[ℝ] ℝ) (hh : height d = 1)
    (hCard : Even S.card) (hLines : LineAllEven S)
    {s t : ℝ} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
    (hbase : baseScore e s a = baseScore e s b)
    (hlift : spatialLiftScore e height t a = spatialLiftScore e height t b) :
    let n := ∑ l ∈ activeBaseScores S e s,
      scoreDeficit S (baseScore e s) (spatialLiftScore e height t) l
    0 < n ∧ n % 2 = 0 := by
  obtain ⟨w, hw, ht⟩ := exists_spatialLiftDirection e height hh s t
  have hwn : w ≠ 0 := by
    intro he
    subst w
    have h := congrArg Prod.fst hw
    simp at h
  have hq := (spatialScores_eq_iff_projection e height hh hw ht).mp (Prod.ext hbase hlift)
  have hlt : (S.image (directionProjection w)).card < S.card :=
    lt_of_le_of_ne Finset.card_image_le (fun he => hne (Finset.injOn_of_card_image_eq he ha hb hq))
  change 0 < _ ∧ _ % 2 = 0
  rw [sum_active_spatialLiftDeficit S e height hh hw ht]
  obtain ⟨k, hk⟩ := hCard
  obtain ⟨m, hm⟩ := hLines w hwn
  omega

end Spatial
end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.card_scorePair_fiber
#print axioms LineAllEven42059.Sweep.RealSweep.sum_scoreDeficit
#print axioms LineAllEven42059.Sweep.RealSweep.sum_scoreDeficit_on_active
#print axioms LineAllEven42059.Sweep.RealSweep.lineDeficit_eq_scoreDeficit
#print axioms LineAllEven42059.Sweep.RealSweep.liftDeficit_eq_sum_scoreDeficit
#print axioms LineAllEven42059.Sweep.RealSweep.liftScore_injective_on_inactive
#print axioms LineAllEven42059.Sweep.RealSweep.sum_active_spatialLiftDeficit
#print axioms LineAllEven42059.Sweep.RealSweep.sum_active_spatialLiftDeficit_pos_even
