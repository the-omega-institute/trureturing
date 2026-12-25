/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralPhysicalMinimax
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralPhysicalMinimax
   mirror-E: none(waiver:literal-physical-orbit-deficiency)
   anchors: []
   utility: none
   digest: Sharp finite minimax total variation reconstruction error for all symmetric restrictions of the original physical signed words. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms
import D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteFibreMinimax
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation

namespace LiteralPhysicalMinimax
open scoped BigOperators
open ActualDiamondDecoder LiteralCategoryHistograms FiniteFibreMinimax
noncomputable section

variable {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
abbrev Words := ↥(physical R δ)
abbrev Labels := ↥((physical R δ).image wordSym)
abbrev Observations := ↥((physical R δ).image capCount)

def label (w : Words R δ) : Labels R δ :=
  ⟨wordSym w.val, Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩⟩

def observation (a : Labels R δ) : Observations R δ :=
  ⟨symCount a.val 0, by
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp a.property
    exact Finset.mem_image.mpr ⟨w,hw,by rw [←he,wordSym_count,count_cap]; rfl⟩⟩

theorem label_surj : Function.Surjective (label R δ) := by
  intro a
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp a.property
  exact ⟨⟨w,hw⟩, Subtype.ext he⟩

theorem observation_word (w : Words R δ) :
    (observation R δ (label R δ w)).val = capCount w.val := by
  change symCount (wordSym w.val) 0=_
  rw [wordSym_count,count_cap]
  rfl

theorem observation_surj : Function.Surjective (observation R δ) := by
  intro b
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp b.property
  exact ⟨label R δ ⟨w,hw⟩, Subtype.ext ((observation_word R δ ⟨w,hw⟩).trans he)⟩

theorem observation_fibre_card (hR : 2≤R.card) (b : Observations R δ) :
    (FiniteFibreMinimax.fibre (observation R δ) b).card = (orbitSet (n+2) b.val δ).card := by
  classical
  obtain ⟨w,hw,hb⟩ := Finset.mem_image.mp b.property
  let A := DiamondCapOwnedMarkGluing.CyclicFlags.typePositions w 2
  have hRA : R⊆A := (Finset.mem_filter.mp hw).2.1
  have hA : A.card=b.val := hb
  apply Finset.card_bij (fun a _=>a.val)
  · intro a ha
    have he := congrArg Subtype.val (Finset.mem_filter.mp ha).2
    obtain ⟨v,hv,hh⟩ := Finset.mem_image.mp a.property
    have hphys := physical_histogram_constraints R δ hR v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,?_⟩
    rw [←hh]
    simp only [wordSym_count]
    exact hphys.2.symm
  · intro a _ a' _ e
    exact Subtype.ext e
  · intro m hm
    have hm' : m∈orbitSet (n+2) A.card δ := by rwa [hA]
    rw [←physical_orbit_image R A δ hR hRA] at hm'
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hm'
    obtain ⟨hvP,hvA⟩ := Finset.mem_filter.mp hv
    let a : Labels R δ := label R δ ⟨v,hvP⟩
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
    apply Subtype.ext
    change symCount (wordSym v) 0=b.val
    rw [wordSym_count,count_cap,hvA,hA]

end
end LiteralPhysicalMinimax

namespace FiniteFibreMinimax
section Restriction
variable {W A B : Type*} [Fintype W] [Fintype A] [Fintype B] [DecidableEq W] [DecidableEq A] [DecidableEq B]

def uniformEvent (E : Finset W) (w : W) : ℚ :=
  if w∈E then 1/(E.card:ℚ) else 0

omit [Fintype W] in
theorem uniformEvent_nonneg (E : Finset W) (w : W) : 0≤uniformEvent E w := by
  unfold uniformEvent
  split <;> positivity

theorem uniformEvent_mass (E : Finset W) (h : E.Nonempty) : ∑ w,uniformEvent E w=1 := by
  have hc : (E.card:ℚ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr h)
  unfold uniformEvent
  rw [← Finset.sum_filter]
  simp [hc]

theorem uniformEvent_lift (g : W→A) (hg : Function.Surjective g) (E : Finset W)
    (hE : ∀ w v, g w=g v → (w∈E ↔ v∈E)) :
    liftDist g (pushDist g (uniformEvent E)) = uniformEvent E := by
  funext w
  rw [liftDist_at]
  unfold pushDist
  have hh (v : W) (hv : v∈fibre g (g w)) : uniformEvent E v = uniformEvent E w := by
    have he := hE v w (Finset.mem_filter.mp hv).2
    by_cases hv' : v∈E
    · simp [uniformEvent,hv',he.mp hv']
    · have hw' : w∉E := fun hw => hv' (he.mpr hw)
      simp [uniformEvent,hv',hw']
  rw [Finset.sum_congr rfl hh, Finset.sum_const, nsmul_eq_mul]
  change count g (g w)*uniformEvent E w*(1/count g (g w))=_
  field_simp [(count_pos g hg (g w)).ne']

omit [DecidableEq A] in
theorem prediction_observation (f : A→B) (p : A→ℚ) (a : A) :
    ∑ b, pushDist f p b * row f b a = prediction f p a := by
  unfold prediction pushDist fibre
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

omit [Fintype B] [DecidableEq W] in
theorem row_lift_nonneg (g : W→A) (hg : Function.Surjective g)
    (f : A→B) (hf : Function.Surjective f) (b : B) (w : W) :
    0≤liftDist g (row f b) w := by
  rw [liftDist_at]
  exact mul_nonneg (row_nonneg f hf b (g w)) (div_nonneg (by norm_num) (count_pos g hg (g w)).le)

omit [Fintype B] [DecidableEq W] in
theorem row_lift_mass (g : W→A) (hg : Function.Surjective g)
    (f : A→B) (hf : Function.Surjective f) (b : B) :
    ∑ w,liftDist g (row f b) w=1 := by
  rw [liftDist_mass g hg,row_sum f hf]

omit [DecidableEq W] in
theorem decode_prediction (g : W→A) (f : A→B) (p : A→ℚ) (w : W) :
    ∑ b, pushDist f p b * liftDist g (row f b) w =
      liftDist g (prediction f p) w := by
  simp only [liftDist_at]
  simp_rw [← mul_assoc, ← Finset.sum_mul, prediction_observation]

theorem event_upper (g : W→A) (hg : Function.Surjective g)
    (f : A→B) (hf : Function.Surjective f) (b : B)
    (hm : ∀ c,count f c≤count f b) (E : Finset W) (hNE : E.Nonempty)
    (hE : ∀ w v, g w=g v → (w∈E ↔ v∈E)) :
    (∑ w, |uniformEvent E w -
     (∑ c, pushDist f (pushDist g (uniformEvent E)) c * liftDist g (row f c) w)|)/2 ≤
        1-1/count f b := by
  let p := pushDist g (uniformEvent E)
  have hp : ∀ a,0≤p a := pushDist_nonneg g _ (uniformEvent_nonneg E)
  have hs : ∑ a,p a=1 := by
    change ∑ a,pushDist g (uniformEvent E) a=1
    rw [pushDist_mass,uniformEvent_mass E hNE]
  have hl := uniformEvent_lift g hg E hE
  simp_rw [decode_prediction]
  change (∑ w, |uniformEvent E w-liftDist g (prediction f p) w|)/2 ≤ _
  have he (w : W) : uniformEvent E w-liftDist g (prediction f p) w =
      liftDist g p w-liftDist g (prediction f p) w :=
    congrArg (fun x => x-liftDist g (prediction f p) w) (congrFun hl w).symm
  simp only [he]
  exact lifted_prediction_tv g hg f hf b hm p hp hs
theorem uniform_fibre_point (g : W→A) (a : A) :
    uniformEvent (fibre g a) = liftDist g (fun x=>if x=a then 1 else 0) := by
  funext w
  rw [liftDist_at]
  by_cases h : g w=a
  · simp [h,uniformEvent,fibre,count]
  · simp [h,uniformEvent,fibre]

omit [Fintype B] in
theorem push_point (f : A→B) (a : A) (b : B) :
    pushDist f (fun x=>if x=a then 1 else 0) b = if b=f a then 1 else 0 := by
  unfold pushDist fibre
  rw [Finset.sum_filter, Finset.sum_eq_single a]
  · simp [eq_comm]
  · intro x _ hx
    simp [hx]
  · simp

theorem fibre_decoder_observation (g : W→A) (hg : Function.Surjective g)
    (f : A→B) (a : A) (K : B→W→ℚ) (w : W) :
    ∑ c, pushDist f (pushDist g (uniformEvent (fibre g a))) c*K c w =
      K (f a) w := by
  rw [uniform_fibre_point, push_lift g hg]
  simp_rw [push_point]
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

theorem event_lower (g : W→A) (hg : Function.Surjective g)
    (f : A→B) (hf : Function.Surjective f) (b : B)
    (K : B→W→ℚ) (hn : ∀ c w,0≤K c w) (hs : ∀ c,∑ w,K c w=1) :
    ∃ a, f a=b ∧ (fibre g a).Nonempty ∧
      1-1/count f b ≤ (∑ w, |uniformEvent (fibre g a) w -
       (∑ c,pushDist f (pushDist g (uniformEvent (fibre g a))) c*K c w)|)/2 := by
  obtain ⟨a,ha,hh⟩ := raw_sharp_tv_lower g hg f hf b K hn hs
  obtain ⟨w,hw⟩ := hg a
  refine ⟨a,ha,⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩,?_⟩
  simp_rw [fibre_decoder_observation g hg,uniform_fibre_point]
  exact hh
omit [Fintype B] [DecidableEq W] in
theorem push_comp (g : W→A) (f : A→B) (p : W→ℚ) :
    pushDist f (pushDist g p) = pushDist (f∘g) p := by
  funext b
  unfold pushDist fibre
  simp_rw [Finset.sum_filter]
  have he : (∑ a, if f a=b then ∑ w, if g w=a then p w else 0 else 0) =
      ∑ a,∑ w, if f a=b then if g w=a then p w else 0 else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : f a=b <;> simp [h]
  rw [he,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (g w)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp
end Restriction
end FiniteFibreMinimax

namespace LiteralPhysicalMinimax
noncomputable section
open scoped BigOperators
open ActualDiamondDecoder LiteralCategoryHistograms FiniteFibreMinimax
variable {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)

theorem wordSym_tag_count (w : Fin (n+2)→Fin 64) (a : Fin 64) :
    ((wordSym w : Multiset (Fin 64)).filter (fun x=>x=a)).card = rawHistogram w a := by
  unfold rawHistogram wordSym
  change (Multiset.filter (fun x=>x=a) (List.ofFn w : Multiset (Fin 64))).card = _
  rw [List.ofFn_eq_map]
  change (Multiset.filter (fun x=>x=a) (Multiset.map w (List.finRange (n+2) : Multiset (Fin (n+2))))).card = _
  rw [Multiset.filter_map, Multiset.card_map]
  have hu : (Finset.univ : Finset (Fin (n+2))).val = (List.finRange (n+2) : Multiset (Fin (n+2))) := by
    rw [Fin.univ_def]
  rw [←hu, ← Finset.filter_val]
  rfl

theorem wordSym_perm_complete (w v : Fin (n+2)→Fin 64) (h : wordSym w=wordSym v) :
    ∃ σ : Equiv.Perm (Fin (n+2)), v=fun i=>w (σ.symm i) := by
  apply rawHistogram_permutation_complete
  funext a
  rw [← wordSym_tag_count, ← wordSym_tag_count, h]

def restriction (P : (Fin (n+2)→Fin 64)→Prop) [DecidablePred P] : Finset (Words R δ) :=
  Finset.univ.filter (fun w=>P w.val)

theorem symmetric_sat (P : (Fin (n+2)→Fin 64)→Prop) [DecidablePred P] (hP : symmetricEvent P) :
    ∀ w v, label R δ w=label R δ v → (w∈restriction R δ P ↔ v∈restriction R δ P) := by
  intro w v he
  have hh := congrArg Subtype.val he
  have h1 := wordSym_perm_complete w.val v.val hh
  have h2 := wordSym_perm_complete v.val w.val hh.symm
  simp only [restriction,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hp
    obtain ⟨σ,hσ⟩ := h1
    rw [hσ]
    exact hP _ σ hp
  · intro hp
    obtain ⟨σ,hσ⟩ := h2
    rw [hσ]
    exact hP _ σ hp

def singleOrbit (a : Labels R δ) (w : Fin (n+2)→Fin 64) : Prop := wordSym w=a.val

instance singleOrbit_decidable (a : Labels R δ) : DecidablePred (singleOrbit R δ a) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

theorem singleOrbit_symmetric (a : Labels R δ) : symmetricEvent (singleOrbit R δ a) := by
  intro w σ hw
  change wordSym (fun i=>w (σ.symm i))=a.val
  rw [wordSym_perm]
  exact hw

theorem singleOrbit_restriction (a : Labels R δ) :
    restriction R δ (singleOrbit R δ a) = FiniteFibreMinimax.fibre (label R δ) a := by
  ext w
  constructor
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext ((Finset.mem_filter.mp h).2)⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Subtype.val (Finset.mem_filter.mp h).2⟩

def capObservation (w : Words R δ) : Observations R δ :=
  ⟨capCount w.val,Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩⟩

theorem capObservation_comp : capObservation R δ = observation R δ ∘ label R δ := by
  funext w
  exact Subtype.ext (observation_word R δ w).symm

def TVError (E : Finset (Words R δ)) (K : Observations R δ→Words R δ→ℚ) : ℚ :=
  (∑ w, |uniformEvent E w-(∑ b, pushDist (capObservation R δ) (uniformEvent E) b*K b w)|)/2

theorem TVError_factor (E : Finset (Words R δ)) (K : Observations R δ→Words R δ→ℚ) :
    TVError R δ E K =
      (∑ w, |uniformEvent E w -
         (∑ b, pushDist (observation R δ) (pushDist (label R δ) (uniformEvent E)) b*K b w)|)/2 := by
  unfold TVError
  rw [capObservation_comp, ← push_comp]

theorem cap_fibre_count (hR : 2≤R.card) (b : Observations R δ) :
    FiniteFibreMinimax.count (observation R δ) b = ((orbitSet (n+2) b.val δ).card : ℚ) := by
  unfold FiniteFibreMinimax.count
  rw [observation_fibre_card R δ hR]

theorem max_observation (h : (physical R δ).Nonempty) :
    ∃ b : Observations R δ, ∀ c : Observations R δ,
      (orbitSet (n+2) c.val δ).card ≤ (orbitSet (n+2) b.val δ).card := by
  obtain ⟨w,hw⟩ := h
  have hb : (Finset.univ : Finset (Observations R δ)).Nonempty := ⟨capObservation R δ ⟨w,hw⟩,Finset.mem_univ _⟩
  obtain ⟨b,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun c : Observations R δ=>(orbitSet (n+2) c.val δ).card) hb
  exact ⟨b,fun c=>hmax c (Finset.mem_univ c)⟩

theorem exact_physical_minimax (hR : 2≤R.card) (b : Observations R δ)
    (hm : ∀ c : Observations R δ,
      (orbitSet (n+2) c.val δ).card ≤ (orbitSet (n+2) b.val δ).card) :
    (∃ K : Observations R δ→Words R δ→ℚ,
      (∀ c w,0≤K c w) ∧ (∀ c,∑ w,K c w=1) ∧
      (∀ P : (Fin (n+2)→Fin 64)→Prop, ∀ d : DecidablePred P, ∀ _hP : symmetricEvent P,
        (@restriction n R δ P d).Nonempty → TVError R δ (@restriction n R δ P d) K ≤
          1-1/((orbitSet (n+2) b.val δ).card:ℚ))) ∧
    (∀ K : Observations R δ→Words R δ→ℚ,
      (∀ c w,0≤K c w) → (∀ c,∑ w,K c w=1) →
      ∃ P : (Fin (n+2)→Fin 64)→Prop, ∃ d : DecidablePred P, ∃ _hP : symmetricEvent P,
        (@restriction n R δ P d).Nonempty ∧
        1-1/((orbitSet (n+2) b.val δ).card:ℚ) ≤ TVError R δ (@restriction n R δ P d) K) := by
  let g := label R δ
  let f := observation R δ
  have hg := label_surj R δ
  have hf := observation_surj R δ
  have hmax : ∀ c,FiniteFibreMinimax.count f c≤FiniteFibreMinimax.count f b := by
    intro c
    change FiniteFibreMinimax.count (observation R δ) c≤FiniteFibreMinimax.count (observation R δ) b
    simp_rw [cap_fibre_count R δ hR]
    exact_mod_cast hm c
  constructor
  · let K := fun c=>liftDist g (row f c)
    refine ⟨K,row_lift_nonneg g hg f hf,row_lift_mass g hg f hf,?_⟩
    intro P d hP hNE
    rw [TVError_factor,← cap_fibre_count R δ hR b]
    exact event_upper g hg f hf b hmax (@restriction n R δ P d) hNE (symmetric_sat R δ P hP)
  · intro K hn hs
    obtain ⟨a,_,ha,he⟩ := event_lower g hg f hf b K hn hs
    refine ⟨singleOrbit R δ a, singleOrbit_decidable R δ a,singleOrbit_symmetric R δ a,?_,?_⟩
    · rw [singleOrbit_restriction]
      exact ha
    · rw [TVError_factor,singleOrbit_restriction,← cap_fibre_count R δ hR b]
      exact he
end
end LiteralPhysicalMinimax

#print axioms LiteralPhysicalMinimax.label_surj
#print axioms LiteralPhysicalMinimax.observation_word
#print axioms LiteralPhysicalMinimax.observation_surj
#print axioms LiteralPhysicalMinimax.observation_fibre_card
#print axioms FiniteFibreMinimax.uniformEvent_nonneg
#print axioms FiniteFibreMinimax.uniformEvent_mass
#print axioms FiniteFibreMinimax.uniformEvent_lift
#print axioms FiniteFibreMinimax.prediction_observation
#print axioms FiniteFibreMinimax.row_lift_nonneg
#print axioms FiniteFibreMinimax.row_lift_mass
#print axioms FiniteFibreMinimax.decode_prediction
#print axioms FiniteFibreMinimax.event_upper
#print axioms FiniteFibreMinimax.uniform_fibre_point
#print axioms FiniteFibreMinimax.push_point
#print axioms FiniteFibreMinimax.fibre_decoder_observation
#print axioms FiniteFibreMinimax.event_lower
#print axioms FiniteFibreMinimax.push_comp
#print axioms LiteralPhysicalMinimax.wordSym_tag_count
#print axioms LiteralPhysicalMinimax.wordSym_perm_complete
#print axioms LiteralPhysicalMinimax.symmetric_sat
#print axioms LiteralPhysicalMinimax.singleOrbit_symmetric
#print axioms LiteralPhysicalMinimax.singleOrbit_restriction
#print axioms LiteralPhysicalMinimax.capObservation_comp
#print axioms LiteralPhysicalMinimax.TVError_factor
#print axioms LiteralPhysicalMinimax.cap_fibre_count
#print axioms LiteralPhysicalMinimax.max_observation
#print axioms LiteralPhysicalMinimax.exact_physical_minimax
