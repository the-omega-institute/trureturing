/- GID: D5/S3/Combinatorics/Probability/Topology/SuspensionSphereEntropy
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/SuspensionSphereEntropy
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Actual cyclic suspension literal complete marginal fibres have a unique normalized entropy optimiser of exact unbounded algebraic degree at every supported probability, and a strict conditional-factorization obstruction. -/
import D5.S3.Combinatorics.Probability.Topology.SuspensionLiteralSphere
import D5.S3.Combinatorics.Probability.Topology.SphereEntropyFiber
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.Topology.SuspensionSphereEntropy
open D5.S3.Combinatorics.Probability.Topology.SuspensionLiteralSphere
open D5.S3.Combinatorics.Probability.Topology.FacetDualIntegral
set_option autoImplicit false
noncomputable section
variable {R : Type*} [Fintype R] [DecidableEq R]

def specialFlag (i0 : R) : Flag R := ((false,i0),0,true)

omit [Fintype R] [DecidableEq R] in
theorem special_negative (i0 : R) : flagSign (specialFlag i0)= -1 := by
  simp [flagSign,specialFlag]

def positiveFlags : Finset (Flag R) := Finset.univ.filter fun h => flagSign h=1
def negativeFlags : Finset (Flag R) := Finset.univ.filter fun h => flagSign h= -1
def ordinaryNegativeFlags (i0 : R) : Finset (Flag R) := negativeFlags.erase (specialFlag i0)

def positiveFlagOf (p : Face R × Fin 3) : Flag R := (p.1,p.2,p.1.1)
def negativeFlagOf (p : Face R × Fin 3) : Flag R := (p.1,p.2,!p.1.1)

omit [Fintype R] [DecidableEq R] in
theorem positiveFlagOf_injective : Function.Injective (positiveFlagOf (R:=R)) := by
  intro a b he
  exact Prod.ext (congrArg (fun x : Flag R=>x.1) he) (congrArg (fun x : Flag R=>x.2.1) he)

omit [Fintype R] [DecidableEq R] in
theorem negativeFlagOf_injective : Function.Injective (negativeFlagOf (R:=R)) := by
  intro a b he
  exact Prod.ext (congrArg (fun x : Flag R=>x.1) he) (congrArg (fun x : Flag R=>x.2.1) he)

theorem positive_flags_image :
    positiveFlags (R:=R) = (Finset.univ : Finset (Face R × Fin 3)).image positiveFlagOf := by
  ext h
  rcases h with ⟨⟨b,i⟩,j,c⟩
  simp only [positiveFlags,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · intro hs
    refine ⟨((b,i),j),?_⟩
    cases b <;> cases c <;> simp [positiveFlagOf,flagSign] at hs ⊢
  · rintro ⟨p,he⟩
    rw [←he]
    simp [positiveFlagOf,flagSign]

theorem negative_flags_image :
    negativeFlags (R:=R) = (Finset.univ : Finset (Face R × Fin 3)).image negativeFlagOf := by
  ext h
  rcases h with ⟨⟨b,i⟩,j,c⟩
  simp only [negativeFlags,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · intro hs
    refine ⟨((b,i),j),?_⟩
    cases b <;> cases c <;> simp [negativeFlagOf,flagSign] at hs ⊢
  · rintro ⟨p,he⟩
    rw [←he]
    rcases p with ⟨⟨s,i⟩,j⟩
    cases s <;> simp [negativeFlagOf,flagSign]

theorem positive_card : (positiveFlags (R:=R)).card = 6*Fintype.card R := by
  rw [positive_flags_image,Finset.card_image_of_injective _ positiveFlagOf_injective]
  simp [Face]
  omega

theorem negative_card : (negativeFlags (R:=R)).card = 6*Fintype.card R := by
  rw [negative_flags_image,Finset.card_image_of_injective _ negativeFlagOf_injective]
  simp [Face]
  omega

theorem ordinary_negative_card (i0 : R) :
    (ordinaryNegativeFlags i0).card=6*Fintype.card R-1 := by
  rw [ordinaryNegativeFlags,Finset.card_erase_of_mem (by simp [negativeFlags,special_negative]),negative_card]

theorem flag_partition (i0 : R) :
    insert (specialFlag i0) (positiveFlags∪ordinaryNegativeFlags i0)=Finset.univ := by
  ext h
  simp only [Finset.mem_insert,Finset.mem_union,ordinaryNegativeFlags,Finset.mem_erase,
    positiveFlags,negativeFlags,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  rcases sign_cases h with hpos | hneg
  · exact Or.inr (Or.inl hpos)
  · by_cases he : h=specialFlag i0
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨he,hneg⟩)

theorem flag_partition_disjoint (i0 : R) :
    Disjoint (positiveFlags (R:=R)) (ordinaryNegativeFlags i0) ∧
      specialFlag i0∉positiveFlags ∧ specialFlag i0∉ordinaryNegativeFlags i0 := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_,?_⟩
  · intro h hp hq
    simp [positiveFlags] at hp
    simp [ordinaryNegativeFlags,negativeFlags] at hq
    omega
  · simp [positiveFlags,special_negative]
  · simp [ordinaryNegativeFlags]

def chartWeight (i0 : R) (a : ℝ) (h : Flag R) : ℝ :=
  (baseline (specialFlag i0) h:ℝ)+(flagSign h:ℝ)*(a-1)

theorem chart_positive_value (i0 : R) (a : ℝ) (h : Flag R) (hh : h∈positiveFlags) :
    chartWeight i0 a h=a := by
  have hs : flagSign h=1 := by simpa [positiveFlags] using hh
  simp [chartWeight,baseline,hs]

theorem chart_ordinary_value (i0 : R) (a : ℝ) (h : Flag R)
    (hh : h∈ordinaryNegativeFlags i0) : chartWeight i0 a h=3-a := by
  have hs : h≠specialFlag i0 ∧ flagSign h= -1 := by
    simpa [ordinaryNegativeFlags,negativeFlags] using hh
  simp [chartWeight,baseline,hs.1,hs.2]
  ring

omit [Fintype R] in
theorem chart_special_value (i0 : R) (a : ℝ) : chartWeight i0 a (specialFlag i0)=5-a := by
  simp [chartWeight,baseline,special_negative]
  ring

theorem chart_nonnegative (i0 : R) (a : ℝ) (ha : 0≤a) (hb : a≤3) (h : Flag R) :
    0≤chartWeight i0 a h := by
  have hm : h∈insert (specialFlag i0) (positiveFlags∪ordinaryNegativeFlags i0) := by rw [flag_partition]; simp
  rw [Finset.mem_insert,Finset.mem_union] at hm
  rcases hm with rfl | hp | hq
  · rw [chart_special_value]; linarith
  · rw [chart_positive_value i0 a h hp]; exact ha
  · rw [chart_ordinary_value i0 a h hq]; linarith

theorem chart_feasible (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (i0 : R) (a : ℝ) :
    Feasible (flagRows next) (target next (specialFlag i0)) (chartWeight i0 a) := by
  intro r
  by_cases he : (flagRows next r).Nonempty
  · obtain ⟨h,hh⟩ := he
    obtain ⟨g,hg,hrow,hs⟩ := active_row_opposite next hn r h hh
    rw [Incidence,target,hrow,Finset.sum_insert (by simp [Ne.symm hg]),Finset.sum_singleton,
      Finset.sum_insert (by simp [Ne.symm hg]),Finset.sum_singleton]
    simp [chartWeight,hs]
    ring
  · have hem : flagRows next r=∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [Incidence,target,hem]

theorem chart_ambient_feasible (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (i0 : R)
    (a : ℝ) (ha : 0≤a) (hb : a≤3) :
    (∀ c,0≤ambientWeight next (chartWeight i0 a) c) ∧
    (∀ r,ambientMarginal (ambientWeight next (chartWeight i0 a)) r=target next (specialFlag i0) r) := by
  refine ⟨ambient_weight_nonneg next _ (chart_nonnegative i0 a ha hb),?_⟩
  intro r
  rw [ambient_marginal_transfer]
  exact chart_feasible next hn i0 a r

theorem chart_ambient_surjective (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (i0 : R) (hc : ∀ i, ∃ k, (next^[k]) i0=i)
    (w : Cell R → ℝ) (hw : ∀ c,0≤w c)
    (hm : ∀ r,ambientMarginal w r=target next (specialFlag i0) r) :
    ∃ a : ℝ, 0≤a ∧ a≤3 ∧ w=ambientWeight next (chartWeight i0 a) := by
  obtain ⟨t,he⟩ := ambient_signed_fibre next hn i0 hc (specialFlag i0) w hw hm
  have heq : w=ambientWeight next (chartWeight i0 (t+1)) := by
    rw [he]
    congr 1
    funext h
    simp [chartWeight]
  refine ⟨t+1,?_,?_,heq⟩
  · have h := hw (flagCell next ((false,i0),0,false))
    rw [heq, ambient_weight_on_flag next hn,chart_positive_value] at h
    · exact h
    · simp [positiveFlags,flagSign]
  · have h := hw (flagCell next ((false,i0),1,true))
    rw [heq, ambient_weight_on_flag next hn,chart_ordinary_value] at h
    · linarith
    · simp [ordinaryNegativeFlags,negativeFlags,specialFlag,flagSign]

theorem chart_ambient_injective (next : Equiv.Perm R) (hn : ∀ i, next i≠i) (i0 : R) :
    Function.Injective (fun a => ambientWeight next (chartWeight i0 a)) := by
  intro a b h
  have he := congrFun h (flagCell next ((false,i0),0,false))
  change ambientWeight next (chartWeight i0 a) (flagCell next ((false,i0),0,false))=ambientWeight next (chartWeight i0 b) (flagCell next ((false,i0),0,false)) at he
  rw [ambient_weight_on_flag next hn,ambient_weight_on_flag next hn,
    chart_positive_value i0 a _ (by simp [positiveFlags,flagSign]),
    chart_positive_value i0 b _ (by simp [positiveFlags,flagSign])] at he
  exact he

theorem ambient_sum_atom (next : Equiv.Perm R) (hn : ∀ i, next i≠i)
    (x : Flag R→ℝ) (f : ℝ→ℝ) (hf : f 0=0) :
    (∑ c : Cell R, f (ambientWeight next x c)) = ∑ h : Flag R, f (x h) := by
  classical
  let A : Finset (Cell R) := Finset.univ.image (flagCell next)
  have hs : (∑ c∈A, f (ambientWeight next x c)) = ∑ c : Cell R, f (ambientWeight next x c) := by
    apply Finset.sum_subset (Finset.subset_univ A)
    intro c _ hc
    have he : ¬∃ h,flagCell next h=c := by
      intro h
      apply hc
      simpa [A] using h
    rw [ambient_weight_off_flag next x c he,hf]
  rw [← hs]
  dsimp [A]
  rw [Finset.sum_image (fun _ _ _ _ he=>flagCell_injective next hn he)]
  exact Finset.sum_congr rfl (fun h _=>by rw [ambient_weight_on_flag next hn])

def ambientEntropy (m : ℚ) (w : Cell R → ℝ) : ℝ :=
  ∑ c : Cell R, -(w c/(m:ℝ))*Real.log (w c/(m:ℝ))

theorem suspension_probability_optimizer (next : Equiv.Perm R) (hn : ∀ i,next i≠i)
    (i0 : R) (hc : ∀ i,∃ k,(next^[k]) i0=i) :
    let n := 6*Fintype.card R-1
    let m : ℚ := 3*(n+1:ℚ)+2
    ∃ w : Cell R → ℝ,
      (∀ c, 0≤w c) ∧
      (∀ r,ambientMarginal w r=target next (specialFlag i0) r) ∧
      (∀ h,0<w (flagCell next h)) ∧
      (∀ c,(¬∃ h,flagCell next h=c) → w c=0) ∧
      (∑ c : Cell R, w c/(m:ℝ))=1 ∧
      (∀ w' : Cell R→ℝ, (∀ c,0≤w' c) →
        (∀ r,ambientMarginal w' r=target next (specialFlag i0) r) →
        w'≠w → ambientEntropy m w' < ambientEntropy m w) ∧
      (∀ h,(minpoly ℚ (w (flagCell next h)/(m:ℝ))).natDegree=n) := by
  dsimp only
  let n := 6*Fintype.card R-1
  let m : ℚ := 3*(n+1:ℚ)+2
  have hcard : 0<Fintype.card R := Fintype.card_pos_iff.mpr ⟨i0⟩
  have hodd : Odd n := by
    refine ⟨3*Fintype.card R-1,?_⟩
    dsimp [n]
    omega
  obtain ⟨hd,hsP,hsQ⟩ := flag_partition_disjoint i0
  have hp : (positiveFlags (R:=R)).card=n+1 := by rw [positive_card]; dsimp [n]; omega
  have hq : (ordinaryNegativeFlags i0).card=n := ordinary_negative_card i0
  obtain ⟨a,ha,hb,hpos,hmass,hmin,hdegree⟩ :=
    SphereEntropyFiber.literal_probability_optimizer positiveFlags (ordinaryNegativeFlags i0)
      (specialFlag i0) n hodd hd hsP hsQ hp hq (chartWeight i0)
      (fun t v hv=>chart_positive_value i0 t v hv)
      (fun t v hv=>chart_ordinary_value i0 t v hv)
      (chart_special_value i0)
  let w := ambientWeight next (chartWeight i0 a)
  have hm : 0<m := by dsimp [m]; positivity
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have hfeas := chart_ambient_feasible next hn i0 a ha.le hb.le
  refine ⟨w,hfeas.1,hfeas.2,?_,?_,?_,?_,?_⟩
  · intro h
    have hh : h∈insert (specialFlag i0) (positiveFlags∪ordinaryNegativeFlags i0) := by rw [flag_partition]; simp
    have hpp := hpos h hh
    change 0<chartWeight i0 a h/(m:ℝ) at hpp
    change 0<ambientWeight next (chartWeight i0 a) (flagCell next h)
    rw [ambient_weight_on_flag next hn]
    exact (div_pos_iff_of_pos_right hmr).mp hpp
  · exact fun c h=>ambient_weight_off_flag next _ c h
  · change (∑ c : Cell R, ambientWeight next (chartWeight i0 a) c/(m:ℝ))=1
    rw [ambient_sum_atom next hn _ (fun z=>z/(m:ℝ)) (by simp)]
    rw [flag_partition] at hmass
    exact hmass
  · intro w' hw' hm' hne
    obtain ⟨b,hb0,hb3,heq⟩ := chart_ambient_surjective next hn i0 hc w' hw' hm'
    have hbne : b≠a := by
      intro he
      apply hne
      rw [heq,he]
    have hstrict := hmin b hb0 hb3 hbne
    rw [flag_partition] at hstrict
    rw [heq]
    change ambientEntropy m (ambientWeight next (chartWeight i0 b)) <
      ambientEntropy m (ambientWeight next (chartWeight i0 a))
    unfold ambientEntropy
    rw [ambient_sum_atom next hn _ (fun z=>-(z/(m:ℝ))*Real.log (z/(m:ℝ))) (by simp),
      ambient_sum_atom next hn _ (fun z=>-(z/(m:ℝ))*Real.log (z/(m:ℝ))) (by simp)]
    exact hstrict
  · intro h
    have hh : h∈insert (specialFlag i0) (positiveFlags∪ordinaryNegativeFlags i0) := by rw [flag_partition]; simp
    change (minpoly ℚ (ambientWeight next (chartWeight i0 a) (flagCell next h)/(m:ℝ))).natDegree=n
    rw [ambient_weight_on_flag next hn]
    exact hdegree h hh

theorem finite_suspension_probability_optimizer (k : ℕ) :
    let n := 6*(k+3)-1
    let m : ℚ := 3*(n+1:ℚ)+2
    ∃ w : Cell (Fin (k+3)) → ℝ,
      (∀ c,0≤w c) ∧
      (∀ r,ambientMarginal w r=target (finRotate (k+3)) (specialFlag 0) r) ∧
      (∀ h,0<w (flagCell (finRotate (k+3)) h)) ∧
      (∀ c,(¬∃ h,flagCell (finRotate (k+3)) h=c) → w c=0) ∧
      (∑ c : Cell (Fin (k+3)), w c/(m:ℝ))=1 ∧
      (∀ w' : Cell (Fin (k+3))→ℝ, (∀ c,0≤w' c) →
        (∀ r,ambientMarginal w' r=target (finRotate (k+3)) (specialFlag 0) r) →
        w'≠w → ambientEntropy m w' < ambientEntropy m w) ∧
      (∀ h,(minpoly ℚ (w (flagCell (finRotate (k+3)) h)/(m:ℝ))).natDegree=n) := by
  have h := suspension_probability_optimizer (finRotate (k+3)) (fin_cycle_fixedpoint_free k)
    (0:Fin (k+3)) (fun i=>⟨i.val,fin_cycle_iterate_zero k i.val i.isLt⟩)
  dsimp only at h ⊢
  rw [Fintype.card_fin] at h
  exact h

def rectangleDet (w : Cell R → ℝ) (e : Edge R)
    (v0 v1 : Vertex R) (f0 f1 : Face R) : ℝ :=
  w (v0,e,f0)*w (v1,e,f1)-w (v0,e,f1)*w (v1,e,f0)

def conditionalProduct (w : Cell R → ℝ) : Prop :=
  ∀ e v0 v1 f0 f1, rectangleDet w e v0 v1 f0 f1=0

theorem ordinary_edge_determinant (next : Equiv.Perm R) (hn : ∀ i,next i≠i)
    (i0 : R) (a : ℝ) :
    rectangleDet (ambientWeight next (chartWeight i0 a)) (Sum.inl i0)
      (Sum.inr i0) (Sum.inr (next i0)) (false,i0) (true,i0) = 6*a-9 := by
  let w := ambientWeight next (chartWeight i0 a)
  have h00 : w (Sum.inr i0,Sum.inl i0,(false,i0))=a := by
    change w (flagCell next ((false,i0),1,false))=a
    dsimp only [w]
    rw [ambient_weight_on_flag next hn,chart_positive_value]
    simp [positiveFlags,flagSign]
  have h11 : w (Sum.inr (next i0),Sum.inl i0,(true,i0))=a := by
    change w (flagCell next ((true,i0),1,true))=a
    dsimp only [w]
    rw [ambient_weight_on_flag next hn,chart_positive_value]
    simp [positiveFlags,flagSign]
  have h01 : w (Sum.inr i0,Sum.inl i0,(true,i0))=3-a := by
    change w (flagCell next ((true,i0),1,false))=3-a
    dsimp only [w]
    rw [ambient_weight_on_flag next hn,chart_ordinary_value]
    simp [ordinaryNegativeFlags,negativeFlags,specialFlag,flagSign]
  have h10 : w (Sum.inr (next i0),Sum.inl i0,(false,i0))=3-a := by
    change w (flagCell next ((false,i0),1,true))=3-a
    dsimp only [w]
    rw [ambient_weight_on_flag next hn,chart_ordinary_value]
    simp [ordinaryNegativeFlags,negativeFlags,specialFlag,flagSign]
  change rectangleDet w _ _ _ _ _=_
  rw [rectangleDet,h00,h11,h01,h10]
  ring

theorem special_edge_determinant (next : Equiv.Perm R) (hn : ∀ i,next i≠i)
    (i0 : R) (a : ℝ) :
    rectangleDet (ambientWeight next (chartWeight i0 a)) (Sum.inr (false,i0))
      (Sum.inl false) (Sum.inr i0) (false,i0) (false,next.symm i0) = 8*a-15 := by
  let w := ambientWeight next (chartWeight i0 a)
  have h00 : w (Sum.inl false,Sum.inr (false,i0),(false,i0))=a := by
    change w (flagCell next ((false,i0),0,false))=a
    dsimp only [w]
    rw [ambient_weight_on_flag next hn,chart_positive_value]
    simp [positiveFlags,flagSign]
  have h10 : w (Sum.inr i0,Sum.inr (false,i0),(false,i0))=5-a := by
    change w (flagCell next (specialFlag i0))=5-a
    dsimp only [w]
    rw [ambient_weight_on_flag next hn,chart_special_value]
  have h01 : w (Sum.inl false,Sum.inr (false,i0),(false,next.symm i0))=3-a := by
    have he : flagCell next ((false,next.symm i0),2,true) =
      (Sum.inl false,Sum.inr (false,i0),(false,next.symm i0)) := by
      simp [flagCell,flagVertex,edgeAt,endpoint]
    rw [←he]
    dsimp only [w]
    rw [ambient_weight_on_flag next hn,chart_ordinary_value]
    simp [ordinaryNegativeFlags,negativeFlags,specialFlag,flagSign]
  have h11 : w (Sum.inr i0,Sum.inr (false,i0),(false,next.symm i0))=a := by
    have he : flagCell next ((false,next.symm i0),2,false) =
      (Sum.inr i0,Sum.inr (false,i0),(false,next.symm i0)) := by
      simp [flagCell,flagVertex,edgeAt,endpoint]
    rw [←he]
    dsimp only [w]
    rw [ambient_weight_on_flag next hn,chart_positive_value]
    simp [positiveFlags,flagSign]
  change rectangleDet w _ _ _ _ _=_
  rw [rectangleDet,h00,h11,h01,h10]
  ring

theorem sphere_markov_obstruction (next : Equiv.Perm R) (hn : ∀ i,next i≠i)
    (i0 : R) (hc : ∀ i,∃ k,(next^[k]) i0=i)
    (w : Cell R→ℝ) (hw : ∀ c,0≤w c)
    (hm : ∀ r,ambientMarginal w r=target next (specialFlag i0) r) :
    ¬conditionalProduct w := by
  obtain ⟨a,ha,hb,he⟩ := chart_ambient_surjective next hn i0 hc w hw hm
  intro h
  have h1 := h (Sum.inl i0) (Sum.inr i0) (Sum.inr (next i0)) (false,i0) (true,i0)
  have h2 := h (Sum.inr (false,i0)) (Sum.inl false) (Sum.inr i0) (false,i0) (false,next.symm i0)
  rw [he,ordinary_edge_determinant next hn] at h1
  rw [he,special_edge_determinant next hn] at h2
  linarith

theorem sphere_markov_det_gap (next : Equiv.Perm R) (hn : ∀ i,next i≠i)
    (i0 : R) (hc : ∀ i,∃ k,(next^[k]) i0=i)
    (w : Cell R→ℝ) (hw : ∀ c,0≤w c)
    (hm : ∀ r,ambientMarginal w r=target next (specialFlag i0) r) :
    9/7 ≤ max
      |rectangleDet w (Sum.inl i0) (Sum.inr i0) (Sum.inr (next i0)) (false,i0) (true,i0)|
      |rectangleDet w (Sum.inr (false,i0)) (Sum.inl false) (Sum.inr i0) (false,i0) (false,next.symm i0)| := by
  obtain ⟨a,ha,hb,he⟩ := chart_ambient_surjective next hn i0 hc w hw hm
  rw [he,ordinary_edge_determinant next hn,special_edge_determinant next hn]
  exact SphereEntropyFiber.conditional_det_gap a

def edgeMass (w : Cell R→ℝ) (e : Edge R) : ℝ :=
  ∑ v : Vertex R, ∑ f : Face R, w (v,e,f)

def vertexEdgeMass (w : Cell R→ℝ) (e : Edge R) (v : Vertex R) : ℝ :=
  ∑ f : Face R, w (v,e,f)

def edgeFaceMass (w : Cell R→ℝ) (e : Edge R) (f : Face R) : ℝ :=
  ∑ v : Vertex R, w (v,e,f)

def conditionalFactorization (w : Cell R→ℝ) : Prop :=
  ∀ e v f, w (v,e,f)*edgeMass w e=vertexEdgeMass w e v*edgeFaceMass w e f

omit [DecidableEq R] in
theorem conditional_minors_imply_factorization (w : Cell R→ℝ)
    (h : conditionalProduct w) : conditionalFactorization w := by
  intro e v f
  unfold edgeMass vertexEdgeMass edgeFaceMass
  calc
    _ = ∑ v' : Vertex R, ∑ f' : Face R, w (v,e,f)*w (v',e,f') := by
      simp_rw [Finset.mul_sum]
    _ = ∑ v' : Vertex R, ∑ f' : Face R, w (v,e,f')*w (v',e,f) := by
      apply Finset.sum_congr rfl
      intro v' _
      apply Finset.sum_congr rfl
      intro f' _
      exact sub_eq_zero.mp (h e v v' f f')
    _ = _ := by
      rw [Finset.sum_comm,Finset.sum_mul_sum]

omit [DecidableEq R] in
theorem conditional_factorization_implies_minors (w : Cell R→ℝ) (hw : ∀ c,0≤w c)
    (h : conditionalFactorization w) : conditionalProduct w := by
  intro e v0 v1 f0 f1
  by_cases hm : edgeMass w e=0
  · have hz (v : Vertex R) (f : Face R) : w (v,e,f)=0 := by
      have h1 : w (v,e,f) ≤ ∑ f' : Face R, w (v,e,f') :=
        Finset.single_le_sum (fun f' _=>hw (v,e,f')) (Finset.mem_univ f)
      have h2 : (∑ f' : Face R,w (v,e,f'))≤edgeMass w e :=
        Finset.single_le_sum (fun v' _=>Finset.sum_nonneg (fun f' _=>hw (v',e,f'))) (Finset.mem_univ v)
      rw [hm] at h2
      exact le_antisymm (h1.trans h2) (hw _)
    simp [rectangleDet,hz]
  · have he (v : Vertex R) (f : Face R) :
        w (v,e,f)=vertexEdgeMass w e v*edgeFaceMass w e f/edgeMass w e :=
      (eq_div_iff hm).mpr (h e v f)
    simp only [rectangleDet,he]
    ring

omit [DecidableEq R] in
theorem conditional_factorization_iff_minors (w : Cell R→ℝ) (hw : ∀ c,0≤w c) :
    conditionalFactorization w ↔ conditionalProduct w :=
  ⟨conditional_factorization_implies_minors w hw,conditional_minors_imply_factorization w⟩

theorem sphere_no_conditional_factorization (next : Equiv.Perm R) (hn : ∀ i,next i≠i)
    (i0 : R) (hc : ∀ i,∃ k,(next^[k]) i0=i)
    (w : Cell R→ℝ) (hw : ∀ c,0≤w c)
    (hm : ∀ r,ambientMarginal w r=target next (specialFlag i0) r) :
    ¬conditionalFactorization w := by
  rw [conditional_factorization_iff_minors w hw]
  exact sphere_markov_obstruction next hn i0 hc w hw hm


end
end D5.S3.Combinatorics.Probability.Topology.SuspensionSphereEntropy
