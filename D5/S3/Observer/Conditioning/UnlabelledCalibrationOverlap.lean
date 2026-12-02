/- GID: D5/S3/Observer/Conditioning/UnlabelledCalibrationOverlap
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/UnlabelledCalibrationOverlap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identification of every matched positive-size subset forces global recovery of the unordered matched labels above that threshold. -/
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.UnlabelledCalibrationOverlap

/-- A finite set of known catalogue indices with its own injective scalar calibration. -/
structure Record where
  ranks : Finset ℕ
  calibrate : ℕ ↪ ℝ

abbrev Trial := Record × Record

/-- Source ranks from one side whose calibrated values occur on the other. -/
def matched (R S : Record) : Finset ℕ := by
  classical
  exact R.ranks.filter fun i => R.calibrate i ∈ S.ranks.map S.calibrate

/-- Number of common unlabelled scalar outputs. -/
def overlap (T : Trial) : ℕ := (matched T.1 T.2).card

/-- The finite catalogue separates calibrated k-subsets with coincident images. -/
def recognizes (T : Trial) (k : ℕ) : Prop := ∀ (A B : Finset ℕ),
  A⊆T.1.ranks → B⊆T.2.ranks → A.card=k → B.card=k →
  A.map T.1.calibrate=B.map T.2.calibrate → A=B

private theorem images (R S : Record) :
    (matched R S).map R.calibrate=(matched S R).map S.calibrate := by
  classical
  ext v
  simp only [Finset.mem_map,matched,Finset.mem_filter]
  constructor
  · rintro ⟨i,⟨hi,j,hj,hji⟩,rfl⟩
    exact ⟨j,⟨hj,i,hi,hji.symm⟩,hji⟩
  · rintro ⟨j,⟨hj,i,hi,hij⟩,rfl⟩
    exact ⟨i,⟨hi,j,hj,hij.symm⟩,hij⟩

private theorem recover_side {R S : Record} {k : ℕ} (hk : 0<k)
    (identify : recognizes (R,S) k) (enough : k≤(matched R S).card) :
    matched R S ⊆ matched S R := by
  classical
  intro i hi
  obtain ⟨A,hiA,hA,hAk⟩ := Finset.exists_subsuperset_card_eq
    (Finset.singleton_subset_iff.mpr hi) (by simp; omega : ({i} : Finset ℕ).card ≤ k) enough
  let B := S.ranks.filter fun j => S.calibrate j ∈ A.map R.calibrate
  have same : A.map R.calibrate=B.map S.calibrate := by
    ext z
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp (hA hi)).2
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,eq ▸ h⟩,eq⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.mem_filter.mp hj).2
  have hB : B.card=k := by simpa [hAk] using (congrArg Finset.card same).symm
  have hAR : A⊆R.ranks := fun _ h => (Finset.mem_filter.mp (hA h)).1
  have eq := identify A B hAR (Finset.filter_subset _ _) hAk hB same
  have sel : i∈A := hiA (Finset.mem_singleton_self _)
  have hb : i∈B := eq ▸ sel
  have hb' := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨hb'.1, Finset.map_subset_map.mpr hAR hb'.2⟩

/-- Once k common observations exist, both records identify exactly the same
set of contributing catalogue labels. The cardinality bound applies at all overlaps. -/
theorem recognized_overlap (T : Trial) (k : ℕ) (hk : 0<k) (h : recognizes T k) :
    (k≤overlap T → matched T.1 T.2=matched T.2 T.1) ∧
      overlap T ≤ max (k-1) (T.1.ranks∩T.2.ranks).card := by
  classical
  obtain ⟨R,S⟩ := T
  have ident : recognizes (R,S) k := h
  have rev : recognizes (S,R) k := fun A B a b c d eq => (ident B A b a d c eq.symm).symm
  have cards : (matched R S).card=(matched S R).card := by
    simpa only [Finset.card_map] using congrArg Finset.card (images R S)
  have recover (enough : k≤overlap (R,S)) : matched R S=matched S R := by
    change k≤(matched R S).card at enough
    exact Finset.Subset.antisymm (recover_side hk ident enough) (recover_side hk rev (cards ▸ enough))
  refine ⟨recover,?_⟩
  by_cases enough : k≤overlap (R,S)
  · have sub : matched R S ⊆ R.ranks ∩ S.ranks := by
      intro i hi
      obtain hj := recover enough ▸ hi
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hj).1⟩
    exact (Finset.card_le_card sub).trans (le_max_right _ _)
  · apply le_trans _ (le_max_left _ _)
    omega

end D5.S3.Observer.Conditioning.UnlabelledCalibrationOverlap
