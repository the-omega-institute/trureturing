/- GID: D5/S3/Observer/Conditioning/UnlabelledCalibrationOverlap
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/UnlabelledCalibrationOverlap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recognition of matched subsets is equivalent to unordered rank recovery at threshold and pointwise recovery strictly above it. -/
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

private theorem recognized_bound (T : Trial) (k : ℕ) (hk : 0<k) (h : recognizes T k) :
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

private theorem pointwise (R S : Record) (k : ℕ) (hk : 0 < k) (H : recognizes (R,S) k)
    (enough : k < overlap (R,S)) {i j : ℕ}
    (hi : i ∈ R.ranks) (hj : j ∈ S.ranks)
    (observation : R.calibrate i = S.calibrate j) : i = j := by
  classical
  by_contra distinct
  let L := matched R S
  have hiL : i ∈ L :=
    Finset.mem_filter.mpr ⟨hi, Finset.mem_map.mpr ⟨j, hj, observation.symm⟩⟩
  have hiErase : i ∈ L.erase j := Finset.mem_erase.mpr ⟨distinct, hiL⟩
  have enoughErase : k ≤ (L.erase j).card := by
    change k < L.card at enough
    by_cases hjL : j ∈ L
    · rw [Finset.card_erase_of_mem hjL]
      omega
    · rw [Finset.erase_eq_of_notMem hjL]
      exact enough.le
  obtain ⟨A, h_i_A, hA, hkA⟩ := Finset.exists_subsuperset_card_eq
    (Finset.singleton_subset_iff.mpr hiErase)
    (by simp; omega : ({i} : Finset ℕ).card ≤ k) enoughErase
  have hAR : A ⊆ R.ranks := fun _ ha =>
    (Finset.mem_filter.mp (Finset.mem_erase.mp (hA ha)).2).1
  let B := S.ranks.filter fun x => S.calibrate x ∈ A.map R.calibrate
  have same : A.map R.calibrate = B.map S.calibrate := by
    ext value
    constructor
    · intro hv
      obtain ⟨rank, hrank, rfl⟩ := Finset.mem_map.mp hv
      have hL : rank ∈ L := (Finset.mem_erase.mp (hA hrank)).2
      obtain ⟨other, hother, heq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hL).2
      exact Finset.mem_map.mpr ⟨other, Finset.mem_filter.mpr ⟨hother, heq ▸ hv⟩, heq⟩
    · intro hv
      obtain ⟨rank, hrank, rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hrank).2
  have hkB : B.card = k := by simpa [hkA] using (congrArg Finset.card same).symm
  have hjB : j ∈ B := Finset.mem_filter.mpr
    ⟨hj, Finset.mem_map.mpr ⟨i, h_i_A (Finset.mem_singleton_self i), observation⟩⟩
  have equalSets := H A B hAR (Finset.filter_subset _ _) hkA hkB same
  have hjA : j ∈ A := equalSets ▸ hjB
  exact (Finset.notMem_erase j L) (hA hjA)

/-- Calibrated values agree at a common output only across the same label. -/
def diagonal (T : Trial) := ∀ i∈T.1.ranks, ∀ j∈T.2.ranks, T.1.calibrate i=T.2.calibrate j → i=j

/-- Recognition in terms of the one measured cardinality and its two possible identification laws. -/
def classification (T : Trial) (k h : ℕ) : Prop :=
  (recognizes T k ↔ (k≤h → matched T.1 T.2=matched T.2 T.1) ∧ (k<h → diagonal T)) ∧
  (recognizes T k → h≤max (k-1) (T.1.ranks∩T.2.ranks).card)

private theorem submatched {R S : Record} {A B : Finset ℕ} (a : A⊆R.ranks) (b : B⊆S.ranks)
    (same : A.map R.calibrate=B.map S.calibrate) : A⊆matched R S := by
  classical
  intro i hi
  refine Finset.mem_filter.mpr ⟨a hi,?_⟩
  exact Finset.map_subset_map.mpr b ((same ▸ Finset.mem_map.mpr ⟨i,hi,rfl⟩) :
    R.calibrate i ∈ B.map S.calibrate)

private theorem reverse_recognition (T : Trial) (k : ℕ)
    (common : k≤overlap T → matched T.1 T.2=matched T.2 T.1)
    (diag : k<overlap T → diagonal T) : recognizes T k := by
  classical
  obtain ⟨R,S⟩ := T
  intro A B a b sizeA sizeB same
  have left := submatched a b same
  have right := submatched b a same.symm
  have enough : k≤overlap (R,S) := sizeA ▸ Finset.card_le_card left
  by_cases strict : k<overlap (R,S)
  · have d := diag strict
    ext i
    constructor
    · intro hi
      have h : R.calibrate i ∈ B.map S.calibrate := same ▸ Finset.mem_map.mpr ⟨i,hi,rfl⟩
      obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp h
      exact (d i (a hi) j (b hj) eq.symm) ▸ hj
    · intro hi
      have h : S.calibrate i ∈ A.map R.calibrate := same.symm ▸ Finset.mem_map.mpr ⟨i,hi,rfl⟩
      obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp h
      exact (d j (a hj) i (b hi) eq) ▸ hj
  · have eq : (matched R S).card=k := le_antisymm (Nat.le_of_not_gt strict) enough
    have both := common enough
    change matched R S=matched S R at both
    have al : A = matched R S := Finset.eq_of_subset_of_card_le left (by rw [eq,sizeA])
    apply al.trans
    rw [both]
    apply (Finset.eq_of_subset_of_card_le right _).symm
    rw [← both,eq,sizeB]

/-- Recognition is equivalent to unordered recovery at and above the threshold together
with pointwise recovery strictly above it. These conditions also imply the sharp overlap bound. -/
theorem recognized_overlap (T : Trial) (k : ℕ) (hk : 0<k) : classification T k (overlap T) := by
  refine ⟨⟨fun h => ⟨(recognized_bound T k hk h).1,?_⟩,fun h => reverse_recognition T k h.1 h.2⟩,
    fun h => (recognized_bound T k hk h).2⟩
  intro enough i hi j hj eq
  exact pointwise T.1 T.2 k hk h enough hi hj eq

end D5.S3.Observer.Conditioning.UnlabelledCalibrationOverlap
