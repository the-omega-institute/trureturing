/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveRX3C
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive RX3 C for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveGraph
import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CEncoding

set_option autoImplicit false

namespace Foucaud45946.Positive

def blockParameter (m : ℕ) : ℕ := 14 * m

def rowNumber (m : ℕ) : Row m ≃ Fin (3 * blockParameter m) :=
  (Equiv.prodCongr (Equiv.refl (Fin m)) rowTagNumber).trans
    (finProdFinEquiv.trans (finCongr (by unfold blockParameter; omega)))

def columnTagNumber : Fin 3 ⊕ StaticTag ≃ Fin 42 :=
  (Equiv.sumCongr (Equiv.refl (Fin 3)) staticTagNumber).trans finSumFinEquiv

def columnNumber (m : ℕ) : Column m ≃ Fin (3 * blockParameter m) :=
  ((Equiv.prodSumDistrib (Fin m) (Fin 3) StaticTag).symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin m)) columnTagNumber)).trans
      (finProdFinEquiv.trans (finCongr (by unfold blockParameter; omega)))

def bits {m : ℕ} (step : Equiv.Perm (Slot m)) : Incidence (blockParameter m) :=
  fun i c => decide (touch step ((rowNumber m).symm i) ((columnNumber m).symm c))

@[simp] theorem bits_true_iff {m : ℕ} (step : Equiv.Perm (Slot m))
    (i c : Fin (3 * blockParameter m)) :
    bits step i c = true ↔ touch step ((rowNumber m).symm i) ((columnNumber m).symm c) :=
  decide_eq_true_iff

theorem triples_bits {m : ℕ} (step : Equiv.Perm (Slot m))
    (i : Fin (3 * blockParameter m)) :
    triples (bits step) i =
      (rowNeighbors step ((rowNumber m).symm i)).map (columnNumber m).toEmbedding := by
  ext c
  rw [mem_triples, bits_true_iff, Finset.mem_map_equiv, mem_rowNeighbors]

def columnRows {m : ℕ} (step : Equiv.Perm (Slot m)) (c : Fin (3 * blockParameter m)) :
    Fin 3 ↪ Fin (3 * blockParameter m) :=
  ⟨fun k => rowNumber m (rowAt step ((columnNumber m).symm c) k),
    fun _ _ h => rowAt_injective step _ ((rowNumber m).injective h)⟩

@[simp] theorem columnRows_apply {m : ℕ} (step : Equiv.Perm (Slot m))
    (c : Fin (3 * blockParameter m)) (k : Fin 3) :
    columnRows step c k = rowNumber m (rowAt step ((columnNumber m).symm c) k) := rfl

theorem incident_bits {m : ℕ} (step : Equiv.Perm (Slot m))
    (c : Fin (3 * blockParameter m)) :
    incident (triples (bits step)) c = Finset.univ.map (columnRows step c) := by
  ext i
  simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and, mem_triples,
    bits_true_iff, touch, Finset.mem_map]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k, (Equiv.eq_symm_apply (rowNumber m)).mp hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨k, (Equiv.eq_symm_apply (rowNumber m)).mpr hk⟩

theorem bits_valid {m : ℕ} (hm : 0 < m) (step : Equiv.Perm (Slot m)) :
    IncidenceValid (bits step) := by
  refine ⟨by unfold blockParameter; omega, ?_, ?_, ?_⟩
  · intro r
    rw [triples_bits, Finset.card_map, rowNeighbors_card]
  · intro c
    rw [incident_bits, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    have hr : (rowNumber m).symm i ≠ (rowNumber m).symm j :=
      fun h => hij ((rowNumber m).symm.injective h)
    obtain ⟨c,hc⟩ := rows_separated step hr
    refine ⟨columnNumber m c, fun he => hc ?_⟩
    have hp := Bool.eq_iff_iff.mp he
    simpa only [bits_true_iff, Equiv.symm_apply_apply] using hp

private theorem isExactCover_iff_unique {I X : Type} [Fintype X] [DecidableEq X]
    (C : I → Finset X) (T : Finset I) :
    IsExactCover C T ↔ ∀ x : X, ∃! i : I, i ∈ T ∧ x ∈ C i := by
  constructor
  · rintro ⟨hdis, hcov⟩ x
    have hx : x ∈ T.biUnion C := by rw [hcov]; exact Finset.mem_univ x
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    refine ⟨i, ⟨hi,hxi⟩, ?_⟩
    rintro j ⟨hj,hxj⟩
    by_contra hn
    exact (Finset.disjoint_left.mp (hdis hj hi hn)) hxj hxi
  · intro h
    constructor
    · intro i hi j hj hn
      refine Finset.disjoint_left.mpr (fun x hxi hxj => hn ?_)
      exact (h x).unique ⟨hi,hxi⟩ ⟨hj,hxj⟩
    · ext x
      obtain ⟨i, ⟨hi,hxi⟩, _⟩ := h x
      exact iff_of_true (Finset.mem_biUnion.mpr ⟨i,hi,hxi⟩) (Finset.mem_univ x)

private theorem one_unique_vector :
    ∀ a b c : Bool, onTriple ![a,b,c] ↔ ∃! i : Fin 3, (![a,b,c] : Fin 3 → Bool) i = true := by
  unfold onTriple ExistsUnique
  decide +kernel

theorem one_iff_unique (value : Fin 3 → Bool) :
    onTriple value ↔ ∃! j : Fin 3, value j = true := by
  have h : value = ![value 0, value 1, value 2] := by
    funext j
    fin_cases j <;> rfl
  have hProp := congrArg (fun f : Fin 3 → Bool => onTriple f ↔ ∃! j, f j = true) h
  exact hProp.mpr (one_unique_vector _ _ _)

private theorem unique_image_iff {I : Type} (entry : Fin 3 → I) (hi : Function.Injective entry)
    (P : I → Prop) :
    (∃! j : Fin 3, P (entry j)) ↔ ∃! i : I, P i ∧ ∃ j, entry j = i := by
  constructor
  · rintro ⟨k,hk,hu⟩
    refine ⟨entry k, ⟨hk, k,rfl⟩, ?_⟩
    rintro _ ⟨hj,j,rfl⟩
    rw [hu j hj]
  · rintro ⟨_, ⟨hk,k,rfl⟩, hu⟩
    refine ⟨k, hk, fun j hj => hi ?_⟩
    exact hu (entry j) ⟨hj,j,rfl⟩

private theorem sat_column_iff {m : ℕ} (step : Equiv.Perm (Slot m))
    (c : Fin (3 * blockParameter m)) (value : Row m → Bool)
    (T : Finset (Fin (3 * blockParameter m)))
    (hT : ∀ i, i ∈ T ↔ value ((rowNumber m).symm i) = true) :
    onTriple (fun j => value (rowAt step ((columnNumber m).symm c) j)) ↔
      ∃! i, i ∈ T ∧ c ∈ triples (bits step) i := by
  rw [one_iff_unique]
  have hsel (k : Fin 3) :
      value (rowAt step ((columnNumber m).symm c) k) = true ↔ columnRows step c k ∈ T := by
    simp [hT]
  have hinc (i : Fin (3 * blockParameter m)) :
      c ∈ triples (bits step) i ↔ ∃ k, columnRows step c k = i := by
    simp only [mem_triples, bits_true_iff, touch, columnRows_apply, Equiv.eq_symm_apply]
  simp only [hsel, hinc]
  exact unique_image_iff (columnRows step c) (columnRows step c).injective (fun i => i ∈ T)

theorem exactCover_bits_iff {m : ℕ} (step : Equiv.Perm (Slot m)) :
    HasExactCover (triples (bits step)) ↔ Satisfiable (rowAt step) := by
  constructor
  · rintro ⟨T,h⟩
    let value : Row m → Bool := fun r => decide (rowNumber m r ∈ T)
    have ht (i : Fin (3 * blockParameter m)) : i ∈ T ↔ value ((rowNumber m).symm i) = true := by
      simp [value]
    refine ⟨value, fun c => ?_⟩
    have hc := (isExactCover_iff_unique _ _).1 h (columnNumber m c)
    simpa only [Equiv.symm_apply_apply] using (sat_column_iff step _ value T ht).2 hc
  · rintro ⟨value,h⟩
    let T := Finset.univ.filter (fun i => value ((rowNumber m).symm i) = true)
    have ht (i : Fin (3 * blockParameter m)) : i ∈ T ↔ value ((rowNumber m).symm i) = true := by
      simp [T]
    refine ⟨T, (isExactCover_iff_unique _ _).2 (fun c => ?_)⟩
    exact (sat_column_iff step c value T ht).1 (h ((columnNumber m).symm c))

def parameter (m : ℕ) : ℕ := blockParameter ((m + 1) * 5)

def toRX3C {m : ℕ} {V : Type} [DecidableEq V] (f : Fin m → Fin 3 → V) :
    Instance (parameter m) :=
  ⟨bits (wire (normalize f)), bits_valid (by omega) (wire (normalize f))⟩

theorem toRX3C_correct {m : ℕ} {V : Type} [DecidableEq V]
    (f : Fin m → Fin 3 → V) :
    HasExactCover (triples (toRX3C f).bits) ↔ Satisfiable f :=
  (exactCover_bits_iff (wire (normalize f))).trans
    ((graph_satisfiable_iff (normalize f)).trans (normalize_iff f))

def toRX3CWord {m : ℕ} {V : Type} [DecidableEq V] (f : Fin m → Fin 3 → V) : List Bool :=
  (toRX3C f).encode

theorem toRX3CWord_correct {m : ℕ} {V : Type} [DecidableEq V]
    (f : Fin m → Fin 3 → V) :
    rx3cLanguage (toRX3CWord f) ↔ Satisfiable f := by
  rw [← toRX3C_correct f]
  unfold toRX3CWord rx3cLanguage
  simp only [Instance.decode_encode]
  constructor
  · rintro ⟨p,I,h,hcover⟩
    cases Option.some.inj h
    exact hcover
  · intro hcover
    exact ⟨parameter m, toRX3C f, rfl, hcover⟩

theorem parameter_eq (m : ℕ) : parameter m = 70 * (m + 1) := by
  unfold parameter blockParameter
  omega

theorem toRX3CWord_length {m : ℕ} {V : Type} [DecidableEq V]
    (f : Fin m → Fin 3 → V) :
    (toRX3CWord f).length = parameter m + 1 + (3 * parameter m) * (3 * parameter m) :=
  Instance.decode_length (Instance.decode_encode (toRX3C f))

end Foucaud45946.Positive
