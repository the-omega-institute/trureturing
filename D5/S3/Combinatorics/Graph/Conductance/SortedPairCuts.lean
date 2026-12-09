/- GID: D5/S3/Combinatorics/Graph/Conductance/SortedPairCuts
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A cut bound by averaging orientations of consecutive pairs in degree order. -/

import D5.S3.Combinatorics.Graph.Conductance.ConnectedDensity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-! Degree-sorted pairs bound side volumes and the average crossing count. -/

namespace ConductanceUpper.SortedPairing

open Finset
open scoped BigOperators Sym2

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "n" => Fintype.card V

/-- Increasing keys put larger degrees first. An arbitrary vertex index breaks ties. -/
private noncomputable def degreeKey (v : V) : ℕ :=
  n * (n - G.degree v) + (Fintype.equivFin V v).val

private theorem degreeKey_lt {v w : V} (h : G.degree v < G.degree w) :
    degreeKey G w < degreeKey G v := by
  have hv := G.degree_lt_card_verts v
  have hw := G.degree_lt_card_verts w
  unfold degreeKey
  calc
    _ < n * (n - G.degree w) + n := Nat.add_lt_add_left (Fintype.equivFin V w).isLt _
    _ = n * (n - G.degree w + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ n * (n - G.degree v) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := Nat.le_add_right _ _

private noncomputable def keyEmbedding : V ↪ ℕ where
  toFun := degreeKey G
  inj' := by
    intro v w h
    have h₁ : ¬ G.degree v < G.degree w := fun hl => (degreeKey_lt G hl).ne h.symm
    have h₂ : ¬ G.degree w < G.degree v := fun hl => (degreeKey_lt G hl).ne h
    have hd : G.degree v = G.degree w := by omega
    unfold degreeKey at h
    rw [hd] at h
    exact (Fintype.equivFin V).injective (Fin.ext (by omega))

private noncomputable def keys : Finset ℕ := univ.map (keyEmbedding G)

private theorem card_keys : (keys G).card = n := by
  simp [keys]

private noncomputable def vertexKey : V ≃ ↥(keys G) :=
  Equiv.ofBijective
    (fun v => ⟨degreeKey G v, mem_map.mpr ⟨v, mem_univ v, rfl⟩⟩)
    ⟨fun _ _ h => (keyEmbedding G).injective (congrArg Subtype.val h), by
      intro z
      obtain ⟨v, _, hv⟩ := mem_map.mp z.property
      exact ⟨v, Subtype.ext hv⟩⟩

/-- The sorted sequence of all vertices, with no repetitions. -/
private noncomputable def vertices : Fin n ≃ V :=
  ((keys G).orderIsoOfFin (card_keys G)).toEquiv.trans (vertexKey G).symm

private theorem vertices_antitone : Antitone (fun i => G.degree (vertices G i)) := by
  intro i j hij
  let sorted := (keys G).orderIsoOfFin (card_keys G)
  have hkey : ∀ i, degreeKey G (vertices G i) = (sorted i).val := by
    intro i
    exact congrArg Subtype.val ((vertexKey G).apply_symm_apply (sorted i))
  by_contra! h
  have hlt := degreeKey_lt G h
  rw [hkey i, hkey j] at hlt
  exact (not_lt_of_ge (show (sorted i).val ≤ (sorted j).val from sorted.monotone hij)) hlt

variable (e : Fin (Fintype.card V) ≃ V)

/-- The first component gives the pair number, and the second is true for its odd slot. -/
private def slot : V ↪ Fin ((n + 1) / 2) × Bool where
  toFun v := (⟨(e.symm v).val / 2, by have := (e.symm v).isLt; omega⟩,
    decide ((e.symm v).val % 2 = 1))
  inj' := by
    intro v w h
    have hpair := congrArg (fun p : Fin ((n + 1) / 2) × Bool => p.1.val) h
    have htag := congrArg Prod.snd h
    change (e.symm v).val / 2 = (e.symm w).val / 2 at hpair
    change decide ((e.symm v).val % 2 = 1) = decide ((e.symm w).val % 2 = 1) at htag
    have hparity : ((e.symm v).val % 2 = 1) ↔ ((e.symm w).val % 2 = 1) := by
      constructor
      · intro hv
        exact of_decide_eq_true (htag.symm.trans (decide_eq_true hv))
      · intro hw
        exact of_decide_eq_true (htag.trans (decide_eq_true hw))
    exact e.symm.injective (Fin.ext (by omega))

/-- With odd order the final odd slot is the dummy. -/
private def vertexAt (j : ℕ) : Option V :=
  if hj : j < n then some (e ⟨j, hj⟩) else none

private def degreeAt (j : ℕ) : ℕ := (vertexAt e j).elim 0 (fun v => G.degree v)

private theorem degreeAt_antitone (h : Antitone fun i => G.degree (e i)) :
    Antitone (degreeAt G e) := by
  intro i j hij
  by_cases hj : j < n
  · have hi : i < n := lt_of_le_of_lt hij hj
    simpa [degreeAt, vertexAt, hi, hj] using h (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
  · simp [degreeAt, vertexAt, hj]

private def gapSum (d : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, (d (2 * i) - d (2 * i + 1))

private def sigma : ℕ := gapSum (degreeAt G e) ((n + 1) / 2)

/-- The omitted differences between pairs are nonnegative. -/
private theorem gapSum_add_last_le (d : ℕ → ℕ) (hd : Antitone d) (k : ℕ) :
    gapSum d k + d (2 * k - 1) ≤ d 0 := by
  induction k with
  | zero => simp [gapSum]
  | succ k ih =>
    have hnext := hd (show 2 * k - 1 ≤ 2 * k by omega)
    have hpair := hd (show 2 * k ≤ 2 * k + 1 by omega)
    unfold gapSum at ih ⊢
    rw [sum_range_succ, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    omega

private theorem sorted_sigma_le_even (heven : n % 2 = 0) :
    sigma G (vertices G) ≤ degreeAt G (vertices G) 0 - degreeAt G (vertices G) (n - 1) := by
  have h := gapSum_add_last_le _ (degreeAt_antitone G (vertices G) (vertices_antitone G)) ((n + 1) / 2)
  rw [show 2 * ((n + 1) / 2) - 1 = n - 1 by omega] at h
  unfold sigma
  omega

private theorem sorted_sigma_le_odd (_hodd : n % 2 = 1) :
    sigma G (vertices G) ≤ degreeAt G (vertices G) 0 := by
  have h := gapSum_add_last_le _ (degreeAt_antitone G (vertices G) (vertices_antitone G)) ((n + 1) / 2)
  unfold sigma
  omega

/-- The numerical gap bounds used in the even and odd density cases. -/
private theorem sorted_sigma_le_degree_bounds (hδ : ∀ v, δ ≤ G.degree v) :
    sigma G (vertices G) ≤ if n % 2 = 0 then n - 1 - δ else n - 1 := by
  by_cases hn : 0 < n
  · have htop : degreeAt G (vertices G) 0 ≤ n - 1 := by
      have := G.degree_lt_card_verts (vertices G ⟨0, hn⟩)
      simp only [degreeAt, vertexAt, dite_eq_left hn, Option.elim]
      omega
    have hbottom : δ ≤ degreeAt G (vertices G) (n - 1) := by
      have hi : n - 1 < n := by omega
      simpa [degreeAt, vertexAt, hi] using hδ (vertices G ⟨n - 1, hi⟩)
    split_ifs with heven
    · exact (sorted_sigma_le_even G heven).trans (by omega)
    · exact (sorted_sigma_le_odd G (by omega)).trans htop
  · have hk : (n + 1) / 2 = 0 := by omega
    simp [sigma, gapSum, hk]

variable [DecidableEq V]

/-- The orientation and cut agree with the definitions in the averaging draft. -/
private def color (a : Fin ((n + 1) / 2) → Bool) (v : V) : Bool :=
  decide ((slot e v).2 = a (slot e v).1)

private def side (a : Fin ((n + 1) / 2) → Bool) (b : Bool) : Finset V :=
  univ.filter fun v => color e a v = b

private theorem side_false_eq_compl (a : Fin ((n + 1) / 2) → Bool) :
    side e a false = (side e a true)ᶜ := by
  ext v
  simp only [side, mem_filter, mem_univ, true_and, mem_compl]
  cases color e a v <;> simp

private def sideDegreeAt (a : Fin ((n + 1) / 2) → Bool) (b : Bool) (j : ℕ) : ℕ :=
  (vertexAt e j).elim 0 fun v => if color e a v = b then G.degree v else 0

private theorem sum_range_double (f : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ range (2 * k), f j = ∑ i ∈ range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, Nat.add_assoc]

omit [DecidableEq V] in
private theorem volume_eq_sum_sideDegreeAt (a : Fin ((n + 1) / 2) → Bool) (b : Bool) :
    volume G (side e a b) = ∑ j ∈ range (2 * ((n + 1) / 2)), sideDegreeAt G e a b j := by
  have hreindex : volume G (side e a b) = ∑ j ∈ range n, sideDegreeAt G e a b j := by
    rw [volume, side, sum_filter, ← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ i : Fin n, (if color e a (e i) = b then G.degree (e i) else 0) :=
        (e.sum_comp fun v => if color e a v = b then G.degree v else 0).symm
      _ = _ := sum_congr rfl fun i _ => by simp [sideDegreeAt, vertexAt, i.isLt]
  rw [hreindex]
  by_cases heven : n % 2 = 0
  · rw [show 2 * ((n + 1) / 2) = n by omega]
  · rw [show 2 * ((n + 1) / 2) = n + 1 by omega, sum_range_succ]
    simp [sideDegreeAt, vertexAt]

omit [DecidableEq V] in
private theorem color_at (a : Fin ((n + 1) / 2) → Bool) (j : Fin n) :
    color e a (e j) =
      decide (decide (j.val % 2 = 1) = a ⟨j.val / 2, by have := j.isLt; omega⟩) := by
  have hslot : slot e (e j) =
      (⟨j.val / 2, by have := j.isLt; omega⟩, decide (j.val % 2 = 1)) := by
    apply Prod.ext
    · apply Fin.ext
      change (e.symm (e j)).val / 2 = j.val / 2
      rw [Equiv.symm_apply_apply]
    · change decide ((e.symm (e j)).val % 2 = 1) = decide (j.val % 2 = 1)
      rw [Equiv.symm_apply_apply]
  unfold color
  rw [hslot]

omit [DecidableEq V] in
/-- Either orientation of a real pair contributes at least its smaller degree. -/
private theorem smallDegree_le_pairContribution
    (h : Antitone (degreeAt G e)) (a : Fin ((n + 1) / 2) → Bool) (b : Bool)
    (i : ℕ) (hi : i < (n + 1) / 2) :
    degreeAt G e (2 * i + 1) ≤ sideDegreeAt G e a b (2 * i) +
      sideDegreeAt G e a b (2 * i + 1) := by
  have hleft : 2 * i < n := by omega
  by_cases hright : 2 * i + 1 < n
  · let p : Fin ((n + 1) / 2) := ⟨i, hi⟩
    have hleftColor : color e a (e ⟨2 * i, hleft⟩) = decide (false = a p) := by
      rw [color_at]
      have hdiv : (⟨(2 * i) / 2, by omega⟩ : Fin ((n + 1) / 2)) = p := by
        apply Fin.ext
        change (2 * i) / 2 = i
        omega
      change decide (decide (2 * i % 2 = 1) = a ⟨(2 * i) / 2, _⟩) = _
      rw [hdiv]
      simp
    have hrightColor : color e a (e ⟨2 * i + 1, hright⟩) = decide (true = a p) := by
      rw [color_at]
      have hdiv : (⟨(2 * i + 1) / 2, by omega⟩ : Fin ((n + 1) / 2)) = p := by
        apply Fin.ext
        change (2 * i + 1) / 2 = i
        omega
      change decide (decide ((2 * i + 1) % 2 = 1) = a ⟨(2 * i + 1) / 2, _⟩) = _
      rw [hdiv]
      simp [show (2 * i + 1) % 2 = 1 by omega]
    have hdeg := h (show 2 * i ≤ 2 * i + 1 by omega)
    simp only [degreeAt, vertexAt, dite_eq_left hleft, dite_eq_left hright, Option.elim] at hdeg
    simp only [sideDegreeAt, degreeAt, vertexAt, dite_eq_left hleft, dite_eq_left hright, Option.elim,
      hleftColor, hrightColor]
    cases a p <;> cases b <;> simp_all
  · simp [degreeAt, vertexAt, hright]

omit [DecidableEq V] in
private theorem sum_degreeAt :
    ∑ j ∈ range (2 * ((n + 1) / 2)), degreeAt G e j = 2 * G.edgeFinset.card := by
  have heq : ∑ j ∈ range n, degreeAt G e j = 2 * G.edgeFinset.card := by
    rw [← Fin.sum_univ_eq_sum_range, ← G.sum_degrees_eq_twice_card_edges,
      ← e.sum_comp (fun v => G.degree v)]
    exact sum_congr rfl fun i _ => by simp [degreeAt, vertexAt, i.isLt]
  by_cases heven : n % 2 = 0
  · rwa [show 2 * ((n + 1) / 2) = n by omega]
  · simpa [show 2 * ((n + 1) / 2) = n + 1 by omega, sum_range_succ, degreeAt, vertexAt] using
      heq

omit [DecidableEq V] in
private theorem twice_volume_add_sigma_ge
    (h : Antitone (degreeAt G e)) (a : Fin ((n + 1) / 2) → Bool) (b : Bool) :
    2 * G.edgeFinset.card ≤ 2 * volume G (side e a b) + sigma G e := by
  let d := degreeAt G e
  let k := (n + 1) / 2
  have hsmall : ∑ i ∈ range k, d (2 * i + 1) ≤ volume G (side e a b) := by
    rw [volume_eq_sum_sideDegreeAt, sum_range_double]
    exact sum_le_sum fun i hi => smallDegree_le_pairContribution G e h a b i (mem_range.mp hi)
  have htotal := sum_degreeAt G e
  rw [sum_range_double] at htotal
  change (∑ i ∈ range k, (d (2 * i) + d (2 * i + 1))) = _ at htotal
  have hdecompose :
      (∑ i ∈ range k, (d (2 * i) + d (2 * i + 1))) =
        2 * (∑ i ∈ range k, d (2 * i + 1)) + sigma G e := by
    unfold sigma gapSum
    change _ = 2 * (∑ i ∈ range k, d (2 * i + 1)) +
      ∑ i ∈ range k, (d (2 * i) - d (2 * i + 1))
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      have hpair : d (2 * i + 1) ≤ d (2 * i) := h (by omega)
      omega
  omega

/-- Every orientation has smaller-side volume at least half of total volume minus the gap. -/
private theorem sorted_volume_bound (a : Fin ((n + 1) / 2) → Bool) :
    2 * G.edgeFinset.card ≤
      2 * min (volume G (side (vertices G) a true)) (volume G (side (vertices G) a true)ᶜ) +
        sigma G (vertices G) := by
  have h := degreeAt_antitone G (vertices G) (vertices_antitone G)
  have ht := twice_volume_add_sigma_ge G (vertices G) h a true
  have hf := twice_volume_add_sigma_ge G (vertices G) h a false
  rw [side_false_eq_compl] at hf
  rcases le_total (volume G (side (vertices G) a true))
      (volume G (side (vertices G) a true)ᶜ) with hle | hle
  · simpa only [min_eq_left hle] using ht
  · simpa only [min_eq_right hle] using hf

private noncomputable def pairedEdges : Finset (Sym2 V) :=
  open scoped Classical in
  G.edgeFinset.filter fun edge => (edge.map fun v => (slot e v).1).IsDiag

private def fullPair (i : Fin (n / 2)) : Sym2 V :=
  s(e ⟨2 * i.val, by have := i.isLt; omega⟩, e ⟨2 * i.val + 1, by have := i.isLt; omega⟩)

/-- A paired edge is the unordered pair of slots in one full block. -/
private theorem card_pairedEdges_le : (pairedEdges G e).card ≤ n / 2 := by
  classical
  have hsubset : pairedEdges G e ⊆ (univ : Finset (Fin (n / 2))).image (fullPair e) := by
    intro edge
    refine Sym2.inductionOn edge ?_
    intro x y he
    obtain ⟨hedge, hsame⟩ := mem_filter.mp he
    have hne : x ≠ y := (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hedge)).ne
    have hblocks : (slot e x).1 = (slot e y).1 :=
      Sym2.mk_isDiag_iff.mp (by simpa only [Sym2.map_mk] using hsame)
    let rx := (e.symm x).val
    let ry := (e.symm y).val
    have hx : rx < n := (e.symm x).isLt
    have hy : ry < n := (e.symm y).isLt
    have hblock : rx / 2 = ry / 2 := congrArg Fin.val hblocks
    have hrank : rx ≠ ry := fun heq => hne (e.symm.injective (Fin.ext heq))
    have hfull : rx / 2 < n / 2 := by omega
    let i : Fin (n / 2) := ⟨rx / 2, hfull⟩
    have hpositions : (2 * i.val = rx ∧ 2 * i.val + 1 = ry) ∨
        (2 * i.val = ry ∧ 2 * i.val + 1 = rx) := by
      change (2 * (rx / 2) = rx ∧ 2 * (rx / 2) + 1 = ry) ∨
        (2 * (rx / 2) = ry ∧ 2 * (rx / 2) + 1 = rx)
      omega
    refine mem_image.mpr ⟨i, mem_univ i, ?_⟩
    unfold fullPair
    apply Sym2.eq_iff.mpr
    have hat {j : Fin n} {v : V} (h : j.val = (e.symm v).val) : e j = v := by
      rw [show j = e.symm v from Fin.ext h, e.apply_symm_apply]
    rcases hpositions with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl ⟨hat hl, hat hr⟩
    · exact Or.inr ⟨hat hl, hat hr⟩
  exact (card_le_card hsubset).trans (card_image_le.trans (by simp))

omit [DecidableEq V] in
/-- When the first pair is full, its opposite colors witness both sides. -/
private theorem side_nonempty (a : Fin ((n + 1) / 2) → Bool) (b : Bool) (hn : 2 ≤ n) :
    (side e a b).Nonempty := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  let i : Fin ((n + 1) / 2) := ⟨0, by omega⟩
  have hx : color e a (e x) = decide (false = a i) := by
    simp [color_at, x, i]
  have hy : color e a (e y) = decide (true = a i) := by
    simp [color_at, y, i]
  by_cases h : color e a (e x) = b
  · exact ⟨e x, by simp [side, h]⟩
  · refine ⟨e y, ?_⟩
    simp only [side, mem_filter, mem_univ, true_and, hy]
    rw [hx] at h
    cases ha : a i <;> cases b <;> simp [ha] at h ⊢

/-- The sorted slot embedding supplies both bounds needed by the averaging argument. -/
private theorem sorted_pairing_bounds :
    (pairedEdges G (vertices G)).card ≤ n / 2 ∧
      ∀ a : Fin ((n + 1) / 2) → Bool,
        2 * G.edgeFinset.card ≤
          2 * min (volume G (side (vertices G) a true))
            (volume G (side (vertices G) a true)ᶜ) + sigma G (vertices G) :=
  ⟨card_pairedEdges_le G _, sorted_volume_bound G⟩

end ConductanceUpper.SortedPairing

namespace ConductanceUpper

open scoped BigOperators Sym2
open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The true side chooses the tag specified by the assignment in each block. -/
private def color (slot : V ↪ I × Bool) (a : I → Bool) (v : V) : Bool :=
  decide ((slot v).2 = a (slot v).1)

/-- Count unordered edges whose ends have different colors. -/
private def cutSize (c : V → Bool) : ℕ :=
  (G.edgeFinset.filter fun e => ¬ (e.map c).IsDiag).card

/-- Edges whose ends are in the same block. -/
private def pairedEdges (slot : V ↪ I × Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => (e.map fun v => (slot v).1).IsDiag

private theorem opposite_tags_cross (s t b : Bool) (h : s ≠ t) :
    decide (s = b) ≠ decide (t = b) := by
  cases s <;> cases t <;> cases b <;> first | exact (h rfl).elim | decide

private theorem swap_cross_iff (s t b d : Bool) :
    (decide (s = b) ≠ decide (t = d)) ↔
      ¬ (decide (s = Equiv.swap false true b) ≠ decide (t = d)) := by
  cases s <;> cases t <;> cases b <;> cases d <;> decide

omit [DecidableEq V] in
private theorem two_mul_crossing_assignments (slot : V ↪ I × Bool)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    2 * ((univ : Finset (I → Bool)).filter fun a => ¬ (e.map (color slot a)).IsDiag).card =
      Fintype.card (I → Bool) +
        if (e.map fun v => (slot v).1).IsDiag then Fintype.card (I → Bool) else 0 := by
  revert he
  refine Sym2.inductionOn e ?_
  intro x y he
  let crosses (a : I → Bool) : Prop := color slot a x ≠ color slot a y
  have hfilter :
      ((univ : Finset (I → Bool)).filter fun a => ¬ (s(x, y).map (color slot a)).IsDiag) =
        (univ : Finset (I → Bool)).filter crosses :=
    Finset.filter_congr fun a _ => by simp only [crosses, Sym2.map_mk, Sym2.mk_isDiag_iff]
  rw [hfilter]
  by_cases hblock : (slot x).1 = (slot y).1
  · have hpaired : (s(x, y).map fun v => (slot v).1).IsDiag :=
      Sym2.mk_isDiag_iff.mpr hblock
    have hxy : x ≠ y :=
      (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)).ne
    have htag : (slot x).2 ≠ (slot y).2 := fun h =>
      hxy (slot.injective (Prod.ext hblock h))
    have hall : ∀ a : I → Bool, color slot a x ≠ color slot a y := by
      intro a
      unfold color
      rw [hblock]
      exact opposite_tags_cross _ _ _ htag
    rw [Finset.filter_true_of_mem (fun a _ => hall a), Finset.card_univ, ite_eq_left hpaired,
      two_mul]
  · let flip : (I → Bool) ≃ (I → Bool) :=
      Equiv.piCongrRight (fun i =>
        if i = (slot x).1 then Equiv.swap false true else Equiv.refl Bool)
    have hflip_x (a : I → Bool) :
        flip a (slot x).1 = Equiv.swap false true (a (slot x).1) := by
      change (if (slot x).1 = (slot x).1 then Equiv.swap false true else Equiv.refl Bool)
        (a (slot x).1) = _
      rw [ite_eq_left rfl]
    have hflip_y (a : I → Bool) : flip a (slot y).1 = a (slot y).1 := by
      change (if (slot y).1 = (slot x).1 then Equiv.swap false true else Equiv.refl Bool)
        (a (slot y).1) = _
      rw [ite_eq_right (fun h => hblock h.symm)]
      rfl
    have hbalance :
        ((univ : Finset (I → Bool)).filter crosses).card =
          ((univ : Finset (I → Bool)).filter fun a => ¬ crosses a).card := by
      apply Finset.card_equiv flip
      intro a
      simp only [mem_filter, mem_univ, true_and]
      unfold crosses color
      rw [hflip_x, hflip_y]
      exact swap_cross_iff _ _ _ _
    have htotal := Finset.card_filter_add_card_filter_not (s := (univ : Finset (I → Bool))) crosses
    have hnotPaired : ¬ (s(x, y).map fun v => (slot v).1).IsDiag :=
      fun h => hblock (Sym2.mk_isDiag_iff.mp h)
    rw [ite_eq_right hnotPaired, add_zero, two_mul]
    simpa only [← hbalance, Finset.card_univ] using htotal

omit [DecidableEq V] in
/-- Every paired edge crosses on every assignment. Each other edge crosses on half
the assignments. Double counting gives an identity over natural numbers. -/
private theorem two_mul_sum_paired_cuts (slot : V ↪ I × Bool) :
    2 * (∑ a : I → Bool, cutSize G (color slot a)) =
      Fintype.card (I → Bool) * (G.edgeFinset.card + (pairedEdges G slot).card) := by
  have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (I → Bool))) (t := G.edgeFinset)
    (fun a e => ¬ (e.map (color slot a)).IsDiag)
  change (∑ a : I → Bool, cutSize G (color slot a)) =
    ∑ e ∈ G.edgeFinset, ((univ : Finset (I → Bool)).filter
      fun a => ¬ (e.map (color slot a)).IsDiag).card at hcount
  rw [hcount, mul_sum]
  calc
    _ = ∑ e ∈ G.edgeFinset, (Fintype.card (I → Bool) +
        if (e.map fun v => (slot v).1).IsDiag then Fintype.card (I → Bool) else 0) :=
      sum_congr rfl fun e he => two_mul_crossing_assignments G slot e he
    _ = Fintype.card (I → Bool) * (G.edgeFinset.card + (pairedEdges G slot).card) := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, pairedEdges, Nat.mul_add]
      rw [Nat.mul_comm G.edgeFinset.card, Nat.mul_comm (G.edgeFinset.filter _).card]

omit [DecidableEq V] in
/-- A minimizing assignment meets the upper bound given by the finite average. -/
private theorem exists_paired_cut_le (slot : V ↪ I × Bool) :
    ∃ a : I → Bool, 2 * cutSize G (color slot a) ≤ G.edgeFinset.card + (pairedEdges G slot).card := by
  obtain ⟨a, _, hmin⟩ := (univ : Finset (I → Bool)).exists_min_image
    (fun b => cutSize G (color slot b)) ⟨fun _ => false, mem_univ _⟩
  refine ⟨a, ?_⟩
  have hbound :
      Fintype.card (I → Bool) * (2 * cutSize G (color slot a)) ≤
        Fintype.card (I → Bool) * (G.edgeFinset.card + (pairedEdges G slot).card) := by
    calc
      _ = 2 * (∑ _b : I → Bool, cutSize G (color slot a)) := by
        simp [Nat.mul_left_comm]
      _ ≤ 2 * (∑ b : I → Bool, cutSize G (color slot b)) :=
        Nat.mul_le_mul_left 2 (sum_le_sum fun b hb => hmin b hb)
      _ = _ := two_mul_sum_paired_cuts G slot
  have hpos : 0 < Fintype.card (I → Bool) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  by_contra! h
  exact (not_lt_of_ge hbound) (Nat.mul_lt_mul_of_pos_left h hpos)

/-- The true side of a Boolean coloring. -/
private def boolSide (c : V → Bool) : Finset V := univ.filter fun v => c v = true

private theorem bool_ne_iff (b d : Bool) :
    b ≠ d ↔ (b = true ∧ d = false) ∨ (d = true ∧ b = false) := by
  cases b <;> cases d <;> decide

/-- Orienting each crossing edge from the true side gives the count in crossing. -/
private theorem crossing_boolSide_eq_cutSize (c : V → Bool) :
    crossing G (boolSide c) = cutSize G c := by
  have hmem (x y : V) :
      (x, y) ∈ ((boolSide c ×ˢ (boolSide c)ᶜ).filter fun p : V × V => G.Adj p.1 p.2) ↔
        (c x = true ∧ c y = false) ∧ G.Adj x y := by
    simp only [mem_filter, mem_product, mem_compl, boolSide, mem_univ, true_and]
    cases c y <;> simp
  unfold crossing cutSize
  apply Finset.card_bij (fun p _ => s(p.1, p.2))
  · rintro ⟨x, y⟩ hp
    obtain ⟨⟨hx, hy⟩, hadj⟩ := (hmem x y).mp hp
    refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj), ?_⟩
    simp [Sym2.map_mk, Sym2.mk_isDiag_iff, hx, hy]
  · rintro ⟨x, y⟩ hp ⟨u, v⟩ hq he
    obtain ⟨⟨hx, _⟩, _⟩ := (hmem x y).mp hp
    obtain ⟨⟨_, hv⟩, _⟩ := (hmem u v).mp hq
    rcases Sym2.eq_iff.mp he with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
    · exact Prod.ext hxu hyv
    · have hvx : c x = false := (congrArg c hxv).trans hv
      exact ((by decide : true ≠ false) (hx.symm.trans hvx)).elim
  · intro e
    refine Sym2.inductionOn e ?_
    intro x y he
    obtain ⟨hedge, hcross⟩ := mem_filter.mp he
    have hadj := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hedge)
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hcross
    rcases (bool_ne_iff _ _).mp hcross with hxy | hyx
    · exact ⟨(x, y), (hmem x y).mpr ⟨hxy, hadj⟩, rfl⟩
    · exact ⟨(y, x), (hmem y x).mpr ⟨hyx, hadj.symm⟩,
        Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩

end ConductanceUpper

namespace ConductanceUpper

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The average crossing bound and the sorted pairing's volume bound give a good cut. -/
private theorem exists_goodCut_of_sorted_pairing_bound (hn : 2 ≤ Fintype.card V)
    (h : 7 * (Fintype.card V / 2) + 5 * SortedPairing.sigma G
      (SortedPairing.vertices G) ≤ 3 * G.edgeFinset.card) :
    ∃ S, GoodCut G S := by
  let e := SortedPairing.vertices G
  obtain ⟨a, ha⟩ := exists_paired_cut_le G (SortedPairing.slot e)
  let S := SortedPairing.side e a true
  have hside : boolSide (color (SortedPairing.slot e) a) = S := rfl
  have hpaired : pairedEdges G (SortedPairing.slot e) =
      SortedPairing.pairedEdges G e := by
    ext edge
    simp only [pairedEdges, SortedPairing.pairedEdges, Finset.mem_filter]
  rw [← crossing_boolSide_eq_cutSize, hside, hpaired] at ha
  obtain ⟨hpairs, hvolume⟩ := SortedPairing.sorted_pairing_bounds G
  have hcross : 2 * crossing G S ≤ G.edgeFinset.card + Fintype.card V / 2 :=
    ha.trans (Nat.add_le_add_left hpairs _)
  have hvol : 2 * G.edgeFinset.card ≤
      2 * min (volume G S) (volume G Sᶜ) + SortedPairing.sigma G e :=
    hvolume a
  have hS : S.Nonempty := SortedPairing.side_nonempty e a true hn
  have hSc : Sᶜ.Nonempty := by
    rw [show Sᶜ = SortedPairing.side e a false from
      (SortedPairing.side_false_eq_compl e a).symm]
    exact SortedPairing.side_nonempty e a false hn
  refine ⟨S, hS, hSc, ?_⟩
  change 7 * (Fintype.card V / 2) + 5 * SortedPairing.sigma G e ≤
    3 * G.edgeFinset.card at h
  omega

end ConductanceUpper

namespace ConductanceUpper

open SortedPairing (sigma vertices sorted_sigma_le_degree_bounds)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "n" => Fintype.card V
local notation "m" => G.edgeFinset.card

/-- The density bound forces a good cut from the sorted pairing at these graph orders. -/
theorem exists_goodCut_of_sorted_pairing (hn : 2 ≤ n)
    (h : ¬ ∃ S, GoodCut G S) (hdeg : ∀ v, 2 ≤ G.degree v)
    (horder : (6 ≤ n ∧ n % 2 = 0) ∨ (9 ≤ n ∧ n % 2 = 1) ∨ (n = 7 ∧ 17 ≤ m)) :
    ∃ S, GoodCut G S := by
  apply exists_goodCut_of_sorted_pairing_bound G hn
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin := G.le_minDegree_of_forall_le_degree 2 hdeg
  have hdensity := twice_edges_ge_half_volume_density G h hdeg
  have hgap := sorted_sigma_le_degree_bounds G hdeg
  rcases horder with ⟨hn, heven⟩ | ⟨hn, hodd⟩ | ⟨hseven, hm⟩
  · rw [ite_eq_left heven] at hgap
    omega
  · rw [ite_eq_right (by omega : n % 2 ≠ 0)] at hgap
    omega
  · rw [ite_eq_right (by omega : n % 2 ≠ 0)] at hgap
    omega

end ConductanceUpper
