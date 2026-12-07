/- GID: D5/S3/Geometry/Polygons/ThinRings/VertexCounts
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/VertexCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact neighborhood counts at lattice vertices of the zonotope. -/

module

public import D5.S3.Geometry.Polygons.MehrdadThinRing
import Mathlib.Data.Int.GCD
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-! Exact neighborhood counts at lattice vertices of the zonotope. -/

open scoped BigOperators Pointwise
namespace MehrdadThinRing

abbrev LatticePoint := ℤ × ℤ

def capacity (n : ℕ) (d : LatticePoint) : ℕ :=
  n / max d.1.natAbs d.2.natAbs

def origin (n : ℕ) : LatticePoint :=
  -(∑ d ∈ directions n,
    (min 0 (capacity n d • d).1, min 0 (capacity n d • d).2))

/-- Integral coefficients in the complete normalized generator sum. -/
def IntegralRepresentation (n : ℕ) (p : LatticePoint) : Prop :=
  ∃ c : LatticePoint → ℤ,
    (∀ d ∈ directions n, 0 ≤ c d ∧ c d ≤ capacity n d) ∧
    p = origin n + ∑ d ∈ directions n, c d • d

private theorem embed_add (a b : LatticePoint) : embed (a + b) = embed a + embed b := by
  ext <;> simp [embed]

private theorem embed_sum (s : Finset LatticePoint) (f : LatticePoint → LatticePoint) :
    embed (∑ d ∈ s, f d) = ∑ d ∈ s, embed (f d) := by
  induction s using Finset.induction_on with
  | empty => simp [embed]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embed_add, ih]

theorem integralRepresentation_mem_hull {n : ℕ} {p : LatticePoint}
    (hp : IntegralRepresentation n p) : embed p ∈ hull n := by
  obtain ⟨c, hc, rfl⟩ := hp
  rw [embed_add, embed_sum]
  unfold hull
  change embed (origin n) + ∑ d ∈ directions n, embed (c d • d) ∈
    {embed (origin n)} + ∑ d ∈ directions n, segment ℝ 0 (embed (capacity n d • d))
  apply Set.add_mem_add (Set.mem_singleton _)
  apply Set.finsetSum_mem_finsetSum
  intro d hd
  obtain ⟨hl, hr⟩ := hc d hd
  by_cases hm : capacity n d = 0
  · have hzero : c d = 0 := by omega
    rw [hzero, zero_smul]
    have hz : embed 0 = 0 := by ext <;> simp [embed]
    rw [hz]
    exact left_mem_segment ℝ _ _
  · have hm' : (0 : ℝ) < capacity n d := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hl' : (0 : ℝ) ≤ c d := by exact_mod_cast hl
    have hr' : (c d : ℝ) ≤ capacity n d := by exact_mod_cast hr
    rw [segment_eq_image' ℝ (0 : ℝ × ℝ) (embed (capacity n d • d))]
    refine ⟨(c d : ℝ) / capacity n d, ⟨div_nonneg hl' hm'.le, (div_le_one hm').2 hr'⟩, ?_⟩
    apply Prod.ext <;>
      simp [embed, smul_eq_mul] <;>
      field_simp

private theorem mem_directions {n : ℕ} {d : LatticePoint} :
    d ∈ directions n ↔
      (0 ≤ d.1 ∧ d.1 ≤ n) ∧ (-(n : ℤ) ≤ d.2 ∧ d.2 ≤ n) ∧
      (0 < d.1 ∨ 0 < d.2) ∧ d.1.natAbs.Coprime d.2.natAbs := by
  simp [directions, and_assoc]

private theorem box_mem {n : ℕ} {p q : LatticePoint} :
    q ∈ box n p ↔
    (p.1 - n ≤ q.1 ∧ q.1 ≤ p.1 + n) ∧
    (p.2 - n ≤ q.2 ∧ q.2 ≤ p.2 + n) := by simp [box]

private def halfOffsets (n : ℕ) : Finset LatticePoint :=
  (Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (-(n : ℤ)) n) ∪
    ({0} ×ˢ Finset.Icc (1 : ℤ) n)

private theorem mem_halfOffsets {n : ℕ} {u : LatticePoint} :
    u ∈ halfOffsets n ↔ u ∈ box n 0 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2) := by
  simp only [halfOffsets, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, box_mem, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]
  omega

private theorem halfOffsets_card (n : ℕ) :
    (halfOffsets n).card = 2 * n * n + 2 * n := by
  unfold halfOffsets
  rw [Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
    have h₁ : ((n : ℤ) + 1 - 1).toNat = n := by omega
    have h₂ : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [h₁, h₂]
    ring
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton] at hu hv
    omega

private theorem decompose_halfOffset {n : ℕ} {u : LatticePoint}
    (hu : u ∈ halfOffsets n) :
    ∃ d ∈ directions n, ∃ k : ℕ, 0 < k ∧ k ≤ capacity n d ∧ u = (k : ℤ) • d := by
  obtain ⟨hb, hsign⟩ := mem_halfOffsets.mp hu
  have hug : 0 < Int.gcd u.1 u.2 := by
    rw [Nat.pos_iff_ne_zero]
    intro he
    have hh := Int.gcd_eq_zero_iff.mp he
    omega
  obtain ⟨k, a, b, hk, hab, hx, hy⟩ := Int.exists_gcd_one' hug
  have hka : (0 : ℤ) < k := by exact_mod_cast hk
  have hx' : u.1.natAbs = a.natAbs * k := by rw [hx, Int.natAbs_mul, Int.natAbs_natCast]
  have hy' : u.2.natAbs = b.natAbs * k := by rw [hy, Int.natAbs_mul, Int.natAbs_natCast]
  have hbounds := box_mem.mp hb
  simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hbounds
  have hxn : u.1.natAbs ≤ n := by omega
  have hyn : u.2.natAbs ≤ n := by omega
  have hmul : max a.natAbs b.natAbs * k ≤ n := by
    rcases le_total a.natAbs b.natAbs with h | h
    · rw [max_eq_right h, ← hy']; exact hyn
    · rw [max_eq_left h, ← hx']; exact hxn
  have ha : a.natAbs ≤ n := by
    have hh := Nat.mul_le_mul_left a.natAbs hk
    omega
  have hb' : b.natAbs ≤ n := by
    have hh := Nat.mul_le_mul_left b.natAbs hk
    omega
  have hsign' : 0 ≤ a ∧ (0 < a ∨ 0 < b) := by
    rcases hsign with h | ⟨h, h'⟩
    · have : 0 < a := pos_of_mul_pos_left (hx ▸ h) hka.le
      omega
    · have : a = 0 := by
        have hh : a * (k : ℤ) = 0 := hx.symm.trans h
        exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt hka)
      have : 0 < b := pos_of_mul_pos_left (hy ▸ h') hka.le
      omega
  have hg : 0 < max a.natAbs b.natAbs := by omega
  refine ⟨(a,b), mem_directions.mpr ?_, k, hk, ?_, ?_⟩
  · change (0 ≤ a ∧ a ≤ n) ∧ (-(n : ℤ) ≤ b ∧ b ≤ n) ∧
      (0 < a ∨ 0 < b) ∧ Nat.Coprime a.natAbs b.natAbs
    exact ⟨⟨hsign'.1, by omega⟩, ⟨by omega, by omega⟩, hsign'.2, hab⟩
  · exact (Nat.le_div_iff_mul_le hg).2 (by simpa [Nat.mul_comm] using hmul)
  · apply Prod.ext <;> simp [hx, hy, mul_comm]

private theorem scaled_mem_box {n : ℕ} {d : LatticePoint} (hd : d ∈ directions n)
    {k : ℤ} (hk : k.natAbs ≤ capacity n d) : k • d ∈ box n 0 := by
  have hs := mem_directions.mp hd
  have hm : 0 < max d.1.natAbs d.2.natAbs := by omega
  have hb := (Nat.le_div_iff_mul_le hm).mp hk
  have hx := (Nat.mul_le_mul_left k.natAbs (le_max_left d.1.natAbs d.2.natAbs)).trans hb
  have hy := (Nat.mul_le_mul_left k.natAbs (le_max_right d.1.natAbs d.2.natAbs)).trans hb
  rw [← Int.natAbs_mul] at hx hy
  apply box_mem.mpr
  simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]
  change (-(n : ℤ) ≤ k * d.1 ∧ k * d.1 ≤ n) ∧
    (-(n : ℤ) ≤ k * d.2 ∧ k * d.2 ≤ n)
  omega

private theorem scaled_injective {n : ℕ} {d e : LatticePoint}
    (hd : d ∈ directions n) (he : e ∈ directions n)
    {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0) (h : k • d = l • e) : d = e ∧ k = l := by
  have hd' := mem_directions.mp hd
  have he' := mem_directions.mp he
  have hx : k * d.1 = l * e.1 := congrArg Prod.fst h
  have hy : k * d.2 = l * e.2 := congrArg Prod.snd h
  have hg : k.natAbs = l.natAbs := by
    have hgcd := congrArg₂ Int.gcd hx hy
    rw [Int.gcd_mul_left, Int.gcd_mul_left] at hgcd
    simpa [Int.gcd_def, hd'.2.2.2.gcd_eq_one, he'.2.2.2.gcd_eq_one] using hgcd
  have hsame : k = l := by
    by_contra hne
    have hneg : l = -k := by omega
    rw [hneg, neg_mul, ← mul_neg] at hx hy
    have hdx := mul_left_cancel₀ hk hx
    have hdy := mul_left_cancel₀ hk hy
    omega
  subst l
  exact ⟨Prod.ext (mul_left_cancel₀ hk hx) (mul_left_cancel₀ hk hy), rfl⟩

private theorem integralRepresentation_add_offset {n : ℕ} {p d : LatticePoint}
    {c : LatticePoint → ℤ} (hd : d ∈ directions n)
    (hc : ∀ j ∈ directions n, 0 ≤ c j ∧ c j ≤ capacity n j)
    (hp : p = origin n + ∑ j ∈ directions n, c j • j)
    {k : ℤ} (hk : 0 ≤ c d + k ∧ c d + k ≤ capacity n d) :
    IntegralRepresentation n (p + k • d) := by
  let c' := Function.update c d (c d + k)
  refine ⟨c', ?_, ?_⟩
  · intro j hj
    by_cases hjd : j = d
    · simpa [c', hjd] using hk
    · simpa [c', Function.update_of_ne hjd] using hc j hj
  · have hsum : ∑ j ∈ (directions n).erase d, c' j • j =
        ∑ j ∈ (directions n).erase d, c j • j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show c' j = c j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
    rw [hp, ← Finset.sum_erase_add _ _ hd, ← Finset.sum_erase_add _ _ hd, hsum]
    simp only [c', Function.update_self, add_smul, add_assoc]

private def coefficientMove (c : ℤ) (k : ℕ) : ℤ :=
  if (k : ℤ) ≤ c then -(k : ℤ) else (k : ℤ) - c

private theorem coefficientMove_bounds {c m : ℤ} {k : ℕ}
    (hc : 0 ≤ c ∧ c ≤ m) (hk : 0 < k) (hm : (k : ℤ) ≤ m) :
    (0 ≤ c + coefficientMove c k ∧ c + coefficientMove c k ≤ m) ∧
    (coefficientMove c k).natAbs ≤ m ∧ coefficientMove c k ≠ 0 := by
  unfold coefficientMove
  split <;> omega

private theorem coefficientMove_inj {c : ℤ} {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (h : coefficientMove c k = coefficientMove c l) : k = l := by
  unfold coefficientMove at h
  split at h <;> split at h <;> omega

private theorem translate_box {n : ℕ} {p u : LatticePoint} (hu : u ∈ box n 0) :
    p + u ∈ box n p := by
  have h := box_mem.mp hu
  apply box_mem.mpr
  simpa only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add,
    add_le_add_iff_left, sub_eq_add_neg] using
    (show (p.1 + -(n : ℤ) ≤ p.1 + u.1 ∧ p.1 + u.1 ≤ p.1 + (n : ℤ)) ∧
      (p.2 + -(n : ℤ) ≤ p.2 + u.2 ∧ p.2 + u.2 ≤ p.2 + (n : ℤ)) by
      simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at h
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)

/-- The closed-box lower bound follows by moving each integral coefficient in both
directions, using all its available steps. -/
theorem hullNeighbors_lower_of_integralRepresentation {n : ℕ} {p : LatticePoint}
    (hp : IntegralRepresentation n p) :
    2 * n * n + 2 * n + 1 ≤ (hullNeighbors (hull n) n p).card := by
  classical
  obtain ⟨c, hc, hrep⟩ := hp
  have hex (u : {u // u ∈ halfOffsets n}) :
      ∃ d ∈ directions n, ∃ k : ℕ, 0 < k ∧ k ≤ capacity n d ∧
        u.val = (k : ℤ) • d := decompose_halfOffset u.property
  choose d hd k hk hkc hu using hex
  let move (u : {u // u ∈ halfOffsets n}) : LatticePoint :=
    p + coefficientMove (c (d u)) (k u) • d u
  have bounds (u : {u // u ∈ halfOffsets n}) :=
    coefficientMove_bounds (hc _ (hd u)) (hk u) (by exact_mod_cast hkc u)
  have hmove (u) : move u ∈ (hullNeighbors (hull n) n p).erase p := by
    apply Finset.mem_erase.mpr
    refine ⟨?_, ?_⟩
    · intro h
      have hh : coefficientMove (c (d u)) (k u) • d u = 0 := add_left_cancel (h.trans (add_zero p).symm)
      have h₁ : coefficientMove (c (d u)) (k u) * (d u).1 = 0 := congrArg Prod.fst hh
      have h₂ : coefficientMove (c (d u)) (k u) * (d u).2 = 0 := congrArg Prod.snd hh
      have h₁' := (mul_eq_zero.mp h₁).resolve_left (bounds u).2.2
      have h₂' := (mul_eq_zero.mp h₂).resolve_left (bounds u).2.2
      have hsign := (mem_directions.mp (hd u)).2.2.1
      omega
    · have hbox := translate_box (p := p) (scaled_mem_box (hd u) (by exact_mod_cast (bounds u).2.1))
      have hhull := integralRepresentation_mem_hull
        (integralRepresentation_add_offset (hd u) hc hrep (bounds u).1)
      exact Finset.mem_filter.mpr ⟨hbox, hhull⟩
  let f (u : {u // u ∈ halfOffsets n}) :
      {q // q ∈ (hullNeighbors (hull n) n p).erase p} := ⟨move u, hmove u⟩
  have hinj : Function.Injective f := by
    intro u v huv
    have heq := add_left_cancel (congrArg Subtype.val huv)
    have ⟨hdir, hmoveEq⟩ := scaled_injective (hd u) (hd v)
      (bounds u).2.2 (bounds v).2.2 heq
    rw [hdir] at hmoveEq
    have hstep := coefficientMove_inj (hk u) (hk v) hmoveEq
    exact Subtype.ext ((hu u).trans (by rw [hdir, hstep, ← hu v]))
  have hcard := Finset.card_le_card_of_injective hinj
  have hp' : p ∈ hullNeighbors (hull n) n p := by
    apply Finset.mem_filter.mpr
    exact ⟨box_mem.mpr (by omega), integralRepresentation_mem_hull ⟨c, hc, hrep⟩⟩
  rw [halfOffsets_card, Finset.card_erase_of_mem hp'] at hcard
  have hpos := Finset.card_pos.mpr ⟨p, hp'⟩
  omega

private theorem embed_injective : Function.Injective embed := by
  intro p q h
  apply Prod.ext
  · have hh : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst h
    exact_mod_cast hh
  · have hh : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd h
    exact_mod_cast hh

private def endpointSet (n : ℕ) (d : LatticePoint) : Set (ℝ × ℝ) :=
  {0, embed (capacity n d • d)}

private def endpointSum (n : ℕ) : Set (ℝ × ℝ) :=
  {embed (origin n)} + ∑ d ∈ directions n, endpointSet n d

private theorem convexHull_endpointSum (n : ℕ) :
    convexHull ℝ (endpointSum n) = hull n := by
  unfold endpointSum
  rw [convexHull_add, convexHull_singleton, convexHull_sum]
  change {embed (origin n)} + ∑ d ∈ directions n, convexHull ℝ (endpointSet n d) =
    {embed (origin n)} + ∑ d ∈ directions n, segment ℝ 0 (embed (capacity n d • d))
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  exact convexHull_pair (𝕜 := ℝ) _ _

/-- Every real extreme point of the complete zonotope is an integral vertex with
an endpoint-only generator representation. This uses the convex hull of the
finite sum of the generator endpoint sets. -/
theorem vertex_integralRepresentation {n : ℕ} {z : ℝ × ℝ}
    (hz : z ∈ (hull n).extremePoints ℝ) :
    ∃ p : LatticePoint, embed p = z ∧ IntegralRepresentation n p := by
  classical
  have hzV : z ∈ endpointSum n :=
    extremePoints_convexHull_subset (by rwa [convexHull_endpointSum])
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hzV
  have ha' : a = embed (origin n) := ha
  subst a
  obtain ⟨g, hg, hsum⟩ := (Set.mem_finsetSum _ _ _).mp hb
  let c : LatticePoint → ℤ := fun d => if g d = 0 then 0 else capacity n d
  have hc (d : LatticePoint) (hd : d ∈ directions n) :
      0 ≤ c d ∧ c d ≤ capacity n d := by
    unfold c
    split <;> omega
  have hf (d : LatticePoint) (hd : d ∈ directions n) :
      embed (c d • d) = g d := by
    have hm : g d = 0 ∨ g d = embed (capacity n d • d) := by simpa [endpointSet] using hg hd
    unfold c
    split
    · rename_i h
      rw [h]
      ext <;> simp [embed]
    · rename_i h
      rw [hm.resolve_left h]
      rfl
  let p := origin n + ∑ d ∈ directions n, c d • d
  refine ⟨p, ?_, ⟨c, hc, rfl⟩⟩
  rw [show p = origin n + ∑ d ∈ directions n, c d • d by rfl, embed_add, embed_sum,
    Finset.sum_congr rfl hf, hsum, hab]

private def opposite (p q : LatticePoint) : LatticePoint := p + p - q

private theorem opposite_involutive (p : LatticePoint) : Function.Involutive (opposite p) := by
  intro q
  apply Prod.ext <;> simp [opposite]

private theorem opposite_mem_box {n : ℕ} {p q : LatticePoint} (hq : q ∈ box n p) :
    opposite p q ∈ box n p := by
  have h := box_mem.mp hq
  apply box_mem.mpr
  simp only [opposite, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

private theorem extreme_opposite {K : Set (ℝ × ℝ)} {p q : LatticePoint}
    (hp : embed p ∈ K.extremePoints ℝ)
    (hq : embed q ∈ K) (hr : embed (opposite p q) ∈ K) : q = p := by
  have hmid : embed p ∈ openSegment ℝ (embed q) (embed (opposite p q)) := by
    rw [openSegment_eq_image ℝ]
    refine ⟨(1/2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    ext <;> simp [embed, opposite, smul_eq_mul] <;> ring
  exact embed_injective ((mem_extremePoints.mp hp).2 _ hq _ hr hmid).1

/-- A vertex has at most half the nonzero box offsets by central reflection. -/
theorem extreme_hullNeighbors_upper {K : Set (ℝ × ℝ)} {n : ℕ} {p : LatticePoint}
    (hp : embed p ∈ K.extremePoints ℝ) :
    (hullNeighbors K n p).card ≤ 2 * n * n + 2 * n + 1 := by
  classical
  let S := hullNeighbors K n p
  let f : LatticePoint ↪ LatticePoint :=
    ⟨opposite p, (opposite_involutive p).injective⟩
  have hsub : S ∪ S.map f ⊆ box n p := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact (Finset.mem_filter.mp hq).1
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
      exact opposite_mem_box (Finset.mem_filter.mp hr).1
  have hinter : S ∩ S.map f ⊆ {p} := by
    intro q hq
    obtain ⟨hq, hqr⟩ := Finset.mem_inter.mp hq
    obtain ⟨r, hr, heq⟩ := Finset.mem_map.mp hqr
    have hqr' : r = opposite p q := by
      rw [← heq]
      exact ((opposite_involutive p) r).symm
    rw [Finset.mem_singleton]
    exact extreme_opposite hp (Finset.mem_filter.mp hq).2
      (hqr' ▸ (Finset.mem_filter.mp hr).2)
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_le_card hinter
  rw [Finset.card_singleton] at h₂
  have hsum := Finset.card_union_add_card_inter S (S.map f)
  rw [Finset.card_map] at hsum
  have intervalCard (a : ℤ) : (Finset.Icc (a - n) (a + n)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  have hsize : (box n p).card + 1 = 2 * (2 * n * n + 2 * n + 1) := by
    rw [box, Finset.card_product, intervalCard, intervalCard]
    ring
  change S.card ≤ _
  omega

/-- Every hull lattice site in a vertex's radius-n neighborhood is in the ring:
an eroded site there would place both axial unit offsets of the vertex in the hull. -/
theorem extreme_neighbors_eq_hullNeighbors {K : Set (ℝ × ℝ)} {n : ℕ} {p : LatticePoint}
    (hp : embed p ∈ K.extremePoints ℝ) :
    neighbors K n p = hullNeighbors K n p := by
  classical
  ext q
  simp only [neighbors, hullNeighbors, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, ?_⟩
    intro he
    have hbox := box_mem.mp h.1
    let v : LatticePoint := (p.1 + 1, p.2)
    have hv : v ∈ box (n + 1) q := box_mem.mpr (by dsimp [v]; omega)
    have hv' : opposite p v ∈ box (n + 1) q := by
      apply box_mem.mpr
      simp only [opposite, v, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      omega
    have hfalse := extreme_opposite hp (he v hv) (he _ hv')
    have hh : p.1 + 1 = p.1 := congrArg Prod.fst hfalse
    omega

/-- Sharp ring and hull counts at every lattice vertex of the real normalized
zonotope, with no integrality-saturation premise. -/
public theorem vertex_counts {n : ℕ} {p : ℤ × ℤ}
    (hp : embed p ∈ (hull n).extremePoints ℝ) :
    (neighbors (hull n) n p).card = 2 * n * n + 2 * n + 1 ∧
    (hullNeighbors (hull n) n p).card = 2 * n * n + 2 * n + 1 := by
  obtain ⟨v, hv, hrep⟩ := vertex_integralRepresentation hp
  have hv' : v = p := embed_injective hv
  subst v
  have hcount := le_antisymm (extreme_hullNeighbors_upper hp)
    (hullNeighbors_lower_of_integralRepresentation hrep)
  exact ⟨(congrArg Finset.card (extreme_neighbors_eq_hullNeighbors hp)).trans hcount, hcount⟩

public theorem vertex_mem_ring {n : ℕ} {p : ℤ × ℤ}
    (hp : embed p ∈ (hull n).extremePoints ℝ) : p ∈ ring (hull n) n := by
  classical
  have hmem : p ∈ hullNeighbors (hull n) n p :=
    Finset.mem_filter.mpr ⟨box_mem.mpr (by omega), extremePoints_subset hp⟩
  rw [← extreme_neighbors_eq_hullNeighbors hp] at hmem
  exact (Finset.mem_filter.mp hmem).2

/-- The complete zonotope has a lattice vertex at every radius. -/
public theorem exists_lattice_vertex (n : ℕ) :
    ∃ p : ℤ × ℤ, embed p ∈ (hull n).extremePoints ℝ := by
  classical
  have hfinite (s : Finset LatticePoint) :
      (∑ d ∈ s, endpointSet n d).Finite := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd]
      exact ((Set.finite_singleton _).insert _).add ih
  have hcompact : IsCompact (hull n) := by
    rw [← convexHull_endpointSum]
    apply Set.Finite.isCompact_convexHull
    exact (Set.finite_singleton _).add (hfinite (directions n))
  have hnonempty : (hull n).Nonempty := by
    refine ⟨embed (origin n), integralRepresentation_mem_hull ?_⟩
    refine ⟨fun _ => 0, fun d hd => by simp, ?_⟩
    simp
  obtain ⟨z, hz⟩ := hcompact.extremePoints_nonempty hnonempty
  obtain ⟨p, hp, _⟩ := vertex_integralRepresentation hz
  exact ⟨p, hp ▸ hz⟩

end MehrdadThinRing
