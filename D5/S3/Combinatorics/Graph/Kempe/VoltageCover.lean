/- GID: D5/S3/Combinatorics/Graph/Kempe/VoltageCover
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kempe/VoltageCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Walk.Maps]
   utility: none
   digest: Every finite simple graph admits a prime cyclic cover with no four-cycle and connected preimages of connected induced subgraphs containing a nonempty closed trail. -/

import D5.S3.Combinatorics.Graph.CutComplex.CutShelling
import D5.S3.ConceptDynamics.GraphColoring.GraphCoverDomination
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite

/-! Prime cyclic voltage covers and connectivity above induced subgraphs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Kempe

open SimpleGraph Finset
open scoped Sym2
open D5.S3.ConceptDynamics.GraphColoring.GraphCoverDomination (IsCover)

private theorem signed_sum_ne_zero {ι : Type*} (s : Finset ι) (index : ι → ℕ)
    (positive : ι → Prop) [DecidablePred positive] {n p : ℕ}
    (hinj : Set.InjOn index (s : Set ι)) (hs : s.Nonempty)
    (hbound : ∀ x ∈ s, index x < n) (hp : (∑ i ∈ range n, 2 ^ i) < p) :
    ((∑ x ∈ s, if positive x then (2 : ℤ) ^ index x else -2 ^ index x : ℤ) :
      ZMod p) ≠ 0 := by
  classical
  let plus := (s.filter positive).image index
  let minus := (s.filter (fun x => ¬ positive x)).image index
  let A : ℕ := ∑ i ∈ plus, 2 ^ i
  let B : ℕ := ∑ i ∈ minus, 2 ^ i
  have hA : A < p := by
    refine lt_of_le_of_lt (sum_le_sum_of_subset ?_) hp
    rintro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hbound x (mem_filter.mp hx).1)
  have hB : B < p := by
    refine lt_of_le_of_lt (sum_le_sum_of_subset ?_) hp
    rintro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hbound x (mem_filter.mp hx).1)
  have hne : A ≠ B := by
    intro he
    have heq : plus = minus :=
      equivBitIndices.symm.injective (by simpa only [equivBitIndices_symm_apply] using he)
    obtain ⟨x, hx⟩ := hs
    have ha : index x ∈ plus := by
      by_cases h : positive x
      · exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩, rfl⟩
      · rw [heq]
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩, rfl⟩
    have hb : index x ∈ minus := heq ▸ ha
    obtain ⟨y, hy, hyx⟩ := mem_image.mp ha
    obtain ⟨z, hz, hzx⟩ := mem_image.mp hb
    obtain ⟨hyS, hyP⟩ := mem_filter.mp hy
    obtain ⟨hzS, hzP⟩ := mem_filter.mp hz
    exact hzP (hinj hyS hzS (hyx.trans hzx.symm) ▸ hyP)
  have hsplit : (∑ x ∈ s, if positive x then (2 : ℤ) ^ index x else -2 ^ index x) =
      (A : ℤ) - (B : ℤ) := by
    rw [show (A : ℤ) = ∑ x ∈ s.filter positive, (2 : ℤ) ^ index x by
      unfold A plus
      rw [Nat.cast_sum, sum_image (fun x hx y hy => hinj (mem_filter.mp hx).1
        (mem_filter.mp hy).1)]
      push_cast
      rfl]
    rw [show (B : ℤ) = ∑ x ∈ s.filter (fun x => ¬ positive x), (2 : ℤ) ^ index x by
      unfold B minus
      rw [Nat.cast_sum, sum_image (fun x hx y hy => hinj (mem_filter.mp hx).1
        (mem_filter.mp hy).1)]
      push_cast
      rfl]
    rw [sub_eq_add_neg, ← sum_neg_distrib, ← sum_filter_add_sum_filter_not s positive]
    congr 1
    · exact sum_congr rfl (fun x hx => ite_eq_left (mem_filter.mp hx).2)
    · exact sum_congr rfl (fun x hx => ite_eq_right (mem_filter.mp hx).2)
  rw [hsplit]
  intro hzero
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have hsmall : ((A : ℤ) - (B : ℤ)).natAbs < (p : ℤ).natAbs := by omega
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hsmall
  exact hne (by omega)

section Lift

variable {V A : Type*} (G : SimpleGraph V) [AddCommGroup A]
  (w : G.Dart → A) (hw : ∀ d, w d.symm = -w d)

/-- A dart with voltage `w` joins sheets whose difference is `w`. -/
private def lift : SimpleGraph (V × A) where
  Adj x y := ∃ h : G.Adj x.1 y.1, y.2 = x.2 + w ⟨(x.1, y.1), h⟩
  symm := ⟨by
    rintro x y ⟨h, he⟩
    refine ⟨h.symm, ?_⟩
    rw [he, show w ⟨(y.1, x.1), h.symm⟩ = -w ⟨(x.1, y.1), h⟩ from
      hw ⟨(x.1, y.1), h⟩, add_neg_cancel_right]⟩
  loopless := ⟨fun x ⟨h, _⟩ => G.irrefl h⟩

private theorem neighbors_injective (x : V × A) {y z : V × A}
    (hy : (lift G w hw).Adj x y) (hz : (lift G w hw).Adj x z) (he : y.1 = z.1) :
    y = z := by
  rcases x with ⟨x, a⟩
  rcases y with ⟨y, b⟩
  rcases z with ⟨z, c⟩
  change y = z at he
  subst z
  exact Prod.ext rfl (hy.choose_spec.trans hz.choose_spec.symm)

private theorem lift_isCover [Finite A] :
    IsCover (lift G w hw) G Prod.fst (Nat.card A) := by
  refine ⟨fun x => ⟨(x, 0), rfl⟩, fun x => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun _ h => h.choose
  · exact fun _ hy _ hz he => neighbors_injective G w hw x hy hz he
  · intro v hv
    exact ⟨(v, x.2 + w ⟨(x.1, v), hv⟩), ⟨hv, rfl⟩, rfl⟩
  · intro v
    apply Nat.card_congr
    exact { toFun := fun x => x.1.2
            invFun := fun a => ⟨(v, a), rfl⟩
            left_inv := fun ⟨⟨x, a⟩, h⟩ => by cases h; rfl
            right_inv := fun _ => rfl }

private def voltage {x y : V} (r : G.Walk x y) : A := (r.darts.map w).sum

private theorem voltage_cons {x y z : V} (h : G.Adj x y) (r : G.Walk y z) :
    voltage G w (.cons h r) = w ⟨(x, y), h⟩ + voltage G w r := by
  simp [voltage]

private theorem no_four_of_nonzero_trails
    (hne : ∀ {x : V} (r : G.Walk x x), r.IsTrail → r.length ≠ 0 → voltage G w r ≠ 0) :
    HexFour.NoFourCycle (lift G w hw) := by
  intro x z y t hxz hyt hxy hzy hxt hzt
  have hac : x.1 ≠ z.1 := fun h => hxz (neighbors_injective G w hw y hxy.symm hzy.symm h)
  have hbd : y.1 ≠ t.1 := fun h => hyt (neighbors_injective G w hw x hxy hxt h)
  obtain ⟨hab, e₁⟩ := hxy
  obtain ⟨hbc, e₂⟩ := hzy.symm
  obtain ⟨hcd, e₃⟩ := hzt
  obtain ⟨hda, e₄⟩ := hxt.symm
  have hab' := hab.ne
  have hbc' := hbc.ne
  have hcd' := hcd.ne
  have hda' := hda.ne
  let r : G.Walk x.1 x.1 := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hr : r.IsTrail := by
    simp only [Walk.isTrail_def, r, Walk.edges_cons, Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.mem_nil_iff, or_false, List.nodup_nil, and_true, Sym2.eq_iff]
    tauto
  apply hne r hr (by simp [r])
  rw [e₃, e₂, e₁] at e₄
  apply add_left_cancel (a := x.2)
  simpa [r, voltage_cons, voltage, ← add_assoc] using e₄.symm

variable {G w hw}
variable (s : Set V)

private def liftVertex (v : s) (a : A) : (Prod.fst ⁻¹' s : Set (V × A)) :=
  ⟨(v, a), v.property⟩

private def inducedVoltage {x y : s} (r : (G.induce s).Walk x y) : A :=
  voltage G w (r.map (Embedding.induce s).toHom)

private theorem reaches_lift {x y : s} (r : (G.induce s).Walk x y) (a : A) :
    ((lift G w hw).induce (Prod.fst ⁻¹' s)).Reachable
      (liftVertex s x a) (liftVertex s y (a + inducedVoltage (w := w) s r)) := by
  induction r generalizing a with
  | nil => simp [inducedVoltage, voltage]
  | @cons x z y h r ih =>
    let d : G.Dart := ⟨(x, z), h⟩
    have hstep : ((lift G w hw).induce (Prod.fst ⁻¹' s)).Adj
        (liftVertex s x a) (liftVertex s z (a + w d)) := ⟨h, rfl⟩
    change ((lift G w hw).induce (Prod.fst ⁻¹' s)).Reachable (liftVertex s x a)
      (liftVertex s y (a + (w d + inducedVoltage (w := w) s r)))
    simpa only [add_assoc] using
      hstep.reachable.trans (ih (a + w d))

private theorem preconnected_lift {p : ℕ} [Fact p.Prime] {G : SimpleGraph V}
    {w : G.Dart → ZMod p} {hw : ∀ d, w d.symm = -w d} {s : Set V}
    (hbase : (G.induce s).Preconnected) {x : s} (r : (G.induce s).Walk x x)
    (hr : inducedVoltage (w := w) s r ≠ 0) :
    ((lift G w hw).induce (Prod.fst ⁻¹' s)).Preconnected := by
  let delta := inducedVoltage (w := w) s r
  have multiples (n : ℕ) :
      ((lift G w hw).induce (Prod.fst ⁻¹' s)).Reachable
        (liftVertex s x 0) (liftVertex s x ((n : ZMod p) * delta)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ih.trans (reaches_lift (hw := hw) s r _)
  have all_sheets (a : ZMod p) :
      ((lift G w hw).induce (Prod.fst ⁻¹' s)).Reachable
        (liftVertex s x 0) (liftVertex s x a) := by
    have h := multiples (a / delta).val
    rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hr] at h
  have from_root (v : (Prod.fst ⁻¹' s : Set (V × ZMod p))) :
      ((lift G w hw).induce (Prod.fst ⁻¹' s)).Reachable (liftVertex s x 0) v := by
    let y : s := ⟨v.1.1, v.property⟩
    obtain ⟨path⟩ := hbase x y
    let a := v.1.2 - inducedVoltage (w := w) s path
    have h := reaches_lift (hw := hw) s path a
    have hv : liftVertex s y (a + inducedVoltage (w := w) s path) = v := by
      apply Subtype.ext
      exact Prod.ext rfl (sub_add_cancel _ _)
    exact (all_sheets a).trans (hv ▸ h)
  exact fun u v => (from_root u).symm.trans (from_root v)

end Lift

/-- Every finite simple graph has a prime-fold cyclic cover without four-cycles.
A preconnected induced subgraph with a nonempty closed trail has preconnected preimage. -/
theorem exists_prime_cover {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ p : ℕ, p.Prime ∧ ∃ H : SimpleGraph (V × ZMod p),
      IsCover H G Prod.fst p ∧ HexFour.NoFourCycle H ∧
        ∀ (s : Set V), (G.induce s).Preconnected →
          (∃ (x : s) (r : (G.induce s).Walk x x), r.IsTrail ∧ r.length ≠ 0) →
          (H.induce (Prod.fst ⁻¹' s)).Preconnected := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite G.edgeSet
  let rank := Fintype.equivFin V
  let index (d : G.Dart) := (Fintype.equivFin G.edgeSet ⟨d.edge, d.edge_mem⟩).val
  let positive (d : G.Dart) : Prop := rank d.fst < rank d.snd
  let n := Fintype.card G.edgeSet
  obtain ⟨p, hp, hpPrime⟩ := Nat.exists_infinite_primes ((∑ i ∈ range n, 2 ^ i) + 1)
  let : Fact p.Prime := ⟨hpPrime⟩
  let w (d : G.Dart) : ZMod p :=
    ((if positive d then (2 : ℤ) ^ index d else -2 ^ index d : ℤ) : ZMod p)
  have hw (d : G.Dart) : w d.symm = -w d := by
    have he : index d.symm = index d := by simp [index]
    have hne : rank d.fst ≠ rank d.snd := fun h => d.adj.ne (rank.injective h)
    change ((if rank d.snd < rank d.fst then (2 : ℤ) ^ index d.symm else
      -2 ^ index d.symm : ℤ) : ZMod p) =
      -((if rank d.fst < rank d.snd then (2 : ℤ) ^ index d else -2 ^ index d : ℤ) : ZMod p)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [he, h, not_lt_of_gt h]
    · simp [he, h, not_lt_of_gt h]
  have htrail {x : V} (r : G.Walk x x) (hr : r.IsTrail) (hlen : r.length ≠ 0) :
      voltage G w r ≠ 0 := by
    have hdarts : (r.darts.map index).Nodup := by
      change (r.darts.map ((fun e : G.edgeSet => (Fintype.equivFin G.edgeSet e).val) ∘
        fun d => ⟨d.edge, d.edge_mem⟩)).Nodup
      rw [← List.map_map]
      apply List.Nodup.map (Fin.val_injective.comp (Fintype.equivFin G.edgeSet).injective)
      apply List.Nodup.of_map Subtype.val
      rw [List.map_map]
      change r.edges.Nodup
      exact hr.edges_nodup
    have hnd := hdarts.of_map
    have hs : r.darts.toFinset.Nonempty := by
      rw [List.toFinset_nonempty_iff]
      intro h
      exact hlen (by simpa [h] using r.length_darts.symm)
    have hne := signed_sum_ne_zero r.darts.toFinset index positive
      (fun x hx y hy he => List.inj_on_of_nodup_map hdarts (List.mem_toFinset.mp hx)
        (List.mem_toFinset.mp hy) he)
      hs (fun x _ => (Fintype.equivFin G.edgeSet ⟨x.edge, x.edge_mem⟩).isLt)
      (Nat.lt_of_succ_le hp)
    unfold voltage w
    rw [← List.sum_toFinset _ hnd, ← Int.cast_sum]
    exact hne
  refine ⟨p, hpPrime, lift G w hw, ?_, no_four_of_nonzero_trails G w hw (fun r => htrail r), ?_⟩
  · simpa [Nat.card_eq_fintype_card, ZMod.card] using lift_isCover G w hw
  · rintro s hbase ⟨x, r, htrail', hlen⟩
    apply preconnected_lift hbase r
    apply htrail
    · exact (Walk.isTrail_map_iff_of_injective (Embedding.induce (G := G) s).injective).mpr htrail'
    · rwa [Walk.length_map]

end D5.S3.Combinatorics.Graph.Kempe
