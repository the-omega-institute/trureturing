/- GID: D5/S3/Analysis/IntervalDivision/EqualHeight
   generality: I
   mirror-B: D5/B/S3/Analysis/IntervalDivision/EqualHeight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Instances.Real.Lemmas, mathlib/module/Mathlib.Topology.Maps.Proper.Basic, mathlib/module/Mathlib.Topology.Order.IntermediateValue, mathlib/module/Mathlib.Tactic.Linarith]
   utility: none
   digest: Continuous interval functions admit ordered divisions of equal height. -/

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Equal-height divisions for monotone continuous interval functions. -/

open Set

namespace D5.S3.Analysis.IntervalDivision.EqualHeight

abbrev Segment (N : ℝ) := Icc (0 : ℝ) N

def ContinuousOnSquare (N : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) (Icc 0 N ×ˢ Icc 0 N)

def IntervalMono (N : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃a b c d : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ N → f b c ≤ f a d

private theorem ContinuousOnSquare.eval {N : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOnSquare N f) {X : Type*} [TopologicalSpace X]
    {s t : X → Segment N} (hs : Continuous s) (ht : Continuous t) :
    Continuous (fun z => f (s z) (t z)) :=
  hf.comp_continuous ((continuous_subtype_val.comp hs).prodMk (continuous_subtype_val.comp ht))
    (fun z => ⟨(s z).property, (t z).property⟩)

private def EndpointSpec {N : ℝ} (f : ℝ → ℝ → ℝ)
    (s : Segment N) (y : ℝ) (t : Segment N) : Prop :=
  (s : ℝ) ≤ t ∧ f s t = min (max y 0) (f s N)

/-- For a strictly increasing right endpoint, the target clipped to the attainable
range has a unique endpoint. The maximum extends the formula to negative heights. -/
private theorem existsUnique_clampedEndpoint {N : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOnSquare N f)
    (hdiag : ∀ s : Segment N, f s s = 0)
    (hstrict : ∀ s : Segment N, StrictMonoOn (f s) (Icc (s : ℝ) N))
    (s : Segment N) (y : ℝ) :
    ∃! t : Segment N, (s : ℝ) ≤ t ∧ f s t = min (max y 0) (f s N) := by
  have hsN := s.property.2
  have hs0 := s.property.1
  have hcont : ContinuousOn (f s) (Icc (s : ℝ) N) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨s.property, hs0.trans ht.1, ht.2⟩)
  have hnonneg : 0 ≤ f s N := by
    rw [← hdiag s]
    exact (hstrict s).monotoneOn (left_mem_Icc.mpr hsN) (right_mem_Icc.mpr hsN) hsN
  have hy : min (max y 0) (f s N) ∈ Icc (f s s) (f s N) :=
    ⟨by rw [hdiag s]; exact le_min (le_max_right _ _) hnonneg, min_le_right _ _⟩
  obtain ⟨t, ht, hyt⟩ := intermediate_value_Icc hsN hcont hy
  refine ⟨⟨t, hs0.trans ht.1, ht.2⟩, ⟨ht.1, hyt⟩, ?_⟩
  intro u hu
  apply Subtype.ext
  exact (hstrict s).injOn ⟨hu.1, u.property.2⟩ ht (hu.2.trans hyt.symm)

/-- The clamped endpoint is jointly continuous in the start and target height. -/
private theorem exists_continuous_clampedEndpoint {N : ℝ} {f : ℝ → ℝ → ℝ}
    (hN : 0 ≤ N) (hf : ContinuousOnSquare N f)
    (hdiag : ∀ s : Segment N, f s s = 0)
    (hstrict : ∀ s : Segment N, StrictMonoOn (f s) (Icc (s : ℝ) N)) :
    ∃ next : Segment N × ℝ → Segment N, Continuous next ∧
      ∀ (s : Segment N) (y : ℝ), (s : ℝ) ≤ next (s, y) ∧
        f s (next (s, y)) = min (max y 0) (f s N) := by
  classical
  let next : Segment N × ℝ → Segment N := fun z =>
    (existsUnique_clampedEndpoint hf hdiag hstrict z.1 z.2).exists.choose
  have hnext (z : Segment N × ℝ) : EndpointSpec f z.1 z.2 (next z) :=
    (existsUnique_clampedEndpoint hf hdiag hstrict z.1 z.2).exists.choose_spec
  refine ⟨next, ?_, fun s y => hnext (s, y)⟩
  let : CompactSpace (Segment N) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply continuous_of_isClosed_graph
  have hgraph : next.graph = {z | EndpointSpec f z.1.1 z.1.2 z.2} := by
    ext z
    change next z.1 = z.2 ↔ EndpointSpec f z.1.1 z.1.2 z.2
    constructor
    · intro hz
      rw [← hz]
      exact hnext z.1
    · intro hz
      exact (existsUnique_clampedEndpoint hf hdiag hstrict z.1.1 z.1.2).unique (hnext z.1) hz
  rw [hgraph]
  let X := (Segment N × ℝ) × Segment N
  let s : X → Segment N := fun z => z.1.1
  let y : X → ℝ := fun z => z.1.2
  let t : X → Segment N := fun z => z.2
  have hs : Continuous s := continuous_fst.comp continuous_fst
  have hy : Continuous y := continuous_snd.comp continuous_fst
  have ht : Continuous t := continuous_snd
  let last : Segment N := ⟨N, hN, le_rfl⟩
  exact (isClosed_le (continuous_subtype_val.comp hs) (continuous_subtype_val.comp ht)).inter
    (isClosed_eq (hf.eval hs ht) ((hy.max continuous_const).min (hf.eval hs (continuous_const (y := last)))))

/-- A division with its common height recorded as the value of its first piece. -/
def IsDivision (N : ℝ) (p : ℕ) (f : ℝ → ℝ → ℝ) (x : ℕ → Segment N) : Prop :=
  (x 0 : ℝ) = 0 ∧ (x p : ℝ) = N ∧
    (∀ i < p, (x i : ℝ) ≤ x (i + 1)) ∧
    ∀ i < p, f (x i) (x (i + 1)) = f (x 0) (x 1)

private def advance {N : ℝ} (start : Segment N)
    (next : Segment N × ℝ → Segment N) : ℕ → ℝ → Segment N
  | 0, _ => start
  | i + 1, y => next (advance start next i y, y)

/-- Iterate the clamped endpoint and match the last interval by scalar IVT. -/
private theorem exists_division_of_strictMono {N : ℝ} {f : ℝ → ℝ → ℝ} {p : ℕ}
    (hp : 0 < p) (hN : 0 < N) (hf : ContinuousOnSquare N f)
    (hdiag : ∀ s : Segment N, f s s = 0) (hmono : IntervalMono N f)
    (hstrict : ∀ s : Segment N, StrictMonoOn (f s) (Icc (s : ℝ) N)) :
    ∃ x, IsDivision N p f x := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨next, hnextCont, hnext⟩ := exists_continuous_clampedEndpoint hN.le hf hdiag hstrict
  let first : Segment N := ⟨0, le_rfl, hN.le⟩
  let last : Segment N := ⟨N, hN.le, le_rfl⟩
  let cuts := advance first next
  have hstep (i : ℕ) (y : ℝ) : (cuts i y : ℝ) ≤ cuts (i + 1) y :=
    (hnext (cuts i y) y).1
  have horder (y : ℝ) : Monotone (fun i => (cuts i y : ℝ)) :=
    monotone_nat_of_le_succ (fun i => hstep i y)
  have hcutCont (i : ℕ) : Continuous (cuts i) := by
    induction i with
    | zero => exact continuous_const
    | succ i ih => exact hnextCont.comp (ih.prodMk continuous_id)
  have hzero (i : ℕ) : cuts i 0 = first := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change next (cuts i 0, 0) = first
      rw [ih]
      apply (existsUnique_clampedEndpoint hf hdiag hstrict first 0).unique (hnext first 0)
      have hn : 0 ≤ f first N := by
        rw [← hdiag first]
        exact hmono le_rfl le_rfl le_rfl hN.le le_rfl
      exact ⟨le_rfl, by rw [hdiag first, max_self, min_eq_left hn]⟩
  let top := f 0 N
  have htop : 0 < top := by
    have hs := hstrict first (left_mem_Icc.mpr hN.le) (right_mem_Icc.mpr hN.le) hN
    rwa [hdiag first] at hs
  let residual : ℝ → ℝ := fun y => f (cuts q y) N - y
  have hres : Continuous residual :=
    (hf.eval (hcutCont q) (continuous_const (y := last))).sub continuous_id
  have hstart : 0 < residual 0 := by simpa [residual, hzero q, first] using htop
  have hend : residual top ≤ 0 :=
    sub_nonpos.mpr (hmono le_rfl (cuts q top).property.1 (cuts q top).property.2 le_rfl le_rfl)
  obtain ⟨y, hy, hyroot⟩ := intermediate_value_Icc' htop.le hres.continuousOn ⟨hend, hstart.le⟩
  have hypos : 0 < y := lt_of_le_of_ne hy.1 (by
    intro heq
    rw [← heq] at hyroot
    exact hstart.ne' hyroot)
  have hlastValue : f (cuts q y) N = y := sub_eq_zero.mp hyroot
  have hlastCut : (cuts q y : ℝ) < N := by
    refine lt_of_le_of_ne (cuts q y).property.2 ?_
    intro heq
    have hz := hdiag (cuts q y)
    have heval := congrArg (f (cuts q y)) heq
    exact hypos.ne' (hlastValue.symm.trans (heval.symm.trans hz))
  have hvalue (i : ℕ) (hi : i < q) : f (cuts i y) (cuts (i + 1) y) = y := by
    have hlt := (horder y (show i + 1 ≤ q by omega)).trans_lt hlastCut
    have hs := hstrict (cuts i y) ⟨hstep i y, (cuts (i + 1) y).property.2⟩
      (right_mem_Icc.mpr (cuts i y).property.2) hlt
    have heq := (hnext (cuts i y) y).2
    change f (cuts i y) (cuts (i + 1) y) = min (max y 0) (f (cuts i y) N) at heq
    rw [max_eq_left hypos.le] at heq
    have hyN : y ≤ f (cuts i y) N := by
      by_contra! hn
      rw [min_eq_right hn.le] at heq
      exact hs.ne heq
    rwa [min_eq_left hyN] at heq
  let x : ℕ → Segment N := fun i => if i ≤ q then cuts i y else last
  have hpiece (i : ℕ) (hi : i < q + 1) :
      (x i : ℝ) ≤ x (i + 1) ∧ f (x i) (x (i + 1)) = y := by
    by_cases hiq : i < q
    · simpa only [x, ite_eq_left (Nat.le_of_lt hiq), ite_eq_left (Nat.succ_le_of_lt hiq)] using ⟨hstep i y, hvalue i hiq⟩
    · have heq : i = q := by omega
      subst i
      simpa only [x, ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self q), last]
        using ⟨(cuts q y).property.2, hlastValue⟩
  refine ⟨x, ?_, ?_, fun i hi => (hpiece i hi).1, fun i hi => ?_⟩
  · simp [x, cuts, advance, first]
  · simp [x, last]
  · exact (hpiece i hi).2.trans (hpiece 0 (Nat.zero_lt_succ q)).2.symm

private def perturb (f : ℝ → ℝ → ℝ) (e s t : ℝ) : ℝ :=
  f s t + e * (t - s)

private theorem continuousOnSquare_perturb {N : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOnSquare N f) (e : ℝ) :
    ContinuousOnSquare N (perturb f e) :=
  hf.add (continuous_const.mul (continuous_snd.sub continuous_fst)).continuousOn

private theorem intervalMono_perturb {N : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IntervalMono N f) {e : ℝ} (he : 0 ≤ e) : IntervalMono N (perturb f e) := by
  intro a b c d ha hab hbc hcd hd
  exact add_le_add (hf ha hab hbc hcd hd)
    (mul_le_mul_of_nonneg_left (sub_le_sub hcd hab) he)

private theorem strictMonoOn_perturb {N : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IntervalMono N f) {e : ℝ} (he : 0 < e) (s : Segment N) :
    StrictMonoOn (perturb f e s) (Icc (s : ℝ) N) := by
  intro a ha b hb hab
  exact add_lt_add_of_le_of_lt (hf s.property.1 le_rfl ha.1 hab.le hb.2)
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hab _) he)

/-- Closed projection from the compact space of cut coordinates passes the
equal-height equations to zero perturbation. -/
private theorem exists_division_of_perturb {N : ℝ} {f : ℝ → ℝ → ℝ} {p : ℕ}
    (hf : ContinuousOnSquare N f)
    (hpositive : ∀ e > 0, ∃ x, IsDivision N p (perturb f e) x) :
    ∃ x, IsDivision N p f x := by
  let Cuts := ℕ → Segment N
  let : CompactSpace (Segment N) := isCompact_iff_compactSpace.mp isCompact_Icc
  let solutions : Set (ℝ × Cuts) := {z | IsDivision N p (perturb f z.1) z.2}
  let coord (i : ℕ) : ℝ × Cuts → Segment N := fun z => z.2 i
  have hc (i : ℕ) : Continuous (coord i) := (continuous_apply i).comp continuous_snd
  let value (i : ℕ) (z : ℝ × Cuts) := perturb f z.1 (coord i z) (coord (i + 1) z)
  have hv (i : ℕ) : Continuous (value i) :=
    (hf.eval (hc i) (hc (i + 1))).add (continuous_fst.mul
      ((continuous_subtype_val.comp (hc (i + 1))).sub (continuous_subtype_val.comp (hc i))))
  have hclosed : IsClosed solutions := by
    have hstart : IsClosed {z | (coord 0 z : ℝ) = 0} :=
      isClosed_eq (continuous_subtype_val.comp (hc 0)) continuous_const
    have hfinish : IsClosed {z | (coord p z : ℝ) = N} :=
      isClosed_eq (continuous_subtype_val.comp (hc p)) continuous_const
    have horder : IsClosed {z | ∀ i < p, (coord i z : ℝ) ≤ coord (i + 1) z} := by
      rw [ofPred_forall]
      refine isClosed_iInter fun i => ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_le (continuous_subtype_val.comp (hc i))
        (continuous_subtype_val.comp (hc (i + 1)))
    have hequal : IsClosed {z | ∀ i < p, value i z = value 0 z} := by
      rw [ofPred_forall]
      refine isClosed_iInter fun i => ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_eq (hv i) (hv 0)
    exact hstart.inter (hfinish.inter (horder.inter hequal))
  have hproj : IsClosed (Prod.fst '' solutions) := isClosedMap_fst_of_compactSpace _ hclosed
  have hsubset : Ioi (0 : ℝ) ⊆ Prod.fst '' solutions := by
    intro e he
    obtain ⟨x, hx⟩ := hpositive e he
    exact ⟨(e, x), hx, rfl⟩
  have hclosure : closure (Ioi (0 : ℝ)) ⊆ Prod.fst '' solutions :=
    closure_minimal hsubset hproj
  have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact self_mem_Ici
  obtain ⟨⟨e, x⟩, hx, he⟩ := hclosure h0
  change e = 0 at he
  subst e
  exact ⟨x, by simpa only [solutions, mem_ofPred_eq, IsDivision, perturb, zero_mul, add_zero] using hx⟩

private theorem exists_division_of_zero_diagonal {N : ℝ} {f : ℝ → ℝ → ℝ} {p : ℕ}
    (hp : 0 < p) (hN : 0 < N) (hf : ContinuousOnSquare N f)
    (hdiag : ∀ s : Segment N, f s s = 0) (hmono : IntervalMono N f) :
    ∃ x, IsDivision N p f x := by
  apply exists_division_of_perturb hf
  intro e he
  exact exists_division_of_strictMono hp hN (continuousOnSquare_perturb hf e)
    (fun s => by simp [perturb, hdiag s]) (intervalMono_perturb hmono he.le)
    (strictMonoOn_perturb hmono he)

/-- The nondegenerate pieces of a sorted division cover the whole segment,
including both endpoints when cuts repeat. -/
private theorem exists_positive_piece {x : ℕ → ℝ} {p : ℕ}
    (horder : ∀ i < p, x i ≤ x (i + 1)) (hspan : x 0 < x p)
    {z : ℝ} (hz : z ∈ Icc (x 0) (x p)) :
    ∃ i < p, x i < x (i + 1) ∧ z ∈ Icc (x i) (x (i + 1)) := by
  induction p with
  | zero => exact (lt_irrefl _ hspan).elim
  | succ p ih =>
    by_cases hlast : x p < x (p + 1) ∧ x p ≤ z
    · exact ⟨p, Nat.lt_succ_self _, hlast.1, hlast.2, hz.2⟩
    · have hz' : z ≤ x p := by
        by_contra! h
        exact hlast ⟨h.trans_le hz.2, h.le⟩
      have hspan' : x 0 < x p := by
        by_contra! h
        exact hlast ⟨h.trans_lt hspan, h.trans hz.1⟩
      obtain ⟨i, hi, hlen, hmem⟩ := ih (fun j hj => horder j (Nat.lt_succ_of_lt hj))
        hspan' ⟨hz.1, hz'⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hlen, hmem⟩

/-- Equal-height division on a real segment for a continuous function that
is monotone under interval inclusion. -/
theorem exists_division_of_intervalFunction {N : ℝ} {f : ℝ → ℝ → ℝ} {p : ℕ}
    (hp : 0 < p) (hN : 0 ≤ N) (hf : ContinuousOnSquare N f)
    (hmono : IntervalMono N f) : ∃ x, IsDivision N p f x := by
  rcases hN.eq_or_lt with hzero | hpos
  · let s : Segment N := ⟨0, le_rfl, hN⟩
    exact ⟨fun _ => s, rfl, hzero, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hdiagCont : ContinuousOn (fun z => f z z) (Icc 0 N) :=
    hf.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ hz => ⟨hz, hz⟩)
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hN⟩ hdiagCont
  let M := f z z
  apply exists_division_of_perturb hf
  intro e he
  let clipped (s t : ℝ) := max (perturb f e s t - M) 0
  have hsub : ContinuousOn (fun w : ℝ × ℝ => perturb f e w.1 w.2 - M) (Icc 0 N ×ˢ Icc 0 N) :=
    (continuousOnSquare_perturb hf e).sub continuousOn_const
  have hcont : ContinuousOnSquare N clipped :=
    continuous_max.comp_continuousOn (hsub.prodMk continuousOn_const)
  have hdiag (s : Segment N) : clipped s s = 0 := by
    simpa only [clipped, perturb, sub_self, mul_zero, add_zero] using
      max_eq_right (sub_nonpos.mpr (hmax s.property))
  have hclipped : IntervalMono N clipped := by
    intro a b c d ha hab hbc hcd hd
    exact max_le_max (sub_le_sub_right (intervalMono_perturb hmono he.le ha hab hbc hcd hd) M) le_rfl
  obtain ⟨x, hstart, hfinish, horder, hequal⟩ :=
    exists_division_of_zero_diagonal hp hpos hcont hdiag hclipped
  obtain ⟨j, hj, hlen, hmem⟩ := exists_positive_piece (x := fun i => (x i : ℝ)) (z := z) horder
    (by rw [hstart, hfinish]; exact hpos) (by rwa [hstart, hfinish])
  have hjpos : 0 < perturb f e (x j) (x (j + 1)) - M := by
    have hle : M ≤ f (x j) (x (j + 1)) :=
      hmono (x j).property.1 hmem.1 le_rfl hmem.2 (x (j + 1)).property.2
    exact sub_pos.mpr (lt_add_of_le_of_pos hle (mul_pos he (sub_pos.mpr hlen)))
  have hcommon : 0 < clipped (x 0) (x 1) :=
    (hjpos.trans_le (le_max_left _ _)).trans_le (hequal j hj).le
  have hunclip (i : ℕ) (hi : i < p) :
      perturb f e (x i) (x (i + 1)) - M = clipped (x 0) (x 1) := by
    have h := hequal i hi
    change max (perturb f e (x i) (x (i + 1)) - M) 0 = _ at h
    have hpos' : 0 < perturb f e (x i) (x (i + 1)) - M := by
      simpa only [← h, lt_max_iff, lt_irrefl, or_false] using hcommon
    rwa [max_eq_left hpos'.le] at h
  exact ⟨x, hstart, hfinish, horder, fun i hi =>
    sub_left_injective ((hunclip i hi).trans (hunclip 0 hp).symm)⟩

end D5.S3.Analysis.IntervalDivision.EqualHeight
