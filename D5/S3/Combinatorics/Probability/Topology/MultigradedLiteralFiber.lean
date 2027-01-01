/- GID: D5/S3/Combinatorics/Probability/Topology/MultigradedLiteralFiber
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/MultigradedLiteralFiber
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Literal pair-marginal box fibres, exact integral reconstruction and reversible kernel moves from signed relative dual charts. -/
import D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.Topology.MultigradedLiteralFiber
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
noncomputable section
set_option autoImplicit false
variable {X : Fin 3 → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable {R : ∀ i j : Fin 3, X i → X j → Prop} {k r : ℕ}

abbrev Row (X : Fin 3 → Type*) := Σ j : Fin 3, Facet X j

def rows (R : ∀ i j : Fin 3, X i → X j → Prop) (e : Row X) :
    Finset (TopCell R) := supportedRow R e.1 e.2

def rowSum (R : ∀ i j : Fin 3, X i → X j → Prop) (q : TopCell R → ℝ)
    (e : Row X) : ℝ := ∑ x ∈ rows R e, q x

/-- Literal signed relative chart. The hypotheses are actual binary pair rows,
opposite signs, internal connectivity, and signed incidence along grade rows.
No fibre equality or lattice assertion is assumed. -/
structure Chart (R : ∀ i j : Fin 3, X i → X j → Prop) (k r : ℕ) where
  piece : TopCell R → Fin r
  sign : TopCell R → Bool
  pos : Fin r → TopCell R
  neg : Fin r → TopCell R
  pos_piece : ∀ i, piece (pos i) = i
  neg_piece : ∀ i, piece (neg i) = i
  pos_sign : ∀ i, sign (pos i) = true
  neg_sign : ∀ i, sign (neg i) = false
  internal : Row X → Prop
  degree : Fin k → Fin r → ℤ
  delta : Row X → Fin k → ℤ
  pivot : Fin k → Row X
  pivot_delta : ∀ j l, delta (pivot j) l = if j = l then 1 else 0
  delta_support : ∀ e, ¬ FacetChain R e.1 e.2 → ∀ j, delta e j = 0
  internal_delta : ∀ e, internal e → ∀ j, delta e j = 0
  signed_columns : ∀ e i,
    (∑ x ∈ rows R e, if piece x = i then (if sign x then 1 else -1 : ℤ) else 0) =
    ∑ j, delta e j * degree j i
  connected : ∀ x, Relation.ReflTransGen
    (fun a b : TopCell R => a ≠ b ∧ piece a = piece b ∧ sign a ≠ sign b ∧
      ∃ e, internal e ∧ rows R e = {a,b}) (pos (piece x)) x

variable (C : Chart R k r)

def encode (H : ℝ) (u : Fin r → ℝ) (x : TopCell R) : ℝ :=
    if C.sign x then u (C.piece x) else 2*H-u (C.piece x)

def baseline (H : ℝ) : TopCell R → ℝ := (encode C) H (fun _ => 0)

def grade (u : Fin r → ℝ) (j : Fin k) : ℝ := ∑ i, (C.degree j i : ℝ)*u i

def target (H : ℝ) (m : Fin k → ℝ) (e : Row X) : ℝ :=
    rowSum R ((baseline C) H) e + ∑ j, (C.delta e j : ℝ)*m j

theorem encode_pos (H : ℝ) (u : Fin r → ℝ) (i : Fin r) :
    (encode C) H u (C.pos i) = u i := by simp [encode,C.pos_piece,C.pos_sign]

theorem encode_neg (H : ℝ) (u : Fin r → ℝ) (i : Fin r) :
    (encode C) H u (C.neg i) = 2*H-u i := by simp [encode,C.neg_piece,C.neg_sign]

theorem box_iff (H : ℝ) (u : Fin r → ℝ) :
    (∀ x, 0 ≤ (encode C) H u x) ↔ (∀ i, 0 ≤ u i ∧ u i ≤ 2*H) := by
  constructor
  · intro h i
    have hp := h (C.pos i)
    have hn := h (C.neg i)
    rw [(encode_pos C)] at hp
    rw [(encode_neg C)] at hn
    exact ⟨hp, by linarith⟩
  · intro h x
    unfold encode
    split
    · exact (h _).1
    · linarith [(h (C.piece x)).2]

private theorem encode_delta (H : ℝ) (u : Fin r → ℝ) (x : TopCell R) :
    (encode C) H u x = (baseline C) H x +
      (if C.sign x then 1 else -1 : ℝ) * u (C.piece x) := by
  cases hs : C.sign x <;> simp [baseline,encode,hs,sub_eq_add_neg]

theorem encoded_rows (H : ℝ) (u : Fin r → ℝ) (e : Row X) :
    rowSum R ((encode C) H u) e = (target C) H ((grade C) u) e := by
  classical
  unfold rowSum target grade
  simp_rw [(encode_delta C) H u]
  rw [Finset.sum_add_distrib]
  congr 1
  calc
    (∑ x ∈ rows R e, (if C.sign x then 1 else -1 : ℝ) * u (C.piece x)) =
        ∑ x ∈ rows R e, ∑ i : Fin r,
          (if C.piece x = i then (if C.sign x then 1 else -1 : ℝ) else 0) * u i := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (C.piece x)]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    _ = ∑ i : Fin r, (∑ x ∈ rows R e,
          (if C.piece x = i then (if C.sign x then 1 else -1 : ℝ) else 0)) * u i := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = ∑ i : Fin r, (∑ j : Fin k, (C.delta e j : ℝ)*(C.degree j i : ℝ))*u i := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact_mod_cast C.signed_columns e i
    _ = ∑ j : Fin k, (C.delta e j : ℝ) * ∑ i : Fin r, (C.degree j i : ℝ)*u i := by
      simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
      rw [Finset.sum_comm]

theorem target_injective (H : ℝ) (m n : Fin k → ℝ)
    (h : ∀ e, (target C) H m e = (target C) H n e) : m = n := by
  funext j
  have hj := h (C.pivot j)
  unfold target at hj
  simp_rw [C.pivot_delta] at hj
  simpa using hj

def readout (q : TopCell R → ℝ) (H : ℝ) (x : TopCell R) : ℝ :=
    if C.sign x then q x else 2*H-q x

private theorem readout_step (H : ℝ) (m : Fin k → ℝ) (q : TopCell R → ℝ)
    (hq : ∀ e, rowSum R q e = (target C) H m e)
    {a b : TopCell R} (hab : a ≠ b) (hs : C.sign a ≠ C.sign b)
    (e : Row X) (he : C.internal e) (hr : rows R e = {a,b}) :
    (readout C) q H a = (readout C) q H b := by
  have h := hq e
  unfold target at h
  simp [C.internal_delta e he] at h
  unfold rowSum at h
  rw [hr] at h
  simp [hab,baseline] at h
  unfold readout
  cases ha : C.sign a <;> cases hb : C.sign b <;>
    simp [ha,hb] at hs ⊢ <;> simp [encode,ha,hb] at h <;> linarith

theorem decode_rows (H : ℝ) (m : Fin k → ℝ) (q : TopCell R → ℝ)
    (hq : ∀ e, rowSum R q e = (target C) H m e) :
    ∃ u : Fin r → ℝ, q = (encode C) H u ∧ (grade C) u = m := by
  let u : Fin r → ℝ := fun i => q (C.pos i)
  have hq' : q = (encode C) H u := by
    funext x
    have hwalk {a b : TopCell R} (hp : Relation.ReflTransGen
        (fun a b : TopCell R => a ≠ b ∧ C.piece a = C.piece b ∧ C.sign a ≠ C.sign b ∧
          ∃ e, C.internal e ∧ rows R e = {a,b}) a b) :
        (readout C) q H a = (readout C) q H b := by
      induction hp with
      | refl => rfl
      | tail hprev hstep ih =>
        obtain ⟨hab, _, hs, e, he, hr⟩ := hstep
        exact ih.trans ((readout_step C) H m q hq hab hs e he hr)
    have hconst := hwalk (C.connected x)
    simp [readout,C.pos_sign] at hconst
    unfold encode
    cases hx : C.sign x <;> simp [hx] at hconst ⊢ <;> linarith
  refine ⟨u,hq',(target_injective C) H _ _ ?_⟩
  intro e
  rw [← (encoded_rows C) H u e, ← hq', hq e]

theorem target_forbidden (H : ℝ) (m : Fin k → ℝ) (e : Row X)
    (he : ¬ FacetChain R e.1 e.2) : (target C) H m e = 0 := by
  have hz : rows R e = ∅ := by
    ext x
    constructor
    · intro hx
      have hh : delete e.1 x.val = e.2 := (Finset.mem_filter.mp hx).2
      exact False.elim (he (hh ▸ chain_implies_facets R x.val x.property e.1))
    · intro hx
      simp at hx
  simp [target,rowSum,hz,C.delta_support e he]

/-- Every literal all-pair marginal fibre is the box fibre, not merely the
sparse incidence problem. The target is required to vanish on forbidden rows. -/
theorem literal_box_fibre (H : ℝ) (m : Fin k → ℝ)
    (w : Cell X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∀ e : Row X, marginal w e.1 e.2 = (target C) H m e) ↔
    ∃! u : Fin r → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 2*H) ∧
      (grade C) u = m ∧ w = extendSupported R ((encode C) H u) := by
  constructor
  · intro h
    have hs := (zero_mask_iff_chain_support (by decide : 3 ≤ 3) R w hw).1
      (fun j y hy => (h ⟨j,y⟩).trans ((target_forbidden C) H m ⟨j,y⟩ hy))
    have hq : ∀ e, rowSum R (fun x : TopCell R => w x.val) e = (target C) H m e := by
      intro e
      rw [← h e, marginal_eq_supported_incidence R w hs]
      rfl
    obtain ⟨u,hu,hg⟩ := (decode_rows C) H m _ hq
    have hb : ∀ i, 0 ≤ u i ∧ u i ≤ 2*H := ((box_iff C) H u).1 (by
      rw [← hu]; exact fun x => hw x.val)
    have he : w = extendSupported R ((encode C) H u) := by
      rw [← hu, extend_supported_inverse R w hs]
    refine ⟨u,⟨hb,hg,he⟩,?_⟩
    intro v hv
    funext i
    have h1 := congrFun (he.symm.trans hv.2.2) (C.pos i).val
    simpa [extend_supported_at,(encode_pos C)] using h1.symm
  · rintro ⟨u,⟨_,hg,he⟩,_⟩ e
    rw [he,extend_supported_marginal]
    exact ((encoded_rows C) H u e).trans (congrArg (fun z => (target C) H z e) hg)


/-- All entries of a full table are integral, including the off-mask zeros. -/
def Integral (w : Cell X → ℝ) : Prop := ∀ x, ∃ a : ℤ, w x = (a : ℝ)

theorem integral_encode_iff (H : ℤ) (u : Fin r → ℝ) :
    Integral (extendSupported R ((encode C) (H : ℝ) u)) ↔
      ∀ i, ∃ a : ℤ, u i = (a : ℝ) := by
  constructor
  · intro h i
    obtain ⟨a,ha⟩ := h (C.pos i).val
    exact ⟨a, by simpa [extend_supported_at,(encode_pos C)] using ha⟩
  · intro h x
    by_cases hx : Chain R x
    · let t : TopCell R := ⟨x,hx⟩
      have he : extendSupported R ((encode C) (H : ℝ) u) x =
          (encode C) (H : ℝ) u t := extend_supported_at R _ t
      rw [he]
      obtain ⟨a,ha⟩ := h (C.piece t)
      unfold encode
      rw [ha]
      cases hs : C.sign t
      · refine ⟨2*H-a,?_⟩
        push_cast
        simp
      · exact ⟨a, by simp⟩
    · exact ⟨0, by simp [extend_supported_zero R _ x hx]⟩

theorem integer_literal_fibre (H : ℤ) (m : Fin k → ℤ)
    (w : Cell X → ℝ) (hw : ∀ x, 0 ≤ w x) (hi : Integral w) :
    (∀ e : Row X, marginal w e.1 e.2 = (target C) (H : ℝ) (fun j => (m j : ℝ)) e) ↔
    ∃! u : Fin r → ℤ, (∀ i, 0 ≤ u i ∧ u i ≤ 2*H) ∧
      (∀ j, ∑ i, C.degree j i * u i = m j) ∧
      w = extendSupported R ((encode C) (H : ℝ) (fun i => (u i : ℝ))) := by
  constructor
  · intro h
    obtain ⟨v,⟨hb,hg,he⟩,_⟩ := ((literal_box_fibre C) (H : ℝ)
      (fun j => (m j : ℝ)) w hw).1 h
    have hv : ∀ i, ∃ a : ℤ, v i = (a : ℝ) := ((integral_encode_iff C) H v).1 (he ▸ hi)
    choose u hu using hv
    have hfun : v = fun i => (u i : ℝ) := funext hu
    rw [hfun] at hb hg he
    refine ⟨u,⟨?_,?_,he⟩,?_⟩
    · intro i
      have hbi : (0 : ℝ) ≤ (u i : ℝ) ∧ (u i : ℝ) ≤ 2*(H : ℝ) := hb i
      exact_mod_cast hbi
    · intro j
      have hj := congrFun hg j
      change (∑ i, (C.degree j i : ℝ) * (u i : ℝ)) = (m j : ℝ) at hj
      exact_mod_cast hj
    · intro a ha
      funext i
      have heq := congrFun (ha.2.2.symm.trans he) (C.pos i).val
      simp [extend_supported_at,(encode_pos C)] at heq
      exact_mod_cast heq
  · rintro ⟨u,⟨_,hg,he⟩,_⟩ e
    rw [he,extend_supported_marginal]
    refine ((encoded_rows C) (H : ℝ) (fun i => (u i : ℝ)) e).trans ?_
    congr 1
    funext j
    change (∑ i, (C.degree j i : ℝ) * (u i : ℝ)) = (m j : ℝ)
    exact_mod_cast hg j

/-- Same full literal positive-horizon observation, for a feasible grade
representative, is the same exact box fibre. -/
theorem observation_box (H : ℝ) (u : Fin r → ℝ)
    (hb : ∀ i, 0 ≤ u i ∧ u i ≤ 2*H)
    (w : Cell X → ℝ) (hw : ∀ x, 0 ≤ w x) (t : ℕ) (ht : 0 < t) :
    (∀ j : Fin 3,
      ControlledMeetObservation.observation (fun x : Cell X => ({delete j x} : Finset (Facet X j))) w t =
      ControlledMeetObservation.observation (fun x : Cell X => ({delete j x} : Finset (Facet X j)))
        (extendSupported R ((encode C) H u)) t) →
    ∃! v : Fin r → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 2*H) ∧
      (grade C) v = (grade C) u ∧ w = extendSupported R ((encode C) H v) := by
  intro h
  apply ((literal_box_fibre C) H ((grade C) u) w hw).1
  intro e
  have hv := extend_supported_nonneg R _ (((box_iff C) H u).2 hb)
  rw [literal_observation_preserves_marginals w _ hw hv t ht h e.1 e.2,
    extend_supported_marginal]
  exact (encoded_rows C) H u e


/-- Existence for some integer height is exactly membership in the affine
monoid generated by the chart's signed integral degree columns. -/
theorem projected_membership (m : Fin k → ℤ) :
    (∃ (H : ℤ) (w : Cell X → ℝ), 0 ≤ H ∧ (∀ x, 0 ≤ w x) ∧ Integral w ∧
      (∀ e : Row X, marginal w e.1 e.2 = (target C) (H : ℝ) (fun j => (m j : ℝ)) e)) ↔
    ∃ u : Fin r → ℤ, (∀ i, 0 ≤ u i) ∧ (∀ j, ∑ i, C.degree j i * u i = m j) := by
  constructor
  · rintro ⟨H,w,_,hw,hi,hm⟩
    obtain ⟨u,⟨hb,hg,_⟩,_⟩ := ((integer_literal_fibre C) H m w hw hi).1 hm
    exact ⟨u,fun i => (hb i).1,hg⟩
  · rintro ⟨u,hn,hg⟩
    let H : ℤ := ∑ i, u i
    have hH : 0 ≤ H := Finset.sum_nonneg (fun i _ => hn i)
    let v : Fin r → ℝ := fun i => (u i : ℝ)
    have hb : ∀ i, 0 ≤ v i ∧ v i ≤ 2*(H : ℝ) := by
      intro i
      have h : u i ≤ H := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
      have h' : 0 ≤ u i ∧ u i ≤ 2*H := ⟨hn i,by omega⟩
      change (0 : ℝ) ≤ (u i : ℝ) ∧ (u i : ℝ) ≤ 2*(H : ℝ)
      exact_mod_cast h'
    let w := extendSupported R ((encode C) (H : ℝ) v)
    refine ⟨H,w,hH,extend_supported_nonneg R _ (((box_iff C) _ _).2 hb),
      ((integral_encode_iff C) H v).2 (fun i => ⟨u i,rfl⟩),?_⟩
    intro e
    rw [show w = extendSupported R ((encode C) (H : ℝ) v) from rfl,extend_supported_marginal]
    refine ((encoded_rows C) (H : ℝ) v e).trans ?_
    congr 1
    funext j
    change (∑ i, (C.degree j i : ℝ) * (u i : ℝ)) = (m j : ℝ)
    exact_mod_cast hg j

/-- A signed relative move as an actual full table on the literal mask. -/
def move (v : Fin r → ℤ) : Cell X → ℝ :=
  extendSupported R ((encode C) 0 (fun i => (v i : ℝ)))

theorem move_rows (v : Fin r → ℤ) (e : Row X) :
    marginal ((move C) v) e.1 e.2 =
      ∑ j, (C.delta e j : ℝ) * ∑ i, (C.degree j i : ℝ) * (v i : ℝ) := by
  rw [move,extend_supported_marginal]
  change rowSum R ((encode C) 0 (fun i => (v i : ℝ))) e = _
  rw [(encoded_rows C)]
  simp [target,rowSum,baseline,encode,grade]

theorem move_kernel_iff (v : Fin r → ℤ) :
    (∀ e : Row X, marginal ((move C) v) e.1 e.2 = 0) ↔
    ∀ j, ∑ i, C.degree j i * v i = 0 := by
  constructor
  · intro h j
    have hp := h (C.pivot j)
    rw [(move_rows C)] at hp
    simp_rw [C.pivot_delta] at hp
    have hp' : (∑ i, (C.degree j i : ℝ) * (v i : ℝ)) = 0 := by simpa using hp
    exact_mod_cast hp'
  · intro h e
    rw [(move_rows C)]
    apply Finset.sum_eq_zero
    intro j _
    have hj : (∑ i, (C.degree j i : ℝ) * (v i : ℝ)) = 0 := by exact_mod_cast h j
    rw [hj,mul_zero]

theorem move_add_encoded (H : ℝ) (u : Fin r → ℝ) (v : Fin r → ℤ) (x : Cell X) :
    extendSupported R ((encode C) H u) x + (move C) v x =
      extendSupported R ((encode C) H (fun i => u i + (v i : ℝ))) x := by
  by_cases hx : Chain R x
  · let y : TopCell R := ⟨x,hx⟩
    change extendSupported R ((encode C) H u) y.val + (move C) v y.val =
      extendSupported R ((encode C) H (fun i => u i + (v i : ℝ))) y.val
    rw [move,extend_supported_at,extend_supported_at,extend_supported_at]
    unfold encode
    cases C.sign y <;> simp [sub_eq_add_neg,add_assoc,add_comm]
  · simp [move,extend_supported_zero R _ x hx]

/-- Literal nonnegativity of a translated table is precisely the translated
box constraint. Thus kernel transitions lift without hidden mask conditions. -/
theorem move_nonneg_iff (H : ℝ) (u : Fin r → ℝ) (v : Fin r → ℤ) :
    (∀ x, 0 ≤ extendSupported R ((encode C) H u) x + (move C) v x) ↔
    ∀ i, 0 ≤ u i + (v i : ℝ) ∧ u i + (v i : ℝ) ≤ 2*H := by
  simp_rw [(move_add_encoded C)]
  constructor
  · intro h
    apply ((box_iff C) H _).1
    intro x
    simpa only [extend_supported_at] using h x.val
  · intro h
    exact extend_supported_nonneg R _ (((box_iff C) H _).2 h)


/-- Exhaustion of signed integral moves on the actual literal top support.
The signed kernel is not assumed in the chart data. -/
theorem all_supported_integer_moves (w : Cell X → ℝ) (hi : Integral w)
    (hs : ∀ x, ¬ Chain R x → w x = 0) :
    (∀ e : Row X, marginal w e.1 e.2 = 0) ↔
      ∃! v : Fin r → ℤ, (∀ j, ∑ i, C.degree j i * v i = 0) ∧ w = (move C) v := by
  constructor
  · intro h
    have hq : ∀ e, rowSum R (fun x : TopCell R => w x.val) e =
        (target C) 0 (fun _ => 0) e := by
      intro e
      have he := h e
      rw [marginal_eq_supported_incidence R w hs] at he
      simpa [rowSum,rows,target,baseline,encode] using he
    obtain ⟨u,hu,hg⟩ := (decode_rows C) 0 (fun _ => 0) _ hq
    have he : w = extendSupported R ((encode C) 0 u) := by
      rw [← hu,extend_supported_inverse R w hs]
    have hI : Integral (extendSupported R ((encode C) (0 : ℝ) u)) := he ▸ hi
    have hv : ∀ i, ∃ a : ℤ, u i = (a : ℝ) := ((integral_encode_iff C) 0 u).1 (by simpa using hI)
    choose v hv using hv
    have hf : u = fun i => (v i : ℝ) := funext hv
    rw [hf] at hg he
    have hm : w = (move C) v := he
    refine ⟨v,⟨?_,hm⟩,?_⟩
    · intro j
      have hj := congrFun hg j
      change (∑ i, (C.degree j i : ℝ) * (v i : ℝ)) = 0 at hj
      exact_mod_cast hj
    · intro a ha
      funext i
      have hh := congrFun (ha.2.symm.trans hm) (C.pos i).val
      simp [move,extend_supported_at,(encode_pos C)] at hh
      exact_mod_cast hh
  · rintro ⟨v,⟨hk,he⟩,_⟩
    rw [he]
    exact ((move_kernel_iff C) v).2 hk

end

