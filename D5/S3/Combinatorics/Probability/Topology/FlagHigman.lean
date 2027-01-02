/- GID: D5/S3/Combinatorics/Probability/Topology/FlagHigman
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/FlagHigman
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Actual Higman flag-loop relation witnesses with finite-order projective gains force a marked commutator contraction's integral curvature pairing to be trivial; in finite fields this excludes all positive matrix widths without an order premise. -/
import D5.S3.Combinatorics.Probability.Topology.ProjectiveFlagPaths
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Conj

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.Topology.FlagHigman

private theorem conjugate_iteration {G : Type*} [Group G] {a b : G}
    (h : a * b * a⁻¹ = b ^ 2) (n : ℕ) : a ^ n * b * (a ^ n)⁻¹ = b ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_inv_rev]
    calc
      a * a ^ n * b * ((a ^ n)⁻¹ * a⁻¹) = a * (a ^ n * b * (a ^ n)⁻¹) * a⁻¹ := by group
      _ = a * b ^ (2 ^ n) * a⁻¹ := by rw [ih]
      _ = (a * b * a⁻¹) ^ (2 ^ n) := conj_pow.symm
      _ = b ^ (2 ^ (n+1)) := by rw [h, ← pow_mul, pow_succ']

private theorem predecessor_prime {G : Type*} [Group G] {a b : G}
    (h : a * b * a⁻¹ = b ^ 2) (ha : IsOfFinOrder a)
    {p : ℕ} (hp : p.Prime) (hpb : p ∣ orderOf b) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ q ∣ orderOf a := by
  have hpow : b ^ (2 ^ orderOf a) = b := by
    simpa only [pow_orderOf_eq_one, inv_one, one_mul, mul_one] using
      (conjugate_iteration h (orderOf a)).symm
  have hpos : 0 < 2 ^ orderOf a := pow_pos (by decide) _
  have hsub : orderOf b ∣ (2 ^ orderOf a - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel (b := b)
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hpow, one_mul]
  have hd : p ∣ (2 ^ orderOf a - 1) := hpb.trans hsub
  let : Fact p.Prime := ⟨hp⟩
  have he : (2 : ZMod p) ^ orderOf a = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    have hs : 2 ^ orderOf a - 1 + 1 = 2 ^ orderOf a := Nat.sub_add_cancel (by omega)
    have hc := congrArg (fun k : ℕ => (k : ZMod p)) hs
    push_cast at hc
    rw [hz, zero_add] at hc
    exact hc.symm
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hh
    rw [hh, zero_pow (ne_of_gt ha.orderOf_pos)] at he
    exact zero_ne_one he
  have h1 : (2 : ZMod p) ≠ 1 := by
    intro hh
    have h' : (1 : ZMod p) + 1 = 1 := by simpa only [one_add_one_eq_two] using hh
    exact one_ne_zero (add_left_cancel (show (1 : ZMod p) + 1 = 1 + 0 by simp [h']))
  let m := orderOf (2 : ZMod p)
  have hm : m ≠ 1 := fun hh => h1 (orderOf_eq_one_iff.mp hh)
  have hmp : m ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmp (by have := hp.two_le; omega)
  refine ⟨m.minFac, Nat.minFac_prime hm, ?_, (Nat.minFac_dvd m).trans (orderOf_dvd_of_pow_eq_one he)⟩
  exact lt_of_le_of_lt ((Nat.minFac_le hmpos).trans (Nat.le_of_dvd (by have := hp.two_le; omega) hmp)) (by have := hp.two_le; omega)

/-- A squaring-conjugation cycle with finite order gains collapses, as does any family
with a predecessor at every node. This uses least-prime descent, not finiteness of the ambient group. -/
theorem all_finite_order_trivial {G I : Type*} [Group G] (prev : I → I) (g : I → G)
    (hfin : ∀ i, IsOfFinOrder (g i)) (hrel : ∀ i, g (prev i) * g i * (g (prev i))⁻¹ = g i ^ 2) :
    ∀ i, g i = 1 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  have hex : ∃ p : ℕ, p.Prime ∧ ∃ j, p ∣ orderOf (g j) :=
    ⟨(orderOf (g i)).minFac, Nat.minFac_prime (fun hh => hi (orderOf_eq_one_iff.mp hh)), i, Nat.minFac_dvd _⟩
  obtain ⟨hp,j,hj⟩ := Nat.find_spec hex
  obtain ⟨q,hqp,hql,hqd⟩ := predecessor_prime (hrel j) (hfin (prev j)) hp hj
  exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨hqp,prev j,hqd⟩)) hql

open CurvedFlagHolonomy ProjectiveFlagPaths Quiver
open scoped ProjectiveFlagPaths
variable {A : Type*} [Fintype A] [DecidableEq A] (K : Finset (Finset A))
variable {F : Type*} [Field F] {r : Type*} [Fintype r] [DecidableEq r]

omit [Fintype A] [DecidableEq A] in
private theorem gain_comp (H : Edge K → Gain (F := F) (r := r))
    {u v w : Symmetrify (Vertex K)} (p : FlagPath K u v) (q : FlagPath K v w) :
    projectivePathGain K H (p.comp q) = projectivePathGain K H p * projectivePathGain K H q := by
  apply Path.weight_comp

omit [Fintype A] [DecidableEq A] in
private theorem gain_reverse (H : Edge K → Gain (F := F) (r := r))
    {u v : Symmetrify (Vertex K)} (p : FlagPath K u v) :
    projectivePathGain K H p.reverse = (projectivePathGain K H p)⁻¹ := by
  induction p with
  | nil => simp [projectivePathGain]
  | @cons b c p e ih =>
    rw [show (p.cons e).reverse = (Path.nil.cons (Quiver.reverse e)).comp p.reverse from rfl, gain_comp, ih]
    cases e <;> simp [projectivePathGain, Path.weight_cons, Path.weight_nil,
      D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion.signedGain, symmetrify_reverse]

/-- Four literal loops and explicit triangle/backtrack moves witnessing the Higman relations.
No hypothesis of contraction of every loop is imposed. -/
structure HigmanWitness (u : Symmetrify (Vertex K)) where
  loops : Fin 4 → FlagPath K u u
  moves (i : Fin 4) : TriangleMove K (((loops (i-1)).comp (loops i)).comp (loops (i-1)).reverse)
    ((loops i).comp (loops i))

omit [Fintype A] [DecidableEq A] in
/-- The actual Higman relation witnesses force every marked projective gain to be trivial
if all four projective gains have finite order. -/
theorem marked_gains_trivial (H : Edge K → Gain (F := F) (r := r)) (phase : Triangle K → Fˣ)
    (h : Curved K H phase) (u : Symmetrify (Vertex K)) (W : HigmanWitness K u)
    (hfin : ∀ i, IsOfFinOrder (projectivePathGain K H (W.loops i))) :
    ∀ i, projectivePathGain K H (W.loops i) = 1 := by
  apply all_finite_order_trivial (fun i : Fin 4 => i-1) _ hfin
  intro i
  have hh := weight_move K H phase h (W.moves i)
  simpa only [gain_comp, gain_reverse, pow_two] using hh


omit [Fintype A] [DecidableEq A] in
/-- Over a finite field, the actual quotient of matrix units is finite; no order premise is needed. -/
theorem finite_field_marked_gains_trivial [Finite F] (H : Edge K → Gain (F := F) (r := r))
    (phase : Triangle K → Fˣ) (h : Curved K H phase) (u : Symmetrify (Vertex K))
    (W : HigmanWitness K u) : ∀ i, projectivePathGain K H (W.loops i) = 1 := by
  have : Finite (Gain (F := F) (r := r)) := inferInstance
  exact marked_gains_trivial K H phase h u W (fun _ => isOfFinOrder_of_finite _)

private def rawArrow (H : Edge K → Gain (F := F) (r := r))
    {u v : Vertex K} (e : u ⟶ v) : Gain (F := F) (r := r) := H ⟨(u,v),e.down⟩

open D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion in
/-- Genuine matrix-unit product along the actual signed flag path, before scalar quotient. -/
def rawPathGain (H : Edge K → Gain (F := F) (r := r))
    {u v : Symmetrify (Vertex K)} (p : FlagPath K u v) : Gain (F := F) (r := r) :=
  p.weight (signedGain (rawArrow K H))

omit [Fintype A] [DecidableEq A] in
private theorem raw_comp (H : Edge K → Gain (F := F) (r := r))
    {u v w : Symmetrify (Vertex K)} (p : FlagPath K u v) (q : FlagPath K v w) :
    rawPathGain K H (p.comp q) = rawPathGain K H p * rawPathGain K H q := by
  apply Path.weight_comp

omit [Fintype A] [DecidableEq A] in
private theorem raw_reverse (H : Edge K → Gain (F := F) (r := r))
    {u v : Symmetrify (Vertex K)} (p : FlagPath K u v) :
    rawPathGain K H p.reverse = (rawPathGain K H p)⁻¹ := by
  induction p with
  | nil => simp [rawPathGain]
  | @cons b c p e ih =>
    rw [show (p.cons e).reverse = (Path.nil.cons (Quiver.reverse e)).comp p.reverse from rfl, raw_comp, ih]
    cases e <;> simp [rawPathGain, Path.weight_cons, Path.weight_nil,
      D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion.signedGain, symmetrify_reverse]

omit [Fintype A] [DecidableEq A] in
private theorem project_raw (H : Edge K → Gain (F := F) (r := r))
    {u v : Symmetrify (Vertex K)} (p : FlagPath K u v) :
    QuotientGroup.mk' scalarSubgroup (rawPathGain K H p) = projectivePathGain K H p := by
  induction p with
  | nil => simp [rawPathGain, projectivePathGain]
  | @cons b c p e ih =>
    simp only [rawPathGain, projectivePathGain, Path.weight_cons] at *
    rw [map_mul, ih]
    cases e <;> simp [D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion.signedGain, rawArrow] <;> rfl

omit [Fintype A] [DecidableEq A] in
private theorem raw_forward (H : Edge K → Gain (F := F) (r := r))
    {u v : Symmetrify (Vertex K)} (h : below K u v) :
    rawPathGain K H (forwardPath K h) = H ⟨(u,v),h⟩ := by
  simp [rawPathGain, forwardPath, Path.weight_cons, Path.weight_nil,
    D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion.signedGain, rawArrow]

private theorem scalar_comm (a : Fˣ) (g : Gain (F := F) (r := r)) :
    scalarGain a * g = g * scalarGain a := by
  apply Units.ext
  exact Algebra.commutes (a : F) (g : Matrix r r F)

private theorem scalar_mul_val (a : Fˣ) (g : Gain (F := F) (r := r)) :
    (↑(scalarGain (r := r) a * g) : Matrix r r F) = (↑a : F) • (↑g : Matrix r r F) := by
  change (algebraMap F (Matrix r r F)) (a : F) * (↑g : Matrix r r F) = _
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]

private theorem scalar_injective [Nonempty r] : Function.Injective (scalarGain (F := F) (r := r)) := by
  intro a b h
  apply Units.ext
  have hc := congrArg (fun g : Gain (F := F) (r := r) => (g : Matrix r r F)) h
  let i : r := Classical.choice (inferInstance : Nonempty r)
  have he := congrFun (congrFun hc i) i
  simpa [scalarGain, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply] using he

private theorem scalar_mul (a b : Fˣ) : scalarGain (r := r) (a*b) = scalarGain a * scalarGain b := by simp [scalarGain]
private theorem scalar_inv (a : Fˣ) : scalarGain (r := r) a⁻¹ = (scalarGain a)⁻¹ := by simp [scalarGain]

/-- An oriented sequence of actual elementary flag-path moves, recording the accumulated
integral two-chain rather than erasing its triangular phases. -/
inductive IntegralMove : {u v : Symmetrify (Vertex K)} → FlagPath K u v → FlagPath K u v →
    (Triangle K → ℤ) → Prop
| refl {u v} (p : FlagPath K u v) : IntegralMove p p 0
| symm {u v} {p q : FlagPath K u v} {z : Triangle K → ℤ} : IntegralMove p q z → IntegralMove q p (-z)
| trans {u v} {p q s : FlagPath K u v} {z w : Triangle K → ℤ} :
    IntegralMove p q z → IntegralMove q s w → IntegralMove p s (z+w)
| comp {u v w} {p q : FlagPath K u v} {s t : FlagPath K v w} {z y : Triangle K → ℤ} :
    IntegralMove p q z → IntegralMove s t y → IntegralMove (p.comp s) (q.comp t) (z+y)
| backtrack {u v : Symmetrify (Vertex K)} (e : @Quiver.Hom (Symmetrify (Vertex K)) _ u v) :
    IntegralMove ((Path.nil.cons e).cons (Quiver.reverse e)) Path.nil 0
| face (t : Triangle K) : IntegralMove ((forwardPath K t.property.1).comp (forwardPath K t.property.2))
    (forwardPath K (below_trans K t.property.1 t.property.2)) (fun s => if s = t then 1 else 0)

omit [DecidableEq A] in
private theorem eval_add (phase : Triangle K → Fˣ) (z w : Triangle K → ℤ) :
    evaluate K phase (z+w) = evaluate K phase z * evaluate K phase w := by
  simp [evaluate, zpow_add, Finset.prod_mul_distrib]

omit [DecidableEq A] in
private theorem eval_neg (phase : Triangle K → Fˣ) (z : Triangle K → ℤ) :
    evaluate K phase (-z) = (evaluate K phase z)⁻¹ := by
  simp [evaluate, Finset.prod_inv_distrib]

/-- An integral move measures exactly the scalar curvature picked up by the actual matrix path. -/
theorem integral_move_gain (H : Edge K → Gain (F := F) (r := r)) (phase : Triangle K → Fˣ)
    (h : Curved K H phase) {u v : Symmetrify (Vertex K)} {p q : FlagPath K u v}
    {z : Triangle K → ℤ} (m : IntegralMove K p q z) :
    rawPathGain K H p = scalarGain (evaluate K phase z) * rawPathGain K H q := by
  classical
  induction m with
  | refl p => simp [evaluate, scalarGain]
  | symm m ih =>
    rw [eval_neg, scalar_inv, ih]
    group
  | trans m n ih ih' =>
    rw [ih, ih', eval_add, scalar_mul, mul_assoc]
  | comp m n ih ih' =>
    rw [raw_comp, raw_comp, ih, ih', eval_add, scalar_mul]
    rw [mul_assoc, ← mul_assoc (rawPathGain K H _) _ _, ← scalar_comm]
    group
  | backtrack e =>
    cases e <;> simp [evaluate,scalarGain,rawPathGain,Path.weight_cons,Path.weight_nil,
      D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion.signedGain,symmetrify_reverse]
  | face t =>
    erw [raw_comp]
    have he : evaluate K phase (fun s => if s = t then 1 else 0) = phase t := by
      unfold evaluate
      rw [Finset.prod_eq_single t]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [he]
    erw [raw_forward, raw_forward, raw_forward]
    apply Units.ext
    exact (h t).trans (scalar_mul_val (phase t) (H (e02 K t))).symm



/-- The torus relator is the actual based commutator of two literal closed flag paths. -/
def commutatorPath {u : Symmetrify (Vertex K)} (p q : FlagPath K u u) : FlagPath K u u :=
  (((p.comp q).comp p.reverse).comp q.reverse)

omit [Fintype A] [DecidableEq A] in
private theorem raw_scalar_of_projective_eq_one (H : Edge K → Gain (F := F) (r := r))
    {u : Symmetrify (Vertex K)} (p : FlagPath K u u) (hp : projectivePathGain K H p = 1) :
    ∃ c : Fˣ, scalarGain c = rawPathGain K H p := by
  have hm := (QuotientGroup.eq_one_iff _).mp ((project_raw K H p).trans hp)
  exact hm

/-- If the two actual torus generators have Higman witnesses with finite-order projective
images, every integral triangular contraction of their commutator has phase one. -/
theorem higman_torus_phase [Nonempty r] (H : Edge K → Gain (F := F) (r := r)) (phase : Triangle K → Fˣ)
    (h : Curved K H phase) (u : Symmetrify (Vertex K)) (W V : HigmanWitness K u)
    (hW : ∀ i, IsOfFinOrder (projectivePathGain K H (W.loops i)))
    (hV : ∀ i, IsOfFinOrder (projectivePathGain K H (V.loops i)))
    (i j : Fin 4) (z : Triangle K → ℤ)
    (disk : IntegralMove K (commutatorPath K (W.loops i) (V.loops j)) Path.nil z) :
    evaluate K phase z = 1 := by
  obtain ⟨a,ha⟩ := raw_scalar_of_projective_eq_one K H _ (marked_gains_trivial K H phase h u W hW i)
  obtain ⟨b,hb⟩ := raw_scalar_of_projective_eq_one K H _ (marked_gains_trivial K H phase h u V hV j)
  have he := integral_move_gain K H phase h disk
  rw [commutatorPath, raw_comp, raw_comp, raw_comp, raw_reverse, raw_reverse, ← ha, ← hb] at he
  have hcomm : scalarGain (r := r) a * scalarGain b = scalarGain b * scalarGain a := scalar_comm _ _
  rw [hcomm] at he
  have hc : scalarGain (r := r) b * scalarGain a * (scalarGain a)⁻¹ * (scalarGain b)⁻¹ = 1 := by group
  rw [hc] at he
  have hh : (1 : Gain (F := F) (r := r)) = scalarGain (evaluate K phase z) := by
    simpa [rawPathGain] using he
  apply scalar_injective (r := r)
  simpa [scalarGain] using hh.symm

/-- In a finite field the same nontrivial marked phase excludes actual curved matrix gains
of every positive physical width, without a separate order condition. -/
theorem finite_field_higman_torus_obstruction [Finite F] [Nonempty r]
    (phase : Triangle K → Fˣ) (u : Symmetrify (Vertex K)) (W V : HigmanWitness K u)
    (i j : Fin 4) (z : Triangle K → ℤ)
    (disk : IntegralMove K (commutatorPath K (W.loops i) (V.loops j)) Path.nil z)
    (hne : evaluate K phase z ≠ 1) :
    ¬ ∃ H : Edge K → Gain (F := F) (r := r), Curved K H phase := by
  rintro ⟨H,h⟩
  apply hne
  exact higman_torus_phase K H phase h u W V (fun _ => isOfFinOrder_of_finite _)
    (fun _ => isOfFinOrder_of_finite _) i j z disk


open scoped BigOperators

private def stepInc (e : Edge K) {u v : Symmetrify (Vertex K)}
    (a : @Quiver.Hom (Symmetrify (Vertex K)) _ u v) : ℤ := by
  classical
  exact match a with
  | Sum.inl f => if (⟨(u,v),f.down⟩ : Edge K) = e then 1 else 0
  | Sum.inr f => if (⟨(v,u),f.down⟩ : Edge K) = e then -1 else 0

/-- Signed integer edge count of the literal physical path. -/
def pathInc (e : Edge K) {u v : Symmetrify (Vertex K)} (p : FlagPath K u v) : ℤ :=
  match p with
  | Path.nil => 0
  | Path.cons p a => pathInc e p + stepInc K e a

omit [Fintype A] in
private theorem inc_comp (e : Edge K) {u v w : Symmetrify (Vertex K)}
    (p : FlagPath K u v) (q : FlagPath K v w) : pathInc K e (p.comp q) = pathInc K e p + pathInc K e q := by
  induction q with
  | nil => simp [pathInc]
  | cons q a ih => simp [Path.comp, pathInc, ih, add_assoc]

omit [Fintype A] in
private theorem inc_step_reverse (e : Edge K) {u v : Symmetrify (Vertex K)}
    (a : @Quiver.Hom (Symmetrify (Vertex K)) _ u v) : stepInc K e (Quiver.reverse a) = -stepInc K e a := by
  classical
  cases a with
  | inl a => simp [symmetrify_reverse, stepInc, apply_ite]
  | inr a => simp [symmetrify_reverse, stepInc, apply_ite]

omit [Fintype A] in
private theorem inc_reverse (e : Edge K) {u v : Symmetrify (Vertex K)}
    (p : FlagPath K u v) : pathInc K e p.reverse = -pathInc K e p := by
  induction p with
  | nil => rfl
  | @cons b c p a ih =>
    rw [show (p.cons a).reverse = (Path.nil.cons (Quiver.reverse a)).comp p.reverse from rfl, inc_comp, ih]
    simp [pathInc, add_comm]
    exact inc_step_reverse K e a

private theorem boundary_add (z w : Triangle K → ℤ) (e : Edge K) :
    boundary K (z+w) e = boundary K z e + boundary K w e := by
  simp [boundary, add_mul, Finset.sum_add_distrib]
private theorem boundary_neg (z : Triangle K → ℤ) (e : Edge K) :
    boundary K (-z) e = -boundary K z e := by
  simp [boundary, Finset.sum_neg_distrib]

/-- The integral move records the actual relative boundary, not an arbitrary scalar oracle. -/
theorem integral_move_boundary {u v : Symmetrify (Vertex K)} {p q : FlagPath K u v}
    {z : Triangle K → ℤ} (m : IntegralMove K p q z) (e : Edge K) :
    boundary K z e = pathInc K e p - pathInc K e q := by
  classical
  induction m with
  | refl p => simp [boundary]
  | symm m ih => rw [boundary_neg, ih]; ring
  | trans m n ih ih' => rw [boundary_add, ih, ih']; ring
  | comp m n ih ih' => rw [boundary_add, ih, ih', inc_comp, inc_comp]; ring
  | backtrack a =>
    change boundary K 0 e = (0 + stepInc K e a + stepInc K e (Quiver.reverse a)) - 0
    rw [inc_step_reverse]
    simp [boundary]
  | face t =>
    have hb : boundary K (fun s => if s = t then 1 else 0) e = inc K t e := by
      unfold boundary
      rw [Finset.sum_eq_single t]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [hb]
    erw [inc_comp]
    simp [inc, pathInc, forwardPath, stepInc, e01, e12, e02]
    rfl

/-- Every actual triangular commutator contraction records a closed integer two-chain. -/
theorem torus_chain_closed {u : Symmetrify (Vertex K)} (p q : FlagPath K u u)
    {z : Triangle K → ℤ} (disk : IntegralMove K (commutatorPath K p q) Path.nil z) :
    ∀ e, boundary K z e = 0 := by
  intro e
  rw [integral_move_boundary K disk e]
  rw [commutatorPath, inc_comp, inc_comp, inc_comp, inc_reverse, inc_reverse]
  simp [pathInc]


end D5.S3.Combinatorics.Probability.Topology.FlagHigman
