/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp fixed and adaptive transcript counts for first-disagreement queries. -/

import D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
import D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

open D5.S1.Words.FoveatedFrontier
open D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryCounting

open scoped Classical

open D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification

variable {q n : ℕ}

abbrev FullProtocol (q n : ℕ) := PassiveProtocol (Word q n) Frontier
abbrev FullTrace (q n : ℕ) := List (Sigma (fun f : Word q n => Frontier f))

def fullRun (P : FullProtocol q n) : Word q n → FullTrace q n :=
  runPassiveProtocol frontierProjection P

private def cylinder (a : Word q n) (k : ℕ) : Finset (Word q n) :=
  Finset.univ.filter fun x => ∀ i : Fin n, i.val < k → x i = a i

@[simp] private theorem mem_cylinder (a w : Word q n) (k : ℕ) :
    w ∈ cylinder a k ↔ ∀ i : Fin n, i.val < k → w i = a i := by simp [cylinder]

@[simp] private theorem self_mem_cylinder (a : Word q n) (k : ℕ) : a ∈ cylinder a k := by simp

private theorem cylinder_of_mem {a f : Word q n} {k : ℕ} (h : f ∈ cylinder a k) :
    cylinder f k = cylinder a k := by
  ext x
  simp only [mem_cylinder] at h ⊢
  exact ⟨fun hh i hi => (hh i hi).trans (h i hi), fun hh i hi => (hh i hi).trans (h i hi).symm⟩

def capacity (q n b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b+1), n.choose i * q^i

@[simp] private theorem capacity_zero_budget (q n : ℕ) : capacity q n 0 = 1 := by
  simp [capacity]

@[simp] private theorem capacity_zero_length (q b : ℕ) : capacity q 0 b = 1 := by
  simp only [capacity, Finset.sum_range_succ', Nat.choose_zero_right, pow_zero, Nat.mul_one]
  have hz : ∑ i ∈ Finset.range b, Nat.choose 0 (i+1) * q^(i+1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos i), zero_mul]
  rw [hz, zero_add]

private theorem capacity_pascal (q n b : ℕ) :
    capacity q (n+1) (b+1) = capacity q n (b+1) + q * capacity q n b := by
  unfold capacity
  rw [Finset.sum_range_succ', Finset.sum_range_succ'
    (fun i => n.choose i * q^i) (b+1)]
  simp only [Nat.choose_zero_right,pow_zero,Nat.mul_one,Nat.choose_succ_succ',
    add_mul, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  have he : (∑ i ∈ Finset.range (b+1), n.choose i * q^(i+1)) =
        ∑ i ∈ Finset.range (b+1), q * (n.choose i * q^i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ac_rfl
  rw [he]
  omega

/-- The two initial conditions and Pascal recurrence for the full-reply capacity. -/
theorem capacity_recurrence (q n b : ℕ) :
    capacity q n 0 = 1 ∧ capacity q 0 b = 1 ∧
      capacity q (n+1) (b+1) = capacity q n (b+1) + q * capacity q n b :=
  ⟨capacity_zero_budget q n, capacity_zero_length q b, capacity_pascal q n b⟩

private theorem capacity_split (q n b : ℕ) :
    capacity q n (b+1) = 1 + q * ∑ s ∈ Finset.range n, capacity q s b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [capacity_pascal,ih, Finset.sum_range_succ, Nat.mul_add]
    omega

private theorem one_le_capacity (q n b : ℕ) : 1 ≤ capacity q n b := by
  cases b with
  | zero => simp
  | succ b => rw [capacity_split]; omega

private theorem capacity_mono_budget (q n b : ℕ) :
    capacity q n b ≤ capacity q n (b+1) := by
  unfold capacity
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))

private theorem capacity_full (q n b : ℕ) (hn : n ≤ b) :
    capacity q n b = (q+1)^n := by
  rw [add_pow]
  unfold capacity
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n+1 ≤ b+1))
      (f := fun i => n.choose i * q^i) (fun i _ hi => by
        simp only [Finset.mem_range, not_lt] at hi
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul])]
  apply Finset.sum_congr rfl
  intro i _
  simp [Nat.mul_comm]

private theorem capacity_lt_full (hq : 0 < q) {n b : ℕ} (h : b < n) :
    capacity q n b < (q+1)^n := by
  rw [← capacity_full q n n le_rfl]
  unfold capacity
  have hmon := Finset.sum_le_sum_of_subset
    (Finset.range_subset_range.mpr (by omega : b+1 ≤ n))
    (f := fun i => n.choose i * q^i)
  rw [Finset.sum_range_succ (fun i => n.choose i * q^i) n, Nat.choose_self, one_mul]
  have hp := pow_pos hq n
  omega

private def replyClass (C : Finset (Word q n)) (f : Word q n) (r : Frontier f) :=
  C.filter fun x => frontierProjection f x = r

private theorem absent_const {a f : Word q n} {k : ℕ} (hf : f ∉ cylinder a k) :
    ∀ x ∈ cylinder a k, frontierProjection f x = frontierProjection f a := by
  intro x hx
  have hex : a ≠ f := fun h => hf (h ▸ self_mem_cylinder a k)
  cases hh : frontierProjection f a with
  | inr v =>
    cases v
    exact False.elim (hex ((projection_focus_iff f a).mp hh))
  | inl r =>
    rcases r with ⟨d,c,hc⟩
    obtain ⟨hda,hp⟩ := (projection_peripheral_iff f a d c hc).mp hh
    have hd : d.val < k := by
      by_contra hn
      apply hf
      apply (mem_cylinder a f k).mpr
      intro i hi
      exact (hp i (by change i.val < d.val; omega)).symm
    exact projection_stays hc hh (fun i hi =>
      (mem_cylinder a x k).mp hx i (lt_of_le_of_lt hi hd))

private theorem exact_class {a f : Word q n} {k : ℕ} (hf : f ∈ cylinder a k) :
    replyClass (cylinder a k) f (.inr ()) = {f} := by
  ext x
  simp only [replyClass, Finset.mem_filter, projection_focus_iff, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hf,h⟩⟩

private theorem early_class {a f : Word q n} {k : ℕ} (hf : f ∈ cylinder a k)
    (d : Fin n) (c : {c : Fin (q+1) // c ≠ f d}) (hd : d.val < k) :
    replyClass (cylinder a k) f (.inl ⟨d,c⟩) = ∅ := by
  rw [← cylinder_of_mem hf]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxf,hr⟩ := Finset.mem_filter.mp hx
  exact c.property (((projection_peripheral_iff f x d c.val c.property).mp hr).1.symm.trans
    ((mem_cylinder f x k).mp hxf d hd))

private theorem late_class {a f : Word q n} {k : ℕ} (hf : f ∈ cylinder a k)
    (d : Fin n) (c : {c : Fin (q+1) // c ≠ f d}) (hd : k ≤ d.val) :
    replyClass (cylinder a k) f (.inl ⟨d,c⟩) = cylinder (Function.update f d c.val) (d.val+1) := by
  rw [← cylinder_of_mem hf]
  ext x
  rw [replyClass, Finset.mem_filter, mem_cylinder, mem_cylinder,
    projection_peripheral_iff f x d c.val c.property]
  constructor
  · rintro ⟨_,hxd,hpre⟩ i hi
    by_cases he : i = d
    · subst i; simpa using hxd
    · rw [Function.update_of_ne he]
      exact hpre i (by
        change i.val < d.val
        have hn : i.val ≠ d.val := fun h => he (Fin.ext h)
        omega)
  · intro h
    have early (i : Fin n) (hi : i < d) : x i = f i := by
      simpa [Function.update_of_ne hi.ne] using h i (by change i.val < d.val at hi; omega)
    exact ⟨fun i hi => early i (by change i.val < d.val; omega),
      by simpa using h d (by omega), early⟩

def fullCount (P : FullProtocol q n) (C : Finset (Word q n)) : ℕ :=
  (C.image (fullRun P)).card

private theorem fullCount_query (C : Finset (Word q n)) (f : Word q n) (next : Frontier f → FullProtocol q n) :
    fullCount (.query f next) C = ∑ r, fullCount (next r) (replyClass C f r) := by
  classical
  let piece (r : Frontier f) : Finset (FullTrace q n) :=
    ((replyClass C f r).image (fullRun (next r))).image (List.cons ⟨f,r⟩)
  have he : C.image (fullRun (.query f next)) = Finset.univ.biUnion piece := by
    ext z
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨frontierProjection f x,Finset.mem_image.mpr
        ⟨_,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩,rfl⟩,rfl⟩⟩
    · rintro ⟨r,h⟩
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hx
      exact ⟨x,hx,by simp [fullRun, runPassiveProtocol, hr]⟩
  have hdis : (↑(Finset.univ : Finset (Frontier f)) : Set (Frontier f)).PairwiseDisjoint piece := by
    intro r _ t _ hne
    refine Finset.disjoint_left.mpr fun z hr ht => hne ?_
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨w,_,he⟩ := Finset.mem_image.mp ht
    have hh := (List.cons.inj he).1
    cases hh
    rfl
  rw [fullCount,he,Finset.card_biUnion hdis]
  apply Finset.sum_congr rfl
  intro r _
  exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)

private theorem one_trace (P : FullProtocol q n) (a : Word q n) :
    fullCount P {a} = 1 := by simp [fullCount]

private theorem empty_trace (P : FullProtocol q n) : fullCount P ∅ = 0 := by simp [fullCount]

private theorem stop_trace (a : Word q n) (k : ℕ) :
    fullCount .stop (cylinder a k) = 1 := by
  have he : (cylinder a k).image (fullRun .stop) = {[]} := by
    ext t
    constructor
    · rintro h
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
      simp [fullRun, runPassiveProtocol]
    · intro h
      have : t = [] := Finset.mem_singleton.mp h
      exact Finset.mem_image.mpr ⟨a,self_mem_cylinder a k,this.symm⟩
  simp [fullCount,he]

private theorem zero_bound_trace (P : FullProtocol q n) (a : Word q n) (k : ℕ)
    (h : ∀ x ∈ cylinder a k, (fullRun P x).length ≤ 0) :
    fullCount P (cylinder a k) = 1 := by
  cases P with
  | stop => exact stop_trace a k
  | query f next =>
    have he := h a (self_mem_cylinder a k)
    simp [fullRun,runPassiveProtocol] at he

private theorem fullCount_branch_sum (a f : Word q n) (k : ℕ) (hf : f ∈ cylinder a k)
    (next : Frontier f → FullProtocol q n) :
    fullCount (.query f next) (cylinder a k) = 1 +
      ∑ d : Fin n, ∑ c : {c : Fin (q+1) // c ≠ f d},
        if k ≤ d.val then fullCount (next (.inl ⟨d,c⟩))
          (cylinder (Function.update f d c.val) (d.val+1)) else 0 := by
  rw [fullCount_query, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [exact_class hf, one_trace, Finset.sum_const, Finset.card_univ,
    Fintype.card_unit, nsmul_eq_mul]
  rw [Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases h : k ≤ d.val
  · simp only [h, ite_true, late_class hf d c h]
  · simp only [h, ite_false, early_class hf d c (Nat.lt_of_not_ge h), empty_trace]

private theorem reverse_sum (n k : ℕ) (hk : k ≤ n) (g : ℕ → ℕ) :
    (∑ d : Fin n, if k ≤ d.val then g (n-(d.val+1)) else 0) =
      ∑ s ∈ Finset.range (n-k), g s := by
  change (∑ d : Fin n, (fun i : ℕ => if k ≤ i then g (n-(i+1)) else 0) d.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if k ≤ i then g (n-(i+1)) else 0),
    ← Finset.sum_range_reflect]
  have he : (∑ j ∈ Finset.range n,
      if k ≤ n - 1 - j then g (n - (n - 1 - j + 1)) else 0) =
        ∑ j ∈ Finset.range (n-k), g j := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show n-k ≤ n from Nat.sub_le n k))
      (f := fun j => if k ≤ n-1-j then g (n-(n-1-j+1)) else 0)
      (fun j hj hn => by
        simp only [Finset.mem_range, not_lt] at hj hn
        have h : ¬k ≤ n-1-j := by omega
        rw [ite_eq_right h])]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have h : k ≤ n-1-j := by omega
    rw [ite_eq_left h]
    congr 1
    omega
  exact he

private theorem capacity_sum (q n k b : ℕ) (hk : k ≤ n) :
    (1 + ∑ d : Fin n, if k ≤ d.val then q * capacity q (n-(d.val+1)) b else 0) =
      capacity q (n-k) (b+1) := by
  rw [reverse_sum n k hk (fun i => q * capacity q i b), capacity_split, Finset.mul_sum]

private theorem reply_card (f : Word q n) (d : Fin n) :
    Fintype.card {c : Fin (q+1) // c ≠ f d} = q :=
  (Fintype.card_congr (finSuccAboveEquiv (f d)).symm).trans (Fintype.card_fin q)

private theorem full_budget_on_branch {C : Finset (Word q n)} {f : Word q n} {next : Frontier f → FullProtocol q n}
    {b : ℕ} (h : ∀ x ∈ C, (fullRun (.query f next) x).length ≤ b+1)
    {r : Frontier f} {x : Word q n} (hx : x ∈ replyClass C f r) :
    (fullRun (next r) x).length ≤ b := by
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  simpa [fullRun,runPassiveProtocol,he] using h x hx

private theorem full_capacity_bound (P : FullProtocol q n) (a : Word q n) {k b : ℕ}
    (hk : k ≤ n) (hb : ∀ x ∈ cylinder a k, (fullRun P x).length ≤ b) :
    fullCount P (cylinder a k) ≤ capacity q (n-k) b := by
  induction b generalizing P a k with
  | zero => rw [zero_bound_trace P a k hb,capacity_zero_budget]
  | succ b ih =>
    cases P with
    | stop =>
      rw [stop_trace]
      exact one_le_capacity _ _ _
    | query f next =>
      by_cases hf : f ∈ cylinder a k
      · rw [fullCount_branch_sum a f k hf]
        apply le_trans _ (capacity_sum q n k b hk).le
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro d _
        by_cases hd : k ≤ d.val
        · rw [ite_eq_left hd]
          have h : ∀ c : {c : Fin (q+1) // c ≠ f d},
              (if k ≤ d.val then fullCount (next (.inl ⟨d,c⟩))
                (cylinder (Function.update f d c.val) (d.val+1)) else 0) ≤
                capacity q (n-(d.val+1)) b := by
            intro c
            rw [ite_eq_left hd]
            apply ih _ _ (Nat.succ_le_of_lt d.isLt)
            intro x hx
            apply full_budget_on_branch hb
            rwa [late_class hf d c hd]
          calc
            _ ≤ ∑ _c : {c : Fin (q+1) // c ≠ f d}, capacity q (n-(d.val+1)) b :=
              Finset.sum_le_sum (fun c _ => h c)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, reply_card, nsmul_eq_mul, Nat.cast_id]
        · simp [hd]
      · let r := frontierProjection f a
        have hc : ∀ x ∈ cylinder a k, frontierProjection f x = r := absent_const hf
        have hlength : ∀ x ∈ cylinder a k, (fullRun (next r) x).length ≤ b := by
          intro x hx
          simpa [fullRun,runPassiveProtocol,hc x hx] using hb x hx
        have he : (cylinder a k).image (fullRun (.query f next)) =
            ((cylinder a k).image (fullRun (next r))).image (List.cons ⟨f,r⟩) := by
          ext z
          constructor
          · intro h
            obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
            refine Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hx, ?_⟩
            simp [fullRun,runPassiveProtocol,hc x hx]
          · intro h
            obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
            obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_image.mpr ⟨x,hx,by simp [fullRun,runPassiveProtocol,hc x hx]⟩
        rw [fullCount,he,Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        exact (ih (next r) a hk hlength).trans (capacity_mono_budget _ _ _)


private def optimalFull (f : Word q n) : ℕ → FullProtocol q n
  | 0 => .stop
  | b+1 => .query f fun r =>
    match r with
    | .inr _ => .stop
    | .inl ⟨d,c⟩ => optimalFull (Function.update f d c.val) b

private theorem optimalFull_budget (f x : Word q n) (b : ℕ) :
    (fullRun (optimalFull f b) x).length ≤ b := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih =>
    simp only [optimalFull, fullRun, runPassiveProtocol, List.length_cons, add_le_add_iff_right]
    cases e : frontierProjection f x with
    | inr v => cases v; exact Nat.zero_le _
    | inl r => exact ih _

private theorem optimalFull_card (a f : Word q n) {k : ℕ} (hk : k ≤ n)
    (hf : f ∈ cylinder a k) (b : ℕ) :
    fullCount (optimalFull f b) (cylinder a k) = capacity q (n-k) b := by
  induction b generalizing a f k with
  | zero => simp only [optimalFull,stop_trace,capacity_zero_budget]
  | succ b ih =>
    rw [optimalFull, fullCount_branch_sum a f k hf, ← capacity_sum q n k b hk]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : k ≤ d.val
    · simp only [hd,ite_true]
      calc
        _ = ∑ _c : {c : Fin (q+1) // c ≠ f d}, capacity q (n-(d.val+1)) b := by
          apply Finset.sum_congr rfl
          intro c _
          exact ih _ _ (Nat.succ_le_of_lt d.isLt) (self_mem_cylinder _ _)
        _ = _ := by rw [Finset.sum_const,Finset.card_univ,reply_card,nsmul_eq_mul,Nat.cast_id]
    · simp [hd]

private theorem cylinder_zero (a : Word q n) : cylinder a 0 = Finset.univ := by
  ext x
  simp

theorem full_adaptive_optimum (q n b : ℕ) :
    (∀ P : FullProtocol q n, (∀ x, (fullRun P x).length ≤ b) →
      fullCount P Finset.univ ≤ capacity q n b) ∧
    (∃ P : FullProtocol q n, (∀ x, (fullRun P x).length ≤ b) ∧
      fullCount P Finset.univ = capacity q n b) := by
  let a : Word q n := fun _ => 0
  constructor
  · intro P h
    have hh := full_capacity_bound P a (k := 0) (Nat.zero_le n) (fun x _ => h x)
    simpa only [cylinder_zero,Nat.sub_zero] using hh
  · refine ⟨optimalFull a b, fun x => optimalFull_budget a x b, ?_⟩
    have hh := optimalFull_card a a (Nat.zero_le n) (self_mem_cylinder a 0) b
    simpa only [cylinder_zero,Nat.sub_zero] using hh

theorem full_adaptive_recovery (q n b : ℕ) :
    (∃ P : FullProtocol q n, (∀ x, (fullRun P x).length ≤ b) ∧
      Function.Injective (fullRun P)) ↔ q = 0 ∨ n ≤ b := by
  classical
  constructor
  · rintro ⟨P,hb,hi⟩
    by_cases h0 : q = 0
    · exact Or.inl h0
    apply Or.inr
    by_contra! h
    have hh := (full_adaptive_optimum q n b).1 P hb
    have he : fullCount P Finset.univ = (q+1)^n := by
      rw [fullCount,Finset.card_image_of_injective _ hi,Finset.card_univ]
      simp
    rw [he] at hh
    exact (not_le_of_gt (capacity_lt_full (Nat.pos_of_ne_zero h0) h)) hh
  · rintro (rfl | hn)
    · refine ⟨.stop, fun _ => Nat.zero_le _, fun x y _ => ?_⟩
      funext i; apply Fin.ext; have h₁ := (x i).isLt; have h₂ := (y i).isLt; omega
    obtain ⟨P,hb,hc⟩ := (full_adaptive_optimum q n b).2
    rw [capacity_full q n b hn] at hc
    refine ⟨P,hb,?_⟩
    have he : (Finset.univ.image (fullRun P)).card = (Finset.univ : Finset (Word q n)).card := by
      rw [Finset.card_univ]
      simpa [fullCount] using hc
    exact fun x y h => (Finset.card_image_iff.mp he) (Finset.mem_univ x) (Finset.mem_univ y) h

def jointCount (S : Finset (Word q n)) : ℕ :=
  (Finset.univ.image (fullTable S)).card

private def takePrefix (d : ℕ) (h : d ≤ n) (w : Word q n) : Word q d :=
  fun i => w (Fin.castLE h i)

def covered (S : Finset (Word q n)) (d : Fin n) : Finset (Word q d.val) :=
  S.image (takePrefix d.val d.isLt.le)

private theorem tableFiber (S : Finset (Word q n)) (x y : Word q n) :
    fullTable S x = fullTable S y ↔
    ∀ (a : Fin n), (∃ f ∈ S, ∀ i < a, x i = f i) → x a = y a := by
  constructor
  · intro h a ⟨f,hf,hxf⟩
    have ht := congrFun h ⟨f,hf⟩
    change frontierProjection f x = frontierProjection f y at ht
    cases e : frontierProjection f x with
    | inr z =>
      cases z
      exact congrFun (((projection_focus_iff f x).mp e).trans
        ((projection_focus_iff f y).mp (ht.symm.trans e)).symm) a
    | inl p =>
      rcases p with ⟨d,c,hc⟩
      obtain ⟨hx, hpx⟩ := (projection_peripheral_iff f x d c hc).mp e
      obtain ⟨hy, hpy⟩ := (projection_peripheral_iff f y d c hc).mp (ht.symm.trans e)
      rcases lt_trichotomy a d with ha | ha | ha
      · exact (hpx a ha).trans (hpy a ha).symm
      · subst a; exact hx.trans hy.symm
      · exact False.elim (hc (hx.symm.trans (hxf _ ha)))
  · intro h
    funext f
    change frontierProjection f.val x = frontierProjection f.val y
    cases e : frontierProjection f.val x with
    | inr z =>
      cases z
      have hx := (projection_focus_iff f.val x).mp e
      have he : x = y := funext fun a => h a ⟨f.val,f.property,fun i _ => congrFun hx i⟩
      exact e.symm.trans (congrArg (frontierProjection f.val) he)
    | inl p =>
      rcases p with ⟨d,c,hc⟩
      obtain ⟨_, hp⟩ := (projection_peripheral_iff f.val x d c hc).mp e
      symm
      apply projection_stays hc e
      intro i hi
      exact (h i ⟨f.val,f.property,fun j hj => hp j (lt_of_lt_of_le hj hi)⟩).symm

private theorem headClass_iff {a : Fin (q+1)} {w : Word q (n+1)} :
    Fin.cons a (Fin.tail w) = w ↔ w 0 = a := by
  constructor
  · intro h
    simpa using (congrFun h 0).symm
  · intro h
    rw [← h,Fin.cons_self_tail]

private def tailQueries (S : Finset (Word q (n+1))) (a : Fin (q+1)) : Finset (Word q n) :=
  (S.filter fun f => f 0 = a).image Fin.tail

private theorem on_head_eq (S : Finset (Word q (n+1))) (a : Fin (q+1)) (x y : Word q n) :
    fullTable S (Fin.cons a x) = fullTable S (Fin.cons a y) ↔
      fullTable (tailQueries S a) x = fullTable (tailQueries S a) y := by
  rw [tableFiber,tableFiber]
  constructor
  · intro h i ⟨f,hf,hi⟩
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hw,ha⟩ := Finset.mem_filter.mp hw
    apply h i.succ
    refine ⟨w,hw,fun j hj => ?_⟩
    refine Fin.cases (by simpa using ha.symm) (fun k hk => ?_) j hj
    simpa only [Fin.cons_succ, Fin.tail] using hi k (Fin.succ_lt_succ_iff.mp hk)
  · intro h i
    refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i
    obtain ⟨f,hf,hpre⟩ := hj
    have ha : f 0 = a := by simpa using (hpre 0 (Fin.succ_pos j)).symm
    exact h j ⟨Fin.tail f,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf,ha⟩),
      fun k hk => hpre k.succ (Fin.succ_lt_succ_iff.mpr hk)⟩

private theorem jointCount_split (S : Finset (Word q (n+1))) (hs : S.Nonempty) :
    jointCount S = ∑ a : Fin (q+1), jointCount (tailQueries S a) := by
  classical
  let part (a : Fin (q+1)) :=
    (Finset.univ : Finset (Word q n)).image (fun x => fullTable S (Fin.cons a x))
  have he : Finset.univ.image (fullTable S) = Finset.univ.biUnion part := by
    ext t
    simp only [Finset.mem_image,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w 0,Finset.mem_image.mpr ⟨Fin.tail w,Finset.mem_univ _,by rw [Fin.cons_self_tail]⟩⟩
    · rintro ⟨a,h⟩
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨Fin.cons a x,rfl⟩
  have hdis : (↑(Finset.univ : Finset (Fin (q+1))) : Set (Fin (q+1))).PairwiseDisjoint part := by
    intro a _ b _ h
    apply Finset.disjoint_left.mpr
    intro t ha hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hb
    have hz := (tableFiber S (Fin.cons a x) (Fin.cons b y)).mp hy.symm 0
      ⟨hs.choose,hs.choose_spec,fun i hi => (not_lt_of_ge (Fin.zero_le i) hi).elim⟩
    exact h (by simpa using hz)
  rw [jointCount, he, Finset.card_biUnion hdis]
  apply Finset.sum_congr rfl
  intro a _
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn
      (f := fun t : (f : S) → Frontier f.val =>
        fullTable (tailQueries S a) (Classical.epsilon (fun x : Word q n =>
          fullTable S (Fin.cons a x) = t)))
    · intro t ht
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro t ht v hv hh
      have representative_eq (z : (f : S) → Frontier f.val) (hz : z ∈ part a) :
          fullTable S (Fin.cons a (Classical.epsilon (fun x : Word q n =>
            fullTable S (Fin.cons a x) = z))) = z := by
        obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hz
        exact Classical.epsilon_spec (p := fun w : Word q n => fullTable S (Fin.cons a w) = z) ⟨x,hx⟩
      exact (representative_eq t ht).symm.trans (((on_head_eq S a _ _).mpr hh).trans (representative_eq v hv))
  · apply Finset.card_le_card_of_injOn
      (f := fun t : (f : tailQueries S a) → Frontier f.val =>
        fullTable S (Fin.cons a (Classical.epsilon (fun x : Word q n =>
          fullTable (tailQueries S a) x = t))))
    · intro t ht
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro t ht v hv hh
      have representative_eq (z : (f : tailQueries S a) → Frontier f.val)
          (hz : z ∈ Finset.univ.image (fullTable (tailQueries S a))) :
          fullTable (tailQueries S a) (Classical.epsilon (fun x : Word q n =>
            fullTable (tailQueries S a) x = z)) = z := by
        obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hz
        exact Classical.epsilon_spec (p := fun w : Word q n => fullTable (tailQueries S a) w = z) ⟨x,hx⟩
      exact (representative_eq t ht).symm.trans (((on_head_eq S a _ _).mp hh).trans (representative_eq v hv))


private theorem jointCount_empty : jointCount (∅ : Finset (Word q n)) = 1 := by
  have he : Finset.univ.image (fullTable (∅ : Finset (Word q n))) =
      {fullTable ∅ (fun _ => 0)} := by
    ext t
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨x,rfl⟩
      funext f
      exact False.elim (Finset.notMem_empty _ f.property)
    · intro ht
      exact ⟨_,ht.symm⟩
  simp [jointCount,he]

private theorem jointCount_zero (S : Finset (Word q 0)) : jointCount S = 1 := by
  simp [jointCount]

private theorem covered_zero (S : Finset (Word q (n+1))) (hs : S.Nonempty) :
    (covered S 0).card = 1 := by
  let p : Word q 0 := fun i => i.elim0
  have hp : covered S 0 = {p} := by
    ext x
    have he : x = p := funext (fun i => i.elim0)
    subst x
    exact ⟨fun _ => Finset.mem_singleton_self _,fun _ => Finset.mem_image.mpr
      ⟨hs.choose,hs.choose_spec,funext (fun i : Fin 0 => i.elim0)⟩⟩
  exact (congrArg Finset.card hp).trans (Finset.card_singleton p)

private theorem covered_succ_sum (S : Finset (Word q (n+1))) (d : Fin n) :
    (covered S d.succ).card = ∑ a : Fin (q+1), (covered (tailQueries S a) d).card := by
  classical
  let part (a : Fin (q+1)) : Finset (Word q (d.val+1)) :=
    (covered (tailQueries S a) d).image (Fin.cons a)
  have he : covered S d.succ = Finset.univ.biUnion part := by
    ext w
    simp only [covered,Finset.mem_image,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨f,hf,rfl⟩
      refine ⟨f 0,Finset.mem_image.mpr ⟨takePrefix d.val d.isLt.le (Fin.tail f),
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf,rfl⟩)),?_⟩⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    · rintro ⟨a,hw⟩
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hf,ha⟩ := Finset.mem_filter.mp hf
      refine ⟨f,hf,funext (fun i => ?_)⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha
      · rfl
  have hd : (↑(Finset.univ : Finset (Fin (q+1))) : Set (Fin (q+1))).PairwiseDisjoint part := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro w ha hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,h⟩ := Finset.mem_image.mp hb
    exact hab ((congrFun h 0).symm)
  rw [he,Finset.card_biUnion hd]
  exact Finset.sum_congr rfl (fun a _ =>
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Fin.tail h))

private theorem covered_empty (d : Fin n) : covered (∅ : Finset (Word q n)) d = ∅ := by simp [covered]

theorem joint_count (S : Finset (Word q n)) :
    jointCount S = 1 + q * ∑ d : Fin n, (covered S d).card := by
  induction n with
  | zero => simp [jointCount_zero]
  | succ n ih =>
    by_cases hs : S.Nonempty
    · rw [jointCount_split S hs, Fin.sum_univ_succ (fun d => (covered S d).card), covered_zero S hs]
      simp only [ih,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [covered_succ_sum]
      ring
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [jointCount_empty,covered_empty]

private theorem covered_card (S : Finset (Word q n)) (d : Fin n) :
    (covered S d).card ≤ min S.card ((q+1)^d.val) := by
  apply le_min Finset.card_image_le
  have h := Finset.card_le_card (Finset.subset_univ (covered S d))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact h

private def orderedWord (z : Fin ((q+1)^n)) : Word q n := finFunctionFinEquiv.symm z


private theorem orderedWord_prefix_val (d : ℕ) (hd : d ≤ n) (z : Fin ((q+1)^n)) :
    finFunctionFinEquiv (takePrefix d hd (orderedWord (q := q) z)) =
      (⟨z.val % (q+1)^d, Nat.mod_lt _ (pow_pos (Nat.succ_pos _) _)⟩ : Fin ((q+1)^d)) := by
  apply finFunctionFinEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  apply Fin.ext
  change z.val / (q+1)^i.val % (q+1) = z.val % (q+1)^d / (q+1)^i.val % (q+1)
  have hdi : i.val+1 ≤ d := i.isLt
  have hf : (q+1)^i.val * (q+1) ∣ (q+1)^d := by
    rw [← pow_succ]
    exact pow_dvd_pow _ hdi
  rw [← Nat.mod_mul_right_div_self z.val ((q+1)^i.val) (q+1),
    ← Nat.mod_mul_right_div_self (z.val % (q+1)^d) ((q+1)^i.val) (q+1),
    Nat.mod_mod_of_dvd _ hf]

private def initialQueries (q n b : ℕ) : Finset (Word q n) :=
  (Finset.univ : Finset (Fin ((q+1)^n))).filter (fun i => i.val < b)
    |>.map finFunctionFinEquiv.symm.toEmbedding

private theorem initial_card (q n b : ℕ) :
    (initialQueries q n b).card = min b ((q+1)^n) := by
  rw [initialQueries,Finset.card_map]
  have he : ((Finset.univ : Finset (Fin ((q+1)^n))).filter (fun i => i.val < b)).image Fin.val =
      Finset.range (min b ((q+1)^n)) := by
    ext k
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range,lt_min_iff]
    exact ⟨fun ⟨i,hi,he⟩ => ⟨he ▸ hi,he ▸ i.isLt⟩,fun ⟨h,h'⟩ => ⟨⟨k,h'⟩,h,rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective,he,Finset.card_range]

private theorem initial_covered (q n b : ℕ) (d : Fin n) :
    (covered (initialQueries q n b) d).card = min b ((q+1)^d.val) := by
  have hpow : (q+1)^d.val ≤ (q+1)^n :=
    Nat.pow_le_pow_right (Nat.succ_pos _) d.isLt.le
  apply le_antisymm
  · have h := covered_card (initialQueries q n b) d
    rw [initial_card,min_assoc,min_eq_right hpow] at h
    exact h
  · let v (i : Fin (min b ((q+1)^d.val))) : Word q d.val :=
      orderedWord (q := q) (Fin.castLE (min_le_right _ _) i)
    have hv : Function.Injective v :=
      finFunctionFinEquiv.symm.injective.comp (Fin.castLE_injective _)
    have sub : Finset.univ.image v ⊆ covered (initialQueries q n b) d := by
      intro w hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      let j : Fin ((q+1)^n) := Fin.castLE ((min_le_right b _).trans hpow) i
      refine Finset.mem_image.mpr ⟨orderedWord (q := q) j, ?_, ?_⟩
      · rw [initialQueries,Finset.mem_map]
        exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt.trans_le (min_le_left _ _)⟩, rfl⟩
      · apply finFunctionFinEquiv.injective
        rw [orderedWord_prefix_val]
        apply Fin.ext
        have hj : j.val < (q+1)^d.val := i.isLt.trans_le (min_le_right _ _)
        change j.val % (q+1)^d.val = (finFunctionFinEquiv (v i)).val
        rw [Nat.mod_eq_of_lt hj]
        simp [v,orderedWord,j]
    have hc := Finset.card_le_card sub
    rwa [Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_fin] at hc

theorem full_fixed_optimum (q n b : ℕ) :
    (∀ S : Finset (Word q n), S.card ≤ b → jointCount S ≤
      1 + q * ∑ d : Fin n, min b ((q+1)^d.val)) ∧
    (∃ S : Finset (Word q n), S.card ≤ b ∧ jointCount S =
      1 + q * ∑ d : Fin n, min b ((q+1)^d.val)) := by
  constructor
  · intro S h
    rw [joint_count]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    exact Finset.sum_le_sum fun d _ => (covered_card S d).trans
      (min_le_min h le_rfl)
  · refine ⟨initialQueries q n b, ?_, ?_⟩
    · rw [initial_card]
      exact min_le_left _ _
    · simp only [joint_count, initial_covered]

end D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryCounting
