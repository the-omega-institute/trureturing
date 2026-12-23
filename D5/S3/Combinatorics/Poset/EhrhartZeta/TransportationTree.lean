/- GID: D5/S3/Combinatorics/Poset/EhrhartZeta/TransportationTree
   generality: G
   mirror-B: none(waiver:explained-by-matrix-duality-blueprint)
   mirror-E: none(waiver:symbolic-finite-preorder-transportation-proof)
   anchors: []
   utility: none
   digest: Lexicographic integer transportation minima and their supporting trees. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Order.PiLex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical

namespace MatrixTransportation

variable {L R : Type*} {r : L → R → Prop}

/-- An indexed edge is an allowed ordered pair, from the left side to the right side. -/
abbrev Edge (r : L → R → Prop) := {p : L × R // r p.1 p.2}

noncomputable instance [Fintype L] [Fintype R] : Fintype (Edge r) :=
  Fintype.ofFinite _

abbrev Flow (r : L → R → Prop) := Edge r → ℤ

def Edge.left (e : Edge r) : L ⊕ R := .inl e.val.1

def Edge.right (e : Edge r) : L ⊕ R := .inr e.val.2

def Edge.key (e : Edge r) : Sym2 (L ⊕ R) := s(e.left, e.right)

theorem Edge.key_injective : Function.Injective (Edge.key (r := r)) := by
  intro e d h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Subtype.ext (Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2))
  · exact (Sum.inl_ne_inr h.1).elim

/-- The graph of a subset of the allowed edges, on the full vertex type. -/
def graph (P : Edge r → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl u, .inr v => ∃ h : r u v, P ⟨(u, v), h⟩
    | .inr v, .inl u => ∃ h : r u v, P ⟨(u, v), h⟩
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> simp_all⟩
  loopless := ⟨by intro a; cases a <;> exact not_false⟩

@[simp] theorem graph_adj_edge (P : Edge r → Prop) (e : Edge r) :
    (graph P).Adj e.left e.right ↔ P e := by
  rcases e with ⟨⟨u, v⟩, h⟩
  change (∃ hr : r u v, P ⟨(u, v), hr⟩) ↔ P ⟨(u, v), h⟩
  exact ⟨fun ⟨_, hP⟩ => hP, fun hP => ⟨h, hP⟩⟩

theorem graph_mono {P Q : Edge r → Prop} (h : ∀ e, P e → Q e) :
    graph P ≤ graph Q := by
  rintro (u | v) (u' | v') hAdj
  · exact False.elim hAdj
  · obtain ⟨hr, hP⟩ := hAdj
    exact ⟨hr, h _ hP⟩
  · obtain ⟨hr, hP⟩ := hAdj
    exact ⟨hr, h _ hP⟩
  · exact False.elim hAdj

def support (f : Flow r) : SimpleGraph (L ⊕ R) := graph fun e => 0 < f e

@[simp] theorem support_adj_edge (f : Flow r) (e : Edge r) :
    (support f).Adj e.left e.right ↔ 0 < f e :=
  graph_adj_edge _ _

noncomputable def indicator (a b : L ⊕ R) : ℤ := if a = b then 1 else 0

noncomputable def incidence (a : L ⊕ R) (e : Edge r) : ℤ :=
  indicator a e.left - indicator a e.right

variable [Fintype L] [Fintype R]

/-- Signed margin, positive on the left and negative on the right. -/
noncomputable def balance (f : Flow r) (a : L ⊕ R) : ℤ :=
  ∑ e, incidence a e * f e

noncomputable def row (f : Flow r) (u : L) : ℤ := balance f (.inl u)

noncomputable def col (f : Flow r) (v : R) : ℤ := -balance f (.inr v)

theorem row_eq_sum (f : Flow r) (u : L) :
    row f u = ∑ e, if u = e.val.1 then f e else 0 := by
  unfold row balance
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : u = e.val.1 <;> simp [incidence, indicator, Edge.left, Edge.right, h]

theorem col_eq_sum (f : Flow r) (v : R) :
    col f v = ∑ e, if v = e.val.2 then f e else 0 := by
  unfold col balance
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : v = e.val.2 <;> simp [incidence, indicator, Edge.left, Edge.right, h]

def Feasible (a : L → ℤ) (b : R → ℤ) (f : Flow r) : Prop :=
  (∀ e, 0 ≤ f e) ∧ (∀ u, row f u = a u) ∧ (∀ v, col f v = b v)

abbrev LexLT [LinearOrder (Edge r)] (f g : Flow r) : Prop := toLex f < toLex g

def IsMinimum [LinearOrder (Edge r)] (a : L → ℤ) (b : R → ℤ) (f : Flow r) : Prop :=
  Feasible a b f ∧ ∀ g, Feasible a b g → ¬ LexLT g f

theorem IsMinimum.unique [LinearOrder (Edge r)] {a : L → ℤ} {b : R → ℤ} {f g : Flow r}
    (hf : IsMinimum a b f) (hg : IsMinimum a b g) : f = g :=
  toLex.injective (le_antisymm (le_of_not_gt (hf.2 g hg.1)) (le_of_not_gt (hg.2 f hf.1)))

theorem balance_add (f g : Flow r) (a : L ⊕ R) :
    balance (f + g) a = balance f a + balance g a := by
  simp [balance, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem balance_smul (k : ℤ) (f : Flow r) (a : L ⊕ R) :
    balance (k • f) a = k * balance f a := by
  simp [balance, Finset.mul_sum, mul_left_comm]

theorem balance_sub (f g : Flow r) (a : L ⊕ R) :
    balance (f - g) a = balance f a - balance g a := by
  simp [balance, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem exists_minimum [LinearOrder (Edge r)] {a : L → ℤ} {b : R → ℤ}
    (h : ∃ f, Feasible (r := r) a b f) : ∃ f, IsMinimum (r := r) a b f := by
  have bound (f : Flow r) (hf : Feasible a b f) (e : Edge r) :
      f e ≤ a e.val.1 := by
    rw [← hf.2.1 e.val.1, row_eq_sum]
    simpa using (Finset.single_le_sum
      (f := fun d : Edge r => if e.val.1 = d.val.1 then f d else 0)
      (fun d _ => by split <;> simp [hf.1])
      (Finset.mem_univ e))
  let boxes := Fintype.piFinset fun e : Edge r => Finset.Icc 0 (a e.val.1)
  let flows := (boxes.filter (Feasible a b)).map
    (show (Flow r) ↪ Lex (Flow r) from toLex.toEmbedding)
  have mem (f : Flow r) : toLex f ∈ flows ↔ Feasible a b f := by
    constructor
    · intro hf
      obtain ⟨g, hg, hgf⟩ := Finset.mem_map.mp hf
      have : g = f := toLex.injective hgf
      exact this ▸ (Finset.mem_filter.mp hg).2
    · intro hf
      refine Finset.mem_map.mpr ⟨f, Finset.mem_filter.mpr ⟨?_, hf⟩, rfl⟩
      exact Fintype.mem_piFinset.mpr fun e => Finset.mem_Icc.mpr ⟨hf.1 e, bound f hf e⟩
  obtain ⟨f₀, hf₀⟩ := h
  have hne : flows.Nonempty := ⟨toLex f₀, (mem f₀).mpr hf₀⟩
  refine ⟨ofLex (flows.min' hne), (mem _).mp (Finset.min'_mem _ hne), ?_⟩
  intro g hg hlt
  exact not_lt_of_ge (Finset.min'_le _ _ ((mem g).mpr hg)) hlt

/-- The unit signed flow on a single oriented step of a walk. -/
private noncomputable def step (a b : L ⊕ R) (e : Edge r) : ℤ :=
  if a = e.left ∧ b = e.right then 1
  else if a = e.right ∧ b = e.left then -1
  else 0

omit [Fintype L] [Fintype R] in
private theorem step_ne_zero_iff (a b : L ⊕ R) (e : Edge r) :
    step a b e ≠ 0 ↔ e.key = s(a, b) := by
  rw [Edge.key, Sym2.eq_iff]
  have aux : (e.left = a ∧ e.right = b ∨ e.left = b ∧ e.right = a) ↔
      (a = e.left ∧ b = e.right ∨ a = e.right ∧ b = e.left) := by
    constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨h₂.symm, h₁.symm⟩
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨h₂.symm, h₁.symm⟩
  rw [aux]
  by_cases h : a = e.left ∧ b = e.right
  · simp [step, h]
  · by_cases h' : a = e.right ∧ b = e.left
    · rw [step, ite_eq_right h, ite_eq_left h']
      exact iff_of_true (by decide) (Or.inr h')
    · rw [step, ite_eq_right h, ite_eq_right h']
      exact iff_of_false (not_not_intro rfl) (not_or.mpr ⟨h, h'⟩)

omit [Fintype L] [Fintype R] in
private theorem step_bounds (a b : L ⊕ R) (e : Edge r) :
    -1 ≤ step a b e ∧ step a b e ≤ 1 := by
  unfold step
  split
  · decide
  · split <;> decide

private theorem balance_step {a b : L ⊕ R} (h : (graph fun _ : Edge r => True).Adj a b)
    (v : L ⊕ R) : balance (step (r := r) a b) v = indicator v a - indicator v b := by
  have oneTerm (e : Edge r) (he : e.key = s(a, b)) :
      balance (step (r := r) a b) v = incidence v e * step a b e := by
    unfold balance
    refine Finset.sum_eq_single e (fun d _ hd => ?_) (by simp)
    have hz : step a b d = 0 := by
      by_contra hne
      exact hd (Edge.key_injective (((step_ne_zero_iff _ _ _).mp hne).trans he.symm))
    simp [hz]
  rcases a with u | v'
  · rcases b with u' | v'
    · exact False.elim h
    · obtain ⟨hr, _⟩ := h
      rw [oneTerm ⟨(u, v'), hr⟩ rfl]
      simp [incidence, step, Edge.left, Edge.right]
  · rcases b with u | w
    · obtain ⟨hr, _⟩ := h
      rw [oneTerm ⟨(u, v'), hr⟩ (by simp [Edge.key, Edge.left, Edge.right, Sym2.eq_swap])]
      simp [incidence, step, Edge.left, Edge.right, neg_sub]
    · exact False.elim h

/-- The signed edge vector of a walk. Left-to-right traversal contributes one. -/
noncomputable def walkFlow {G : SimpleGraph (L ⊕ R)} {a b : L ⊕ R} :
    G.Walk a b → Flow r
  | .nil => 0
  | @SimpleGraph.Walk.cons _ _ u v _ _ p => step u v + walkFlow p

theorem balance_walkFlow {G : SimpleGraph (L ⊕ R)}
    (hG : G ≤ graph fun _ : Edge r => True) {a b : L ⊕ R} (p : G.Walk a b)
    (v : L ⊕ R) : balance (walkFlow (r := r) p) v = indicator v a - indicator v b := by
  induction p with
  | nil => simp [walkFlow, balance]
  | cons h p ih =>
    rw [walkFlow, balance_add, balance_step (hG h), ih]
    omega

omit [Fintype L] [Fintype R] in
theorem walkFlow_eq_zero_of_notMem {G : SimpleGraph (L ⊕ R)} {a b : L ⊕ R}
    (p : G.Walk a b) (e : Edge r) (he : e.key ∉ p.edges) : walkFlow p e = 0 := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at he
    simp [walkFlow, ih he.2, not_not.mp ((step_ne_zero_iff u v e).not.mpr he.1)]

omit [Fintype L] [Fintype R] in
theorem walkFlow_bounds {G : SimpleGraph (L ⊕ R)} {a b : L ⊕ R}
    (p : G.Walk a b) (hp : p.IsTrail) (e : Edge r) :
    -1 ≤ walkFlow p e ∧ walkFlow p e ≤ 1 := by
  induction p with
  | nil => change -1 ≤ (0 : ℤ) ∧ 0 ≤ (1 : ℤ); decide
  | @cons u v w h p ih =>
    have hnd := List.nodup_cons.mp hp.edges_nodup
    by_cases he : e.key = s(u, v)
    · have hz := walkFlow_eq_zero_of_notMem p e (he ▸ hnd.1)
      simpa [walkFlow, hz] using step_bounds u v e
    · have hz := not_not.mp ((step_ne_zero_iff u v e).not.mpr he)
      simpa [walkFlow, hz] using ih ⟨hnd.2⟩

omit [Fintype L] [Fintype R] in
theorem walkFlow_ne_zero_of_mem {G : SimpleGraph (L ⊕ R)} {a b : L ⊕ R}
    (p : G.Walk a b) (hp : p.IsTrail) (e : Edge r) (he : e.key ∈ p.edges) :
    walkFlow p e ≠ 0 := by
  induction p with
  | nil => simp at he
  | @cons u v w h p ih =>
    have hnd := List.nodup_cons.mp hp.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · have hz := walkFlow_eq_zero_of_notMem p e (he ▸ hnd.1)
      simpa [walkFlow, hz] using (step_ne_zero_iff u v e).mpr he
    · have hne : e.key ≠ s(u, v) := fun hEq => hnd.1 (show s(u, v) ∈ p.edges by rwa [← hEq])
      have hz := not_not.mp ((step_ne_zero_iff u v e).not.mpr hne)
      simpa [walkFlow, hz] using ih ⟨hnd.2⟩ he

omit [Fintype L] [Fintype R] in
theorem exists_edge_of_mem_edgeSet {P : Edge r → Prop} {s : Sym2 (L ⊕ R)}
    (hs : s ∈ (graph P).edgeSet) : ∃ e, e.key = s ∧ P e := by
  induction s using Sym2.ind with
  | h a b =>
    have hab := (SimpleGraph.mem_edgeSet _).mp hs
    rcases a with u | v
    · rcases b with u' | v
      · exact False.elim hab
      · obtain ⟨hr, hP⟩ := hab
        exact ⟨⟨(u, v), hr⟩, rfl, hP⟩
    · rcases b with u | w
      · obtain ⟨hr, hP⟩ := hab
        exact ⟨⟨(u, v), hr⟩, Sym2.eq_swap, hP⟩
      · exact False.elim hab

theorem minimum_acyclic [LinearOrder (Edge r)] {a : L → ℤ} {b : R → ℤ} {f : Flow r}
    (hf : IsMinimum a b f) : (support f).IsAcyclic := by
  intro v p hp
  let δ : Flow r := walkFlow p
  have hδ (e : Edge r) : -1 ≤ δ e ∧ δ e ≤ 1 :=
    walkFlow_bounds p hp.isCircuit.isTrail e
  have hzero (e : Edge r) (he : δ e ≠ 0) : 0 < f e := by
    have hm : e.key ∈ p.edges := by
      by_contra hnot
      exact he (walkFlow_eq_zero_of_notMem p e hnot)
    exact (support_adj_edge f e).mp ((SimpleGraph.mem_edgeSet _).mp (p.edges_subset_edgeSet hm))
  have hnz : {e | δ e ≠ 0}.Nonempty := by
    obtain ⟨s, hs⟩ := p.edges.exists_mem_of_ne_nil (by simp [hp.not_nil])
    obtain ⟨e, he, _⟩ := exists_edge_of_mem_edgeSet (p.edges_subset_edgeSet hs)
    exact ⟨e, walkFlow_ne_zero_of_mem p hp.isCircuit.isTrail e (he.symm ▸ hs)⟩
  obtain ⟨e, he : δ e ≠ 0, hfirst⟩ := (wellFounded_lt (α := Edge r)).has_min _ hnz
  let k : ℤ := if δ e < 0 then 1 else -1
  let g : Flow r := f + k • δ
  have hbetter : LexLT g f := by
    refine ⟨e, fun d hd => ?_, ?_⟩
    · have hz : δ d = 0 := by
        by_contra hd'
        exact hfirst d hd' hd
      simp [g, hz]
    · change f e + k * δ e < f e
      unfold k
      split <;> simp <;> omega
  have hbalance (u : L ⊕ R) : balance g u = balance f u := by
    have h : balance δ u = 0 := by
      simpa only [sub_self] using
        balance_walkFlow (r := r) (G := support f) (graph_mono fun _ _ => trivial) p u
    change balance (f + k • δ) u = balance f u
    rw [balance_add, balance_smul, h, mul_zero, add_zero]
  refine hf.2 g ⟨fun d => ?_, fun u => ?_, fun w => ?_⟩ hbetter
  · change 0 ≤ f d + k * δ d
    by_cases hd : δ d = 0
    · simpa [hd] using hf.1.1 d
    · have hpos := hzero d hd
      have hb := hδ d
      unfold k
      split <;> simp <;> omega
  · exact (hbalance (.inl u)).trans (hf.1.2.1 u)
  · exact (congrArg Neg.neg (hbalance (.inr w))).trans (hf.1.2.2 w)

/-- The excess of the row margins over the column margins across a bipartite cut. -/
theorem cut_balance (f : Flow r) (U : Finset L) (V : Finset R) :
    (∑ u ∈ U, row f u) - (∑ v ∈ V, col f v) =
      ∑ e, ((if e.val.1 ∈ U then 1 else 0) - (if e.val.2 ∈ V then 1 else 0)) * f e := by
  simp only [row_eq_sum, col_eq_sum, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := U), Finset.sum_comm (s := V)]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_ite_eq']
    split <;> simp
  · apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_ite_eq']
    split <;> simp

private theorem exists_pos_of_sum_pos {I : Type*} [Fintype I] {w : I → ℤ}
    (h : 0 < ∑ i, w i) : ∃ i, 0 < w i := by
  by_contra! hle
  exact (not_le_of_gt h) (Finset.sum_nonpos fun i _ => hle i)

private theorem left_reaches_right {f : Flow r} {u : L} (h : 0 < row f u) :
    ∃ v : R, (support f).Adj (.inl u) (.inr v) := by
  rw [row_eq_sum] at h
  obtain ⟨e, he⟩ := exists_pos_of_sum_pos h
  by_cases hu : u = e.val.1
  · have hp : 0 < f e := by simpa [hu] using he
    exact ⟨e.val.2, hu.symm ▸ (support_adj_edge f e).mpr hp⟩
  · simp [hu] at he

/-- Residue connectivity when every non-root row is a multiple of the scale.
The root row need only be positive. The scale may equal the number of columns. -/
theorem connected_of_perturbed {a : L → ℤ} {x : R → ℤ} {M : ℤ}
    {f : Flow r} (hf : Feasible a (fun v => M * x v + 1) f)
    (root : L) (hM : (Fintype.card R : ℤ) ≤ M)
    (ha : ∀ u, 0 < a u)
    (hdiv : ∀ u, u ≠ root → M ∣ a u) : (support f).Connected := by
  let G := support f
  let U := Finset.univ.filter fun u : L => ¬ G.Reachable (.inl root) (.inl u)
  let V := Finset.univ.filter fun v : R => ¬ G.Reachable (.inl root) (.inr v)
  have hU (u : L) : u ∈ U ↔ ¬ G.Reachable (.inl root) (.inl u) := by simp [U]
  have hV (v : R) : v ∈ V ↔ ¬ G.Reachable (.inl root) (.inr v) := by simp [V]
  obtain ⟨w, hw⟩ := left_reaches_right ((hf.2.1 root).symm ▸ ha root)
  have hwV : w ∉ V := fun hw' => (hV w).mp hw' hw.reachable
  have hcut : (∑ u ∈ U, row f u) = ∑ v ∈ V, col f v := by
    apply sub_eq_zero.mp
    rw [cut_balance]
    apply Finset.sum_eq_zero
    intro e _
    rcases (hf.1 e).eq_or_lt with hzero | hpos
    · simp [← hzero]
    · have he : G.Adj e.left e.right := (support_adj_edge f e).mpr hpos
      have hreach : G.Reachable (.inl root) e.left ↔ G.Reachable (.inl root) e.right :=
        ⟨fun h => h.trans he.reachable, fun h => h.trans he.symm.reachable⟩
      have hmem : e.val.1 ∈ U ↔ e.val.2 ∈ V :=
        (hU _).trans (hreach.not.trans (hV _).symm)
      rw [if_congr hmem rfl rfl, sub_self, zero_mul]
  have hrow : M ∣ ∑ u ∈ U, row f u := by
    apply Finset.dvd_sum
    intro u hu
    rw [hf.2.1]
    apply hdiv u
    intro heq
    subst u
    exact (hU root).mp hu SimpleGraph.Reachable.rfl
  have hcol : (∑ v ∈ V, col f v) = M * (∑ v ∈ V, x v) + V.card := by
    simp [hf.2.2, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hcut, hcol] at hrow
  have hcardDvd : M ∣ (V.card : ℤ) :=
    (Int.dvd_add_right (dvd_mul_right M _)).mp hrow
  have hcardLt : (V.card : ℤ) < M := by
    have hlt : V.card < Fintype.card R := by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => hwV (h ▸ Finset.mem_univ w)⟩
    exact (Int.ofNat_lt.mpr hlt).trans_le hM
  have hVempty : ¬V.Nonempty := by
    intro hne
    have hposNat := Finset.card_pos.mpr hne
    have hpos : (0 : ℤ) < V.card := by omega
    exact (not_le_of_gt hcardLt) (Int.le_of_dvd hpos hcardDvd)
  have reachRight (v : R) : G.Reachable (.inl root) (.inr v) := by
    by_contra hn
    exact hVempty ⟨v, (hV v).mpr hn⟩
  have reachAll (v : L ⊕ R) : G.Reachable (.inl root) v := by
    rcases v with u | v
    · obtain ⟨v, hv⟩ := left_reaches_right ((hf.2.1 u).symm ▸ ha u)
      exact (reachRight v).trans hv.symm.reachable
    · exact reachRight v
  let : Nonempty (L ⊕ R) := ⟨.inl root⟩
  exact ⟨fun u v => (reachAll u).symm.trans (reachAll v)⟩

/-- Every lexicographic minimum for these integral margins has spanning-tree support. -/
theorem minimum_isTree [LinearOrder (Edge r)] {a : L → ℤ} {x : R → ℤ} {M : ℤ}
    {f : Flow r} (hf : IsMinimum a (fun v => M * x v + 1) f)
    (root : L) (hM : (Fintype.card R : ℤ) ≤ M)
    (ha : ∀ u, 0 < a u)
    (hdiv : ∀ u, u ≠ root → M ∣ a u) : (support f).IsTree :=
  ⟨connected_of_perturbed hf.1 root hM ha hdiv, minimum_acyclic hf⟩

/-- The left and right vertices reachable from the left endpoint after deleting an edge. -/
noncomputable def leftCut (G : SimpleGraph (L ⊕ R)) (e : Edge r) : Finset L :=
  Finset.univ.filter fun u => (G.deleteEdges {e.key}).Reachable e.left (.inl u)

noncomputable def rightCut (G : SimpleGraph (L ⊕ R)) (e : Edge r) : Finset R :=
  Finset.univ.filter fun v => (G.deleteEdges {e.key}).Reachable e.left (.inr v)

/-- The flow on a forest edge is exactly the excess on the cut at its left endpoint. -/
theorem forest_edge_eq_cut {P : Edge r → Prop} (hG : (graph P).IsAcyclic)
    {f : Flow r} (hf : ∀ e, ¬ P e → f e = 0) {e : Edge r} (he : P e) :
    f e = (∑ u ∈ leftCut (graph P) e, row f u)
      - (∑ v ∈ rightCut (graph P) e, col f v) := by
  let G := graph P
  let H := G.deleteEdges {e.key}
  let U := leftCut G e
  let V := rightCut G e
  have hU (u : L) : u ∈ U ↔ H.Reachable e.left (.inl u) := by simp [U, H, leftCut]
  have hV (v : R) : v ∈ V ↔ H.Reachable e.left (.inr v) := by simp [V, H, rightCut]
  have hleft : e.val.1 ∈ U := (hU _).mpr SimpleGraph.Reachable.rfl
  have hright : e.val.2 ∉ V := by
    intro h
    have abridge := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG)
      ((graph_adj_edge P e).mpr he)
    exact (SimpleGraph.isBridge_iff.mp abridge) ((hV _).mp h)
  change f e = (∑ u ∈ U, row f u) - ∑ v ∈ V, col f v
  rw [cut_balance, Finset.sum_eq_single e _ (by simp)]
  · simp [hleft, hright]
  · intro d _ hde
    by_cases hd : P d
    · have hadj : H.Adj d.left d.right := SimpleGraph.deleteEdges_adj.mpr
        ⟨(graph_adj_edge P d).mpr hd,
          fun hdkey => hde (Edge.key_injective (Set.mem_singleton_iff.mp hdkey))⟩
      have hreach : H.Reachable e.left d.left ↔ H.Reachable e.left d.right :=
        ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
      have hmem : d.val.1 ∈ U ↔ d.val.2 ∈ V :=
        (hU _).trans (hreach.trans (hV _).symm)
      rw [if_congr hmem rfl rfl, sub_self, zero_mul]
    · simp [hf d hd]

theorem eq_zero_of_forest_balance {P : Edge r → Prop} (hG : (graph P).IsAcyclic)
    {f : Flow r} (hf : ∀ e, ¬ P e → f e = 0) (hb : ∀ v, balance f v = 0) : f = 0 := by
  funext e
  by_cases he : P e
  · rw [forest_edge_eq_cut hG hf he]
    simp [row, col, hb]
  · exact hf e he

/-- Congruent margins imply congruent edge values for flows carried by the same forest. -/
theorem forest_flow_sub_dvd {P : Edge r → Prop} (hG : (graph P).IsAcyclic)
    {f g : Flow r} (hf : ∀ e, ¬ P e → f e = 0) (hg : ∀ e, ¬ P e → g e = 0)
    {M : ℤ} (hr : ∀ u, M ∣ row f u - row g u) (hc : ∀ v, M ∣ col f v - col g v)
    (e : Edge r) : M ∣ f e - g e := by
  by_cases he : P e
  · have hsub (d : Edge r) (hd : ¬ P d) : (f - g) d = 0 := by
      simp [hf d hd, hg d hd]
    change M ∣ (f - g) e
    rw [forest_edge_eq_cut hG hsub he]
    apply dvd_sub
    · exact Finset.dvd_sum fun u _ => by simpa [row, balance_sub] using hr u
    · refine Finset.dvd_sum fun v _ => ?_
      have hcol : col (f - g) v = col f v - col g v := by
        simp only [col, balance_sub]
        omega
      rw [hcol]
      exact hc v
  · simp [hf e he, hg e he]

private noncomputable def returnPath {P : Edge r → Prop} (hT : (graph P).IsTree)
    (e : Edge r) : (graph P).Path e.right e.left :=
  ⟨(hT.connected.exists_isPath e.right e.left).choose,
    (hT.connected.exists_isPath e.right e.left).choose_spec⟩

/-- The vector of the fundamental cycle for an outside edge, oriented positively at that edge. -/
noncomputable def fundamentalCycle {P : Edge r → Prop} (hT : (graph P).IsTree)
    (e : Edge r) : Flow r :=
  step e.left e.right + walkFlow (returnPath hT e).val

theorem fundamentalCycle_balance {P : Edge r → Prop} (hT : (graph P).IsTree)
    (e : Edge r) (v : L ⊕ R) : balance (fundamentalCycle hT e) v = 0 := by
  have he : (graph fun _ : Edge r => True).Adj e.left e.right :=
    (graph_adj_edge _ e).mpr trivial
  unfold fundamentalCycle
  rw [balance_add, balance_step he,
    balance_walkFlow (r := r) (G := graph P) (graph_mono fun _ _ => trivial)]
  omega

omit [Fintype L] [Fintype R] in
theorem fundamentalCycle_at_outside {P : Edge r → Prop} (hT : (graph P).IsTree)
    (e d : Edge r) (hd : ¬ P d) : fundamentalCycle hT e d = if d = e then 1 else 0 := by
  have hn : d.key ∉ (returnPath hT e).val.edges := by
    intro h
    exact hd ((graph_adj_edge P d).mp
      ((SimpleGraph.mem_edgeSet _).mp ((returnPath hT e).val.edges_subset_edgeSet h)))
  rw [fundamentalCycle, Pi.add_apply, walkFlow_eq_zero_of_notMem _ _ hn, add_zero]
  by_cases h : d = e
  · subst d
    simp [step]
  · have hstep : step e.left e.right d = 0 :=
      not_not.mp ((step_ne_zero_iff _ _ _).not.mpr (fun hk => h (Edge.key_injective hk)))
    simp [hstep, h]

omit [Fintype L] [Fintype R] in
theorem fundamentalCycle_bounds {P : Edge r → Prop} (hT : (graph P).IsTree)
    {e : Edge r} (he : ¬ P e) (d : Edge r) :
    -1 ≤ fundamentalCycle hT e d ∧ fundamentalCycle hT e d ≤ 1 := by
  by_cases hd : d = e
  · subst d
    simp [fundamentalCycle_at_outside hT _ _ he]
  · have hstep : step e.left e.right d = 0 :=
      not_not.mp ((step_ne_zero_iff _ _ _).not.mpr (fun hk => hd (Edge.key_injective hk)))
    simpa [fundamentalCycle, hstep] using
      walkFlow_bounds (returnPath hT e).val (returnPath hT e).property.isTrail d

/-- The fundamental-cycle test uses only the tree and the ordering of allowed edges. -/
def PassesCycleTest [LinearOrder (Edge r)] {P : Edge r → Prop} (hT : (graph P).IsTree) : Prop :=
  ∀ e, ¬ P e → LexLT 0 (fundamentalCycle hT e)

private theorem feasible_add_of_balance {a : L → ℤ} {b : R → ℤ} {f δ : Flow r}
    (hf : Feasible a b f) (hδ : ∀ v, balance δ v = 0)
    (hn : ∀ e, 0 ≤ f e + δ e) : Feasible a b (f + δ) := by
  refine ⟨hn, fun u => ?_, fun v => ?_⟩
  · simpa [row, balance_add, hδ] using hf.2.1 u
  · simpa [col, balance_add, hδ] using hf.2.2 v

omit [Fintype L] [Fintype R] in
private theorem lex_pos_add [LinearOrder (Edge r)] {f g : Flow r}
    (hf : LexLT 0 f) (hg : LexLT 0 g) : LexLT 0 (f + g) := by
  obtain ⟨i, hi, hip⟩ := hf
  obtain ⟨j, hj, hjp⟩ := hg
  change ∀ d < i, (0 : ℤ) = f d at hi
  change ∀ d < j, (0 : ℤ) = g d at hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun d hd => ?_, ?_⟩
    · change 0 = f d + g d
      rw [← hi d hd, ← hj d (hd.trans hij)]
      simp
    · change 0 < f i + g i
      simpa [← hj i hij] using hip
  · refine ⟨i, fun d hd => ?_, ?_⟩
    · change 0 = f d + g d
      rw [← hi d hd, ← hj d hd]
      simp
    · exact add_pos hip hjp
  · refine ⟨j, fun d hd => ?_, ?_⟩
    · change 0 = f d + g d
      rw [← hi d (hd.trans hji), ← hj d hd]
      simp
    · change 0 < f j + g j
      simpa [← hi j hji] using hjp

omit [Fintype L] [Fintype R] in
private theorem lex_pos_sum [LinearOrder (Edge r)] {I : Type*} (S : Finset I) (hS : S.Nonempty)
    (z : I → Flow r) (hz : ∀ i ∈ S, LexLT 0 (z i)) : LexLT 0 (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact hS.ne_empty rfl |>.elim
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    have hzi := hz i (Finset.mem_insert_self _ _)
    by_cases hs : S.Nonempty
    · exact lex_pos_add hzi (ih hs (fun j hj => hz j (Finset.mem_insert_of_mem hj)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, add_zero]
      exact hzi

omit [Fintype L] [Fintype R] in
private theorem lex_pos_smul [LinearOrder (Edge r)] {k : ℤ} {δ : Flow r}
    (hk : 0 < k) (h : LexLT 0 δ) : LexLT 0 (k • δ) := by
  obtain ⟨e, he, hpos⟩ := h
  refine ⟨e, fun d hd => ?_, mul_pos hk hpos⟩
  change 0 = k * δ d
  have hz : δ d = 0 := (he d hd).symm
  simp [hz]

theorem balance_sum {I : Type*} (S : Finset I) (z : I → Flow r) (v : L ⊕ R) :
    balance (∑ i ∈ S, z i) v = ∑ i ∈ S, balance (z i) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [balance]
  | @insert i S hi ih => simp [Finset.sum_insert hi, balance_add, ih]

/-- A feasible flow with this positive tree support is lexicographically minimal
exactly when the tree passes the fundamental-cycle test. -/
theorem minimum_iff_cycleTest [LinearOrder (Edge r)] {P : Edge r → Prop}
    (hT : (graph P).IsTree) {a : L → ℤ} {b : R → ℤ} {f : Flow r}
    (hf : Feasible a b f) (hs : support f = graph P) :
    IsMinimum a b f ↔ PassesCycleTest hT := by
  have hs' (e : Edge r) : P e ↔ 0 < f e := by
    rw [← graph_adj_edge P e, ← hs, support_adj_edge]
  have hzero (e : Edge r) (he : ¬ P e) : f e = 0 :=
    le_antisymm (not_lt.mp (he ∘ (hs' e).mpr)) (hf.1 e)
  constructor
  · intro hmin e he
    let δ := fundamentalCycle hT e
    have hδ (v : L ⊕ R) : balance δ v = 0 := fundamentalCycle_balance hT e v
    have hδne : δ ≠ 0 := by
      intro hh
      have := congrFun hh e
      simp [δ, fundamentalCycle_at_outside hT _ _ he] at this
    change toLex (0 : Flow r) < toLex δ
    by_contra! hbad
    have hneg : toLex δ < toLex (0 : Flow r) := by
      refine lt_of_le_of_ne (le_of_not_gt hbad) ?_
      exact fun h => hδne (toLex.injective h)
    have hbetter : LexLT (f + δ) f := by
      obtain ⟨d, hfirst, hlt⟩ := hneg
      refine ⟨d, fun j hj => ?_, ?_⟩
      · change f j + δ j = f j
        have hz : δ j = 0 := hfirst j hj
        rw [hz, add_zero]
      · change f d + δ d < f d
        exact add_lt_of_neg_right _ hlt
    refine hmin.2 _ (feasible_add_of_balance hf hδ ?_) hbetter
    intro d
    by_cases hd : P d
    · have hfpos := (hs' d).mp hd
      have hbound := (fundamentalCycle_bounds hT he d).1
      change -1 ≤ δ d at hbound
      omega
    · have hv := fundamentalCycle_at_outside hT e d hd
      change δ d = _ at hv
      rw [hv, hzero d hd]
      split <;> decide
  · intro htest
    refine ⟨hf, fun g hg hlt => ?_⟩
    let S := Finset.univ.filter fun e : Edge r => ¬ P e ∧ 0 < g e
    let z : Edge r → Flow r := fun e => g e • fundamentalCycle hT e
    let D : Flow r := ∑ e ∈ S, z e
    have hS (e : Edge r) : e ∈ S ↔ ¬ P e ∧ 0 < g e := by simp [S]
    have hD (v : L ⊕ R) : balance D v = 0 := by
      change balance (∑ e ∈ S, z e) v = 0
      rw [balance_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      change balance (g e • fundamentalCycle hT e) v = 0
      rw [balance_smul, fundamentalCycle_balance, mul_zero]
    have houtside (d : Edge r) (hd : ¬ P d) : D d = g d := by
      change (∑ e ∈ S, z e) d = _
      rw [Finset.sum_apply]
      by_cases hmem : d ∈ S
      · rw [Finset.sum_eq_single_of_mem d hmem]
        · simp [z, fundamentalCycle_at_outside hT _ _ hd]
        · intro e _ hed
          simp [z, fundamentalCycle_at_outside hT _ _ hd, Ne.symm hed]
      · have hgzero : g d = 0 := by
          have hnot : ¬ 0 < g d := fun h => hmem ((hS d).mpr ⟨hd, h⟩)
          exact le_antisymm (not_lt.mp hnot) (hg.1 d)
        rw [hgzero]
        refine Finset.sum_eq_zero fun e he => ?_
        have hne : d ≠ e := fun heq => hmem (heq.symm ▸ he)
        simp [z, fundamentalCycle_at_outside hT _ _ hd, hne]
    have hresidual : g - f - D = 0 := by
      apply eq_zero_of_forest_balance hT.isAcyclic
      · intro d hd
        simp [houtside d hd, hzero d hd]
      · intro v
        have hfg : balance g v = balance f v := by
          rcases v with u | v
          · exact (hg.2.1 u).trans (hf.2.1 u).symm
          · simpa [col] using (hg.2.2 v).trans (hf.2.2 v).symm
        simp [balance_sub, hfg, hD]
    have hdiff : g - f = D := sub_eq_zero.mp hresidual
    obtain ⟨i, hi, hil⟩ := hlt
    have hDneg : LexLT D 0 := by
      rw [← hdiff]
      refine ⟨i, fun j hj => ?_, ?_⟩
      · change g j - f j = 0
        exact sub_eq_zero.mpr (hi j hj)
      · exact sub_neg.mpr hil
    by_cases hne : S.Nonempty
    · exact (not_lt_of_gt (show LexLT 0 D from
          lex_pos_sum S hne z fun e he =>
            lex_pos_smul ((hS e).mp he).2 (htest e ((hS e).mp he).1))) hDneg
    · have hDz : D = 0 := by simp [D, Finset.not_nonempty_iff_eq_empty.mp hne]
      exact (lt_irrefl (toLex (0 : Flow r))) (hDz ▸ hDneg)

/-- Restrict a nonnegative matrix whose positive entries follow the relation to indexed edges. -/
theorem feasible_of_matrix {a : L → ℤ} {b : R → ℤ} (f : L → R → ℤ)
    (hn : ∀ u v, 0 ≤ f u v) (hr : ∀ u, ∑ v, f u v = a u)
    (hc : ∀ v, ∑ u, f u v = b v) (hs : ∀ u v, 0 < f u v → r u v) :
    Feasible a b (fun e : Edge r => f e.val.1 e.val.2) := by
  have hz (p : L × R) (hp : ¬ r p.1 p.2) : f p.1 p.2 = 0 :=
    le_antisymm (not_lt.mp (hp ∘ hs _ _)) (hn _ _)
  let S : Finset (L × R) := Finset.univ.filter fun p => r p.1 p.2
  have hS (p : L × R) : p ∈ S ↔ r p.1 p.2 := by simp [S]
  refine ⟨fun e => hn _ _, fun u => ?_, fun v => ?_⟩
  · let w : L × R → ℤ := fun p => if u = p.1 then f p.1 p.2 else 0
    rw [row_eq_sum, ← Finset.sum_subtype S hS w]
    have hcompl : ∀ p ∈ Finset.univ, ¬ r p.1 p.2 → w p = 0 := by
      intro p _ hp
      simp [w, hz p hp]
    rw [show (∑ p ∈ S, w p) = ∑ p, w p from
      Finset.sum_subset (Finset.subset_univ S) fun p hp hn' => hcompl p hp ((hS p).not.mp hn')]
    rw [Fintype.sum_prod_type_right' (fun x y => w (x, y))]
    simpa [w, Finset.sum_ite_eq] using hr u
  · let w : L × R → ℤ := fun p => if v = p.2 then f p.1 p.2 else 0
    rw [col_eq_sum, ← Finset.sum_subtype S hS w]
    have hcompl : ∀ p ∈ Finset.univ, ¬ r p.1 p.2 → w p = 0 := by
      intro p _ hp
      simp [w, hz p hp]
    rw [show (∑ p ∈ S, w p) = ∑ p, w p from
      Finset.sum_subset (Finset.subset_univ S) fun p hp hn' => hcompl p hp ((hS p).not.mp hn')]
    rw [Fintype.sum_prod_type]
    simpa [w, Finset.sum_ite_eq] using hc v

end MatrixTransportation
