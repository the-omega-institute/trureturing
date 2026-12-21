/- GID: D5/S3/Combinatorics/Poset/UMEL/RankGrid
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/UMEL/RankGrid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Path counts and minors of the monotone rank grid. -/

import D5.S3.Combinatorics.Poset.UMEL.Shellability
import D5.S3.Combinatorics.WeightedLGV.Signed
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Path counts and minors of the monotone rank grid. -/

section IntervalsSection

namespace CFL

/-- Entrance and exit heights of a path in each of its occupied columns. -/
private structure ColumnTrace (width : ℕ → ℕ) (descent : ℕ → ℕ → ℕ)
    (a h b k : ℕ) where
  enter : ℕ → ℕ
  leave : ℕ → ℕ
  columns : a ≤ b
  start : enter a = h
  finish : leave b = k
  ordered : ∀ r, a ≤ r → r ≤ b → enter r ≤ leave r
  bounded : ∀ r, a ≤ r → r ≤ b → leave r ≤ width r
  jump : ∀ r, a ≤ r → r < b → enter (r + 1) = descent r (leave r + 1)
  departure : ∀ r, a ≤ r → r < b → leave r < width r

private theorem ColumnTrace.inverted_intersection
    {width : ℕ → ℕ} {descent : ℕ → ℕ → ℕ}
    (mono : ∀ r i j, i ≤ j → j ≤ width r → descent r i ≤ descent r j)
    {a b c d : ℕ} (p : ColumnTrace width descent a 0 d (width d))
    (q : ColumnTrace width descent b 0 c (width c))
    (hab : a < b) (hcd : c < d) :
    ∃ r j, b ≤ r ∧ r ≤ c ∧
      p.enter r ≤ j ∧ j ≤ p.leave r ∧ q.enter r ≤ j ∧ j ≤ q.leave r := by
  classical
  by_contra h
  have disjoint (r j : ℕ) (hrb : b ≤ r) (hrc : r ≤ c)
      (hp₁ : p.enter r ≤ j) (hp₂ : j ≤ p.leave r)
      (hq₁ : q.enter r ≤ j) : ¬ j ≤ q.leave r :=
    fun hq₂ => h ⟨r, j, hrb, hrc, hp₁, hp₂, hq₁, hq₂⟩
  have separation : ∀ r, b ≤ r → r ≤ c → q.leave r < p.enter r := by
    intro r hbr hrc
    induction r, hbr using Nat.le_induction with
    | base =>
      have hqp : q.enter b ≤ p.enter b := by rw [q.start]; exact Nat.zero_le _
      have noMeet := disjoint b (p.enter b) (Nat.le_refl _) hrc (Nat.le_refl _)
        (p.ordered b (Nat.le_of_lt hab) (by omega)) hqp
      omega
    | succ r hbr ih =>
      have hsep := ih (by omega)
      have hdi : q.leave r + 1 ≤ p.leave r + 1 := by
        have hp := p.ordered r (by omega) (by omega)
        omega
      have hbound : p.leave r + 1 ≤ width r := by
        have hp := p.departure r (by omega) (by omega)
        omega
      have harr : q.enter (r + 1) ≤ p.enter (r + 1) := by
        rw [p.jump r (by omega) (by omega), q.jump r hbr (by omega)]
        exact mono r _ _ hdi hbound
      have noMeet := disjoint (r + 1) (p.enter (r + 1)) (by omega) hrc
        (Nat.le_refl _) (p.ordered (r + 1) (by omega) (by omega)) harr
      omega
  have hbad := separation c q.columns (Nat.le_refl _)
  have hp₁ := p.ordered c (by have := q.columns; omega) (Nat.le_of_lt hcd)
  have hp₂ := p.bounded c (by have := q.columns; omega) (Nat.le_of_lt hcd)
  rw [q.finish] at hbad
  omega

end CFL

end IntervalsSection

section GridSection

namespace CFL
namespace Grid

open Quiver
open scoped BigOperators

variable {n : ℕ} {L : ℕ → ℕ} {D : ℕ → ℕ → ℕ}

def Vertex (n : ℕ) (L : ℕ → ℕ) (_D : ℕ → ℕ → ℕ) :=
  Σ r : Fin n, Fin (L r + 1)

instance : Fintype (Vertex n L D) := by
  unfold Vertex
  infer_instance

instance : DecidableEq (Vertex n L D) := by
  unfold Vertex
  infer_instance

private def Edge (D : ℕ → ℕ → ℕ) (a b : Vertex n L D) : Prop :=
  (b.1.val = a.1.val ∧ b.2.val = a.2.val + 1) ∨
  (b.1.val = a.1.val + 1 ∧ a.2.val < L a.1 ∧ b.2.val = D a.1 (a.2.val + 1))

instance quiver : Quiver (Vertex n L D) :=
  ⟨fun a b => PLift (Edge D a b)⟩

noncomputable instance (a b : Vertex n L D) : Fintype (@Quiver.Hom _ (quiver (D := D)) a b) := by
  classical
  change Fintype (PLift (Edge D a b))
  infer_instance

def source (L : ℕ → ℕ) (r : Fin n) : Vertex n L D :=
  ⟨r, ⟨0, Nat.zero_lt_succ _⟩⟩

private def sink (L : ℕ → ℕ) (r : Fin n) : Vertex n L D :=
  ⟨r, ⟨L r, Nat.lt_succ_self _⟩⟩

theorem vertex_eq {a b : Vertex n L D} (hr : a.1.val = b.1.val)
    (hh : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨ra, ha⟩
  rcases b with ⟨rb, hb⟩
  have : ra = rb := Fin.ext hr
  subst rb
  congr 1
  exact Fin.ext hh

private theorem trace_exists {a b : Vertex n L D} (p : @Quiver.Path _ (quiver (D := D)) a b) :
    ∃ t : ColumnTrace L D a.1 a.2 b.1 b.2, ∀ v : Vertex n L D,
      v ∈ p.vertices ↔
        a.1.val ≤ v.1.val ∧ v.1.val ≤ b.1.val ∧ t.enter v.1 ≤ v.2 ∧ v.2.val ≤ t.leave v.1 := by
  induction p with
  | nil =>
    refine ⟨⟨fun _ => a.2, fun _ => a.2, le_rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intros; exact le_rfl
    · intro r h₁ h₂
      have hr : r = a.1.val := by omega
      subst r
      exact Nat.le_of_lt_succ a.2.isLt
    · omega
    · omega
    · intro v
      simp only [Quiver.Path.vertices_nil, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
      · rintro ⟨h₁, h₂, h₃, h₄⟩
        exact vertex_eq (Nat.le_antisymm h₂ h₁) (Nat.le_antisymm h₄ h₃)
  | @cons b c p e ih =>
    obtain ⟨t, ht⟩ := ih
    have hc := c.2.isLt
    have htcol := t.columns
    have hbfinish := t.finish
    have he : Edge D b c := e.down
    rcases he with ⟨hcol, hstep⟩ | ⟨hcol, hdep, harr⟩
    · let out : ℕ → ℕ := fun r => if r = b.1.val then c.2.val else t.leave r
      have old_le (r : ℕ) : t.leave r ≤ out r := by
        dsimp [out]
        split <;> rename_i h
        · subst r
          omega
        · exact le_rfl
      refine ⟨⟨t.enter, out, by omega, t.start, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [out, hcol]
      · intro r har hrc
        exact (t.ordered r har (by omega)).trans (old_le r)
      · intro r har hrc
        by_cases h : r = b.1.val
        · simpa [out, h, hcol] using (Nat.le_of_lt_succ hc)
        · simpa [out, h] using t.bounded r har (by omega)
      · intro r har hrc
        have hn : r ≠ b.1.val := by omega
        simpa [out, hn] using t.jump r har (by omega)
      · intro r har hrc
        have hn : r ≠ b.1.val := by omega
        simpa [out, hn] using t.departure r har (by omega)
      · intro v
        rw [Quiver.Path.mem_vertices_cons, ht]
        constructor
        · rintro (⟨h₁, h₂, h₃, h₄⟩ | rfl)
          · exact ⟨h₁, by omega, h₃, h₄.trans (old_le _)⟩
          · refine ⟨by omega, le_rfl, ?_, by simp [out, hcol]⟩
            have hb := t.ordered b.1 htcol le_rfl
            have hh : t.enter v.1 = t.enter b.1 := congrArg t.enter hcol
            change t.enter v.1 ≤ v.2.val
            omega
        · rintro ⟨h₁, h₂, h₃, h₄⟩
          by_cases h : v.1.val = b.1.val
          · change v.2.val ≤ out v.1 at h₄
            rw [show out v.1 = c.2.val by simp [out, h]] at h₄
            by_cases hv : v.2.val = c.2.val
            · exact Or.inr (vertex_eq (by omega) hv)
            · left
              refine ⟨h₁, by omega, h₃, ?_⟩
              have hh : t.leave v.1 = t.leave b.1 := congrArg t.leave h
              omega
          · exact Or.inl ⟨h₁, by omega, h₃, by simpa [out, h] using h₄⟩
    · let inn : ℕ → ℕ := fun r => if r = c.1.val then c.2.val else t.enter r
      let out : ℕ → ℕ := fun r => if r = c.1.val then c.2.val else t.leave r
      have old (r : ℕ) (hr : r ≤ b.1.val) :
          inn r = t.enter r ∧ out r = t.leave r := by
        have hn : r ≠ c.1.val := by omega
        simp [inn, out, hn]
      refine ⟨⟨inn, out, by omega, (old _ htcol).1.trans t.start, by simp [out],
        ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r har hrc
        by_cases h : r = c.1.val
        · simp [inn, out, h]
        · have hh := old r (by omega)
          rw [hh.1, hh.2]
          exact t.ordered r har (by omega)
      · intro r har hrc
        by_cases h : r = c.1.val
        · simpa [out, h] using Nat.le_of_lt_succ hc
        · rw [(old r (by omega)).2]
          exact t.bounded r har (by omega)
      · intro r har hrc
        rw [(old r (by omega)).2]
        by_cases h : r = b.1.val
        · subst r
          rw [← hcol, hbfinish]
          simpa [inn] using harr
        · rw [(old (r+1) (by omega)).1]
          exact t.jump r har (by omega)
      · intro r har hrc
        rw [(old r (by omega)).2]
        by_cases h : r = b.1.val
        · simpa [h, hbfinish] using hdep
        · exact t.departure r har (by omega)
      · intro v
        rw [Quiver.Path.mem_vertices_cons, ht]
        constructor
        · rintro (⟨h₁, h₂, h₃, h₄⟩ | rfl)
          · have hh := old v.1 h₂
            exact ⟨h₁, by omega, hh.1.le.trans h₃, h₄.trans hh.2.ge⟩
          · exact ⟨by omega, le_rfl, by simp [inn], by simp [out]⟩
        · rintro ⟨h₁, h₂, h₃, h₄⟩
          by_cases h : v.1.val = c.1.val
          · right
            apply vertex_eq h
            have hle : v.2.val ≤ c.2.val := by simpa [out, h] using h₄
            have hge : c.2.val ≤ v.2.val := by simpa [inn, h] using h₃
            exact Nat.le_antisymm hle hge
          · have h₂' : v.1.val ≤ b.1.val := by omega
            have hh := old v.1 h₂'
            exact Or.inl ⟨h₁, h₂', hh.1.ge.trans h₃, h₄.trans hh.2.le⟩

private theorem inverted_intersection
    (mono : ∀ r i j, i ≤ j → j ≤ L r → D r i ≤ D r j)
    {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (p : @Quiver.Path _ (quiver (D := D)) (source L a) (sink L d))
    (q : @Quiver.Path _ (quiver (D := D)) (source L b) (sink L c)) :
    ∃ v, v ∈ p.vertices ∧ v ∈ q.vertices := by
  obtain ⟨tp, hp⟩ := trace_exists p
  obtain ⟨tq, hq⟩ := trace_exists q
  change ColumnTrace L D a.val 0 d.val (L d) at tp
  change ColumnTrace L D b.val 0 c.val (L c) at tq
  obtain ⟨r, j, hbr, hrc, hpe, hpl, hqe, hql⟩ :=
    tp.inverted_intersection mono tq hab hcd
  let v : Vertex n L D := ⟨⟨r, hrc.trans_lt c.isLt⟩,
    ⟨j, Nat.lt_succ_of_le (hql.trans (tq.bounded r hbr hrc))⟩⟩
  have har : a.val ≤ r := (Nat.le_of_lt hab).trans hbr
  have hrd : r ≤ d.val := hrc.trans (Nat.le_of_lt hcd)
  exact ⟨v, (hp v).2 ⟨har, hrd, hpe, hpl⟩, (hq v).2 ⟨hbr, hrc, hqe, hql⟩⟩

end Grid
end CFL

end GridSection

section MinorsSection

namespace CFL

open Quiver
open scoped BigOperators

private theorem det_nonneg_of_crossing {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] {k : ℕ}
    (N : LGV.RankedQuiverNetwork ℤ V (Fin k))
    (nonnegative : ∀ {a b : V} (e : a ⟶ b), 0 ≤ N.edgeWeight e)
    (crossing : ∀ {i j s t : Fin k}, i < j → t < s →
      ∀ (p : Path (N.source i) (N.sink s)) (q : Path (N.source j) (N.sink t)),
      ∃ v, v ∈ p.vertices ∧ v ∈ q.vertices) :
    0 ≤ N.pathMatrix.det := by
  rw [N.det_pathMatrix_eq_sum_signedVertexDisjoint]
  apply Finset.sum_nonneg
  intro family _
  obtain ⟨⟨σ, paths⟩, disjoint⟩ := family
  have hd : ∀ i j : Fin k, i ≠ j →
      LGV.RankedQuiverNetwork.VertexDisjoint (paths i) (paths j) := disjoint
  have hmono : StrictMono σ := by
    intro i j hij
    apply lt_of_le_of_ne
    · by_contra h
      exact (LGV.RankedQuiverNetwork.not_vertexDisjoint_iff _ _).2
        (crossing hij (lt_of_not_ge h) (paths i) (paths j)) (hd i j hij.ne)
    · exact fun h => hij.ne (σ.injective h)
  have hσ : σ = 1 := Equiv.ext (fun i => congrFun hmono.eq_id i)
  subst σ
  change 0 ≤ (Equiv.Perm.sign (1 : Equiv.Perm (Fin k))) •
    ∏ i, Quiver.Path.weight N.edgeWeight (paths i)
  simp only [map_one, one_smul]
  exact Finset.prod_nonneg (fun i _ => Quiver.Path.weight_nonneg (fun e => nonnegative e) (paths i))

namespace Grid

variable {n : ℕ} {L : ℕ → ℕ} {D : ℕ → ℕ → ℕ}

private def stride (n : ℕ) (L : ℕ → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin n)).sup (fun r => L r) + 1

private theorem lt_stride (r : Fin n) : L r < stride n L := by
  unfold stride
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun r : Fin n => L r) (Finset.mem_univ r))

private def score (a : Vertex n L D) : ℕ :=
  (n - a.1.val) * stride n L + (L a.1 - a.2.val)

private theorem score_decreases {a b : Vertex n L D} (e : a ⟶ b) : score b < score a := by
  have he : Edge D a b := e.down
  have ha := a.2.isLt
  have hb := b.2.isLt
  unfold score
  rcases he with ⟨hr, hj⟩ | ⟨hr, _, _⟩
  · have hL : L b.1 = L a.1 := congrArg L hr
    rw [show n - b.1.val = n - a.1.val by omega]
    omega
  · have h₁ : L b.1 - b.2.val < stride n L :=
      (Nat.sub_le _ _).trans_lt (lt_stride b.1)
    have h₂ : (n - b.1.val + 1) * stride n L = (n - a.1.val) * stride n L := by
      congr 1
      have := b.1.isLt
      omega
    rw [Nat.add_mul, Nat.one_mul] at h₂
    omega

private def edgeWeight (W : ℕ → ℕ → ℕ) {a b : Vertex n L D} (_ : a ⟶ b) : ℤ :=
  if a.1.val = b.1.val then 1 else (W a.1 (a.2.val + 1) : ℤ)

def network (W : ℕ → ℕ → ℕ) {k : ℕ} (rows cols : Fin k → Fin n) :
    LGV.RankedQuiverNetwork ℤ (Vertex n L D) (Fin k) where
  source i := source L (rows i)
  sink i := sink L (cols i)
  rank := score
  rank_decreases := score_decreases
  edgeWeight := edgeWeight W

theorem det_network_nonneg (W : ℕ → ℕ → ℕ) {k : ℕ}
    {rows cols : Fin k → Fin n} (hrow : StrictMono rows) (hcol : StrictMono cols)
    (mono : ∀ r i j, i ≤ j → j ≤ L r → D r i ≤ D r j) :
    0 ≤ (network (L := L) (D := D) W rows cols).pathMatrix.det := by
  apply det_nonneg_of_crossing
  · intro a b e
    change 0 ≤ edgeWeight W e
    unfold edgeWeight
    split <;> simp
  · intro i j s t hi hj p q
    exact inverted_intersection mono (hrow hi) (hcol hj) p q

end Grid

theorem totallyNonnegative_reverse {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : CoronFerroniLi.AllMinors A) :
    CoronFerroniLi.AllMinors (A.submatrix Fin.rev Fin.rev) := by
  intro k rows cols hrows hcols
  let rr : Fin k → Fin n := fun i => (rows i.rev).rev
  let cc : Fin k → Fin n := fun i => (cols i.rev).rev
  have hr : StrictMono rr := fun _ _ h => Fin.rev_lt_rev.2 (hrows (Fin.rev_lt_rev.2 h))
  have hc : StrictMono cc := fun _ _ h => Fin.rev_lt_rev.2 (hcols (Fin.rev_lt_rev.2 h))
  have heq : (A.submatrix Fin.rev Fin.rev).submatrix rows cols =
      (A.submatrix rr cc).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp [Matrix.submatrix_apply, rr, cc]
  rw [heq, Matrix.det_submatrix_equiv_self]
  exact hA k rr cc hr hc

end CFL

end MinorsSection

section PathFirstSection

namespace CFL
open Quiver
open scoped BigOperators

section FirstEdge
variable {V : Type*} [Quiver V] [∀ a b : V, Subsingleton (a ⟶ b)]
variable {a b : V}

noncomputable def firstEdgeEquiv (hne : a ≠ b) :
    (Σ c : V, (a ⟶ c) × Path c b) ≃ Path a b := by
  apply Equiv.ofBijective (fun q => q.2.1.toPath.comp q.2.2)
  constructor
  · rintro ⟨c, e, p⟩ ⟨d, f, q⟩ h
    have second (x : V) (g : a ⟶ x) (u : Path x b) :
        (g.toPath.comp u).vertices[1]? = some x := by
      simp [Path.vertices_comp]
    change e.toPath.comp p = f.toPath.comp q at h
    have hcd : c = d := by
      have hh := congrArg (fun (u : Path a b) => u.vertices[1]?) h
      simpa only [second, Option.some.injEq] using hh
    subst d
    have he : e = f := Subsingleton.elim _ _
    subst f
    obtain rfl := e.toPath.comp_injective_right h
    rfl
  · intro p
    have hl : p.length ≠ 0 := fun h => hne (p.eq_of_length_zero h)
    obtain ⟨c, e, q, hp, _⟩ := p.length_ne_zero_iff_eq_comp.1 hl
    exact ⟨⟨c, e, q⟩, hp.symm⟩

private theorem firstEdgeEquiv_apply (hne : a ≠ b) (q : Σ c : V, (a ⟶ c) × Path c b) :
    firstEdgeEquiv hne q = q.2.1.toPath.comp q.2.2 := rfl

end FirstEdge

section Weighted
variable {V : Type*} [Quiver V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, Subsingleton (a ⟶ b)]
variable {R : Type*} [Semiring R]
variable (measure : V → ℕ)
variable (decreases : ∀ {a b : V}, (a ⟶ b) → measure b < measure a)
variable (weight : ∀ {a b : V}, (a ⟶ b) → R)

private noncomputable def pathSum (a b : V) : R :=
  letI := Path.fintypeOfRank measure decreases a b
  ∑ p : Path a b, p.weight weight

private theorem pathSum_step {a b : V} (hne : a ≠ b) :
    pathSum measure decreases weight a b =
      ∑ c : V, ∑ e : a ⟶ c, weight e * pathSum measure decreases weight c b := by
  classical
  let (x y : V) := Path.fintypeOfRank measure decreases x y
  unfold pathSum
  calc
    _ = ∑ f : Σ c : V, (a ⟶ c) × Path c b, (weight f.2.1) * f.2.2.weight weight := by
      symm
      apply Fintype.sum_equiv (firstEdgeEquiv hne)
      intro f
      simp [firstEdgeEquiv_apply, Path.weight_comp, Hom.toPath]
    _ = _ := by
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]

omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, Subsingleton (a ⟶ b)] in
include decreases in
private theorem path_of_rank_le {a b : V} (p : Path a b) :
    measure b ≤ measure a := by
  induction p with
  | nil => rfl
  | cons p e ih => exact (decreases e).le.trans ih

omit [∀ a b : V, Subsingleton (a ⟶ b)] in
private theorem pathSum_self (a : V) : pathSum measure decreases weight a a = 1 := by
  classical
  have h (p : Path a a) : p = .nil := by
    cases p with
    | nil => rfl
    | cons p e =>
      have hh := path_of_rank_le measure decreases p
      exact False.elim ((decreases e).not_ge hh)
  let _ := Path.fintypeOfRank measure decreases a a
  have huniv : (Finset.univ : Finset (Path a a)) = {Path.nil} := by
    ext p
    simp [h p]
  unfold pathSum
  rw [huniv, Finset.sum_singleton, Path.weight_nil]

end Weighted

end CFL

end PathFirstSection

section GridCountSection

namespace CFL.Grid

open Quiver
open scoped BigOperators

variable {n : ℕ} {L : ℕ → ℕ} {D : ℕ → ℕ → ℕ}

instance (a b : Vertex n L D) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift (Edge D a b)))

noncomputable def weightedCount (W : ℕ → ℕ → ℕ) (a : Vertex n L D)
    (s : Fin n) : ℤ :=
  CFL.pathSum score score_decreases (edgeWeight W) a (sink L s)

private def up (a : Vertex n L D) (hj : a.2.val < L a.1) : Vertex n L D :=
  ⟨a.1, ⟨a.2.val + 1, by omega⟩⟩

private def across (a : Vertex n L D) (hr : a.1.val + 1 < n)
    (hd : D a.1 (a.2.val + 1) ≤ L (a.1.val + 1)) : Vertex n L D :=
  ⟨⟨a.1.val + 1, hr⟩, ⟨D a.1 (a.2.val + 1), Nat.lt_succ_of_le hd⟩⟩

private theorem no_edge_top {a b : Vertex n L D} (htop : a.2.val = L a.1) :
    IsEmpty (a ⟶ b) := by
  refine ⟨fun e => ?_⟩
  have he : Edge D a b := e.down
  obtain ⟨hr, hj⟩ | ⟨_, hj, _⟩ := he
  · have hL : L b.1 = L a.1 := congrArg L hr
    have hb := b.2.isLt
    omega
  · omega

private theorem weightedCount_top (W : ℕ → ℕ → ℕ) (r s : Fin n) :
    weightedCount W (sink L r : Vertex n L D) s = if r = s then 1 else 0 := by
  classical
  split
  · rename_i h
    subst s
    exact CFL.pathSum_self _ _ _ _
  · rename_i h
    unfold weightedCount
    rw [CFL.pathSum_step _ _ _ (fun h' => h (congrArg (fun a : Vertex n L D => a.1) h'))]
    apply Finset.sum_eq_zero
    intro b _
    have := no_edge_top (a := (sink L r : Vertex n L D)) (b := b) rfl
    exact Fintype.sum_empty _

private theorem contribution_eq (W : ℕ → ℕ → ℕ) (a : Vertex n L D) (s : Fin n)
    (b : Vertex n L D) (e : a ⟶ b) :
    (∑ f : a ⟶ b, edgeWeight W f * weightedCount W b s) =
      edgeWeight W e * weightedCount W b s := by
  classical
  have huniv : (Finset.univ : Finset (a ⟶ b)) = {e} := by
    ext f
    simp [Subsingleton.elim f e]
  rw [huniv, Finset.sum_singleton]

private theorem weightedCount_step (W : ℕ → ℕ → ℕ) (a : Vertex n L D) (s : Fin n)
    (hj : a.2.val < L a.1) (hr : a.1.val + 1 < n)
    (hd : D a.1 (a.2.val + 1) ≤ L (a.1.val + 1)) :
    weightedCount W a s =
      weightedCount W (up a hj) s +
        (W a.1 (a.2.val + 1) : ℤ) * weightedCount W (across a hr hd) s := by
  classical
  have hne : a ≠ sink L s := by
    intro h
    subst a
    exact (Nat.lt_irrefl _) hj
  let U := up a hj
  let A := across a hr hd
  have huv : U ≠ A := by
    intro h
    have hh := congrArg (fun v : Vertex n L D => v.1.val) h
    change a.1.val = a.1.val + 1 at hh
    omega
  let F (b : Vertex n L D) :=
    ∑ e : a ⟶ b, edgeWeight W e * weightedCount W b s
  have hF (b : Vertex n L D) :
      F b = (if b = U then weightedCount W U s else 0) +
          (if b = A then (W a.1 (a.2.val + 1) : ℤ) * weightedCount W A s else 0) := by
    by_cases hU : b = U
    · subst b
      have e : a ⟶ U := ⟨Or.inl ⟨rfl, rfl⟩⟩
      dsimp [F]
      rw [contribution_eq W a s U e]
      have hw : edgeWeight W e = 1 := by simp [edgeWeight, U, up]
      simp [huv, hw]
    · by_cases hA : b = A
      · subst b
        have e : a ⟶ A := ⟨Or.inr ⟨rfl, hj, rfl⟩⟩
        dsimp [F]
        rw [contribution_eq W a s A e]
        have hw : edgeWeight W e = (W a.1 (a.2.val + 1) : ℤ) := by
          simp [edgeWeight, A, across]
        simp [hU, hw]
      · have : IsEmpty (a ⟶ b) := by
          refine ⟨fun e => ?_⟩
          have he : Edge D a b := e.down
          obtain ⟨h₁, h₂⟩ | ⟨h₁, _, h₂⟩ := he
          · exact hU (vertex_eq h₁ h₂)
          · exact hA (vertex_eq h₁ h₂)
        dsimp [F]
        simp [hU, hA]
  calc
    weightedCount W a s = ∑ b : Vertex n L D, F b :=
      CFL.pathSum_step _ _ _ hne
    _ = _ := by
      change _ = weightedCount W U s + (W a.1 (a.2.val + 1) : ℤ) * weightedCount W A s
      simp [hF, Finset.sum_add_distrib]

theorem weightedCount_after (W : ℕ → ℕ → ℕ) (a : Vertex n L D) (s : Fin n)
    (h : s.val < a.1.val) : weightedCount W a s = 0 := by
  classical
  have : IsEmpty (Path a (sink L s)) := ⟨fun p => by
    obtain ⟨t, _⟩ := trace_exists p
    exact h.not_ge t.columns⟩
  unfold weightedCount CFL.pathSum
  let _ := Path.fintypeOfRank score score_decreases a (sink L s)
  exact Fintype.sum_empty _

theorem weightedCount_same_column (W : ℕ → ℕ → ℕ) (a : Vertex n L D) :
    weightedCount W a a.1 = 1 := by
  classical
  let s := a.1
  have hstep (a' : Vertex n L D) (ha' : a'.1 = s)
      (hj : a'.2.val < L a'.1) :
      weightedCount W a' s = weightedCount W (up a' hj) s := by
    let U := up a' hj
    have hne : a' ≠ sink L s := by
      intro h
      subst a'
      exact (Nat.lt_irrefl _) hj
    calc
      weightedCount W a' s =
          ∑ b : Vertex n L D, ∑ e : a' ⟶ b, edgeWeight W e * weightedCount W b s :=
        CFL.pathSum_step _ _ _ hne
      _ = weightedCount W U s := by
        rw [Finset.sum_eq_single U]
        · let e : a' ⟶ U := ⟨Or.inl ⟨rfl, rfl⟩⟩
          rw [contribution_eq W a' s U e]
          simp [edgeWeight, U, up]
        · intro b _ hbu
          apply Finset.sum_eq_zero
          intro e _
          have he : Edge D a' b := e.down
          rcases he with ⟨hr, hj'⟩ | ⟨hr, _, _⟩
          · exact False.elim (hbu (vertex_eq hr hj'))
          · have h' : s.val < b.1.val := by
              have hs := congrArg Fin.val ha'
              omega
            rw [weightedCount_after W b s h', mul_zero]
        · simp
  suffices ∀ a' : Vertex n L D, a'.1 = s → weightedCount W a' s = 1 from this a rfl
  intro a'
  generalize h : L a'.1 - a'.2.val = m
  induction m using Nat.strong_induction_on generalizing a' with
  | h m ih =>
    intro ha'
    by_cases hj : a'.2.val < L a'.1
    · rw [hstep a' ha' hj]
      refine ih (L (up a' hj).1 - (up a' hj).2.val) ?_ (up a' hj) rfl ha'
      change L a'.1 - (a'.2.val + 1) < m
      omega
    · have he : a' = sink L s := by
        apply vertex_eq (b := sink L s) (congrArg Fin.val ha')
        have hl := a'.2.isLt
        have heq : L a'.1 = L s := congrArg (fun r : Fin n => L r) ha'
        change a'.2.val = L s
        omega
      rw [he, weightedCount_top]
      simp

end CFL.Grid

end GridCountSection

section GridSumSection

namespace CFL.Grid
open scoped BigOperators

variable {n : ℕ} {L : ℕ → ℕ} {D : ℕ → ℕ → ℕ}

theorem weightedCount_sum_departures
    (W : ℕ → ℕ → ℕ) (r s : Fin n) (hrs : r < s)
    (bound : ∀ i : Fin (L r), D r (i.val + 1) ≤ L (r.val + 1))
    (j : Fin (L r + 1)) :
    let hr : r.val + 1 < n := (Nat.succ_le_of_lt hrs).trans_lt s.isLt
    weightedCount (D := D) W (⟨r, j⟩ : Vertex n L D) s =
      ∑ i : Fin (L r), if j.val ≤ i.val then
        (W r (i.val + 1) : ℤ) *
          weightedCount (D := D) W (⟨⟨r.val + 1, hr⟩,
            ⟨D r (i.val + 1), Nat.lt_succ_of_le (bound i)⟩⟩ : Vertex n L D) s
      else 0 := by
  classical
  dsimp only
  let hr : r.val + 1 < n := (Nat.succ_le_of_lt hrs).trans_lt s.isLt
  let term (i : Fin (L r)) : ℤ := (W r (i.val + 1) : ℤ) *
    weightedCount (D := D) W (⟨⟨r.val + 1, hr⟩,
      ⟨D r (i.val + 1), Nat.lt_succ_of_le (bound i)⟩⟩ : Vertex n L D) s
  change weightedCount (D := D) W (⟨r, j⟩ : Vertex n L D) s =
    ∑ i : Fin (L r), if j.val ≤ i.val then term i else 0
  generalize h : L r - j.val = m
  induction m using Nat.strong_induction_on generalizing j with
  | h m ih =>
    by_cases hj : j.val < L r
    · let ix : Fin (L r) := ⟨j.val, hj⟩
      let j' : Fin (L r + 1) := ⟨j.val + 1, by omega⟩
      have hs := ih (L r - j'.val) (by change L r - (j.val + 1) < m; omega) j' rfl
      have hstep := weightedCount_step W (⟨r, j⟩ : Vertex n L D) s hj hr (bound ix)
      change weightedCount (D := D) W (⟨r, j⟩ : Vertex n L D) s =
        weightedCount (D := D) W (⟨r, j'⟩ : Vertex n L D) s + term ix at hstep
      rw [hstep, hs]
      have hsplit (i : Fin (L r)) :
          (if j.val ≤ i.val then term i else 0) =
            (if j'.val ≤ i.val then term i else 0) + (if i = ix then term ix else 0) := by
        by_cases he : i = ix
        · subst i
          have hbad : ¬ j'.val ≤ ix.val := by
            change ¬ j.val + 1 ≤ j.val
            omega
          have hjx : j.val ≤ ix.val := Nat.le_refl _
          simp [hbad, hjx]
        · have hneq : i.val ≠ j.val := fun hh => he (Fin.ext hh)
          have heq : j.val ≤ i.val ↔ j'.val ≤ i.val := by
            change j.val ≤ i.val ↔ j.val + 1 ≤ i.val
            omega
          simp [he, heq]
      simp [hsplit, Finset.sum_add_distrib]
    · have htop : j.val = L r := by
        have := j.isLt
        omega
      have he : (⟨r, j⟩ : Vertex n L D) = sink (D := D) L r := vertex_eq (D := D) rfl htop
      rw [he, weightedCount_top (D := D)]
      have hrne : r ≠ s := hrs.ne
      simp only [hrne, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hno : ¬ j.val ≤ i.val := by have := i.isLt; omega
      simp [hno]

end CFL.Grid

end GridSumSection
