/- GID: D5/S3/Combinatorics/Graph/Barbell/DetourDistance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Barbell/DetourDistance
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact lower detour different-distance number for equal-clique barbells. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import OmegaBuild.Commands

/-! Native simple walks and the lower detour different-distance number of equal-clique barbells. -/

compile_only_with_mathlib

@[expose] public section

namespace AlsinaiAhmed.Barbell

open SimpleGraph SimpleGraph.Walk

/-- The nonattachment vertices of the left clique, the bridge, and the nonattachment vertices
of the right clique, respectively. -/
abbrev Vertex (d L : ℕ) := Fin d ⊕ (Fin (L + 1) ⊕ Fin d)

private abbrev left {d L : ℕ} (i : Fin d) : Vertex d L := .inl i
private abbrev bridge {d L : ℕ} (i : Fin (L + 1)) : Vertex d L := .inr (.inl i)
private abbrev right {d L : ℕ} (i : Fin d) : Vertex d L := .inr (.inr i)

/-- The two cliques have order `d + 1` and are joined by a bridge of `L` edges. -/
def barbell (d L : ℕ) : SimpleGraph (Vertex d L) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ≠ b
    | .inl _, .inr (.inl j) | .inr (.inl j), .inl _ => j.val = 0
    | .inr (.inl i), .inr (.inl j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inr (.inr _), .inr (.inl j) | .inr (.inl j), .inr (.inr _) => j.val = L
    | .inr (.inr a), .inr (.inr b) => a ≠ b
    | _, _ => False
  symm.symm := by
    rintro (a | a | a) (b | b | b) <;>
      first | exact fun h => h | exact Ne.symm | exact Or.symm
  loopless.irrefl := by
    rintro (a | a | a)
    · exact fun h => h rfl
    · change ¬ (a.val + 1 = a.val ∨ a.val + 1 = a.val)
      omega
    · exact fun h => h rfl

/-- Edge lengths of native simple walks between the two vertices. -/
def pathLengths {d L : ℕ} (x y : Vertex d L) : Set ℕ :=
  {r | ∃ p : (barbell d L).Walk x y, p.IsPath ∧ p.length = r}

/-- The greatest native simple-walk length between the two vertices. -/
noncomputable def detourDistance {d L : ℕ} (x y : Vertex d L) : ℕ :=
  sSup (pathLengths x y)

/-- A nonempty proper set whose distinct vertices have different detour distances
from every outside vertex. -/
def IsDDD {d L : ℕ} (S : Finset (Vertex d L)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      detourDistance w x ≠ detourDistance w y

/-- The orders of detour different-distance sets maximal under inclusion. -/
def maximalOrders (d L : ℕ) : Set ℕ :=
  {r | ∃ S : Finset (Vertex d L), Maximal IsDDD S ∧ S.card = r}

private theorem transition_index {P : ℕ → Prop} {i j : ℕ}
    (hij : i ≤ j) (hi : P i) (hj : ¬ P j) :
    ∃ k, i ≤ k ∧ k < j ∧ P k ∧ ¬ P (k + 1) := by
  classical
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact (hj hi).elim
  | succ j ih =>
    by_cases h : P j
    · have hij' : i ≤ j := by
        by_contra! hn
        have : i = j + 1 := by omega
        exact hj (this ▸ hi)
      exact ⟨j, hij', by omega, h, hj⟩
    · have hij' : i ≤ j := by
        by_contra! hn
        have : i = j + 1 := by omega
        exact hj (this ▸ hi)
      obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ := ih hij' h
      exact ⟨k, hk₁, by omega, hk₃, hk₄⟩

private theorem support_on_side {V : Type*} {G : SimpleGraph V} {x y s : V}
    {P : V → Prop} (hs : P s)
    (hcut : ∀ ⦃a b⦄, G.Adj a b → P a → ¬ P b → a = s ∨ b = s)
    {p : G.Walk x y} (hp : p.IsPath) (hx : P x) (hy : P y) :
    ∀ v ∈ p.support, P v := by
  intro v hv
  obtain ⟨i, hi, hibound⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  by_contra hnv
  have hzero : P (p.getVert 0) := by simpa using hx
  have hend : P (p.getVert p.length) := by simpa using hy
  have hi' : ¬ P (p.getVert i) := hi ▸ hnv
  obtain ⟨a, _, ha, hpa, hna⟩ :=
    transition_index (P := fun k => P (p.getVert k)) (Nat.zero_le i) hzero hi'
  obtain ⟨b, hb, hbl, hnb, hpb⟩ :=
    transition_index (P := fun k => ¬ P (p.getVert k)) hibound hi'
      (fun h => h hend)
  have hpb' : P (p.getVert (b + 1)) := not_not.mp hpb
  have hca := hcut (p.adj_getVert_succ (i := a) (by omega)) hpa hna
  have hcb := hcut (p.adj_getVert_succ (i := b) hbl).symm hpb' hnb
  have hca' : p.getVert a = s := hca.resolve_right (fun h => hna (h.symm ▸ hs))
  have hcb' : p.getVert (b + 1) = s := hcb.resolve_right (fun h => hnb (h.symm ▸ hs))
  have heq : a = b + 1 :=
    hp.getVert_injOn (by change a ≤ p.length; omega) (by change b + 1 ≤ p.length; omega)
      (hca'.trans hcb'.symm)
  omega

private def MidpointClosed (T : Finset ℕ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ k : ℕ, 2 * k = a + b → k ∈ T

-- Adapted from the arithmetic argument in D5.S3.Combinatorics.Graph.Lollipop.DetourDistance.
private theorem consecutive_sum_odd {T : Finset ℕ} (hT : MidpointClosed T)
    {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hgap : ∀ c ∈ T, a < c → c < b → False) : (a + b) % 2 = 1 := by
  by_contra h
  have heq : 2 * ((a + b) / 2) = a + b := by omega
  exact hgap _ (hT a ha b hb _ heq) (by omega) (by omega)

private theorem consecutive_gaps_eq {T : Finset ℕ} (hT : MidpointClosed T)
    {a b c : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a < b) (hbc : b < c)
    (hgap₁ : ∀ v ∈ T, a < v → v < b → False)
    (hgap₂ : ∀ v ∈ T, b < v → v < c → False) : b - a = c - b := by
  have h₁ := consecutive_sum_odd hT ha hb hab hgap₁
  have h₂ := consecutive_sum_odd hT hb hc hbc hgap₂
  let v := (a + c) / 2
  have hsum : 2 * v = a + c := by dsimp [v]; omega
  have hv : v ∈ T := hT a ha c hc v hsum
  rcases lt_trichotomy v b with hlt | heq | hgt
  · exact (hgap₁ v hv (by omega) hlt).elim
  · omega
  · exact (hgap₂ v hv hgt (by omega)).elim

private theorem midpoint_progression {T : Finset ℕ}
    (hT : MidpointClosed T) (hsize : 2 ≤ T.card) :
    ∃ a q : ℕ, q % 2 = 1 ∧
      ∀ j : ℕ, j ∈ T ↔ ∃ r < T.card, j = a + r * q := by
  let e := T.orderIsoOfFin rfl
  let f (r : ℕ) (hr : r < T.card) : ℕ := (e ⟨r, hr⟩).val
  have hfmem (r : ℕ) (hr : r < T.card) : f r hr ∈ T := (e ⟨r, hr⟩).property
  have hlt {r s : ℕ} (hr : r < T.card) (hs : s < T.card) :
      f r hr < f s hs ↔ r < s :=
    e.lt_iff_lt
  have hgap (r : ℕ) (hr : r + 1 < T.card) :
      ∀ v ∈ T, f r (by omega) < v → v < f (r + 1) hr → False := by
    intro v hv hav hvb
    let k := e.symm ⟨v, hv⟩
    have he : f k.val k.isLt = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
    have h1 := (hlt (by omega : r < T.card) k.isLt).mp (he.symm ▸ hav)
    have h2 := (hlt k.isLt hr).mp (he.symm ▸ hvb)
    omega
  let a := f 0 (by omega)
  let q := f 1 (by omega) - a
  have hab : a < f 1 (by omega) := (hlt (by omega) (by omega)).mpr (by decide)
  have hodd : q % 2 = 1 := by
    have h := consecutive_sum_odd hT (hfmem 0 (by omega))
      (hfmem 1 (by omega)) hab (hgap 0 (by omega))
    dsimp [q, a] at *
    omega
  have hstep (r : ℕ) (hr : r + 1 < T.card) :
      f (r + 1) hr = f r (by omega) + q := by
    induction r with
    | zero => dsimp [q, a] at *; omega
    | succ r ih =>
      have hprev := ih (by omega)
      have hg := consecutive_gaps_eq hT (hfmem r (by omega)) (hfmem (r + 1) (by omega))
        (hfmem (r + 2) (by omega)) ((hlt (by omega) (by omega)).mpr (by omega))
        ((hlt (by omega) (by omega)).mpr (by omega)) (hgap r (by omega)) (hgap (r + 1) hr)
      have hl := (hlt (by omega : r + 1 < T.card) hr).mpr (by omega)
      change f (r + 2) hr = f (r + 1) (by omega) + q
      omega
  have hformula (r : ℕ) (hr : r < T.card) : f r hr = a + r * q := by
    induction r with
    | zero => simp [a]
    | succ r ih => rw [hstep r hr, ih (by omega), Nat.succ_mul, Nat.add_assoc]
  refine ⟨a, q, hodd, fun j => ⟨?_, ?_⟩⟩
  · intro hj
    let k := e.symm ⟨j, hj⟩
    have he : f k.val k.isLt = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    exact ⟨k.val, k.isLt, he.symm.trans (hformula _ _)⟩
  · rintro ⟨r, hr, rfl⟩
    exact hformula r hr ▸ hfmem r hr

def bridgePointSets (L : ℕ) : Finset (Finset ℕ) :=
  let starts := Finset.range (L + 1)
  let indices := starts.product (starts.product starts)
  insert ∅ ((starts.image fun a => {a}) ∪
    ((indices.filter fun t =>
        t.2.1 % 2 = 1 ∧ 1 ≤ t.2.2 ∧ t.1 + t.2.1 * t.2.2 ≤ L).image
      fun t => (Finset.range (t.2.2 + 1)).image fun i => t.1 + t.2.1 * i))

private theorem mem_bridgePointSets_of_midpoint {L : ℕ} {T : Finset ℕ}
    (hbound : ∀ t ∈ T, t ≤ L) (hmid : MidpointClosed T) : T ∈ bridgePointSets L := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact Finset.mem_insert_self _ _
  have hpos := Finset.card_pos.mpr hT
  by_cases hcard : T.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have ha : a ≤ L := hbound a (Finset.mem_singleton_self a)
    unfold bridgePointSets
    exact Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩
  obtain ⟨a, q, hodd, hform⟩ := midpoint_progression hmid (by omega)
  let h := T.card - 1
  have hhpos : 0 < h := by dsimp [h]; omega
  have hhcard : h + 1 = T.card := by dsimp [h]; omega
  have hlast : a + h * q ≤ L := hbound _ ((hform _).mpr ⟨h, by omega, rfl⟩)
  have hqpos : 0 < q := by omega
  have haq : a + q * h ≤ L := by simpa only [Nat.mul_comm q h] using hlast
  have ha : a < L + 1 := by omega
  have hq : q < L + 1 := by
    have := Nat.le_mul_of_pos_right q hhpos
    omega
  have hh : h < L + 1 := by
    have := Nat.le_mul_of_pos_left h hqpos
    omega
  have hrepr : (Finset.range (h + 1)).image (fun i => a + q * i) = T := by
    ext j
    rw [Finset.mem_image, hform]
    simp only [Finset.mem_range, hhcard, Nat.mul_comm q, eq_comm]
  unfold bridgePointSets
  refine Finset.mem_insert_of_mem <| Finset.mem_union_right _ <|
    Finset.mem_image.mpr ⟨(a, q, h), ?_, hrepr⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mk_mem_product (Finset.mem_range.mpr ha)
    (Finset.mk_mem_product (Finset.mem_range.mpr hq) (Finset.mem_range.mpr hh)),
    hodd, hhpos, haq⟩

def withSides (d L : ℕ) (T : Finset ℕ) (left right : Bool) : Finset ℤ :=
  (T.image fun i : ℕ => (i : ℤ)) ∪
    (if left then {-(d : ℤ)} else ∅) ∪
    (if right then {(L : ℤ) + d} else ∅)

def labels (d L : ℕ) : Finset ℤ :=
  insert (-(d : ℤ)) (insert ((L : ℤ) + d) (Finset.Icc 0 (L : ℤ)))

def admissible (d L : ℕ) (S : Finset ℤ) : Prop :=
  S.Nonempty ∧
  (-(d : ℤ) ∈ S → 0 ∉ S) ∧
  ((L : ℤ) + d ∈ S → (L : ℤ) ∉ S) ∧
  ∀ x ∈ labels d L, ∀ y ∈ labels d L,
    x ∈ S → y ∈ S → ∀ k ∈ Finset.Icc (0 : ℤ) L, 2 * k = x + y → k ∈ S

instance (d L : ℕ) : DecidablePred (admissible d L) := by
  intro S
  unfold admissible
  infer_instance

def candidates (d L : ℕ) : Finset (Finset ℤ) :=
  ((bridgePointSets L).biUnion fun T =>
    {withSides d L T false false, withSides d L T false true,
     withSides d L T true false, withSides d L T true true}).filter (admissible d L)

def maximalCandidates (d L : ℕ) : Finset (Finset ℤ) :=
  (candidates d L).filter fun S =>
    ((candidates d L).filter fun T => S ⊆ T ∧ S ≠ T) = ∅

private theorem mem_maximalCandidates {d L : ℕ} {S : Finset ℤ} :
    S ∈ maximalCandidates d L ↔
      S ∈ candidates d L ∧ ∀ ⦃T⦄, T ∈ candidates d L → S ⊆ T → S = T := by
  rw [maximalCandidates, Finset.mem_filter, Finset.filter_eq_empty_iff]
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, ?_⟩
    intro T hT hST
    by_contra hne
    exact hmax hT ⟨hST, hne⟩
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, ?_⟩
    intro T hT hbad
    exact hbad.2 (hmax hT hbad.1)

private theorem maximalCandidates_nonempty {d L : ℕ} (h : (candidates d L).Nonempty) :
    (maximalCandidates d L).Nonempty := by
  obtain ⟨S, hS, hcard⟩ := Finset.exists_max_image (candidates d L) Finset.card h
  refine ⟨S, mem_maximalCandidates.mpr ⟨hS, ?_⟩⟩
  intro T hT hST
  exact Finset.eq_of_subset_of_card_le hST (hcard T hT)

def candidateOrders (d L : ℕ) : Finset ℕ :=
  (maximalCandidates d L).image Finset.card

def arithmeticNumber (d L : ℕ) : ℕ :=
  if h : (candidateOrders d L).Nonempty then (candidateOrders d L).min' h else 0

private theorem answer_isLeast {d L : ℕ} (h : (candidates d L).Nonempty) :
    IsLeast (↑(candidateOrders d L) : Set ℕ) (arithmeticNumber d L) := by
  have hn : (candidateOrders d L).Nonempty := (maximalCandidates_nonempty h).image _
  rw [arithmeticNumber, dite_eq_left hn]
  exact Finset.isLeast_min' _ _

end AlsinaiAhmed.Barbell
