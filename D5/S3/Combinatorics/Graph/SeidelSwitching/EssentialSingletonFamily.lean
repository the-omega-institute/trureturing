/- GID: D5/S3/Combinatorics/Graph/SeidelSwitching/EssentialSingletonFamily
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SeidelSwitching/EssentialSingletonFamily
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Singleton transport, two-degree fixing and exact arbitrary-base switch classification. -/

import D5.S3.Combinatorics.Graph.SeidelSwitching.VertexIdentitySwitches
import Mathlib.Tactic.Tauto
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Option
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily
open SimpleGraph Finset
open VertexIdentitySwitches
open scoped Classical

section
variable {V T : Type}

def IsISS (G : SimpleGraph V) (S : Set V) : Prop := Nonempty (seidelSwitch G S ≃g G)

def singletonVertices (G : SimpleGraph V) : Set V := {v | IsVertexISS G v}

def partnerGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ IsISS G {x, y}
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    simpa [Set.pair_comm] using h.2⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

def essentialVertices (G : SimpleGraph V) : Set V := {v | ∀ x, ¬ (partnerGraph G).Adj v x}

def Covered (G : SimpleGraph V) : Prop :=
  ∀ v, IsVertexISS G v ∨ ∃ x, (partnerGraph G).Adj v x

private theorem switch_twice (G : SimpleGraph V) (S : Set V) :
    seidelSwitch (seidelSwitch G S) S = G := by
  ext x y
  simp only [seidelSwitch]
  have := @SimpleGraph.Adj.ne V G x y
  tauto

theorem switch_pair (G : SimpleGraph V) (v x : V) (hx : x ≠ v) :
    seidelSwitch (seidelSwitch G {v}) {x} = seidelSwitch G {v, x} := by
  ext a b
  simp only [seidelSwitch, Set.mem_singleton_iff, Set.mem_insert_iff]
  by_cases hav : a = v <;> by_cases hax : a = x <;>
    by_cases hbv : b = v <;> by_cases hbx : b = x <;> simp_all

private def switchIso {G : SimpleGraph V} {H : SimpleGraph T} (f : G ≃g H) (v : V) :
    seidelSwitch G {v} ≃g seidelSwitch H {f v} := by
  exact { f.toEquiv with
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ (H.Adj (f x) (f y) ↔ (f x = f v ↔ f y = f v))) ↔
        (x ≠ y ∧ (G.Adj x y ↔ (x = v ↔ y = v)))
      simp only [f.injective.eq_iff, f.injective.ne_iff, f.map_adj_iff] }

theorem singleton_transport {G : SimpleGraph V} {H : SimpleGraph T}
    (f : G ≃g H) (x : V) : IsVertexISS G x ↔ IsVertexISS H (f x) := by
  constructor
  · rintro ⟨q⟩
    exact ⟨f.comp (q.comp (switchIso f x).symm)⟩
  · rintro ⟨q⟩
    exact ⟨f.symm.comp (q.comp (switchIso f x))⟩

private theorem local_singleton {G : SimpleGraph V} {v : V}
    (p : seidelSwitch G {v} ≃g G) (x : V) :
    IsVertexISS (seidelSwitch G {v}) x ↔ x = v ∨ (x ≠ v ∧ IsISS G {v, x}) := by
  by_cases hx : x = v
  · subst x
    have hv : IsVertexISS (seidelSwitch G {v}) v := by
      unfold IsVertexISS
      rw [switch_twice]
      exact ⟨p.symm⟩
    simp [hv]
  · unfold IsVertexISS IsISS
    rw [switch_pair G v x hx]
    constructor
    · intro ⟨q⟩
      exact Or.inr ⟨hx, ⟨p.comp q⟩⟩
    · rintro (he | ⟨_, ⟨q⟩⟩)
      · exact (hx he).elim
      · exact ⟨p.symm.comp q⟩

/-- Transport holds for each actual switching isomorphism, with no choice of witness. -/
theorem switching_image_singleton {G : SimpleGraph V} {v : V}
    (p : seidelSwitch G {v} ≃g G) : IsVertexISS G (p v) := by
  apply (singleton_transport p v).mp
  exact (local_singleton p v).mpr (Or.inl rfl)

/-- The local singleton set is determined by all two-point identity switches. -/
theorem singleton_switch_set {G : SimpleGraph V} {v : V}
    (p : seidelSwitch G {v} ≃g G) :
    singletonVertices (seidelSwitch G {v}) =
      {x | x = v ∨ (x ≠ v ∧ IsISS G {v, x})} := by
  ext x
  exact local_singleton p x

/-- Original-edge partners correspond to nonneighbors in the transported singleton set. -/
theorem partner_transport {G : SimpleGraph V} {v : V}
    (p : seidelSwitch G {v} ≃g G) (x : V) :
    (partnerGraph G).Adj v x ↔
      IsVertexISS G (p x) ∧ p x ≠ p v ∧ ¬ G.Adj (p v) (p x) := by
  have ht := singleton_transport p x
  have hl := Set.ext_iff.mp (singleton_switch_set p) x
  change IsVertexISS (seidelSwitch G {v}) x ↔ x = v ∨ (x ≠ v ∧ IsISS G {v, x}) at hl
  have ha := p.map_adj_iff (v := v) (w := x)
  change (_ ∧ _) ↔ _
  simp only [seidelSwitch, Set.mem_singleton_iff, true_iff] at ha
  have hn := @SimpleGraph.Adj.ne V G v x
  have hne : v ≠ x ↔ x ≠ v := ne_comm
  simp only [p.injective.ne_iff]
  tauto

/-- The exact partner count, including the induced degree at the image of v. -/
theorem partner_count [Fintype V] {G : SimpleGraph V} {v : V}
    (p : seidelSwitch G {v} ≃g G) :
    (partnerGraph G).degree v = Fintype.card (singletonVertices G) - 1 -
      (G.induce (singletonVertices G)).degree ⟨p v, switching_image_singleton p⟩ := by
  classical
  let w : singletonVertices G := ⟨p v, switching_image_singleton p⟩
  let K := G.induce (singletonVertices G)
  let e : (partnerGraph G).neighborSet v ≃ Kᶜ.neighborSet w := {
    toFun := fun x =>
      ⟨⟨p x, ((partner_transport p x).mp x.2).1⟩, by
        change w ≠ _ ∧ ¬ G.Adj (p v) (p x)
        exact ⟨fun h => ((partner_transport p x).mp x.2).2.1
          (congrArg Subtype.val h).symm, ((partner_transport p x).mp x.2).2.2⟩⟩
    invFun := fun y => ⟨p.symm y.1, by
      apply (partner_transport p _).mpr
      refine ⟨?_, ?_, ?_⟩
      · rw [p.apply_symm_apply]; exact y.1.2
      · rw [p.apply_symm_apply]
        intro h
        exact y.2.1 (Subtype.ext h.symm)
      · rw [p.apply_symm_apply]; exact y.2.2⟩
    left_inv := by intro x; apply Subtype.ext; exact p.symm_apply_apply x
    right_inv := by intro y; apply Subtype.ext; apply Subtype.ext; exact p.apply_symm_apply y.1 }
  have he := Fintype.card_congr e
  rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree, degree_compl] at he
  exact he

/-- Coverage supplies a singleton switch at every vertex isolated in the partner graph. -/
theorem covered_essential_singleton {G : SimpleGraph V} (hc : Covered G) :
    essentialVertices G ⊆ singletonVertices G := by
  intro v hv
  rcases hc v with h | ⟨x, hx⟩
  · exact h
  · exact False.elim (hv x hx)

/-- A singleton set of singleton switches forces every switching isomorphism to fix it. -/
theorem unique_singleton_fixes {G : SimpleGraph V} {v : V}
    (h : singletonVertices G = {v}) (p : seidelSwitch G {v} ≃g G) : p v = v := by
  have hp := switching_image_singleton p
  change p v ∈ singletonVertices G at hp
  simpa [h] using hp

/-- At an essential singleton, its image is universal in the induced singleton graph. -/
theorem essential_image_universal {G : SimpleGraph V} {v : V}
    (hv : v ∈ essentialVertices G) (p : seidelSwitch G {v} ≃g G) :
    ∀ y ∈ singletonVertices G, y ≠ p v → G.Adj (p v) y := by
  intro y hy hne
  obtain ⟨x, rfl⟩ := p.surjective y
  by_contra ha
  exact hv x ((partner_transport p x).mpr ⟨hy, hne, ha⟩)

/-- Independence turns essentiality into uniqueness and universal fixing. -/
theorem independent_essential_unique {G : SimpleGraph V} {v : V}
    (hind : ∀ x ∈ singletonVertices G, ∀ y ∈ singletonVertices G, ¬ G.Adj x y)
    (hv : v ∈ essentialVertices G) (p : seidelSwitch G {v} ≃g G) :
    singletonVertices G = {v} ∧ ∀ q : seidelSwitch G {v} ≃g G, q v = v := by
  have hp := switching_image_singleton p
  have hall : ∀ y ∈ singletonVertices G, y = p v := by
    intro y hy
    by_contra hne
    exact hind (p v) hp y hy (essential_image_universal hv p y hy hne)
  have hvw : v ∈ singletonVertices G := ⟨p⟩
  have hfix := hall v hvw
  have heq : singletonVertices G = {v} := by
    ext y
    exact ⟨fun hy => by simpa [hfix.symm] using hall y hy,
      fun hy => by simpa [Set.mem_singleton_iff.mp hy] using hvw⟩
  exact ⟨heq, unique_singleton_fixes heq⟩
end


section
variable {V : Type} [Fintype V]

private theorem singleton_balance {G : SimpleGraph V} {v : V} (hv : IsVertexISS G v) :
    2 * G.degree v = Fintype.card V - 1 := by
  obtain ⟨p⟩ := hv
  have he := vertex_edge_balance G v
  rw [p.card_edgeFinset_eq] at he
  omega

/-- The singleton edge change is an integer identity, without truncated subtraction. -/
theorem singleton_edge_change (G : SimpleGraph V) (v : V) :
    ((seidelSwitch G {v}).edgeFinset.card : ℤ) - G.edgeFinset.card =
      (Fintype.card V : ℤ) - 1 - 2 * G.degree v := by
  classical
  have he := vertex_edge_balance G v
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- The signed edge change for an original adjacent pair. -/
theorem pair_edge_change (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    ((seidelSwitch G {x, y}).edgeFinset.card : ℤ) - G.edgeFinset.card =
      2 * ((Fintype.card V : ℤ) - G.degree x - G.degree y) := by
  classical
  have hx := singleton_edge_change G x
  have hy := singleton_edge_change (seidelSwitch G {x}) y
  rw [switch_pair G x y hxy.ne.symm] at hy
  have hd := vertex_degree_off G x y hxy.ne.symm
  rw [if_pos hxy.symm] at hd
  omega

/-- Every original-edge identity switch obeys the degree-sum test. -/
theorem partner_degree_sum {G : SimpleGraph V} {x y : V}
    (h : (partnerGraph G).Adj x y) : G.degree x + G.degree y = Fintype.card V := by
  obtain ⟨p⟩ := h.2
  have he := pair_edge_change G h.1
  rw [p.card_edgeFinset_eq] at he
  omega

/-- A singleton switch has exactly the upper degree level as its neighborhood. -/
theorem singleton_neighborhood {G : SimpleGraph V} {h : ℕ}
    (hn : Fintype.card V = 2 * h + 1)
    (hd : ∀ x, G.degree x = h ∨ G.degree x = h + 1)
    {v : V} (hv : IsVertexISS G v) :
    G.degree v = h ∧ ∀ x, G.Adj v x ↔ G.degree x = h + 1 := by
  classical
  have hb := singleton_balance hv
  have hvd : G.degree v = h := by omega
  refine ⟨hvd, ?_⟩
  obtain ⟨p⟩ := hv
  intro x
  by_cases hx : x = v
  · subst x; simp [hvd]
  · have hoff := vertex_degree_off G v x hx
    have hpx := p.degree_eq x
    have hdx := hd x
    have hdp := hd (p x)
    rw [G.adj_comm x v] at hoff
    by_cases ha : G.Adj v x
    · simp only [ha, if_true] at hoff
      have he : G.degree x = h + 1 := by omega
      exact ⟨fun _ => he, fun _ => ha⟩
    · simp only [ha, if_false] at hoff
      have he : G.degree x = h := by omega
      exact ⟨fun hh => (ha hh).elim, fun hh => by omega⟩

/-- The singleton vertices are independent, without any coverage assumption. -/
theorem singleton_independent {G : SimpleGraph V} {h : ℕ}
    (hn : Fintype.card V = 2 * h + 1)
    (hd : ∀ x, G.degree x = h ∨ G.degree x = h + 1) :
    ∀ x ∈ singletonVertices G, ∀ y ∈ singletonVertices G, ¬ G.Adj x y := by
  intro x hx y hy ha
  have he := (singleton_neighborhood hn hd hx).2 y |>.mp ha
  have he' := (singleton_neighborhood hn hd hy).1
  omega

/-- Essential singleton switches in the two-degree class are unique and universally fixed. -/
theorem two_degree_fixing {G : SimpleGraph V} {h : ℕ}
    (hn : Fintype.card V = 2 * h + 1)
    (hd : ∀ x, G.degree x = h ∨ G.degree x = h + 1)
    {v : V} (hv : v ∈ essentialVertices G) (p : seidelSwitch G {v} ≃g G) :
    singletonVertices G = {v} ∧ ∀ q : seidelSwitch G {v} ≃g G, q v = v :=
  independent_essential_unique (singleton_independent hn hd) hv p

theorem pair_degree_off (G : SimpleGraph V) {x y z : V}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    (seidelSwitch G {x, y}).degree z +
      2 * ((if G.Adj z x then 1 else 0) + (if G.Adj z y then 1 else 0)) =
      G.degree z + 2 := by
  classical
  have hb := vertex_degree_off G x z hzx
  have hc := vertex_degree_off (seidelSwitch G {x}) y z hzy
  have he : (seidelSwitch G {x}).Adj z y ↔ G.Adj z y := by
    simp [seidelSwitch, hzx, hxy.symm, hzy]
  rw [switch_pair G x y hxy.symm] at hc
  by_cases ha : G.Adj z x <;> by_cases ha' : G.Adj z y <;>
    simp only [he, ha, ha', if_true, if_false] at hb hc ⊢ <;> omega

/-- Exchanging complementary endpoints certifies the actual switch, fixing every outside vertex. -/
def complementarySwap (G : SimpleGraph V) {x y : V} (hxy : x ≠ y)
    (hc : ∀ z, z ≠ x → z ≠ y → (G.Adj z x ↔ ¬ G.Adj z y)) :
    seidelSwitch G {x, y} ≃g G := by
  classical
  refine { Equiv.swap x y with map_rel_iff' := ?_ }
  intro a b
  change G.Adj (Equiv.swap x y a) (Equiv.swap x y b) ↔
    (a ≠ b ∧ (G.Adj a b ↔ (a ∈ ({x, y} : Set V) ↔ b ∈ ({x, y} : Set V))))
  have hca := hc a
  have hcb := hc b
  have hax := G.adj_comm a x
  have hay := G.adj_comm a y
  have hbx := G.adj_comm b x
  have hby := G.adj_comm b y
  have hab := @SimpleGraph.Adj.ne V G a b
  by_cases hax' : a = x <;> by_cases hay' : a = y <;>
    by_cases hbx' : b = x <;> by_cases hby' : b = y
  all_goals try exact (hxy (hax'.symm.trans hay')).elim
  all_goals try exact (hxy (hbx'.symm.trans hby')).elim
  all_goals simp [hax', hay', hbx', hby'] at hca hcb hax hay hbx hby hab
  all_goals simp [Equiv.swap_apply_def, hax', hay', hbx', hby', hxy, hxy.symm, ne_comm]
  all_goals tauto

/-- Both directions of the original-edge criterion hold throughout the two-degree class. -/
theorem edge_iss_iff {G : SimpleGraph V} {h : ℕ}
    (hd : ∀ x, G.degree x = h ∨ G.degree x = h + 1)
    {x y : V} (hxy : G.Adj x y) :
    IsISS G {x, y} ↔ ∀ z, z ≠ x → z ≠ y → (G.Adj z x ↔ ¬ G.Adj z y) := by
  classical
  constructor
  · rintro ⟨p⟩ z hzx hzy
    have hb := pair_degree_off G hxy.ne hzx hzy
    have hp := p.degree_eq z
    have hz := hd z
    have hzp := hd (p z)
    by_cases ha : G.Adj z x <;> by_cases ha' : G.Adj z y
    all_goals simp only [ha, ha', if_true, if_false] at hb
    all_goals simp [ha, ha']
    all_goals omega
  · intro hc
    exact ⟨complementarySwap G hxy.ne hc⟩
end


section
variable {I J : Type}

abbrev Vertex (I : Type) := Option (Bool × I)
def apex : Vertex I := none
def a (i : I) : Vertex I := some (false, i)
def b (i : I) : Vertex I := some (true, i)

/-- Each layer induces F; cross-layer edges complement its adjacency, including the diagonal. -/
def construction (F : SimpleGraph I) : SimpleGraph (Vertex I) where
  Adj
    | none, none => False
    | none, some (s, _) => s = false
    | some (s, _), none => s = false
    | some (s, i), some (t, j) => if s = t then F.Adj i j else ¬ F.Adj i j
  symm := ⟨by
    rintro (_ | ⟨s, i⟩) (_ | ⟨t, j⟩) <;> simp
    cases s <;> cases t <;> simp [F.adj_comm]⟩
  loopless := ⟨by rintro (_ | ⟨s, i⟩) <;> simp⟩

private def layerSwap : Equiv.Perm (Vertex I) where
  toFun := Option.map (fun si => (!si.1, si.2))
  invFun := Option.map (fun si => (!si.1, si.2))
  left_inv := by rintro (_ | ⟨s, i⟩) <;> simp
  right_inv := by rintro (_ | ⟨s, i⟩) <;> simp

/-- The layer exchange fixes the apex and witnesses its singleton identity switch. -/
def apexSwitch (F : SimpleGraph I) :
    seidelSwitch (construction F) {apex} ≃g construction F := by
  refine { layerSwap with map_rel_iff' := ?_ }
  rintro (_ | ⟨s, i⟩) (_ | ⟨t, j⟩)
  all_goals try cases s
  all_goals try cases t
  all_goals simp [construction, seidelSwitch, layerSwap, apex, F.adj_comm]
  all_goals have hn := @SimpleGraph.Adj.ne I F i j
  all_goals tauto

/-- Every matched pair is complementary, so its actual transposition certifies coverage. -/
def matchedSwitch (F : SimpleGraph I) (i : I) :
    seidelSwitch (construction F) {a i, b i} ≃g construction F := by
  apply complementarySwap (construction F) (by simp [a, b])
  rintro (_ | ⟨s, j⟩) hza hzb
  · simp [construction, a, b]
  · cases s <;> simp_all [construction, a, b, F.adj_comm]

theorem construction_covered (F : SimpleGraph I) : Covered (construction F) := by
  rintro (_ | ⟨s, i⟩)
  · exact Or.inl ⟨apexSwitch F⟩
  · cases s
    · exact Or.inr ⟨b i, by
        refine ⟨?_, ⟨matchedSwitch F i⟩⟩
        simp [construction, a, b]⟩
    · exact Or.inr ⟨a i, by
        refine ⟨?_, ?_⟩
        · simp [construction, a, b]
        · change IsISS (construction F) {b i, a i}
          rw [Set.pair_comm]
          exact ⟨matchedSwitch F i⟩⟩

private def apexNeighbors (F : SimpleGraph I) : I ≃ (construction F).neighborSet apex where
  toFun i := ⟨a i, rfl⟩
  invFun := fun | ⟨none, hz⟩ => False.elim hz | ⟨some (_, i), _⟩ => i
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_ | ⟨s, i⟩, hz⟩
    · exact False.elim hz
    · cases s
      · rfl
      · simp [construction, apex] at hz

private def bNeighbors (F : SimpleGraph I) (i : I) :
    I ≃ (construction F).neighborSet (b i) := by
  classical
  exact {
    toFun := fun j => ⟨if F.Adj i j then b j else a j, by
      split <;> simp_all [construction, a, b]⟩
    invFun := fun z => match z.1 with | none => i | some (_, j) => j
    left_inv := by intro j; by_cases h : F.Adj i j <;> simp [h, a, b]
    right_inv := by
      rintro ⟨_ | ⟨s, j⟩, hz⟩
      · simp [construction, b] at hz
      · apply Subtype.ext
        cases s
        · change ¬ F.Adj i j at hz
          simp [hz, a, b]
        · change F.Adj i j at hz
          simp [hz, a, b] }

private def aNeighbors (F : SimpleGraph I) (i : I) :
    Option I ≃ (construction F).neighborSet (a i) := by
  classical
  exact {
    toFun := fun j => match j with
      | none => ⟨apex, rfl⟩
      | some j => ⟨if F.Adj i j then a j else b j, by
          split <;> simp_all [construction, a, b]⟩
    invFun := fun z => match z.1 with | none => none | some (_, j) => some j
    left_inv := by
      rintro (_ | j)
      · rfl
      · by_cases h : F.Adj i j <;> simp [h, a, b]
    right_inv := by
      rintro ⟨_ | ⟨s, j⟩, hz⟩
      · rfl
      · apply Subtype.ext
        cases s
        · change F.Adj i j at hz
          simp [hz, a, b]
        · change ¬ F.Adj i j at hz
          simp [hz, a, b] }

/-- The three degree formulas hold for arbitrary bases, including every isolated vertex. -/
theorem construction_degrees [Fintype I] (F : SimpleGraph I) :
    (construction F).degree apex = Fintype.card I ∧
      (∀ i, (construction F).degree (a i) = Fintype.card I + 1) ∧
      (∀ i, (construction F).degree (b i) = Fintype.card I) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simpa only [card_neighborSet_eq_degree] using (Fintype.card_congr (apexNeighbors F)).symm
  · intro i
    simpa only [card_neighborSet_eq_degree, Fintype.card_option] using
      (Fintype.card_congr (aNeighbors F i)).symm
  · intro i
    simpa only [card_neighborSet_eq_degree] using (Fintype.card_congr (bNeighbors F i)).symm

private theorem degree_levels [Fintype I] (F : SimpleGraph I) :
    ∀ x, (construction F).degree x = Fintype.card I ∨
      (construction F).degree x = Fintype.card I + 1 := by
  rintro (_ | ⟨s, i⟩)
  · exact Or.inl (construction_degrees F).1
  · cases s
    · exact Or.inr ((construction_degrees F).2.1 i)
    · exact Or.inl ((construction_degrees F).2.2 i)

private theorem construction_order [Fintype I] :
    Fintype.card (Vertex I) = 2 * Fintype.card I + 1 := by
  simp [Vertex, Fintype.card_prod, Fintype.card_option, Fintype.card_bool]

private def isolatedSwap (F : SimpleGraph I) (i : I) (hi : ∀ j, ¬ F.Adj i j) :
    construction F ≃g construction F := by
  classical
  refine { Equiv.swap apex (b i) with map_rel_iff' := ?_ }
  rintro (_ | ⟨s, j⟩) (_ | ⟨t, k⟩)
  all_goals try cases s
  all_goals try cases t
  all_goals simp [construction, apex, a, b, Equiv.swap_apply_def, hi, F.adj_comm]
  all_goals split_ifs <;> simp_all [construction, hi, F.adj_comm]

/-- Exact singleton switches: the apex and precisely the isolated vertices in the b-layer. -/
theorem construction_singletons [Fintype I] (F : SimpleGraph I) (x : Vertex I) :
    IsVertexISS (construction F) x ↔
      x = apex ∨ ∃ i, x = b i ∧ ∀ j, ¬ F.Adj i j := by
  classical
  constructor
  · intro hx
    have hn := singleton_neighborhood (construction_order (I := I)) (degree_levels F) hx
    rcases x with _ | ⟨s, i⟩
    · exact Or.inl rfl
    · cases s
      · have hh := (construction_degrees F).2.1 i
        have hl := hn.1
        change (construction F).degree (a i) = _ at hl
        omega
      · refine Or.inr ⟨i, rfl, ?_⟩
        intro j haj
        have he := (hn.2 (b j)).mp (by simpa [construction, b] using haj)
        have hd := (construction_degrees F).2.2 j
        omega
  · rintro (rfl | ⟨i, rfl, hi⟩)
    · exact ⟨apexSwitch F⟩
    · have ht := (singleton_transport (isolatedSwap F i hi) apex).mp ⟨apexSwitch F⟩
      simpa [isolatedSwap, Equiv.swap_apply_def, apex, b] using ht

private theorem ab_partner [Fintype I] (F : SimpleGraph I) (i j : I) :
    (partnerGraph (construction F)).Adj (a i) (b j) ↔ F.neighborSet i = F.neighborSet j := by
  classical
  constructor
  · intro hp
    have hc := (edge_iss_iff (degree_levels F) hp.1).mp hp.2
    have hij : ¬ F.Adj i j := hp.1
    ext k
    by_cases hki : k = i
    · subst k; simp [F.adj_comm, hij]
    · have hk := hc (a k) (by simpa [a] using hki) (by simp [a, b])
      simpa [construction, a, b, F.adj_comm] using hk
  · intro hr
    have hr' : ∀ k, F.Adj i k ↔ F.Adj j k := fun k => Set.ext_iff.mp hr k
    have hij : ¬ F.Adj i j := by simpa using (hr' j)
    have he : (construction F).Adj (a i) (b j) := hij
    refine ⟨he, (edge_iss_iff (degree_levels F) he).mpr ?_⟩
    rintro (_ | ⟨s, k⟩) hka hkb
    · simp [construction, a, b]
    · cases s <;> simp [construction, a, b, F.adj_comm, hr' k]

/-- A genuine base edge exposes the degree drop rejecting every corresponding apex candidate. -/
theorem apex_pair_obstruction [Fintype I] (F : SimpleGraph I) {i j : I}
    (hij : F.Adj i j) :
    (seidelSwitch (construction F) {apex, a i}).degree (a j) = Fintype.card I - 1 ∧
      ¬ IsISS (construction F) {apex, a i} := by
  classical
  have hb := pair_degree_off (construction F) (x := apex) (y := a i) (z := a j)
    (by simp [apex, a]) (by simp [apex, a]) (by simpa [a] using hij.ne.symm)
  have hd := (construction_degrees F).2.1 j
  have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hja : (construction F).Adj (a j) apex := rfl
  have hji : (construction F).Adj (a j) (a i) := hij.symm
  rw [if_pos hja, if_pos hji] at hb
  have he : (seidelSwitch (construction F) {apex, a i}).degree (a j) = Fintype.card I - 1 := by omega
  refine ⟨he, ?_⟩
  rintro ⟨p⟩
  have hp := p.degree_eq (a j)
  have hl := degree_levels F (p (a j))
  omega

private theorem apex_a_partner [Fintype I] (F : SimpleGraph I) (i : I) :
    (partnerGraph (construction F)).Adj apex (a i) ↔ ∀ j, ¬ F.Adj i j := by
  classical
  have he : (construction F).Adj apex (a i) := rfl
  constructor
  · intro hp j hij
    exact (apex_pair_obstruction F hij).2 hp.2
  · intro hi
    refine ⟨he, (edge_iss_iff (degree_levels F) he).mpr ?_⟩
    rintro (_ | ⟨s, j⟩) hja hji
    · exact False.elim (hja rfl)
    · cases s <;> simp_all [construction, apex, a, b, F.adj_comm]

/-- A row description of the partner graph, with the original adjacency condition retained. -/
theorem construction_partners [Fintype I] (F : SimpleGraph I) (x y : Vertex I) :
    (partnerGraph (construction F)).Adj x y ↔
      (∃ i j, x = a i ∧ y = b j ∧ F.neighborSet i = F.neighborSet j) ∨
      (∃ i j, x = b j ∧ y = a i ∧ F.neighborSet i = F.neighborSet j) ∨
      (∃ i, x = apex ∧ y = a i ∧ ∀ j, ¬ F.Adj i j) ∨
      (∃ i, x = a i ∧ y = apex ∧ ∀ j, ¬ F.Adj i j) := by
  classical
  have no : ∀ z w, (construction F).degree z + (construction F).degree w ≠
      Fintype.card (Vertex I) → ¬ (partnerGraph (construction F)).Adj z w := by
    intro z w hn hp; exact hn (partner_degree_sum hp)
  have d0 : (construction F).degree none = Fintype.card I := (construction_degrees F).1
  have da : ∀ i, (construction F).degree (some (false, i)) = Fintype.card I + 1 :=
    (construction_degrees F).2.1
  have db : ∀ i, (construction F).degree (some (true, i)) = Fintype.card I :=
    (construction_degrees F).2.2
  rcases x with _ | ⟨s, i⟩ <;> rcases y with _ | ⟨t, j⟩
  all_goals try cases s
  all_goals try cases t
  all_goals simp [a, b, apex]
  all_goals first
    | exact ab_partner F _ _
    | exact ((partnerGraph (construction F)).adj_comm _ _).trans (ab_partner F _ _)
    | exact apex_a_partner F _
    | exact ((partnerGraph (construction F)).adj_comm _ _).trans (apex_a_partner F _)
    | apply no
      simp only [d0, da, db, construction_order]
      omega

/-- The essential set has both isolate branches, even for mixed or entirely isolated bases. -/
theorem construction_essential [Fintype I] (F : SimpleGraph I) :
    essentialVertices (construction F) =
      if (∃ i, ∀ j, ¬ F.Adj i j) then ∅ else {apex} := by
  classical
  ext x
  rcases x with _ | ⟨s, i⟩
  · change (∀ y, ¬ (partnerGraph (construction F)).Adj apex y) ↔ _
    by_cases hi : ∃ i, ∀ j, ¬ F.Adj i j
    · simp only [hi, if_true, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
      obtain ⟨i, hi⟩ := hi
      exact ⟨a i, (apex_a_partner F i).mpr hi⟩
    · simp only [hi, if_false, Set.mem_singleton_iff, apex, iff_true]
      have hw : singletonVertices (construction F) = {apex} := by
        ext z
        change IsVertexISS (construction F) z ↔ z = apex
        rw [construction_singletons]
        exact ⟨fun h => h.elim id (fun ⟨i, _, hz⟩ => (hi ⟨i, hz⟩).elim), Or.inl⟩
      have hk : Fintype.card (singletonVertices (construction F)) = 1 := by simp [hw]
      have hp := partner_count (apexSwitch F)
      rw [hk] at hp
      have hz : (partnerGraph (construction F)).degree apex = 0 := by simpa using hp
      exact ((partnerGraph (construction F)).degree_eq_zero apex).mp hz
  · cases s
    · have hp : (partnerGraph (construction F)).Adj (a i) (b i) :=
        (ab_partner F i i).mpr rfl
      have hn : a i ∉ essentialVertices (construction F) := fun h => h _ hp
      change (a i ∈ essentialVertices (construction F)) ↔ _
      by_cases hi : ∃ i, ∀ j, ¬ F.Adj i j <;> simp only [hi, if_true, if_false]
      all_goals simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff, a, apex,
        Option.some_ne_none, iff_false]
      all_goals exact hn
    · have hp : (partnerGraph (construction F)).Adj (b i) (a i) :=
        ((ab_partner F i i).mpr rfl).symm
      have hn : b i ∉ essentialVertices (construction F) := fun h => h _ hp
      change (b i ∈ essentialVertices (construction F)) ↔ _
      by_cases hi : ∃ i, ∀ j, ¬ F.Adj i j <;> simp only [hi, if_true, if_false]
      all_goals simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff, b, apex,
        Option.some_ne_none, iff_false]
      all_goals exact hn

/-- Isolate-free bases give a unique singleton switch, and every switch isomorphism fixes it. -/
theorem isolate_free_fixing [Fintype I] (F : SimpleGraph I)
    (hf : ∀ i, ∃ j, F.Adj i j) :
    singletonVertices (construction F) = {apex} ∧
      essentialVertices (construction F) = {apex} ∧
      ∀ p : seidelSwitch (construction F) {apex} ≃g construction F, p apex = apex := by
  classical
  have hn : ¬ ∃ i, ∀ j, ¬ F.Adj i j := by
    rintro ⟨i, hi⟩; obtain ⟨j, hj⟩ := hf i; exact hi j hj
  have hu : essentialVertices (construction F) = {apex} := by
    simp [construction_essential, hn]
  have hv : apex ∈ essentialVertices (construction F) := by simp [hu]
  obtain ⟨p⟩ := covered_essential_singleton (construction_covered F) hv
  have ht := two_degree_fixing (construction_order (I := I)) (degree_levels F) hv p
  exact ⟨ht.1, hu, ht.2⟩

/-- The apex neighborhood recovers the base as an actual graph isomorphism. -/
def recoverNeighborhood (F : SimpleGraph I) :
    F ≃g (construction F).induce ((construction F).neighborSet apex) :=
  { apexNeighbors F with map_rel_iff' := by intro i j; rfl }

/-- Base isomorphisms lift, ensuring the construction is well-defined on isomorphism classes. -/
def liftIso {F : SimpleGraph I} {F' : SimpleGraph J} (f : F ≃g F') :
    construction F ≃g construction F' := by
  refine { Equiv.optionCongr (Equiv.prodCongr (Equiv.refl Bool) f.toEquiv) with
    map_rel_iff' := ?_ }
  rintro (_ | ⟨s, i⟩) (_ | ⟨t, j⟩) <;>
    simp [construction, f.map_adj_iff]

/-- Every constructed-graph isomorphism between isolate-free bases recovers a base isomorphism. -/
def recoverIso [Fintype J] {F : SimpleGraph I} {F' : SimpleGraph J}
    (hf' : ∀ i, ∃ j, F'.Adj i j)
    (f : construction F ≃g construction F') : F ≃g F' := by
  have hv : f apex = apex := by
    have ht := (singleton_transport f apex).mp ⟨apexSwitch F⟩
    change f apex ∈ singletonVertices (construction F') at ht
    simpa [(isolate_free_fixing F' hf').1] using ht
  have hbij : Set.BijOn f ((construction F).neighborSet apex)
      ((construction F').neighborSet apex) := by
    refine ⟨?_, f.injective.injOn, ?_⟩
    · intro x hx
      simpa [hv] using f.map_adj_iff.mpr hx
    · intro y hy
      refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
      have hh := f.map_adj_iff (v := apex) (w := f.symm y)
      apply hh.mp
      simpa [hv] using hy
  exact (recoverNeighborhood F').symm.comp ((f.induce hbij).comp (recoverNeighborhood F))
end


section
variable {I : Type}

abbrev Bases (I : Type) := {F : SimpleGraph I // ∀ i, ∃ j, F.Adj i j}

abbrev CoveredUnique (I : Type) :=
  {G : SimpleGraph (Vertex I) // Covered G ∧ ∃ v, essentialVertices G = {v}}

private def baseSetoid (I : Type) : Setoid (Bases I) where
  r F H := Nonempty (F.1 ≃g H.1)
  iseqv := ⟨fun _ => ⟨Iso.refl⟩, fun ⟨f⟩ => ⟨f.symm⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨g.comp f⟩⟩

private def coveredSetoid (I : Type) : Setoid (CoveredUnique I) where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv := ⟨fun _ => ⟨Iso.refl⟩, fun ⟨f⟩ => ⟨f.symm⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨g.comp f⟩⟩

abbrev BaseClasses (I : Type) := Quotient (baseSetoid I)
abbrev CoveredClasses (I : Type) := Quotient (coveredSetoid I)

/-- Lifting makes the quotient map well-defined; reconstruction proves injectivity. -/
def classEmbedding [Fintype I] : BaseClasses I ↪ CoveredClasses I where
  toFun := Quotient.map (fun F => ⟨construction F.1,
    construction_covered F.1, apex, (isolate_free_fixing F.1 F.2).2.1⟩)
    (by rintro F H ⟨f⟩; exact ⟨liftIso f⟩)
  inj' := by
    intro F H
    induction F using Quotient.inductionOn with | h F =>
      induction H using Quotient.inductionOn with | h H =>
        intro h
        apply Quotient.sound
        obtain ⟨f⟩ := Quotient.exact h
        exact ⟨recoverIso H.2 f⟩

/-- The injection gives the source lower bound on numbers of isomorphism classes. -/
theorem class_count [Fintype I] :
    Nat.card (BaseClasses I) ≤ Nat.card (CoveredClasses I) := by
  classical
  exact Nat.card_le_card_of_injective _ (classEmbedding (I := I)).injective
end

end D5.S3.Combinatorics.Graph.SeidelSwitching.EssentialSingletonFamily
