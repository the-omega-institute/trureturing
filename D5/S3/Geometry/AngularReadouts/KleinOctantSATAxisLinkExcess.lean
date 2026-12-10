/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisLinkExcess
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisLinkExcess
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A root permutation and one relative orientation bit per extra vertex-link component determine an entire triangle colouring. A rational monomial projection to the permanent requires at least as many possible codes as permutations. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSurfaceSupport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisLinkExcess

open Equiv KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation KleinOctantSATAxisSurfaceSupport
set_option autoImplicit false
variable {V F : Type} {f : Faces V F}

/-- Choose one incident face in each sector. A redundant cover also gives an upper bound. -/
structure Sectors (f : Faces V F) (k : V → ℕ) where
  rep (v : V) : Fin (k v + 1) → F
  incident (v i) : AtVertex f v (rep v i)
  covers (v s) : AtVertex f v s → ∃ i, Relation.ReflTransGen (LinkStep f v) s (rep v i)

private def orientation (p : Axis → Axis) : Bool := decide (p 1 = p 0 + 1)

private theorem from_corner : ∀ p q : Axis → Axis, Function.Injective p → Function.Injective q →
    ∀ i, p i = q i → orientation p = orientation q → ∀ j, p j = q j := by
  unfold Function.Injective orientation
  decide

private abbrev Agrees (a b : Solution f) (s : F) := ∀ i, a.val (f s i) = b.val (f s i)
private def hand (a : Solution f) (s : F) := orientation (a.val ∘ f s)

private theorem along_link (a b : Solution f) {v s t} (path : Relation.ReflTransGen (LinkStep f v) s t) :
    Agrees a b s ↔ Agrees a b t := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    apply ih.trans
    constructor
    · exact propagate f a b (link_touch step)
    · obtain ⟨i,j,k,l,hi,hk,hl,ne⟩ := step
      exact propagate f a b (link_touch ⟨k,l,i,j,hk,hi,hl.symm,hl ▸ ne⟩)

private theorem hand_eq (a b : Solution f) {s} (h : Agrees a b s) : hand a s = hand b s :=
  congrArg orientation (funext h)

private theorem across_vertex (a b : Solution f) {s t v}
    (hs : AtVertex f v s) (ht : AtVertex f v t)
    (relative : (hand a s == hand a t) = (hand b s == hand b t)) :
    Agrees a b s ↔ Agrees a b t := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  have bits : ∀ p q r u : Bool, (p == q) = (r == u) → (p = r ↔ q = u) := by decide
  have h := bits _ _ _ _ relative
  constructor
  · intro eq
    apply from_corner _ _ (a.property t) (b.property t) j _ (h.mp (hand_eq a b eq))
    simpa only [Function.comp_apply,hj,←hi] using eq i
  · intro eq
    apply from_corner _ _ (a.property s) (b.property s) i _ (h.mpr (hand_eq a b eq))
    simpa only [Function.comp_apply,hi,←hj] using eq j

variable {k : V → ℕ}

def bit (sectors : Sectors f k) (a : Solution f) (p : (v : V) × Fin (k v)) : Bool :=
  hand a (sectors.rep p.1 0) == hand a (sectors.rep p.1 p.2.succ)

private theorem meet_transfer (sectors : Sectors f k) (a b : Solution f)
    (same : bit sectors a = bit sectors b) {s t} (meet : Meet f s t) : Agrees a b s ↔ Agrees a b t := by
  obtain ⟨v,hs,ht⟩ := meet
  have toBase (u : F) (hu : AtVertex f v u) : Agrees a b u ↔ Agrees a b (sectors.rep v 0) := by
    obtain ⟨i,path⟩ := sectors.covers v u hu
    apply (along_link a b path).trans
    refine Fin.cases Iff.rfl (fun j => ?_) i
    exact (across_vertex a b (sectors.incident v 0) (sectors.incident v j.succ)
      (congrFun same ⟨v,j⟩)).symm
  exact (toBase s hs).trans (toBase t ht).symm

private noncomputable def rootFrame (seed : F) (a : Solution f) : Perm Axis :=
  Equiv.ofBijective (a.val ∘ f seed) ⟨a.property seed,Finite.surjective_of_injective (a.property seed)⟩

noncomputable def code (sectors : Sectors f k) (seed : F)
    (connected : ∀ t, Relation.ReflTransGen (Meet f) seed t) :
    Solution f ↪ Perm Axis × (((v : V) × Fin (k v)) → Bool) where
  toFun a := (rootFrame seed a,bit sectors a)
  inj' := by
    intro a b h
    have same := congrArg Prod.snd h
    have root : Agrees a b seed := fun i => congrArg (fun p : Perm Axis => p i) (congrArg Prod.fst h)
    have onFace (t : F) : Agrees a b t := by
      induction connected t with
      | refl => exact root
      | tail _ meet ih => exact (meet_transfer sectors a b same meet).mp ih
    apply Subtype.ext
    funext v
    obtain ⟨i,atVertex⟩ := sectors.incident v 0
    simpa only [atVertex] using onFace (sectors.rep v 0) i

open scoped Classical in
theorem count [Fintype V] [Fintype F] (sectors : Sectors f k) (seed : F)
    (connected : ∀ t, Relation.ReflTransGen (Meet f) seed t) :
    Fintype.card (Solution f) ≤ 6 * 2 ^ (∑ v, k v) := by
  apply (Fintype.card_le_of_injective _ (code sectors seed connected).injective).trans_eq
  simp [Fintype.card_perm,Fintype.card_sigma,Axis,Nat.factorial]

theorem permanent_budget [Fintype V] [Fintype F] (sectors : Sectors f k) (seed : F)
    (connected : ∀ t, Relation.ReflTransGen (Meet f) seed t) {n : ℕ}
    (e : V → Axis → (Fin n × Fin n) →₀ ℕ) (q : V → Axis → ℚ)
    (realizes : weightSum f e q = Statement.perm ℚ n) : n.factorial ≤ 6 * 2 ^ (∑ v, k v) := by
  have h := (support_le_solutions f e q).trans (count sectors seed connected)
  rwa [realizes,SharedSlotPermanentBarrier.permanent_card] at h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisLinkExcess
