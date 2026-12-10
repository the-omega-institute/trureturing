/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisSurfaceSupport
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisSurfaceSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a vertex-connected triangle complex with connected vertex links, any legal global axis colouring lies in one six-element orbit. Rational monomial vertex weights therefore cannot give a permanent of order four or higher. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFacePropagation
import D5.S3.Geometry.AngularReadouts.SharedSlotPermanentBarrier

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSurfaceSupport

open Equiv Finset MvPolynomial KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
set_option autoImplicit false
variable {V F T : Type}

def AtVertex (f : Faces V F) (v : V) (s : F) := ∃ i, f s i = v

def Meet (f : Faces V F) (s t : F) := ∃ v, AtVertex f v s ∧ AtVertex f v t

/-- Consecutive incident triangles in the link share an edge starting at the vertex. -/
def LinkStep (f : Faces V F) (v : V) (s t : F) :=
  ∃ i j k l : Fin 3, f s i = v ∧ f t k = v ∧ f s j = f t l ∧ f t l ≠ v

def ConnectedLinks (f : Faces V F) := ∀ v s t, AtVertex f v s → AtVertex f v t →
  Relation.ReflTransGen (LinkStep f v) s t

theorem link_touch {f : Faces V F} {v s t} (h : LinkStep f v s t) : Touch f s t := by
  obtain ⟨i,j,k,l,hi,hk,hl,ne⟩ := h
  exact ⟨i,j,k,l,fun eq => ne (eq ▸ hk),hi.trans hk.symm,hl⟩

theorem edge_connected (f : Faces V F) (seed : F)
    (connected : ∀ t, Relation.ReflTransGen (Meet f) seed t) (links : ConnectedLinks f) :
    ∀ t, Relation.ReflTransGen (Touch f) seed t := by
  intro t
  induction connected t with
  | refl => exact .refl
  | tail _ meet ih =>
    obtain ⟨v,hs,ht⟩ := meet
    apply ih.trans
    exact Relation.ReflTransGen.mono (fun _ _ h => link_touch h) _ _ (links v _ _ hs ht)

open scoped Classical in
noncomputable def weightSum [Fintype V] [Fintype F] (f : Faces V F)
    (e : V → Axis → T →₀ ℕ) (q : V → Axis → ℚ) : MvPolynomial T ℚ :=
  ∑ a : Solution f, ∏ v, monomial (e v (a.val v)) (q v (a.val v))

open scoped Classical in
theorem support_image [Fintype V] [Fintype F] (f : Faces V F)
    (e : V → Axis → T →₀ ℕ) (q : V → Axis → ℚ) :
    (weightSum f e q).support ⊆ univ.image (fun a : Solution f => ∑ v, e v (a.val v)) := by
  classical
  intro m hm
  obtain ⟨a,ha,hterm⟩ := exists_ne_zero_of_sum_ne_zero (by
    simpa only [weightSum,coeff_sum] using mem_support_iff.mp hm)
  rw [SharedSlotPermanentBarrier.prod_terms,coeff_monomial] at hterm
  split at hterm
  · exact mem_image.mpr ⟨a,ha,by assumption⟩
  · contradiction

open scoped Classical in
theorem support_le_solutions [Fintype V] [Fintype F] (f : Faces V F)
    (e : V → Axis → T →₀ ℕ) (q : V → Axis → ℚ) :
    (weightSum f e q).support.card ≤ Fintype.card (Solution f) := by
  exact (card_le_card (support_image f e q)).trans (card_image_le.trans_eq card_univ)

theorem support_le_six [Fintype V] [Fintype F] (f : Faces V F) (seed : F)
    (connected : ∀ t, Relation.ReflTransGen (Meet f) seed t) (links : ConnectedLinks f)
    (cover : ∀ v, ∃ t i, f t i = v) (e : V → Axis → T →₀ ℕ) (q : V → Axis → ℚ) :
    (weightSum f e q).support.card ≤ 6 := by
  classical
  apply (support_le_solutions f e q).trans
  by_cases h : Nonempty (Solution f)
  · rw [←Fintype.card_congr (orbit f seed (edge_connected f seed connected links) cover h.some)]
    simp [Axis,Fintype.card_perm,Nat.factorial]
  · have : IsEmpty (Solution f) := not_nonempty_iff.mp h
    simp

theorem permanent_obstruction [Fintype V] [Fintype F] (f : Faces V F) (seed : F)
    (connected : ∀ t, Relation.ReflTransGen (Meet f) seed t) (links : ConnectedLinks f)
    (cover : ∀ v, ∃ t i, f t i = v) {n : ℕ} (order : 4 ≤ n)
    (e : V → Axis → (Fin n × Fin n) →₀ ℕ) (q : V → Axis → ℚ) :
    weightSum f e q ≠ Statement.perm ℚ n := by
  intro eq
  have bound := support_le_six f seed connected links cover e q
  rw [eq,SharedSlotPermanentBarrier.permanent_card] at bound
  have lower := Nat.factorial_le order
  norm_num at lower
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSurfaceSupport
