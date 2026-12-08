/- GID: D5/S3/Geometry/AngularReadouts/FixedSlotThreeColor
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FixedSlotThreeColor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sparse three-coloring reduces to legal equality windows for every non-diagonal slot by adjoining six mutually adjacent colors when its palette has size nine. -/
import D5.S3.Geometry.AngularReadouts.FixedSlotColoring

namespace D5.S3.Geometry.AngularReadouts.FixedSlotThreeColor
open IntervalTape FreeSlotPolynomial PartialSlotFeasibility FixedSlotWalk FixedSlotColoring
set_option autoImplicit false
variable {V : Type*}

def Colorable (q : ℕ) (es : List (V × V)) := ∃ c : V → Fin q, ∀ e ∈ es, c e.1 ≠ c e.2

private def clique (k : ℕ) : List (Fin k × Fin k) :=
  ((List.finRange k).product (List.finRange k)).filter (fun e => decide (e.1 < e.2))

private theorem clique_mem {k : ℕ} (i j : Fin k) : (i,j) ∈ clique k ↔ i<j := by
  simp [clique]

private def original {k : ℕ} (e : V × V) : (V ⊕ Fin k) × (V ⊕ Fin k) := (.inl e.1,.inl e.2)
private def crossEdge {k : ℕ} (e : V × Fin k) : (V ⊕ Fin k) × (V ⊕ Fin k) := (.inl e.1,.inr e.2)
private def freshEdge {k : ℕ} (e : Fin k × Fin k) : (V ⊕ Fin k) × (V ⊕ Fin k) := (.inr e.1,.inr e.2)

def augmentWith (k : ℕ) (vs : List V) (es : List (V × V)) : List ((V ⊕ Fin k) × (V ⊕ Fin k)) :=
  es.map original ++ (vs ×ˢ List.finRange k).map crossEdge ++ (clique k).map freshEdge

abbrev augment := augmentWith (V:=V) 6

theorem augmented_size (vs : List V) (es : List (V × V)) :
    (augment vs es).length = es.length + 6*vs.length + 15 := by
  have len : (vs ×ˢ List.finRange 6).length=vs.length*6 := by simpa using List.length_product vs (List.finRange 6)
  simp [augment,augmentWith,show (clique 6).length=15 by decide,len,Nat.mul_comm,Nat.add_assoc]

theorem five_size (vs : List V) (es : List (V × V)) :
    (augmentWith 5 vs es).length = es.length + 5*vs.length + 10 := by
  have len : (vs ×ˢ List.finRange 5).length=vs.length*5 := by simpa using List.length_product vs (List.finRange 5)
  simp [augmentWith,show (clique 5).length=10 by decide,len,Nat.mul_comm,Nat.add_assoc]

theorem five_cover (vs : List V) (es : List (V × V)) (listed : ∀ v, v ∈ vs)
    (u : V ⊕ Fin 5) : ∃ e ∈ augmentWith 5 vs es, u=e.1 ∨ u=e.2 := by
  cases u with
  | inl v =>
    refine ⟨crossEdge (v,0),?_,Or.inl rfl⟩
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_product.mpr ⟨listed v,List.mem_finRange (0 : Fin 5)⟩)))
  | inr i =>
    have all : ∀ j : Fin 5, ∃ e ∈ clique 5, j=e.1 ∨ j=e.2 := by decide
    obtain ⟨e,he,h⟩ := all i
    refine ⟨freshEdge e,List.mem_append_right _ (List.mem_map_of_mem he),?_⟩
    rcases h with h|h <;> simp [freshEdge,h]

theorem restrictions {C : Type*} {k : ℕ} (vs : List V) (es : List (V × V)) (c : (V ⊕ Fin k) → C) :
    (∀ e ∈ augmentWith k vs es, c e.1 ≠ c e.2) ↔
      (∀ e ∈ es, c (.inl e.1) ≠ c (.inl e.2)) ∧
      (∀ v ∈ vs, ∀ i : Fin k, c (.inl v) ≠ c (.inr i)) ∧
      Function.Injective (fun i : Fin k => c (.inr i)) := by
  simp only [augmentWith,List.forall_mem_append,List.forall_mem_map,original,crossEdge,freshEdge]
  constructor
  · rintro ⟨⟨old,cross⟩,inside⟩
    refine ⟨old,fun v hv i => cross (v,i) (List.mem_product.mpr ⟨hv,List.mem_finRange i⟩),?_⟩
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact inside (i,j) ((clique_mem i j).mpr h) eq
    · exact inside (j,i) ((clique_mem j i).mpr h) eq.symm
  · rintro ⟨old,cross,inj⟩
    exact ⟨⟨old,fun p hp => cross _ (List.mem_product.mp hp).1 _⟩,
      fun p hp eq => (clique_mem p.1 p.2 |>.mp hp).ne (inj eq)⟩

/-- Vertices absent from both the join list and all original edges may be colored arbitrarily. -/
theorem joined (vs : List V) (es : List (V × V))
    (cover : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) :
    Colorable 9 (augment vs es) ↔ Colorable 3 es := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨old,cross,inj⟩ := (restrictions vs es c).mp hc
    let used := Finset.univ.image (fun i : Fin 6 => c (.inr i))
    have six : used.card = 6 := by simp [used,Finset.card_image_of_injective _ inj]
    have three : usedᶜ.card = 3 := by rw [Finset.card_compl,six]; decide
    let number := usedᶜ.equivFinOfCardEq three
    have free (v : V) (hv : v ∈ vs) : c (.inl v) ∈ usedᶜ := by
      apply Finset.mem_compl.mpr
      rintro h
      obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
      exact cross v hv i eq.symm
    let color (v : V) := if hv : v ∈ vs then number ⟨_,free v hv⟩ else 0
    refine ⟨color,fun e he eq => ?_⟩
    obtain ⟨hu,hv⟩ := cover e he
    simp only [color,hu,hv,dite_eq_left] at eq
    exact old e he (congrArg Subtype.val (number.injective eq))
  · rintro ⟨c,hc⟩
    let pal : Fin 3 ⊕ Fin 6 ≃ Fin 9 := finSumFinEquiv
    let f : (V ⊕ Fin 6) → Fin 9 := Sum.elim (fun v => pal (.inl (c v))) (fun i => pal (.inr i))
    refine ⟨f,(restrictions vs es f).mpr ⟨?_,?_,?_⟩⟩
    · exact fun e he eq => hc _ he (Sum.inl.inj (pal.injective eq))
    · exact fun _ _ _ eq => Sum.inl_ne_inr (pal.injective eq)
    · exact fun _ _ eq => Sum.inr.inj (pal.injective eq)

variable [DecidableEq V]

/-- Only vertices actually occurring in the binary edge list need universal neighbors. -/
def incident (es : List (V × V)) : List V := (es.map Prod.fst ++ es.map Prod.snd).dedup

private theorem covers (es : List (V × V)) (e : V × V) (he : e ∈ es) :
    e.1 ∈ incident es ∧ e.2 ∈ incident es := by
  simp only [incident,List.mem_dedup,List.mem_append]
  exact ⟨Or.inl (List.mem_map_of_mem he),Or.inr (List.mem_map_of_mem he)⟩

theorem incident_bound (es : List (V × V)) : (incident es).length ≤ 2*es.length := by
  simpa [incident,two_mul] using (List.dedup_sublist (es.map Prod.fst ++ es.map Prod.snd)).length_le

private def tapeFor (s : Name) (es : List (V × V)) : ℕ × List Window :=
  (frameCount s es,compile s es)

def tape (s : Name) (es : List (V × V)) : ℕ × List Window :=
  if colors (delta s)=3 then tapeFor s es else tapeFor s (augment (incident es) es)

private theorem fixed (s : Name) (hs : delta s ≠ 0) (es : List (V × V)) :
    feasible (n:=(tapeFor s es).1) (fun _ => some s) (tapeFor s es).2 ↔
    Colorable (colors (delta s)) es := correct s hs es

/-- Both branches reduce the same three-colorability predicate to the native gate semantics. -/
theorem reduction (s : Name) (hs : delta s ≠ 0) (es : List (V × V)) :
    feasible (n:=(tape s es).1) (fun _ => some s) (tape s es).2 ↔ Colorable 3 es := by
  let accepts (out : ℕ × List Window) := feasible (n:=out.1) (fun _ => some s) out.2
  change accepts (tape s es) ↔ Colorable 3 es
  by_cases h : colors (delta s)=3
  · simp only [tape,ite_eq_left h]
    exact (fixed s hs es).trans ((congrArg (fun q => Colorable q es) h).to_iff)
  · have nine : colors (delta s) = 9 := by unfold colors at *; split at * <;> simp_all
    simp only [tape,ite_eq_right h]
    let es' := augment (incident es) es
    exact (fixed s hs es').trans (((congrArg (fun q => Colorable q es') nine).to_iff).trans (joined _ es (covers es)))

theorem resources (s : Name) (es : List (V × V)) :
    (tape s es).1 ≤ 195*es.length+225 ∧ (tape s es).2.length ≤ 26*es.length+30 ∧
    ∀ w ∈ (tape s es).2, Fits (tape s es).1 w ∧ w.color=0 := by
  unfold tape
  split <;> rename_i h
  · obtain ⟨hf,hw⟩ := size s es
    rw [h] at hf
    exact ⟨by simp [tapeFor,hf]; omega,by simp [tapeFor,hw]; omega,legal s es⟩
  · have nine : colors (delta s)=9 := by unfold colors at *; split at * <;> simp_all
    obtain ⟨hf,hw⟩ := size s (augment (incident es) es)
    rw [nine,augmented_size] at hf
    rw [augmented_size] at hw
    have bound := incident_bound es
    exact ⟨by simp [tapeFor,hf]; omega,by simp [tapeFor,hw]; omega,legal s _⟩

end D5.S3.Geometry.AngularReadouts.FixedSlotThreeColor
