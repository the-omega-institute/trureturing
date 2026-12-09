/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOccurrenceChains
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOccurrenceChains
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Linking each occurrence to its previous occurrence, starting at its variable, imposes exactly the original literal equalities. Each source and each destination is used once at most. -/
import D5.S3.Geometry.AngularReadouts.ExactOneRookBlocks
import Mathlib.Data.List.FinRange

namespace D5.S3.Geometry.AngularReadouts.ExactOneOccurrenceChains
open ExactOneRookBlocks
set_option autoImplicit false

abbrev Occ (m : ℕ) := Fin m × Fin 3
abbrev Vertex (v m : ℕ) := Fin v ⊕ Occ m

def occurrences (m : ℕ) : List (Occ m) := List.ofFn finProdFinEquiv.symm

private def advance {v m : ℕ} (F : Formula v m) (last : Fin v → Vertex v m) (o : Occ m) :=
  Function.update last (F o.1 o.2) (Sum.inr o)

def walk {v m : ℕ} (F : Formula v m) (last : Fin v → Vertex v m) :
    List (Occ m) → List (Vertex v m × Occ m)
  | [] => []
  | o::os => (last (F o.1 o.2),o)::walk F (advance F last o) os

def chains {v m : ℕ} (F : Formula v m) := walk F Sum.inl (occurrences m)

private theorem invariance {v m : ℕ} (F : Formula v m) (P : Vertex v m → Prop) (os : List (Occ m))
    (last : Fin v → Vertex v m) :
    (∀ l ∈ walk F last os, P l.1 ↔ P (.inr l.2)) ↔
      ∀ o∈os, P (last (F o.1 o.2)) ↔ P (.inr o) := by
  induction os generalizing last with
  | nil => simp [walk]
  | cons o os ih =>
    simp only [walk,List.forall_mem_cons,ih]
    apply and_congr_right
    intro head
    apply forall_congr'; intro p
    apply forall_congr'; intro _
    by_cases eq : F p.1 p.2=F o.1 o.2
    · simp [advance,eq,head]
    · simp [advance,eq]

theorem chain_iff {v m : ℕ} (F : Formula v m) (P : Vertex v m → Prop) :
    (∀ l∈chains F, P l.1 ↔ P (.inr l.2)) ↔ ∀ c t, P (.inl (F c t)) ↔ P (.inr (c,t)) := by
  rw [chains,invariance]
  have mem (o : Occ m) : o∈occurrences m := List.mem_ofFn.mpr (finProdFinEquiv.symm.surjective o)
  exact ⟨fun h c t => h (c,t) (mem _),fun h o _ => h o.1 o.2⟩

private theorem origin {v m : ℕ} (F : Formula v m) (last : Fin v → Vertex v m) (os : List (Occ m))
    (l : Vertex v m × Occ m) (hl : l∈walk F last os) :
    (∃ x, last x=l.1) ∨ ∃ t∈os, Sum.inr t=l.1 := by
  induction os generalizing last with
  | nil => simp [walk] at hl
  | cons o os ih =>
    rcases List.mem_cons.mp hl with rfl|mem
    · exact Or.inl ⟨_,rfl⟩
    · rcases ih _ mem with ⟨x,h⟩|⟨t,ht,h⟩
      · by_cases eq : x=F o.1 o.2
        · exact Or.inr ⟨o,List.mem_cons_self,by simpa [advance,eq] using h⟩
        · exact Or.inl ⟨x,by simpa [advance,eq] using h⟩
      · exact Or.inr ⟨t,List.mem_cons_of_mem _ ht,h⟩

private theorem sources {v m : ℕ} (F : Formula v m) (os : List (Occ m)) (last : Fin v → Vertex v m)
    (inj : Function.Injective last) (fresh : ∀ x t, t∈os → last x≠.inr t) (nd : os.Nodup) :
    ((walk F last os).map Prod.fst).Nodup := by
  induction os generalizing last with
  | nil => simp [walk]
  | cons o os ih =>
    obtain ⟨new,rest⟩ := List.nodup_cons.mp nd
    have clean (x) := fresh x o List.mem_cons_self
    simp only [walk,List.map_cons,List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨l,hl,eq⟩ := List.mem_map.mp mem
      rcases origin F _ os l hl with ⟨x,h⟩|⟨t,ht,h⟩
      · have same := h.trans eq
        by_cases hx : x=F o.1 o.2
        · exact clean _ (by simpa [advance,hx] using same.symm)
        · exact hx (inj (by simpa [advance,hx] using same))
      · exact fresh _ t (List.mem_cons_of_mem _ ht) (h.trans eq).symm
    · apply ih _ _ _ rest
      · intro x y eq
        by_cases hx : x=F o.1 o.2 <;> by_cases hy : y=F o.1 o.2
        · exact hx.trans hy.symm
        · exact False.elim (clean y (by simpa [advance,hx,hy] using eq.symm))
        · exact False.elim (clean x (by simpa [advance,hx,hy] using eq))
        · exact inj (by simpa [advance,hx,hy] using eq)
      · intro x t ht
        by_cases hx : x=F o.1 o.2
        · simpa [advance,hx] using (show o≠t from fun eq => new (eq ▸ ht))
        · simpa [advance,hx] using fresh x t (List.mem_cons_of_mem _ ht)

private theorem destinations {v m : ℕ} (F : Formula v m) (os : List (Occ m)) (last : Fin v → Vertex v m) :
    (walk F last os).map Prod.snd=os := by
  induction os generalizing last with
  | nil => rfl
  | cons o os ih => simp [walk,ih]

theorem endpoints {v m : ℕ} (F : Formula v m) :
    ((chains F).map Prod.fst).Nodup ∧ ((chains F).map Prod.snd).Nodup := by
  have nd : (occurrences m).Nodup := List.nodup_ofFn_ofInjective finProdFinEquiv.symm.injective
  exact ⟨sources _ _ _ Sum.inl_injective (fun _ _ _ => Sum.inl_ne_inr) nd,
    (destinations F (occurrences m) Sum.inl).symm ▸ nd⟩

theorem length_chains {v m : ℕ} (F : Formula v m) : (chains F).length=m*3 := by
  simpa [chains,occurrences] using congrArg List.length (destinations F (occurrences m) Sum.inl)

end D5.S3.Geometry.AngularReadouts.ExactOneOccurrenceChains
