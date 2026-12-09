/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRookMasks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRookMasks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One occupancy check per column and pairwise exclusions in each row force exactly the permutation boards. The monotone clause count is q plus q times binomial(q,2). -/
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseBits

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRookMasks
set_option autoImplicit false

open KleinOctantClauseBits TernarySupportTransfer
variable {q : ℕ}
abbrev Pair (q : ℕ) := {p : Fin q × Fin q // p.1 < p.2}
abbrev Test (q : ℕ) := Fin q ⊕ (Fin q × Pair q)
def cell (i j : Fin q) : Fin (q*q) := finProdFinEquiv (i,j)
def polarity : Test q → Bool := Sum.elim (fun _ => true) (fun _ => false)
def mask : Test q → KleinOctantClauseBits.Mask (q*q)
  | .inl j => fun t => decide ((finProdFinEquiv.symm t).2=j)
  | .inr (i,p) => fun t => decide (t=cell i p.val.1 ∨ t=cell i p.val.2)

theorem length (q : ℕ) : Fintype.card (Test q)=q+q*(q.choose 2) := by
  classical
  have h : Fintype.card (Pair q)=q.choose 2 := by
    rw [Fintype.card_subtype]
    simpa using (Fintype.card_product_filter_lt (α:=Fin q))
  simp [Test,h]

theorem nonempty (hq : 0<q) (c : Test q) : 0<full (mask c) := by
  have hit : ∃ t, mask c t=true := by
    rcases c with j|⟨i,p⟩
    · exact ⟨cell ⟨0,hq⟩ j,by simp [mask,cell]⟩
    · exact ⟨cell i p.val.1,by simp [mask]⟩
  obtain ⟨t,ht⟩ := hit
  have pickedEq : keep (mask c) (ones (mask c))=ones (mask c) := by
    funext j; cases e : mask c j <;> simp [keep,ones,e]
  have h := (compare (mask c) (ones (mask c)) true).mp ⟨t,ht,by simp [ones,ht]⟩
  simpa [picked,full,pickedEq] using h

private theorem col (x : Bits (q*q)) (j : Fin q) :
    sat (polarity (.inl j)) (mask (.inl j)) x ↔ ∃ i, x (cell i j)=1 := by
  constructor
  · rintro ⟨t,h,one⟩
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective t
    have e : k=j := by simpa [mask] using h
    exact ⟨i,e ▸ one⟩
  · rintro ⟨i,h⟩
    exact ⟨cell i j,by simp [mask,cell],h⟩

private theorem pair (x : Bits (q*q)) (i : Fin q) (p : Pair q) :
    sat (polarity (.inr (i,p))) (mask (.inr (i,p))) x ↔
      x (cell i p.val.1)=0 ∨ x (cell i p.val.2)=0 := by
  constructor
  · rintro ⟨t,hit,zero⟩
    have eq : t=cell i p.val.1 ∨ t=cell i p.val.2 := by simpa [mask] using hit
    rcases eq with rfl|rfl
    · exact Or.inl zero
    · exact Or.inr zero
  · rintro (h|h)
    · exact ⟨_,by simp [mask],h⟩
    · exact ⟨_,by simp [mask],h⟩

def board (σ : Equiv.Perm (Fin q)) : Bits (q*q) := fun t =>
  let ij := finProdFinEquiv.symm t
  if ij.1=σ ij.2 then 1 else 0

@[simp] theorem board_cell (σ : Equiv.Perm (Fin q)) (i j : Fin q) :
    board σ (cell i j)=if i=σ j then 1 else 0 := by simp [board,cell]

theorem board_ok (σ : Equiv.Perm (Fin q)) (c : Test q) : sat (polarity c) (mask c) (board σ) := by
  rcases c with j|⟨i,p⟩
  · exact (col ..).mpr ⟨σ j,by simp⟩
  · apply (pair ..).mpr
    by_cases e : i=σ p.val.1
    · have ne : i≠σ p.val.2 := fun h => p.property.ne (σ.injective (e.symm.trans h))
      exact Or.inr (by simp [ne])
    · exact Or.inl (by simp [e])

theorem board_injective : Function.Injective (@board q) := by
  intro σ τ h
  apply Equiv.ext
  intro j
  by_contra ne
  have e := congrFun h (cell (σ j) j)
  simp [ne] at e

theorem decode (x : Bits (q*q)) (ok : ∀ c : Test q, sat (polarity c) (mask c) x) :
    ∃ σ : Equiv.Perm (Fin q), x=board σ := by
  classical
  choose f hf using (fun j => (col x j).mp (ok (.inl j)))
  have unique (i j k : Fin q) (a : x (cell i j)=1) (b : x (cell i k)=1) : j=k := by
    have rule (u v : Fin q) (lt : u<v) := (pair x i ⟨(u,v),lt⟩).mp (ok (.inr (i,⟨(u,v),lt⟩)))
    rcases lt_trichotomy j k with lt|eq|gt
    · simpa [a,b] using rule j k lt
    · exact eq
    · simpa [a,b] using rule k j gt
  have inj : Function.Injective f := by
    intro j k eq
    exact unique (f j) j k (hf j) (eq ▸ hf k)
  let σ := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨σ,?_⟩
  funext t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
  change x (cell i j)=board σ (cell i j)
  rw [board_cell]
  by_cases e : i=σ j
  · subst i; simpa using (show x (cell (σ j) j)=1 from hf j)
  · simp only [e,ite_false]
    obtain ⟨k,hk⟩ := σ.surjective i
    have h := hf k
    change x (cell (σ k) k)=1 at h
    rw [hk] at h
    have ne : x (cell i j)≠1 := fun hj => e (hk.symm.trans (congrArg σ (unique i k j h hj)))
    have hlt := (x (cell i j)).isLt
    have hn : (x (cell i j)).val≠1 := fun w => ne (Fin.ext w)
    exact Fin.ext (show (x (cell i j)).val=0 by omega)


end D5.S3.Geometry.AngularReadouts.KleinOctantRookMasks
