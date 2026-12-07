/- GID: D5/S3/Geometry/AngularReadouts/ConcentricCutMessages
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ConcentricCutMessages
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At every cut the minimum one-way alphabet counts products of nonempty local right neighborhoods and one rejection message exactly when attainable. -/
import D5.S3.Geometry.AngularReadouts.ConcentricCutRank

namespace D5.S3.Geometry.AngularReadouts.ConcentricCutMessages
open ConcentricCutRank ReachableSlotProfiles SingleWindowStates SingleWindowRank FreeSlotPolynomial
open NestedWindowRank (residue)
open Fintype (piFinset mem_piFinset)
set_option autoImplicit false

section Products
variable {k : ℕ} {Y : Fin k → Type} [∀ j, DecidableEq (Y j)]
variable (pool : (j : Fin k) → Finset (Finset (Y j)))

private def products := (piFinset pool).image piFinset

private theorem product_count (inhabitedRow : ∀ j, (pool j).Nonempty) :
    (products pool).card = (∏ j, ((pool j).erase ∅).card) + if ∃ j, ∅ ∈ pool j then 1 else 0 := by
  let live (j : Fin k) := (pool j).erase ∅
  have factors {s : (j : Fin k) → Finset (Y j)} (h : s ∈ piFinset live) (j : Fin k) :
      (s j).Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (mem_piFinset.mp h j)).1
  have inj : Set.InjOn (fun s : (j : Fin k) → Finset (Y j) => piFinset s) ↑(piFinset live) := by
    intro s hs t ht eq
    change piFinset s = piFinset t at eq
    funext j
    rw [← Fintype.eval_image_piFinset s j (fun i _ => factors hs i),eq,
      Fintype.eval_image_piFinset t j (fun i _ => factors ht i)]
  have kept : (products pool).erase ∅ = (piFinset live).image piFinset := by
    ext p
    constructor
    · intro hp
      obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hp
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
      have h := Fintype.piFinset_nonempty.mp (Finset.nonempty_iff_ne_empty.mpr hn)
      exact Finset.mem_image.mpr ⟨s,mem_piFinset.mpr fun j =>
        Finset.mem_erase.mpr ⟨(h j).ne_empty,mem_piFinset.mp hs j⟩,rfl⟩
    · intro hp
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_erase.mpr ⟨(Fintype.piFinset_nonempty.mpr (factors hs)).ne_empty,
        Finset.mem_image.mpr ⟨s,mem_piFinset.mpr (fun j =>
          (Finset.mem_erase.mp (mem_piFinset.mp hs j)).2),rfl⟩⟩
  have countLive : ((products pool).erase ∅).card = ∏ j, (live j).card := by
    rw [kept,Finset.card_image_of_injOn inj,Fintype.card_piFinset]
  have dead : ∅ ∈ products pool ↔ ∃ j, ∅ ∈ pool j := by
    constructor
    · intro h
      obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp h
      obtain ⟨j,hj⟩ := Fintype.piFinset_eq_empty.mp eq
      exact ⟨j,hj ▸ mem_piFinset.mp hs j⟩
    · rintro ⟨j,hj⟩
      choose s hs using inhabitedRow
      let t := Function.update s j ∅
      refine Finset.mem_image.mpr ⟨t,mem_piFinset.mpr ?_,Fintype.piFinset_eq_empty.mpr ⟨j,by simp [t]⟩⟩
      intro i
      by_cases h : i=j
      · subst i; simpa [t] using hj
      · simpa [t,Function.update_of_ne h] using hs i
  by_cases h : ∃ j, ∅ ∈ pool j
  · rw [ite_eq_left h,←countLive,Finset.card_erase_add_one (dead.mpr h)]
  · rw [ite_eq_right h,add_zero,←countLive,Finset.erase_eq_of_notMem (fun q => h (dead.mp q))]

end Products

private def neighborsOn (c : Fin 3) (right : Finset State) (s : State) : Finset ↥right :=
  Finset.univ.filter fun t => hit (residue c) s t.val=true

private def rowsOn (c : Fin 3) (left right : Finset State) := left.image (neighborsOn c right)

private abbrev neighborhood (c : Fin 3) (n : ℕ) := neighborsOn c (reached n)
def rows (c : Fin 3) (n u : ℕ) := rowsOn c (reached n) (reached u)

/-- The first entry counts distinct nonempty neighborhoods. The second records rejection. -/
theorem local_counts : ∀ (c : Fin 3) (t : Fin 9),
    let r := rows c t.val (8-t.val)
    ((r.erase ∅).card, decide (∅ ∈ r)) =
      ((if c=0 then #[1,5,15,26,27,27,27,27,1] else #[1,5,12,14,14,14,14,14,1])[t.val]!,
        decide (t.val=8)) := by
  simp only [rows,reached_levels]
  decide +kernel

variable {k : ℕ} (cs : Fin k → Fin 3) (m : Mask k)
abbrev localRows (j : Fin k) := rows (cs j) (Count m true j) (Count m false j)

private def packets := products (localRows cs m)
def Message := ↥(packets cs m)
instance : Fintype (Message cs m) := inferInstanceAs (Fintype ↥(packets cs m))

def count := (∏ j, ((localRows cs m j).erase ∅).card) +
  if ∃ j, ∅ ∈ localRows cs m j then 1 else 0

theorem cardinal : Fintype.card (Message cs m) = count cs m := by
  change Fintype.card ↥(packets cs m) = _
  rw [Fintype.card_coe]
  apply product_count
  intro j
  let s : States (Count m true j) := index (fun _ => ⟨(0,0),by decide⟩)
  exact ⟨_,Finset.mem_image.mpr ⟨s.val,s.property,rfl⟩⟩

noncomputable def encode (l : Side m true → Name) : Message cs m :=
  ⟨piFinset (fun j => neighborhood (cs j) (Count m false j) (indices m true l j).val),
    Finset.mem_image.mpr ⟨_,mem_piFinset.mpr (fun j =>
      Finset.mem_image.mpr ⟨_,(indices m true l j).property,rfl⟩),rfl⟩⟩

noncomputable def decode (p : Message cs m) (r : Side m false → Name) :=
  decide (indices m false r ∈ p.val)

theorem correct (l : Side m true → Name) (r : Side m false → Name) :
    decode cs m (encode cs m l) r = ConcentricSlotFormula.accepts cs (join m l r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decode,encode,decide_eq_true_eq,mem_piFinset,neighborhood,neighborsOn,Finset.mem_filter,
    Finset.mem_univ,true_and,accepts_iff]

theorem represented : Function.Surjective (encode cs m) := by
  intro p
  obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp p.property
  have attainable (j : Fin k) : ∃ q : States (Count m true j), neighborhood (cs j) (Count m false j) q.val=s j := by
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (mem_piFinset.mp hs j)
    exact ⟨⟨v,hv⟩,eq⟩
  choose q hq using attainable
  obtain ⟨l,hl⟩ := allIndices m true q
  exact ⟨l,Subtype.ext (by simpa only [encode,hl,hq] using eq)⟩

theorem decode_injective : Function.Injective (decode cs m) := by
  intro p q eq
  apply Subtype.ext
  apply Finset.ext
  intro t
  obtain ⟨r,rfl⟩ := allIndices m false t
  simpa only [decode,decide_eq_decide] using congrFun eq r

/-- Any two different packets disagree on an attainable right-side record. -/
theorem optimal {M : Type} [Fintype M] (send : (Side m true → Name) → M)
    (receive : M → (Side m false → Name) → Bool)
    (exactAnswer : ∀ l r, receive (send l) r = ConcentricSlotFormula.accepts cs (join m l r)) :
    count cs m ≤ Fintype.card M := by
  classical
  choose rep hrep using represented cs m
  rw [←cardinal]
  apply Fintype.card_le_of_injective (fun p => send (rep p))
  intro p q eq
  change send (rep p) = send (rep q) at eq
  apply decode_injective
  funext r
  rw [←hrep p,←hrep q,correct,correct,←exactAnswer,←exactAnswer,eq]

end D5.S3.Geometry.AngularReadouts.ConcentricCutMessages
