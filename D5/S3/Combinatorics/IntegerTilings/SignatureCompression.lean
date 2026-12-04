/- GID: D5/S3/Combinatorics/IntegerTilings/SignatureCompression
   generality: G
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/SignatureCompression
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Preserve the packing ratio when compressing all unused digit depths. -/
import D5.S3.Combinatorics.IntegerTilings.DigitDeletion
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.BigOperators

namespace BKT

open DigitDeletion Function Finset
open scoped BigOperators

abbrev Words {I : Type} (base height : I → ℕ) := (i : I) → Fin (height i) → Fin (base i)

noncomputable def prefixLengths {I : Type} {base height : I → ℕ}
    (x y : Words base height) : I → ℕ :=
  fun i => commonPrefixLength (x i) (y i)

noncomputable def signatureGraph {I : Type} (base height : I → ℕ) (F : Finset (I → ℕ)) :
    SimpleGraph (Words base height) where
  Adj x y := x ≠ y ∧ prefixLengths x y ∈ F
  symm.symm x y := by
    rintro ⟨hne, edge⟩
    have he : prefixLengths x y = prefixLengths y x :=
      funext fun i => commonPrefixLength_comm (x i) (y i)
    exact ⟨hne.symm, he ▸ edge⟩
  loopless.irrefl _ := fun h => h.1 rfl

private theorem indepNum_le_of_equiv {U T : Type*} [Finite T] (A : SimpleGraph U)
    (B : SimpleGraph T) (f : U ≃ T) (hf : ∀ x y, A.Adj x y ↔ B.Adj (f x) (f y)) :
    A.indepNum ≤ B.indepNum := by
  classical
  obtain ⟨s, hs⟩ := A.exists_isNIndepSet_indepNum
  have hi : B.IsIndepSet (s.map f.toEmbedding : Finset T) := by
    intro x hx y hy hne hedge
    have hxs := Finset.mem_map_equiv.mp hx
    have hys := Finset.mem_map_equiv.mp hy
    apply hs.isIndepSet hxs hys (fun h => hne (f.symm.injective h))
    apply (hf _ _).mpr
    simpa using hedge
  simpa [hs.card_eq] using hi.card_le_indepNum

theorem indepNum_congr {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : V ≃ W)
    (adj : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) : G.indepNum = H.indepNum :=
  le_antisymm (indepNum_le_of_equiv G H e adj)
    (indepNum_le_of_equiv H G e.symm fun x y => by
      simpa using (adj (e.symm x) (e.symm y)).symm)

def depths {I : Type} [DecidableEq (I → ℕ)] (F : Finset (I → ℕ)) (i : I) : Finset ℕ :=
  F.image fun f => f i

def depthRank (D : Finset ℕ) (d : ℕ) : ℕ := (D.filter (· < d)).card

def ranks {I : Type} [DecidableEq (I → ℕ)] (F : Finset (I → ℕ)) : Finset (I → ℕ) :=
  F.image fun f i => depthRank (depths F i) (f i)

def cutDepth (j d : ℕ) : ℕ := if d < j then d else d - 1

private theorem cut_restore (j d : ℕ) : cutDepth j (restoreDepth j d) = d := by
  unfold cutDepth restoreDepth
  split <;> (try split) <;> omega

private theorem restore_cut (j d : ℕ) (hne : d ≠ j) : restoreDepth j (cutDepth j d) = d := by
  unfold cutDepth restoreDepth
  split <;> (try split) <;> omega

private theorem cut_lt_iff (j a b : ℕ) (ha : a ≠ j) (hb : b ≠ j) :
    cutDepth j a < cutDepth j b ↔ a < b := by
  unfold cutDepth
  split <;> (try split) <;> omega

def cutSignature {I : Type} [DecidableEq I] (i : I) (j : ℕ) (f : I → ℕ) : I → ℕ :=
  update f i (cutDepth j (f i))

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq (I → ℕ)]

private theorem split_indep {base height : I → ℕ} (F : Finset (I → ℕ)) (i : I)
    (j : Fin (height i)) (absent : j.val ∉ depths F i) :
    (signatureGraph base height F).indepNum = base i *
      (signatureGraph base (update height i (height i - 1)) (F.image (cutSignature i j.val))).indepNum := by
  classical
  let C := (k : {k : I // k ≠ i}) → Fin (height k) → Fin (base k)
  have hn : height i - 1 + 1 = height i := by have := j.isLt; omega
  let j' : Fin (height i - 1 + 1) := ⟨j.val, hn.symm ▸ j.isLt⟩
  let pack (d : ℕ) (x y : C) : I → ℕ :=
    fun k => if h : k = i then d else commonPrefixLength (x ⟨k, h⟩) (y ⟨k, h⟩)
  let forb (x y : C) (d : ℕ) : Prop := pack d x y ∈ F
  have symm (d : ℕ) ⦃x y : C⦄ : forb x y d → forb y x d := by
    have he : pack d x y = pack d y x := by
      funext k
      by_cases h : k = i <;> simp [pack, h, commonPrefixLength_comm]
    simp only [forb, he, imp_self]
  have unused (x y : C) : ¬forb x y j'.val := by
    intro h
    exact absent (mem_image.mpr ⟨_, h, by simp [pack, j']⟩)
  have transport {H : I → ℕ} {n : ℕ} (hi : H i = n)
      (ho : ∀ k ≠ i, H k = height k) (S : Finset (I → ℕ))
      (test : C → C → ℕ → Prop) (hs : ∀ d ⦃x y : C⦄, test x y d → test y x d)
      (hv : ∀ x y d, pack d x y ∈ S ↔ test x y d) :
      (signatureGraph base H S).indepNum =
        (prefixGraph (n := n) (L := Fin (base i)) test hs).indepNum := by
    let reword (k : I) (l : ℕ) (h : H k = l) :
        (Fin (H k) → Fin (base k)) ≃ (Fin l → Fin (base k)) :=
      Equiv.arrowCongr (finCongr h) (Equiv.refl _)
    have hprefix (k : I) (l : ℕ) (h : H k = l) (x y : Fin (H k) → Fin (base k)) :
        commonPrefixLength (reword k l h x) (reword k l h y) = commonPrefixLength x y := by
      subst l
      rfl
    let e₀ := Equiv.piSplitAt i (fun k => Fin (H k) → Fin (base k))
    let e := e₀.trans ((Equiv.prodCongr (reword i n hi)
      (Equiv.piCongrRight fun k : {k : I // k ≠ i} => reword k (height k) (ho k k.property))).trans
      (Equiv.prodComm _ _))
    apply indepNum_congr _ _ e
    intro x y
    have he : pack (commonPrefixLength (e x).2 (e y).2) (e x).1 (e y).1 =
        prefixLengths x y := by
      funext k
      by_cases hk : k = i
      · subst k
        simpa [pack, e, e₀, prefixLengths] using hprefix i n hi (x i) (y i)
      · simpa [pack, hk, e, e₀, prefixLengths] using hprefix k (height k) (ho k hk) (x k) (y k)
    change (x ≠ y ∧ prefixLengths x y ∈ S) ↔
      (e x ≠ e y ∧ test (e x).1 (e y).1 (commonPrefixLength (e x).2 (e y).2))
    rw [← hv, he, e.injective.ne_iff]
  have old := transport hn.symm (fun _ _ => rfl) F forb symm (fun _ _ _ => Iff.rfl)
  have new := transport (H := update height i (height i - 1)) (n := height i - 1)
    (update_self ..) (fun _ hk => update_of_ne hk ..)
    (F.image (cutSignature i j.val)) (fun x y d => forb x y (restoreDepth j.val d))
    (fun d => symm (restoreDepth j.val d)) (by
      intro x y d
      constructor
      · rintro h
        obtain ⟨f, hf, he⟩ := mem_image.mp h
        have hne : f i ≠ j.val := fun h => absent (mem_image.mpr ⟨f, hf, h⟩)
        have hi : cutDepth j.val (f i) = d := by
          simpa [cutSignature, pack] using congrFun he i
        have hsame : f = pack (restoreDepth j.val d) x y := by
          funext k
          by_cases hk : k = i
          · subst k
            simp [pack, ← hi, restore_cut _ _ hne]
          · simpa [cutSignature, pack, hk] using congrFun he k
        change pack (restoreDepth j.val d) x y ∈ F
        exact hsame ▸ hf
      · intro h
        refine mem_image.mpr ⟨_, h, ?_⟩
        funext k
        by_cases hk : k = i
        · subst k
          simp [cutSignature, pack, cut_restore]
        · simp [cutSignature, pack, hk])
  rw [old, new]
  simpa using indepNum_deleteDigit (L := Fin (base i)) j' forb symm unused

def graphOrder {I : Type} [Fintype I] (base height : I → ℕ) : ℕ :=
  ∏ i, base i ^ height i

omit [DecidableEq (I → ℕ)] in
private theorem split_order (base height : I → ℕ) (i : I) (j : Fin (height i)) :
    graphOrder base height = base i * graphOrder base (update height i (height i - 1)) := by
  have hn : height i = height i - 1 + 1 := by have := j.isLt; omega
  unfold graphOrder
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _ (mem_univ i)]
  have he : ∏ k ∈ univ.erase i, base k ^ (update height i (height i - 1) k) =
      ∏ k ∈ univ.erase i, base k ^ height k :=
    prod_congr rfl (fun _ hk => by rw [update_of_ne (mem_erase.mp hk).1])
  rw [he, update_self, ← mul_assoc, ← pow_succ', ← hn]

omit [Fintype I] in
private theorem image_depths_cut (F : Finset (I → ℕ)) (i : I) (j : ℕ) (k : I) :
    depths (F.image (cutSignature i j)) k =
      if k = i then (depths F k).image (cutDepth j) else depths F k := by
  unfold depths
  rw [image_image]
  split
  · subst k
    rw [image_image]
    simp [cutSignature, Function.comp_def]
  · rename_i h
    simp [cutSignature, Function.comp_def, h]

omit [Fintype I] in
private theorem cut_bounds {height : I → ℕ} (F : Finset (I → ℕ)) (i : I)
    (j : Fin (height i)) (absent : j.val ∉ depths F i)
    (bounded : ∀ f ∈ F, ∀ k, f k < height k) :
    ∀ f ∈ F.image (cutSignature i j.val), ∀ k, f k < update height i (height i - 1) k := by
  intro f hf k
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
  by_cases hk : k = i
  · subst k
    simp only [cutSignature, update_self]
    have hne : g i ≠ j.val := fun h => absent (mem_image.mpr ⟨g, hg, h⟩)
    have hle := bounded g hg i
    have hj := j.isLt
    unfold cutDepth
    split <;> omega
  · simpa [cutSignature, update_of_ne hk] using bounded g hg k

omit [Fintype I] in
private theorem cut_data (F : Finset (I → ℕ)) (i : I) (j : ℕ)
    (absent : j ∉ depths F i) :
    (fun k => (depths (F.image (cutSignature i j)) k).card) =
      (fun k => (depths F k).card) ∧ ranks (F.image (cutSignature i j)) = ranks F := by
  have hne (x : ℕ) (hx : x ∈ depths F i) : x ≠ j := fun he => absent (he ▸ hx)
  have hinj : Set.InjOn (cutDepth j) (depths F i : Set ℕ) := by
    intro x hx y hy h
    exact (restore_cut j x (hne x hx)).symm.trans
      ((congrArg (restoreDepth j) h).trans (restore_cut j y (hne y hy)))
  have hc : ((depths F i).image (cutDepth j)).card = (depths F i).card :=
    card_image_of_injOn hinj
  refine ⟨funext fun k => ?_, ?_⟩
  · by_cases hk : k = i
    · subst k
      simpa [image_depths_cut] using hc
    · simp [image_depths_cut, hk]
  · unfold ranks
    rw [image_image]
    apply image_congr
    intro f hf
    funext k
    by_cases hk : k = i
    · subst k
      simp only [Function.comp_apply, image_depths_cut, ite_true, cutSignature, update_self, depthRank]
      have hfi : f i ∈ depths F i := mem_image.mpr ⟨f, hf, rfl⟩
      have he : ((depths F i).image (cutDepth j)).filter (· < cutDepth j (f i)) =
          ((depths F i).filter (· < f i)).image (cutDepth j) := by
        ext x
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
          exact ⟨a, ⟨ha, (cut_lt_iff j a (f i) (hne a ha) (hne _ hfi)).mp hlt⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, (cut_lt_iff j a (f i) (hne a ha) (hne _ hfi)).mpr hlt⟩
      rw [he, card_image_of_injOn (hinj.mono fun _ ha => (mem_filter.mp ha).1)]
    · simp [depthRank, image_depths_cut, cutSignature, hk]

/-- Removing every depth absent from the joint signature preserves the exact
independence-to-order equation. The surviving depths are numbered by rank. -/
theorem compressed_acceptance (base height : I → ℕ) (F : Finset (I → ℕ)) (k : ℕ)
    (positive : ∀ i, 0 < base i) (bounded : ∀ f ∈ F, ∀ i, f i < height i) :
    k * (signatureGraph base height F).indepNum = graphOrder base height ↔
      k * (signatureGraph base (fun i => (depths F i).card) (ranks F)).indepNum =
        graphOrder base (fun i => (depths F i).card) := by
  classical
  let measure (h : I → ℕ) := ∑ i, h i
  suffices h : ∀ m height F, measure height = m →
      (∀ f ∈ F, ∀ i, f i < height i) →
      (k * (signatureGraph base height F).indepNum = graphOrder base height ↔
        k * (signatureGraph base (fun i => (depths F i).card) (ranks F)).indepNum =
          graphOrder base (fun i => (depths F i).card)) from h _ height F rfl bounded
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro height F hm hb
    by_cases done : ∀ i, ∀ j < height i, j ∈ depths F i
    · have hd (i : I) : depths F i = range (height i) := by
        ext j
        exact ⟨fun hj => mem_range.mpr (by
          obtain ⟨f, hf, rfl⟩ := mem_image.mp hj
          exact hb f hf i), fun hj => done i j (mem_range.mp hj)⟩
      have he : (fun i => (depths F i).card) = height := funext fun i => by simp [hd]
      have hr : ranks F = F := by
        unfold ranks
        conv_rhs => rw [← image_id (s := F)]
        apply image_congr
        intro f hf
        funext i
        have hfilter : (range (height i)).filter (· < f i) = range (f i) := by
          ext d
          simp only [mem_filter, mem_range]
          exact ⟨And.right, fun h => ⟨h.trans (hb f hf i), h⟩⟩
        simp [depthRank, hd, hfilter]
      rw [he, hr]
    · push Not at done
      obtain ⟨i, j, hj, ha⟩ := done
      let next := update height i (height i - 1)
      have hl : measure next < m := by
        rw [← hm]
        apply sum_lt_sum
        · intro q _
          by_cases hq : q = i
          · subst q
            simp [next]
          · simp [next, update_of_ne hq]
        · exact ⟨i, mem_univ i, by simp [next]; omega⟩
      have hind := ih (measure next) hl next (F.image (cutSignature i j)) rfl
        (cut_bounds F i ⟨j, hj⟩ ha hb)
      have ⟨hc, hr⟩ := cut_data F i j ha
      rw [hc, hr] at hind
      rw [split_indep F i ⟨j, hj⟩ ha, split_order base height i ⟨j, hj⟩,
        mul_left_comm k, Nat.mul_left_cancel_iff (positive i)]
      exact hind

end BKT
