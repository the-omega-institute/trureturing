/- GID: D5/S3/Observer/Separation/FixedBlockTeaching
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/FixedBlockTeaching
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Fully sensitive fixed-block compositions have exact teaching and adaptive point-query budgets. -/

import D5.S3.Observer.Separation.FixedBlockBoolean
import D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound

/-! Teaching and exact identification of fully sensitive fixed Boolean block compositions. -/

set_option autoImplicit false

namespace D5.S3.Observer.Separation.FixedBlockTeaching

open Function Finset
open D5.S3.Observer.Separation.CapacitySensitiveSupport (sensitive)
open D5.S3.Observer.Separation.FixedBlockBoolean
  (Realized evaluate active_partition_iff)
open D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound

universe u v w

variable {I : Type u} {X : I → Type v} {Y : Type w}

/-- Every block matters somewhere hit the full product. -/
def FullySensitive (F : Realized X Y) : Prop := ∀ i, i ∈ sensitive F.val

/-- Point labels hit the sample determine the target among the allowed candidates. -/
def Teaches (P : Realized X Y → Prop) (F : Realized X Y) (S : Finset (∀ i, X i)) : Prop :=
  ∀ G, P G → (∀ x ∈ S, G.val x = F.val x) → G = F

/-- Size of the representative cube plus the number of nonrepresentative block values. -/
def teachingBudget (X : I → Type v) [Fintype I] [∀ i, Fintype (X i)] : ℕ :=
  2 ^ Fintype.card I + ∑ i, (Fintype.card (X i) - 2)

private abbrev ProbeIndex (r : ∀ i, Bool ↪ X i) :=
  (I → Bool) ⊕ (Σ i, {a : X i // a ∉ Set.range (r i)})

private theorem card_probeIndex [Fintype I] [∀ i, Fintype (X i)] (r : ∀ i, Bool ↪ X i) :
    Nat.card (ProbeIndex r) = teachingBudget X := by
  classical
  have h (i : I) :
      Nat.card {a : X i // a ∉ Set.range (r i)} = Fintype.card (X i) - 2 := by
    have hr : Fintype.card (Set.range (r i)) = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_range_of_injective (r i).injective,
        Nat.card_eq_fintype_card, Fintype.card_bool]
    calc
      Nat.card _ = Fintype.card {a : X i // a ∉ Set.range (r i)} := Nat.card_eq_fintype_card
      _ = Fintype.card (X i) - Fintype.card (Set.range (r i)) :=
        Fintype.card_subtype_compl _
      _ = _ := by rw [hr]
  unfold ProbeIndex teachingBudget
  rw [Nat.card_sum, Nat.card_sigma, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.card_eq_fintype_card (α := I)]
  simp only [h]

private theorem split_surj {b : ∀ i, X i → Bool} {H : (I → Bool) → Y}
    {i : I} (hi : i ∈ sensitive (evaluate b H)) : Surjective (b i) := by
  classical
  have witness := hi
  obtain ⟨x, y, hxy, hdiff⟩ := witness
  have hn : b i (x i) ≠ b i (y i) := by
    intro he
    have hy : update x i (y i) = y := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [update_of_ne hj, hxy j hj]
    apply hdiff
    simpa [hy] using (active_partition_iff b H hi (x i) (y i)).mpr he x
  intro z
  cases he : b i (x i) <;> cases hf : b i (y i) <;> cases z
  all_goals first
    | exact ⟨x i, he⟩
    | exact ⟨y i, hf⟩
    | exact (hn (he.trans hf.symm)).elim

private theorem sensitive_edge {b : ∀ i, X i → Bool} {H : (I → Bool) → Y}
    [DecidableEq I] {i : I} (hi : i ∈ sensitive (evaluate b H)) :
    ∃ z : I → Bool, H (update z i false) ≠ H (update z i true) := by
  obtain ⟨x, y, hxy, hdiff⟩ := hi
  let z := Pi.map b x
  have hx : update z i (b i (x i)) = Pi.map b x := update_eq_self i z
  have hy : update z i (b i (y i)) = Pi.map b y := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [Pi.map]
    · simp [z, Pi.map, update_of_ne hj, hxy j hj]
  have h : H (update z i (b i (x i))) ≠ H (update z i (b i (y i))) := by
    rw [hx, hy]
    exact hdiff
  refine ⟨z, ?_⟩
  cases he : b i (x i) <;> cases hf : b i (y i) <;> simp_all
  exact fun hrev => h hrev.symm

/-- A fully sensitive target has a sample of the stated size even among all realized candidates. -/
theorem teaching_upper [Fintype I] [∀ i, Fintype (X i)] {F : Realized X Y}
    (hF : FullySensitive F) :
    ∃ S, S.card ≤ teachingBudget X ∧ Teaches (fun _ => True) F S := by
  classical
  obtain ⟨b, H, hb⟩ := F.prop
  have sens i : i ∈ sensitive (evaluate b H) := hb.symm ▸ hF i
  let rep (i : I) : Bool ↪ X i :=
    ⟨surjInv (split_surj (sens i)), (rightInverse_surjInv (split_surj (sens i))).injective⟩
  have br (i : I) (t : Bool) : b i (rep i t) = t := rightInverse_surjInv (split_surj (sens i)) t
  choose edge he using fun i => sensitive_edge (sens i)
  let cube (z : I → Bool) : (i : I) → X i := fun i => rep i (z i)
  let sample : ProbeIndex rep → (i : I) → X i
    | .inl z => cube z
    | .inr ⟨i, a⟩ => update (cube (edge i)) i a.val
  let : Fintype (ProbeIndex rep) := Fintype.ofFinite _
  let S := univ.image sample
  refine ⟨S, ?_, ?_⟩
  · have h := Finset.card_image_le (s := univ) (f := sample)
    simpa only [S, Finset.card_univ, ← Nat.card_eq_fintype_card, card_probeIndex] using h
  intro G _ hG
  obtain ⟨c, K, hc⟩ := G.prop
  have agree (p : ProbeIndex rep) : evaluate c K (sample p) = evaluate b H (sample p) := by
    rw [hb, hc]
    exact hG _ (Finset.mem_image.mpr ⟨p, mem_univ _, rfl⟩)
  have hcub (z : I → Bool) : evaluate c K (cube z) = H z := by
    exact (agree (.inl z)).trans (congrArg H (funext fun i => br i (z i)))
  have repEdge (i : I) (t : Bool) :
      update (cube (edge i)) i (rep i t) = cube (update (edge i) i t) :=
    (Pi.map_update (f := fun j => (rep j : Bool → X j)) (edge i) i t).symm
  have labels (i : I) (t : Bool) :
      evaluate c K (update (cube (edge i)) i (rep i t)) = H (update (edge i) i t) := by
    rw [repEdge, hcub]
  have ct (i : I) : c i (rep i false) ≠ c i (rep i true) := by
    intro eq
    apply he i
    rw [← labels, ← labels]
    change K (Pi.map c (update (cube (edge i)) i (rep i false))) =
      K (Pi.map c (update (cube (edge i)) i (rep i true)))
    rw [Pi.map_update, Pi.map_update, eq]
  have encode_equal (i : I) (a : X i) : c i a = c i (rep i (b i a)) := by
    by_cases hmem : a ∈ Set.range (rep i)
    · obtain ⟨t, rfl⟩ := hmem
      rw [br]
    · let q := update (cube (edge i)) i a
      have atq : evaluate c K q = H (update (edge i) i (b i a)) := by
        apply (agree (.inr ⟨i, ⟨a, hmem⟩⟩)).trans
        change H (Pi.map b q) = _
        rw [Pi.map_update]
        apply congrArg H
        have hbase : Pi.map b (cube (edge i)) = edge i := funext fun j => br j _
        rw [hbase]
      by_contra hd
      have hop : c i a = c i (rep i (!(b i a))) := by
        have hct := ct i
        cases hbᵢ : b i a <;> cases hcᵢ : c i a <;>
          cases h₀ : c i (rep i false) <;> cases h₁ : c i (rep i true) <;> simp_all
      have hh : evaluate c K q = evaluate c K (update (cube (edge i)) i (rep i (!(b i a)))) := by
        change K (Pi.map c (update (cube (edge i)) i a)) =
          K (Pi.map c (update (cube (edge i)) i (rep i (!(b i a)))))
        rw [Pi.map_update, Pi.map_update, hop]
      have hf := atq.symm.trans (hh.trans (labels i _))
      cases h : b i a with
      | false => exact he i (by simpa [h] using hf)
      | true => exact he i (by simpa [h] using hf.symm)
  apply Subtype.ext
  rw [← hb, ← hc]
  funext x
  calc
    evaluate c K x = evaluate c K (cube (Pi.map b x)) := congrArg K (funext fun i => encode_equal i _)
    _ = evaluate b H x := hcub _

private abbrev Word (X : I → Type v) := (i : I) → X i

private noncomputable def differing (a : Word X) (i : I) (x : X i) : Bool := by
  classical
  exact decide (x ≠ a i)

private def zeroBits : I → Bool := fun _ => false

private def singleBit [DecidableEq I] (i : I) : I → Bool := update zeroBits i true

private theorem mask_zero_iff (a x : Word X) :
    Pi.map (differing a) x = zeroBits ↔ x = a := by
  classical
  rw [funext_iff, funext_iff]
  simp [differing, zeroBits, Pi.map]

private theorem mask_update [DecidableEq I] (a : Word X) (i : I) {v : X i} (hv : v ≠ a i) :
    Pi.map (differing a) (update a i v) = singleBit i := by
  classical
  rw [Pi.map_update, (mask_zero_iff a a).mpr rfl]
  simp [differing, singleBit, hv]

private noncomputable def spike (a : Word X) (off hit : Y) : Realized X Y := by
  classical
  refine ⟨fun x => if x = a then hit else off, differing a,
    fun z => if z = zeroBits then hit else off, ?_⟩
  funext x
  change (if Pi.map (differing a) x = zeroBits then hit else off) = _
  rw [mask_zero_iff]

open Classical in
private theorem spike_eval (a x : Word X) (off hit : Y) :
    (spike a off hit).val x = (if x = a then hit else off) := by
  classical
  rfl

private theorem spike_sensitive [∀ i, Nontrivial (X i)] (a : Word X) {off hit : Y}
    (h : hit ≠ off) : FullySensitive (spike a off hit) := by
  classical
  intro i
  obtain ⟨v, hv⟩ := exists_ne (a i)
  refine ⟨a, update a i v, fun j hj => (update_of_ne hj v a).symm, ?_⟩
  have hu : update a i v ≠ a := by
    intro e
    exact hv (by simpa using congrFun e i)
  rw [spike_eval, spike_eval, ite_eq_left rfl, ite_eq_right hu]
  exact h

private noncomputable def alterMask (a : Word X) (off hit new : Y) (z : I → Bool) :
    Realized X Y := by
  classical
  refine ⟨fun x => if Pi.map (differing a) x = z then new else (spike a off hit).val x,
    differing a, fun t => if t = z then new else if t = zeroBits then hit else off, ?_⟩
  funext x
  change (if Pi.map (differing a) x = z then new else
    if Pi.map (differing a) x = zeroBits then hit else off) = _
  simp only [mask_zero_iff, spike_eval]

open Classical in
private theorem alterMask_eval (a x : Word X) (off hit new : Y) (z : I → Bool) :
    (alterMask a off hit new z).val x =
      (if Pi.map (differing a) x = z then new else (spike a off hit).val x) := by
  classical
  rfl

private theorem alterMask_sensitive [∀ i, Nontrivial (X i)] (a : Word X)
    {off hit new : Y} (h₁ : hit ≠ off) (h₂ : new ≠ off) (h₃ : new ≠ hit)
    (z : I → Bool) : FullySensitive (alterMask a off hit new z) := by
  classical
  intro i
  obtain ⟨v, hv⟩ := exists_ne (a i)
  refine ⟨a, update a i v, fun j hj => (update_of_ne hj v a).symm, ?_⟩
  have hu : update a i v ≠ a := by
    intro e
    exact hv (by simpa using congrFun e i)
  rw [alterMask_eval, alterMask_eval, (mask_zero_iff a a).mpr rfl, mask_update a i hv,
    spike_eval, spike_eval, ite_eq_left rfl, ite_eq_right hu]
  have hmask : singleBit i ≠ zeroBits := by
    intro e
    have h := congrFun e i
    simp [singleBit, zeroBits] at h
  split_ifs with hzero hone hone
  · exact (hmask (hone.trans hzero.symm)).elim
  · exact h₂
  · exact h₃.symm
  · exact h₁

private theorem update_ne_base [DecidableEq I] (a : Word X) (i : I) {v : X i}
    (h : v ≠ a i) : update a i v ≠ a := by
  intro e
  exact h (by simpa using congrFun e i)

private theorem singleBit_inj [DecidableEq I] :
    Injective (singleBit (I := I)) :=
  update_left_injective (f := zeroBits) (fun _ => Bool.false_ne_true)

open Classical in
private theorem oneAway_forced [∀ i, Nontrivial (X i)] (a : Word X) (i : I)
    {v : X i} (hv : v ≠ a i) {off hit new : Y}
    (h₁ : hit ≠ off) (h₂ : new ≠ off) (h₃ : new ≠ hit)
    {S : Finset (Word X)} (teach : Teaches FullySensitive (spike a off hit) S) :
    update a i v ∈ S := by
  classical
  let p := update a i v
  have hp : p ≠ a := update_ne_base a i hv
  by_contra hmiss
  change p ∉ S at hmiss
  by_cases spare : ∃ r : X i, r ≠ a i ∧ r ≠ v
  · obtain ⟨r, hra, hrv⟩ := spare
    let b := update (differing a) i (fun t => decide (t ≠ a i ∧ t ≠ v))
    have mask_iff (x : Word X) : Pi.map b x = zeroBits ↔ x = a ∨ x = p := by
      constructor
      · intro hz
        have hi := congrFun hz i
        have hchoice : x i = a i ∨ x i = v := by
          simpa only [Pi.map_apply, b, update_self, zeroBits, decide_eq_false_iff_not,
            not_and_or, not_not] using hi
        have other (j : I) (hj : j ≠ i) : x j = a j := by
          have h := congrFun hz j
          simpa [Pi.map, b, update_of_ne hj, zeroBits, differing] using h
        rcases hchoice with ht | ht
        · exact Or.inl (funext fun j => by rcases eq_or_ne j i with rfl | hj; exacts [ht, other j hj])
        · right
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simpa [p] using ht
          · simpa [p, update_of_ne hj] using other j hj
      · rintro (rfl | rfl)
        · funext j
          rcases eq_or_ne j i with rfl | hj
          · simp [Pi.map, b, zeroBits]
          · simp [Pi.map, b, zeroBits, differing, update_of_ne hj]
        · funext j
          rcases eq_or_ne j i with rfl | hj
          · simp [Pi.map, b, p, zeroBits]
          · simp [Pi.map, b, p, zeroBits, differing, update_of_ne hj]
    let G : Realized X Y :=
      ⟨fun x => if x = a ∨ x = p then hit else off,
        b, (fun s => if s = zeroBits then hit else off), funext fun x => by
          change (if Pi.map b x = zeroBits then hit else off) = _
          rw [mask_iff]
          split_ifs <;> rfl⟩
    have hG : FullySensitive G := by
      intro j
      have existsValue : ∃ w : X j, w ≠ a j ∧ w ≠ p j := by
        rcases eq_or_ne j i with rfl | hj
        · exact ⟨r, hra, by simpa [p] using hrv⟩
        · obtain ⟨w, hw⟩ := exists_ne (a j)
          exact ⟨w, hw, by simpa [p, update_of_ne hj] using hw⟩
      obtain ⟨w, hwa, hwp⟩ := existsValue
      refine ⟨a, update a j w, fun k hk => (update_of_ne hk w a).symm, ?_⟩
      have hwp' : update a j w ≠ p := by
        intro h
        exact hwp (by simpa using congrFun h j)
      change (if a = a ∨ a = p then hit else off) ≠
        (if update a j w = a ∨ update a j w = p then hit else off)
      simpa [update_ne_base a j hwa, hwp'] using h₁
    have e := teach G hG (by
      intro x hx
      have hx' : x ≠ p := fun eq => hmiss (eq ▸ hx)
      change (if x = a ∨ x = p then hit else off) = _
      simp [spike_eval, hx'])
    have he := congrArg (fun C : Realized X Y => C.val p) e
    change (if p = a ∨ p = p then hit else off) = (spike a off hit).val p at he
    exact h₁ (by simpa [spike_eval, hp] using he)
  · let G := alterMask a off hit new (singleBit i)
    have identifies (x : Word X) (h : Pi.map (differing a) x = singleBit i) : x = p := by
      have hi : x i ≠ a i := by
        have hlocal := congrFun h i
        simpa [Pi.map, differing, singleBit] using hlocal
      have hv' : x i = v := by
        by_contra huv
        exact spare ⟨x i, hi, huv⟩
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simpa [p] using hv'
      · have hlocal := congrFun h j
        simpa [Pi.map, differing, singleBit, zeroBits, p, update_of_ne hj] using hlocal
    have e := teach G (alterMask_sensitive a h₁ h₂ h₃ _) (by
      intro x hx
      have hneq : Pi.map (differing a) x ≠ singleBit i := by
        intro h
        exact hmiss (identifies x h ▸ hx)
      simp [G, alterMask_eval, hneq])
    have he := congrArg (fun C : Realized X Y => C.val p) e
    exact h₂ (by simpa [G, p, alterMask_eval, mask_update a i hv, spike_eval, hp] using he)

private theorem spike_teaching_lower [Fintype I] [∀ i, Fintype (X i)]
    [∀ i, Nontrivial (X i)] (a : Word X)
    {off hit new : Y} (h₁ : hit ≠ off) (h₂ : new ≠ off) (h₃ : new ≠ hit)
    {S : Finset (Word X)} (teach : Teaches FullySensitive (spike a off hit) S) :
    teachingBudget X ≤ S.card := by
  classical
  choose v hv using fun i => exists_ne (a i)
  let rep (i : I) : Bool ↪ X i :=
    ⟨fun t => if t then v i else a i, by
      intro t u e
      cases t <;> cases u <;> simp_all [hv i, (hv i).symm]⟩
  have rep_true (i : I) : rep i true = v i := rfl
  have rep_false (i : I) : rep i false = a i := rfl
  have mask_cube (z : I → Bool) : Pi.map (differing a) (fun i => rep i (z i)) = z := by
    funext i
    cases he : z i <;> simp [Pi.map, differing, he, rep_true, rep_false, hv i]
  have hits (z : I → Bool) : ∃ x ∈ S, Pi.map (differing a) x = z := by
    by_contra hn
    let G := alterMask a off hit new z
    have eq := teach G (alterMask_sensitive a h₁ h₂ h₃ z) (by
      intro x hx
      have hnx : Pi.map (differing a) x ≠ z := fun he => hn ⟨x, hx, he⟩
      simp [G, alterMask_eval, hnx])
    let x : Word X := fun i => rep i (z i)
    have he := congrArg (fun C : Realized X Y => C.val x) eq
    change (alterMask _ _ _ _ _).val x = _ at he
    rw [alterMask_eval, mask_cube z, ite_eq_left rfl, spike_eval] at he
    by_cases hxa : x = a
    · exact h₃ (by simpa [hxa] using he)
    · exact h₂ (by simpa [hxa] using he)
  choose witness hS hz using hits
  let pick (z : I → Bool) : Word X :=
    if h : ∃ i, singleBit i = z then update a h.choose (v h.choose) else witness z
  have pick_mem (z : I → Bool) : pick z ∈ S := by
    unfold pick
    split_ifs with h
    · exact oneAway_forced a h.choose (hv h.choose) h₁ h₂ h₃ teach
    · exact hS z
  have pick_mask (z : I → Bool) : Pi.map (differing a) (pick z) = z := by
    unfold pick
    split_ifs with h
    · exact (mask_update a h.choose (hv h.choose)).trans h.choose_spec
    · exact hz z
  have pick_single (i : I) : pick (singleBit i) = update a i (v i) := by
    let h : ∃ j, singleBit j = singleBit i := ⟨i,rfl⟩
    simp only [pick, dite_eq_left h]
    rw [singleBit_inj h.choose_spec]
  have extra_ne (i : I) (u : {a : X i // a ∉ Set.range (rep i)}) : u.val ≠ a i := by
    intro he
    exact u.prop ⟨false, (rep_false i).trans he.symm⟩
  let probe : ProbeIndex rep → S
    | .inl z => ⟨pick z, pick_mem z⟩
    | .inr ⟨i,u⟩ =>
        ⟨update a i u.val, oneAway_forced a i (extra_ne i u) h₁ h₂ h₃ teach⟩
  have no_cross (z : I → Bool) (i : I) (u : {a : X i // a ∉ Set.range (rep i)})
      (h : pick z = update a i u.val) : False := by
    have e := congrArg (Pi.map (differing a)) h
    rw [pick_mask, mask_update a i (extra_ne i u)] at e
    rw [e, pick_single] at h
    have he : v i = u.val := by simpa using congrFun h i
    exact u.prop ⟨true, (rep_true i).trans he⟩
  have inj : Injective probe := by
    intro x y e
    have h := congrArg Subtype.val e
    rcases x with z | ⟨i,u⟩ <;> rcases y with z' | ⟨j,u'⟩
    · change pick z = pick z' at h
      have hm := congrArg (Pi.map (differing a)) h
      rw [pick_mask, pick_mask] at hm
      exact congrArg Sum.inl hm
    · exact (no_cross z j u' h).elim
    · exact (no_cross z' i u h.symm).elim
    · change update a i u.val = update a j u'.val at h
      have hm := congrArg (Pi.map (differing a)) h
      rw [mask_update a i (extra_ne i u), mask_update a j (extra_ne j u')] at hm
      obtain rfl := singleBit_inj hm
      have he : u = u' := Subtype.ext (by simpa using congrFun h i)
      rw [he]
  let : Fintype (ProbeIndex rep) := Fintype.ofFinite _
  simpa only [← card_probeIndex rep, Nat.card_eq_fintype_card, Fintype.card_coe]
    using Fintype.card_le_of_injective probe inj

/-- Teaching budget for the class of fully sensitive block compositions. -/
theorem teaching_budget_iff [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nontrivial (X i)]
    (off hit new : Y) (h₁ : hit ≠ off) (h₂ : new ≠ off) (h₃ : new ≠ hit) (n : ℕ) :
    (∀ F : Realized X Y, FullySensitive F →
      ∃ S, S.card ≤ n ∧ Teaches FullySensitive F S) ↔ teachingBudget X ≤ n := by
  classical
  constructor
  · intro h
    let a : Word X := fun i => Classical.arbitrary (X i)
    obtain ⟨S, hS, ht⟩ := h (spike a off hit) (spike_sensitive a h₁)
    exact (spike_teaching_lower a h₁ h₂ h₃ ht).trans hS
  · intro hn F hF
    obtain ⟨S, hS, ht⟩ := teaching_upper hF
    exact ⟨S, hS.trans hn, fun G _ => ht G trivial⟩

private theorem paired_query_lower {A : Type*} {Y : Type*} [DecidableEq A]
    (L R : A → A → Y) (off : Y)
    (hL : ∀ a q, q ≠ a → L a q = off) (hR : ∀ a q, q ≠ a → R a q = off)
    (T : PassiveProtocol A (fun _ => Y)) (S : Finset A) (n : ℕ)
    (sep : ∀ a ∈ S, replayPassiveProtocol T (L a) ≠ replayPassiveProtocol T (R a))
    (hbudget : ∀ a ∈ S, (replayPassiveProtocol T (L a)).length ≤ n ∧
      (replayPassiveProtocol T (R a)).length ≤ n) :
    S.card ≤ n := by
  induction T generalizing S n with
  | stop =>
    have e : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact sep x hx rfl
    simp [e]
  | query q next ih =>
    by_cases hS : S.Nonempty
    · cases n with
      | zero =>
        obtain ⟨x, hx⟩ := hS
        have h := (hbudget x hx).1
        simp [replayPassiveProtocol] at h
      | succ n =>
        have hb : (S.erase q).card ≤ n := by
          apply ih off (S.erase q) n
          · intro x hx hEq
            obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hx
            apply sep x hm
            simp [replayPassiveProtocol, hL x q hn.symm, hR x q hn.symm, hEq]
          · intro x hx
            obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hx
            simpa [replayPassiveProtocol, hL x q hn.symm, hR x q hn.symm] using hbudget x hm
        have hs := pred_card_le_card_erase (s := S) (a := q)
        omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

private def scan {A : Type*} {Y : Type*} : List A → PassiveProtocol A (fun _ => Y)
  | [] => .stop
  | q :: qs => .query q (fun _ => scan qs)

private theorem scan_replay {A : Type*} {Y : Type*}
    (qs : List A) (f : A → Y) :
    replayPassiveProtocol (scan qs) f = qs.map (fun q => (⟨q, f q⟩ : Σ _ : A, Y)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [scan, replayPassiveProtocol, ih]

private theorem run_points {A : Type*} {B : Type*} {C : Type*}
    (f : C → A → B) (T : PassiveProtocol A (fun _ => B)) (c : C) :
    runPassiveProtocol (fun q s => f s q) T c = replayPassiveProtocol T (f c) := by
  induction T with
  | stop => rfl
  | query q next ih => simp [runPassiveProtocol, replayPassiveProtocol, ih]

/-- Exact worst-case adaptive point-query budget for the fully sensitive class. -/
theorem adaptive_budget_iff [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nontrivial (X i)]
    (off left right : Y) (hL : left ≠ off) (hR : right ≠ off) (hne : left ≠ right) (n : ℕ) :
    (∃ T : PassiveProtocol (Word X) (fun _ => Y),
      Injective (fun F : {F : Realized X Y // FullySensitive F} =>
        runPassiveProtocol (fun q G => G.val.val q) T F) ∧
      ∀ F : {F : Realized X Y // FullySensitive F},
        (runPassiveProtocol (fun q G => G.val.val q) T F).length ≤ n) ↔
      Nat.card (Word X) ≤ n := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp only [run_points (fun F : {F : Realized X Y // FullySensitive F} => F.val.val)]
  constructor
  · rintro ⟨T, hinj, hbudget⟩
    rw [← Finset.card_univ]
    refine paired_query_lower (fun a => (spike a off left).val)
      (fun a => (spike a off right).val) off ?_ ?_ T univ n ?_ ?_
    · intro a q hq
      simp [spike_eval, hq]
    · intro a q hq
      simp [spike_eval, hq]
    · intro a _ h
      let F₁ := (⟨spike a off left, spike_sensitive a hL⟩ :
        {F : Realized X Y // FullySensitive F})
      let F₂ := (⟨spike a off right, spike_sensitive a hR⟩ :
        {F : Realized X Y // FullySensitive F})
      have e : F₁ = F₂ := hinj h
      have e' := congrArg (fun F : {F : Realized X Y // FullySensitive F} => F.val.val a) e
      exact hne (by simpa [F₁, F₂, spike_eval] using e')
    · intro a _
      exact ⟨hbudget ⟨spike a off left, spike_sensitive a hL⟩,
        hbudget ⟨spike a off right, spike_sensitive a hR⟩⟩
  · intro hn
    let qs := (univ : Finset (Word X)).toList
    refine ⟨scan qs, ?_, ?_⟩
    · intro F G hf
      change replayPassiveProtocol (scan qs) F.val.val =
        replayPassiveProtocol (scan qs) G.val.val at hf
      rw [scan_replay, scan_replay] at hf
      apply Subtype.ext
      apply Subtype.ext
      funext q
      have he := List.map_inj_left.mp hf q (by simp [qs])
      exact congrArg (fun s : Σ _ : Word X, Y => s.2) he
    · intro F
      rw [scan_replay, List.length_map]
      change (Finset.univ : Finset (Word X)).toList.length ≤ n
      rw [Finset.length_toList, Finset.card_univ]
      exact hn

end D5.S3.Observer.Separation.FixedBlockTeaching
