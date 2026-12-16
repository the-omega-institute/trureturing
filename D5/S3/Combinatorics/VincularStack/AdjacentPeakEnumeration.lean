/- GID: D5/S3/Combinatorics/VincularStack/AdjacentPeakEnumeration
   generality: G
   mirror-B: D5/B/S3/Combinatorics/VincularStack/AdjacentPeakEnumeration
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The stack avoiding 1-32 and 2-31 has a large Schroeder sorting class. -/

import D5.S3.Combinatorics.VincularStack.AdjacentPeakMachine
import D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
import D5.S3.Combinatorics.VincularStack.VincularStackCatalan

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.VincularStack.AdjacentPeakEnumeration

open D5.S3.Combinatorics.VincularStack.AdjacentPeakMachine D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration

/-- A subsequence of length three with its largest value in the middle. -/
def HasPeak (w : List ℕ) : Prop :=
  ∃ a b c : ℕ, [a, b, c].Sublist w ∧ a < b ∧ c < b

private theorem hasPeak_mono {u v : List ℕ} (h : u.Sublist v) : HasPeak u → HasPeak v := by
  rintro ⟨a, b, c, habc, hab, hcb⟩
  exact ⟨a, b, c, habc.trans h, hab, hcb⟩

/-- Inserting a new largest entry can only create a forbidden pattern if an
    earlier peak precedes the insertion site. -/
private theorem has1324Or2314_insert_max_iff (u v : List ℕ) (maximum : ℕ)
    (below : ∀ x ∈ u ++ v, x < maximum) :
    Has1324Or2314 (u ++ maximum :: v) ↔ Has1324Or2314 (u ++ v) ∨ HasPeak u := by
  have hmem {x : ℕ} (h : x ∈ u ++ maximum :: v) (hne : x ≠ maximum) : x < maximum := by
    rcases List.mem_append.mp h with h | h
    · exact below _ (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact (hne rfl).elim
      · exact below _ (List.mem_append_right _ h)
  constructor
  · rintro ⟨a, b, c, d, h, hab, hcb, hbd⟩
    obtain ⟨l, r, hlr, hl, hr⟩ := List.sublist_append_iff.mp h
    rcases List.sublist_cons_iff.mp hr with hr | ⟨rest, rfl, hr⟩
    · left
      exact ⟨a, b, c, d, hlr ▸ hl.append hr, hab, hcb, hbd⟩
    · right
      have hle : d ≤ maximum := by
        by_cases hd : d = maximum
        · omega
        · exact (hmem (h.mem (by simp)) hd).le
      have hnema : maximum ≠ a := by omega
      have hnemb : maximum ≠ b := by omega
      have hnemc : maximum ≠ c := by omega
      refine ⟨a, b, c, ?_, hab, hcb⟩
      cases l with
      | nil => simp [Ne.symm hnema] at hlr
      | cons x l =>
        simp only [List.cons_append, List.cons.injEq] at hlr
        obtain ⟨rfl, hlr⟩ := hlr
        cases l with
        | nil => simp [Ne.symm hnemb] at hlr
        | cons y l =>
          simp only [List.cons_append, List.cons.injEq] at hlr
          obtain ⟨rfl, hlr⟩ := hlr
          cases l with
          | nil => simp [Ne.symm hnemc] at hlr
          | cons z l =>
            simp only [List.cons_append, List.cons.injEq] at hlr
            obtain ⟨rfl, _⟩ := hlr
            exact (List.sublist_append_left [a, b, c] l).trans hl
  · rintro (h | ⟨a, b, c, h, hab, hcb⟩)
    · exact has1324Or2314_mono ((List.sublist_cons_self _ _).append_left _) h
    · exact ⟨a, b, c, maximum, h.append (List.singleton_sublist.mpr (by simp)), hab, hcb,
        below b (List.mem_append_left _ (h.mem (by simp)))⟩

private theorem hasPeak_cons_max_iff (w : List ℕ) (maximum : ℕ) (bound : ∀ x ∈ w, x < maximum) :
    HasPeak (maximum :: w) ↔ HasPeak w := by
  constructor
  · rintro ⟨a, b, c, h, hab, hcb⟩
    rcases List.sublist_cons_iff.mp h with h | ⟨rest, he, hrest⟩
    · exact ⟨a, b, c, h, hab, hcb⟩
    · have ha : a = maximum := (List.cons.inj he).1
      have htail : [b, c] = rest := (List.cons.inj he).2
      have hb : b ∈ w := hrest.mem (htail ▸ List.mem_cons_self)
      subst a
      exact (hab.not_gt (bound b hb)).elim
  · exact hasPeak_mono (List.sublist_cons_self _ _)

/-- Appending a fresh maximum leaves the peak condition unchanged. -/
private theorem hasPeak_append_max_iff (u : List ℕ) (maximum : ℕ)
    (bound : ∀ x ∈ u, x < maximum) : HasPeak (u ++ [maximum]) ↔ HasPeak u := by
  constructor
  · rintro ⟨a, b, c, h, hab, hcb⟩
    obtain ⟨l, r, hlr, hl, hr⟩ := List.sublist_append_iff.mp h
    rcases List.sublist_singleton.mp hr with rfl | rfl
    · exact ⟨a, b, c, (by simpa only [List.append_nil] using hlr) ▸ hl, hab, hcb⟩
    · have hb : b < maximum := by
        have hbmem : b ∈ l := by
          have hm : b ∈ l ++ [maximum] := by rw [← hlr]; simp
          apply (List.mem_append.mp hm).resolve_right
          intro he
          have heq : b = maximum := List.mem_singleton.mp he
          have hc : c = maximum := by
            have he := congrArg (fun w : List ℕ => w.getLast?) hlr
            simpa using he
          omega
        exact bound b (hl.mem hbmem)
      have hc : c = maximum := by
        have he := congrArg (fun w : List ℕ => w.getLast?) hlr
        simpa using he
      omega
  · exact hasPeak_mono (List.sublist_append_left _ _)

private theorem hasPeak_insert_max_of_nonempty (u v : List ℕ) (maximum : ℕ)
    (u_nonempty : u ≠ []) (v_nonempty : v ≠ [])
    (bound : ∀ x ∈ u ++ v, x < maximum) :
    HasPeak (u ++ maximum :: v) := by
  cases u with
  | nil => contradiction
  | cons a u =>
    cases v with
    | nil => contradiction
    | cons c v =>
      refine ⟨a, maximum, c, ?_, ?_, ?_⟩
      · exact (List.singleton_sublist.mpr List.mem_cons_self).append
          ((List.singleton_sublist.mpr List.mem_cons_self).cons_cons maximum)
      · exact bound a (by simp)
      · exact bound c (by simp)

private theorem take_sublist_take {w : List ℕ} {i j : ℕ} (h : i ≤ j) :
    (w.take i).Sublist (w.take j) := List.take_sublist_take_left h

def ActiveSite (w : List ℕ) (site : ℕ) : Prop :=
  site ≤ w.length ∧ ¬ HasPeak (w.take site)

private theorem active_of_le {w : List ℕ} {i j : ℕ} (h : i ≤ j) (active : ActiveSite w j) :
    ActiveSite w i :=
  ⟨h.trans active.1, fun bad => active.2 (hasPeak_mono (take_sublist_take h) bad)⟩

private theorem active_site_iff {w : List ℕ} {site maximum : ℕ} (hs : site ≤ w.length)
    (bound : ∀ x ∈ w, x < maximum) (good : ¬ Has1324Or2314 w) :
    ¬ Has1324Or2314 (w.take site ++ maximum :: w.drop site) ↔ ActiveSite w site := by
  have split := List.take_append_drop site w
  rw [has1324Or2314_insert_max_iff _ _ _ (by simpa only [split] using bound),
    split, not_or]
  simp [good, hs, ActiveSite]

private theorem active_site_after_prepend (w : List ℕ) (maximum i : ℕ)
    (bound : ∀ x ∈ w, x < maximum) :
    ActiveSite (maximum :: w) (i + 1) ↔ ActiveSite w i := by
  have h := hasPeak_cons_max_iff (w.take i) maximum
    (fun x hx => bound x ((List.take_sublist i w).mem hx))
  simp only [ActiveSite, List.take_succ_cons, List.length_cons, Nat.succ_le_succ_iff, h]

private theorem active_site_after_append (w : List ℕ) (maximum i : ℕ)
    (bound : ∀ x ∈ w, x < maximum) :
    ActiveSite (w ++ [maximum]) i ↔ ActiveSite w (min i w.length) ∧ i ≤ w.length + 1 := by
  have hlen : (w ++ [maximum]).length = w.length + 1 := by simp
  by_cases hi : i ≤ w.length
  · simp [ActiveSite, hlen, List.take_append_of_le_length hi,
      hi, hi.trans (Nat.le_succ _)]
  · have hgt : w.length < i := Nat.lt_of_not_ge hi
    rw [min_eq_right hgt.le]
    by_cases hnext : i ≤ w.length + 1
    · have he : i = w.length + 1 := by omega
      subst i
      have htake : (w ++ [maximum]).take (w.length + 1) = w ++ [maximum] := by
        rw [← hlen, List.take_length]
      simp [ActiveSite, hlen, htake, hasPeak_append_max_iff _ _ bound]
    · simp [ActiveSite, hlen, hnext]

private theorem active_site_after_interior (u v : List ℕ) (maximum i : ℕ)
    (u_nonempty : u ≠ []) (v_nonempty : v ≠ []) (peak_free : ¬ HasPeak u)
    (bound : ∀ x ∈ u ++ v, x < maximum) :
    ActiveSite (u ++ maximum :: v) i ↔ i ≤ u.length + 1 := by
  let child := u ++ maximum :: v
  have hlen : child.length = u.length + v.length + 1 := by simp [child, Nat.add_assoc]
  have hpref : child.take (u.length + 1) = u ++ [maximum] := by
    simp [child, List.take_append]
  have hactive : ActiveSite child (u.length + 1) := by
    rw [ActiveSite, hlen, hpref, hasPeak_append_max_iff _ _ (fun x hx =>
      bound x (List.mem_append_left v hx))]
    exact ⟨by omega, peak_free⟩
  constructor
  · intro active
    by_contra! hgt
    have hn : v.take 1 ≠ [] := by cases v <;> simp_all
    have hpeak : HasPeak (u ++ maximum :: v.take 1) :=
      hasPeak_insert_max_of_nonempty u _ maximum u_nonempty hn
        (fun x hx => bound x (((List.take_sublist 1 v).append_left u).mem hx))
    have hpref2 : child.take (u.length + 2) = u ++ maximum :: v.take 1 := by
      simp [child, List.take_append]
    exact (active_of_le hgt active).2 (hpref2 ▸ hpeak)
  · intro hi
    exact active_of_le hi hactive

noncomputable def activeSites (w : List ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (w.length + 1)).filter (fun i => ¬ HasPeak (w.take i))

private theorem mem_activeSites {w : List ℕ} {i : ℕ} : i ∈ activeSites w ↔ ActiveSite w i := by
  classical
  simp [activeSites, ActiveSite]

private theorem activeSites_eq_range (w : List ℕ) : activeSites w = Finset.range (activeSites w).card := by
  classical
  let s := activeSites w
  have hnonempty : s.Nonempty := by
    refine ⟨0, mem_activeSites.mpr ⟨Nat.zero_le _, ?_⟩⟩
    simp [HasPeak]
  let M := s.max' hnonempty
  have hM : M ∈ s := Finset.max'_mem _ _
  have hs : s = Finset.range (M + 1) := by
    ext i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun hi => Finset.le_max' s i hi, fun hi => mem_activeSites.mpr
      (active_of_le hi (mem_activeSites.mp hM))⟩
  change s = Finset.range s.card
  conv_rhs => rw [hs, Finset.card_range]
  exact hs

private theorem active_iff_count {w : List ℕ} {i : ℕ} :
    ActiveSite w i ↔ i < (activeSites w).card := by
  rw [← mem_activeSites]
  nth_rw 1 [activeSites_eq_range w]
  exact Finset.mem_range

private theorem activeSite_zero (w : List ℕ) : ActiveSite w 0 := by
  simp [ActiveSite, HasPeak]

private theorem active_count_after_insert (w : List ℕ) (maximum i : ℕ)
    (bound : ∀ x ∈ w, x < maximum) (active : ActiveSite w i) :
    (activeSites (w.take i ++ maximum :: w.drop i)).card =
      if i = 0 then (activeSites w).card + 1 else i + 2 := by
  let child := w.take i ++ maximum :: w.drop i
  have hchild (j : ℕ) : ActiveSite child j ↔
      j < (if i = 0 then (activeSites w).card + 1 else i + 2) := by
    by_cases hz : i = 0
    · subst i
      simp only [child, List.take_zero, List.drop_zero, List.nil_append, ite_true]
      cases j with
      | zero => simp [activeSite_zero]
      | succ j =>
        rw [active_site_after_prepend w maximum j bound, active_iff_count]
        omega
    · rw [ite_eq_right hz]
      obtain ⟨hile, hf⟩ := active
      by_cases he : i = w.length
      · subst i
        have hall : (activeSites w).card = w.length + 1 := by
          have hlo : w.length < (activeSites w).card := active_iff_count.mp ⟨le_rfl, hf⟩
          have hup : (activeSites w).card ≤ w.length + 1 := by
            classical
            exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
          omega
        simp only [child, List.take_length, List.drop_length]
        rw [show w ++ maximum :: [] = w ++ [maximum] by rfl, active_site_after_append _ _ _ bound,
          active_iff_count, hall]
        omega
      · let u := w.take i
        let v := w.drop i
        have hlen : u.length = i := List.length_take_of_le hile
        have hu : u ≠ [] := by intro e; rw [e, List.length_nil] at hlen; omega
        have hv : v ≠ [] := by
          intro e
          have hl : v.length = w.length - i := List.length_drop
          rw [e, List.length_nil] at hl
          omega
        have hb : ∀ x ∈ u ++ v, x < maximum := by
          simpa only [u, v, List.take_append_drop] using bound
        change ActiveSite (u ++ maximum :: v) j ↔ _
        rw [active_site_after_interior u v maximum j hu hv hf hb, hlen]
        omega
  classical
  have heq : activeSites child =
      Finset.range (if i = 0 then (activeSites w).card + 1 else i + 2) := by
    ext j
    rw [mem_activeSites, hchild, Finset.mem_range]
  exact (congrArg Finset.card heq).trans (Finset.card_range _)

/-- The permutations of the consecutive values 1 through n avoiding both forbidden patterns. -/
def AvoidanceWord (n : ℕ) := {w : List ℕ // w.Perm (List.range' 1 n) ∧ ¬ Has1324Or2314 w}

open scoped List

noncomputable def avoidanceParentEquiv (size : ℕ) :
    (Σ parent : AvoidanceWord size, {site : Fin (size + 1) //
      (parent.val.take site.val ++ (size + 1) :: parent.val.drop site.val).Perm
        (List.range' 1 (size + 1)) ∧
      ¬ Has1324Or2314 (parent.val.take site.val ++ (size + 1) :: parent.val.drop site.val)}) ≃
      AvoidanceWord (size + 1) := by
  classical
  let ParentSites := Σ parent : AvoidanceWord size, {site : Fin (size + 1) //
      (parent.val.take site.val ++ (size + 1) :: parent.val.drop site.val).Perm
        (List.range' 1 (size + 1)) ∧
      ¬ Has1324Or2314 (parent.val.take site.val ++ (size + 1) :: parent.val.drop site.val)}
  let forward : ParentSites → AvoidanceWord (size + 1) := fun pair =>
    ⟨pair.1.val.take pair.2.val.val ++ (size + 1) :: pair.1.val.drop pair.2.val.val,
      pair.2.property⟩
  have hparentLength (parent : AvoidanceWord size) : parent.val.length = size := by
    have := parent.property.1.length_eq
    simpa only [List.length_range'] using this
  have hparentNot (parent : AvoidanceWord size) : size + 1 ∉ parent.val := by
    intro hmem
    have hmemRange := parent.property.1.mem_iff.mp hmem
    obtain ⟨index, hindex, hvalue⟩ := List.mem_range'.mp hmemRange
    omega
  have hprefixNot (parent : AvoidanceWord size) (site : Fin (size + 1)) :
      size + 1 ∉ parent.val.take site.val := fun hmem =>
    hparentNot parent ((List.take_sublist site.val parent.val).subset hmem)
  have hinsertionErase (parent : AvoidanceWord size) (site : Fin (size + 1)) :
      (parent.val.take site.val ++ (size + 1) :: parent.val.drop site.val).erase (size + 1) =
        parent.val := by
    rw [List.erase_append_right _ (hprefixNot parent site), List.erase_cons_head,
      List.take_append_drop]
  have hinsertionIndex (parent : AvoidanceWord size) (site : Fin (size + 1)) :
      (parent.val.take site.val ++ (size + 1) :: parent.val.drop site.val).idxOf (size + 1) =
        site.val := by
    rw [List.idxOf_append_of_notMem (hprefixNot parent site), List.idxOf_cons_self,
      Nat.add_zero, List.length_take, hparentLength parent, Nat.min_eq_left (by omega)]
  have hinjective : Function.Injective forward := by
    intro left right heq
    rcases left with ⟨leftParent, leftSite⟩
    rcases right with ⟨rightParent, rightSite⟩
    have hwords := congrArg Subtype.val heq
    change leftParent.val.take leftSite.val.val ++
        (size + 1) :: leftParent.val.drop leftSite.val.val =
      rightParent.val.take rightSite.val.val ++
        (size + 1) :: rightParent.val.drop rightSite.val.val at hwords
    have hparentValues := congrArg (fun word : List ℕ => word.erase (size + 1)) hwords
    rw [hinsertionErase, hinsertionErase] at hparentValues
    have hparents : leftParent = rightParent := Subtype.ext hparentValues
    subst rightParent
    have hsiteValues := congrArg (fun word : List ℕ => word.idxOf (size + 1)) hwords
    rw [hinsertionIndex, hinsertionIndex] at hsiteValues
    have hsites : leftSite = rightSite := Subtype.ext (Fin.ext hsiteValues)
    subst rightSite
    rfl
  let inverseData : (child : AvoidanceWord (size + 1)) →
      {pair : ParentSites // forward pair = child} := by
    intro child
    have hchildLength : child.val.length = size + 1 := by
      have := child.property.1.length_eq
      simpa only [List.length_range'] using this
    have hmaximumMem : size + 1 ∈ child.val := by
      apply child.property.1.mem_iff.mpr
      exact List.mem_range'.mpr ⟨size, by omega, by omega⟩
    have hindex : child.val.idxOf (size + 1) < child.val.length :=
      List.idxOf_lt_length_iff.mpr hmaximumMem
    let site : Fin (size + 1) := ⟨child.val.idxOf (size + 1), by omega⟩
    let front := child.val.take site.val
    let suffix := child.val.drop (site.val + 1)
    have hfrontLength : front.length = site.val := List.length_take_of_le (by omega)
    have hsplit : child.val = front ++ (size + 1) :: suffix := by
      have htake := List.take_append_drop site.val child.val
      rw [List.drop_eq_getElem_cons (by exact hindex)] at htake
      rw [List.getElem_idxOf hindex] at htake
      exact htake.symm
    have hchildNodup : child.val.Nodup :=
      child.property.1.nodup_iff.mpr (List.nodup_range')
    have hwholeNodup : (front ++ (size + 1) :: suffix).Nodup := by rwa [← hsplit]
    have hfrontNot : size + 1 ∉ front := by
      intro hmem
      exact (List.nodup_append.mp hwholeNodup).2.2 (size + 1) hmem (size + 1)
        List.mem_cons_self rfl
    have hchildErase : child.val.erase (size + 1) = front ++ suffix := by
      rw [hsplit, List.erase_append_right _ hfrontNot, List.erase_cons_head]
    have hrangeNot : size + 1 ∉ List.range' 1 size := by
      intro hmem
      obtain ⟨index, hindex, hvalue⟩ := List.mem_range'.mp hmem
      omega
    have hrangeErase : (List.range' 1 (size + 1)).erase (size + 1) =
        List.range' 1 size := by
      rw [List.range'_1_concat]
      have hlast : 1 + size = size + 1 := by omega
      rw [hlast, List.erase_append_right _ hrangeNot, List.erase_cons_head]
      simp
    have hparentPerm : (front ++ suffix).Perm (List.range' 1 size) := by
      have hperm := child.property.1.erase (size + 1)
      rwa [hchildErase, hrangeErase] at hperm
    have hparentAvoid : ¬ Has1324Or2314 (front ++ suffix) := by
      intro bad
      apply child.property.2
      rw [hsplit]
      exact has1324Or2314_mono ((List.sublist_cons_self _ _).append_left _) bad
    let parent : AvoidanceWord size := ⟨front ++ suffix, hparentPerm, hparentAvoid⟩
    have hreconstruct : parent.val.take site.val ++ (size + 1) :: parent.val.drop site.val =
        child.val := by
      change (front ++ suffix).take site.val ++ (size + 1) ::
        (front ++ suffix).drop site.val = child.val
      rw [← hfrontLength, List.take_append_length, List.drop_append_length]
      exact hsplit.symm
    let pair : ParentSites := ⟨parent, ⟨site, by rw [hreconstruct]; exact child.property⟩⟩
    exact ⟨pair, Subtype.ext hreconstruct⟩
  exact
    { toFun := forward
      invFun := fun child => (inverseData child).val
      left_inv := fun pair => hinjective (inverseData (forward pair)).property
      right_inv := fun child => (inverseData child).property }

open D5.S3.Combinatorics.VincularStack.VincularStackCounting

private theorem wordLength {size : ℕ} (w : AvoidanceWord size) : w.val.length = size := by
  simpa only [List.length_range'] using w.property.1.length_eq

private theorem wordBound {size : ℕ} (w : AvoidanceWord size) :
    ∀ x ∈ w.val, x < size + 1 := by
  intro x hx
  obtain ⟨i, hi, he⟩ := List.mem_range'.mp (w.property.1.mem_iff.mp hx)
  omega

private theorem insertion_perm {size : ℕ} (w : AvoidanceWord size) (i : ℕ) :
    (w.val.take i ++ (size + 1) :: w.val.drop i).Perm (List.range' 1 (size + 1)) := by
  have move := (List.perm_middle (a := size + 1) (l₁ := w.val.take i) (l₂ := w.val.drop i))
  rw [List.take_append_drop] at move
  have h := move.trans (w.property.1.cons (size + 1))
  rw [List.range'_1_concat]
  simpa [Nat.add_comm 1 size] using h.trans
    (List.perm_append_comm : ([(size + 1)] ++ List.range' 1 size).Perm
      (List.range' 1 size ++ [(size + 1)]))

private theorem activeBound (w : List ℕ) : (activeSites w).card ≤ w.length + 1 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

private noncomputable def edgeEquiv {size : ℕ} (w : AvoidanceWord size) :
    {site : Fin (size + 1) //
       (w.val.take site.val ++ (size + 1) :: w.val.drop site.val).Perm
         (List.range' 1 (size + 1)) ∧
       ¬ Has1324Or2314 (w.val.take site.val ++ (size + 1) :: w.val.drop site.val)} ≃
      Fin (activeSites w.val).card where
  toFun site :=
    ⟨site.val.val, active_iff_count.mp <| (active_site_iff
      (by have := site.val.isLt; rw [wordLength w]; omega) (wordBound w) w.property.2).mp
        site.property.2⟩
  invFun site := by
    have hsize := activeBound w.val
    rw [wordLength w] at hsize
    refine ⟨⟨site.val, lt_of_lt_of_le site.isLt hsize⟩, insertion_perm w site.val, ?_⟩
    have hactive := active_iff_count.mpr site.isLt
    exact (active_site_iff hactive.1 (wordBound w) w.property.2).mpr hactive
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

private theorem level_equivalence (depth : ℕ) :
    ∃ e : AvoidanceWord (depth + 1) ≃ (labelledLevel depth).1,
      ∀ w, (activeSites w.val).card = (labelledLevel depth).2 (e w) := by
  induction depth with
  | zero =>
    have hperm : ([1] : List ℕ).Perm (List.range' 1 (0 + 1)) := by simp
    have hroot : AvoidanceWord (0 + 1) := ⟨[1], hperm, by
      rintro ⟨_, _, _, _, h, _⟩
      have := h.length_le
      simp at this⟩
    have one (w : AvoidanceWord (0 + 1)) : w.val = [1] := by
      simpa using (w.property.1.trans hperm.symm)
    let rootEquiv : AvoidanceWord (0 + 1) ≃ PUnit :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => hroot
        left_inv := fun w => by
          apply Subtype.ext
          exact (one hroot).trans (one w).symm
        right_inv := fun _ => rfl }
    refine ⟨rootEquiv, ?_⟩
    intro w
    change (activeSites w.val).card = 2
    have hsite : ActiveSite w.val 1 := by
      rw [one w]
      refine ⟨by simp, ?_⟩
      rintro ⟨_, _, _, h, _, _⟩
      have := h.length_le
      simp at this
    have hupper := activeBound w.val
    rw [wordLength w] at hupper
    exact le_antisymm hupper (active_iff_count.mp hsite)
  | succ depth ih =>
    obtain ⟨previous, hprevious⟩ := ih
    let parents := avoidanceParentEquiv (depth + 1)
    let edges (w : AvoidanceWord (depth + 1)) :=
      (edgeEquiv w).trans (finCongr (hprevious w))
    let encode := (parents.symm.trans (Equiv.sigmaCongrRight edges)).trans
      (Equiv.sigmaCongrLeft (β := fun node : (labelledLevel depth).1 =>
        Fin ((labelledLevel depth).2 node)) previous)
    refine ⟨encode, ?_⟩
    intro w
    let pair := parents.symm w
    have hw : w.val = pair.1.val.take pair.2.val.val ++
        (depth + 2) :: pair.1.val.drop pair.2.val.val := by
      exact (congrArg Subtype.val (parents.apply_symm_apply w)).symm
    have hindex : pair.2.val.val ≤ pair.1.val.length := by
      rw [wordLength pair.1]
      exact Nat.le_of_lt_succ pair.2.val.isLt
    have hsite := (active_site_iff hindex (wordBound pair.1) pair.1.property.2).mp pair.2.property.2
    have fact := active_count_after_insert pair.1.val (depth + 2) pair.2.val.val
      (wordBound pair.1) hsite
    rw [hw, fact]
    change (if pair.2.val.val = 0 then (activeSites pair.1.val).card + 1 else pair.2.val.val + 2) =
      if pair.2.val.val = 0 then (labelledLevel depth).2 (previous pair.1) + 1 else pair.2.val.val + 2
    rw [hprevious]

private theorem avoidance_count (depth : ℕ) :
    Nat.card (AvoidanceWord (depth + 1)) =
      ∑ k ∈ Finset.range (depth + 1), (depth + k).choose (2 * k) * catalan k := by
  obtain ⟨e, _⟩ := level_equivalence depth
  obtain ⟨p, _⟩ := paths_level depth
  exact (Nat.card_congr (e.trans p.symm)).trans (path_count_binomial depth)

open D5.S3.Combinatorics.VincularStack.VincularStackCatalan (standardWord PermutationWord
  permutationWordEquiv permutationWord)

private theorem standardWord_eq_range (n : ℕ) : standardWord n = List.range' 1 n := by
  apply List.ext_getElem
  · simp [standardWord]
  · intro i hi hj
    simp [standardWord, Nat.add_comm]

private theorem avoids_map_add_iff (k : ℕ) (w : List ℕ) :
    Has1324Or2314 (w.map (k + ·)) ↔ Has1324Or2314 w := by
  constructor
  · rintro ⟨a, b, c, d, hsub, hab, hcb, hbd⟩
    obtain ⟨u, hu, he⟩ := List.sublist_map_iff.mp hsub
    obtain ⟨a', b', c', d', rfl⟩ : ∃ a' b' c' d', u = [a', b', c', d'] := by
      cases u with
      | nil => simp at he
      | cons a' u =>
        cases u with
        | nil => simp at he
        | cons b' u =>
          cases u with
          | nil => simp at he
          | cons c' u =>
            cases u with
            | nil => simp at he
            | cons d' u =>
              cases u with
              | nil => exact ⟨a', b', c', d', rfl⟩
              | cons e u => simp at he
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨a', b', c', d', hu, by omega, by omega, by omega⟩
  · rintro ⟨a, b, c, d, hsub, hab, hcb, hbd⟩
    exact ⟨k + a, k + b, k + c, k + d, hsub.map _, by omega, by omega, by omega⟩

private noncomputable def permOfFinEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {w : List ℕ // w.Perm (List.range' 1 n)} :=
  (permutationWordEquiv n).trans (Equiv.subtypeEquivRight (fun w => by
    rw [← standardWord_eq_range]))

private theorem permOfFinEquiv_val {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (permOfFinEquiv n p).val = (List.ofFn fun i : Fin n => (p i).val).map (1 + ·) := by
  change (permutationWord p).val = _
  rw [List.map_ofFn]
  simp [permutationWord, Function.comp_def, Nat.add_comm]

private theorem exact_count_eq_word_count (n : ℕ) :
    zhaoTableFourSortingCount n = Nat.card (AvoidanceWord n) := by
  classical
  let good (p : Equiv.Perm (Fin n)) : Prop :=
    zhaoTableFourAvoidsClassical231 (zhaoTableFourSort (List.ofFn fun i => (p i).val) []) = true
  have criterion (p : Equiv.Perm (Fin n)) :
      good p ↔ ¬ Has1324Or2314 (permOfFinEquiv n p).val := by
    have hn : (List.ofFn fun i : Fin n => (p i).val).Nodup := by
      rw [List.nodup_ofFn]
      intro a b eq
      exact p.injective (Fin.ext eq)
    rw [permOfFinEquiv_val, avoids_map_add_iff]
    exact peak_sortable_iff_avoid hn
  let domain := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter good
  change domain.card = _
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have hbase : ↥domain ≃ {p : Equiv.Perm (Fin n) // good p} :=
    Equiv.subtypeEquivRight (fun p => by simp [domain])
  let e : {p : Equiv.Perm (Fin n) // good p} ≃
      {w : {v : List ℕ // v.Perm (List.range' 1 n)} // ¬ Has1324Or2314 w.val} :=
    Equiv.subtypeEquiv (permOfFinEquiv n) criterion
  let flatten : {w : {v : List ℕ // v.Perm (List.range' 1 n)} // ¬ Has1324Or2314 w.val} ≃
      AvoidanceWord n := {
    toFun w := ⟨w.val.val, w.val.property, w.property⟩
    invFun w := ⟨⟨w.val, w.property.1⟩, w.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact Nat.card_congr (hbase.trans (e.trans flatten))


def zhaoTableFourLargeSchroeder (m : ℕ) : ℕ :=
  (Finset.range (m + 1)).sum fun k =>
    Nat.choose (m + k) (2 * k) * (Nat.choose (2 * k) k / (k + 1))

theorem result (n : ℕ) (hn : 0 < n) :
    zhaoTableFourSortingCount n = zhaoTableFourLargeSchroeder (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [exact_count_eq_word_count, avoidance_count, Nat.add_sub_cancel]
  simp only [zhaoTableFourLargeSchroeder, catalan_eq_centralBinom_div, Nat.centralBinom]

end D5.S3.Combinatorics.VincularStack.AdjacentPeakEnumeration
