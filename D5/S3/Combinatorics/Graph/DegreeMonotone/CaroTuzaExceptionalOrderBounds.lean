/- GID: D5/S3/Combinatorics/Graph/DegreeMonotone/CaroTuzaExceptionalOrderBounds
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Square-sum bounds and finite graph representations for exceptional orders. -/

import Mathlib

/-! Bounds and finite graph constructions used in the exceptional-order classification. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.DegreeMonotone.CaroTuzaExceptionalOrderBounds

open scoped BigOperators

/-- A staircase with one gap of size two minimizes the squared norm at its sum. -/
theorem staircase_energy {n cut : ℕ} (d : Fin n → ℤ) (hd : StrictMono d)
    (hs : (∑ i, d i) = ∑ i : Fin n, ((i.val : ℤ) + 1 + if cut ≤ i.val then 1 else 0)) :
    (∑ i : Fin n, ((i.val : ℤ) + 1 + if cut ≤ i.val then 1 else 0) ^ 2)
      ≤ ∑ i, d i ^ 2 := by
  classical
  let step : Fin n → ℤ := fun i => if cut ≤ i.val then 1 else 0
  let base : Fin n → ℤ := fun i => (i.val : ℤ) + 1 + step i
  let diff : Fin n → ℤ := fun i => d i - base i
  change (∑ i, base i ^ 2) ≤ ∑ i, d i ^ 2
  have hsum : (∑ i, diff i) = 0 := by
    simp only [diff, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hs
  have step_bounds (i : Fin n) : 0 ≤ step i ∧ step i ≤ 1 := by
    dsimp [step]
    split <;> omega
  have step_mono : Monotone step := by
    intro i j hij
    dsimp [step]
    change i.val ≤ j.val at hij
    split <;> split <;> omega
  have base_mono : Monotone base := by
    intro i j hij
    have h := step_mono hij
    change i.val ≤ j.val at hij
    dsimp [base]
    omega
  have res_mono : Monotone (fun i : Fin n => d i - (i.val : ℤ)) := by
    cases n with
    | zero =>
        intro i
        exact Fin.elim0 i
    | succ n =>
        apply Fin.monotone_iff_le_succ.mpr
        intro i
        have h := hd (Fin.castSucc_lt_succ (i := i))
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
  have sign_order {i j : Fin n} (hij : i ≤ j) (hpos : 0 < diff i) : 0 ≤ diff j := by
    have hi := (step_bounds i).1
    have hj := (step_bounds j).2
    have hmono := res_mono hij
    dsimp [diff, base] at hpos ⊢
    dsimp only at hmono
    omega
  by_cases hpositive : ∃ i, 0 < diff i
  · obtain ⟨p, hp, hp_min⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun i : Fin n => 0 < diff i)) id
      (by simpa only [Finset.filter_nonempty_iff, Finset.mem_univ, true_and] using hpositive)
    have hdp : 0 < diff p := (Finset.mem_filter.mp hp).2
    let pivot := d p + base p
    have hterm (i : Fin n) : 0 ≤ (d i + base i - pivot) * diff i := by
      by_cases hi : p ≤ i
      · exact mul_nonneg (by have := hd.monotone hi; have := base_mono hi; dsimp [pivot]; omega)
          (sign_order hi hdp)
      · have hip : i ≤ p := by omega
        have hneg : diff i ≤ 0 := by
          by_contra! h
          have := hp_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact hi this
        apply mul_nonneg_of_nonpos_of_nonpos _ hneg
        have := hd.monotone hip
        have := base_mono hip
        dsimp [pivot]
        omega
    have hall : 0 ≤ ∑ i, (d i + base i - pivot) * diff i :=
      Finset.sum_nonneg fun i _ => hterm i
    have heq (i : Fin n) :
        (d i + base i - pivot) * diff i = (d i ^ 2 - base i ^ 2) - pivot * diff i := by
      dsimp [diff]
      ring
    simp only [heq, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero] at hall
    exact sub_nonneg.mp hall
  · push Not at hpositive
    have hequal (i : Fin n) : diff i = 0 := by
      have hi := hpositive i
      by_contra hne
      have hlt : diff i < 0 := lt_of_le_of_ne hi hne
      have hneg : (∑ j, diff j) < ∑ _j : Fin n, (0 : ℤ) :=
        Finset.sum_lt_sum (fun j _ => hpositive j) ⟨i, Finset.mem_univ _, hlt⟩
      simp [hsum] at hneg
    have heq (i : Fin n) : base i = d i := by
      have h := hequal i
      dsimp [diff] at h
      omega
    simp only [heq, le_refl]

theorem staircase_energy_of_injective {n cut : ℕ} (d : Fin n → ℤ)
    (hd : Function.Injective d)
    (hs : (∑ i, d i) = ∑ i : Fin n, ((i.val : ℤ) + 1 + if cut ≤ i.val then 1 else 0)) :
    (∑ i : Fin n, ((i.val : ℤ) + 1 + if cut ≤ i.val then 1 else 0) ^ 2)
      ≤ ∑ i, d i ^ 2 := by
  classical
  let support : Finset ℤ := Finset.univ.image d
  have hcard : support.card = n := by
    simp [support, Finset.card_image_of_injective _ hd]
  let embed : Fin n ≃ support := (support.orderIsoOfFin hcard).toEquiv
  let lift : Fin n → support :=
    fun i => ⟨d i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let reorder : Fin n ≃ support := Equiv.ofBijective lift ⟨
    fun i j h => hd (congrArg Subtype.val h), fun x => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩⟩
  let perm : Fin n ≃ Fin n := embed.trans reorder.symm
  have hexact (i : Fin n) : d (perm i) = support.orderEmbOfFin hcard i := by
    change (reorder (reorder.symm (embed i))).val = (embed i).val
    rw [Equiv.apply_symm_apply]
  have hmono : StrictMono (d ∘ perm) := by
    intro i j hij
    change d (perm i) < d (perm j)
    simpa only [hexact] using (support.orderEmbOfFin hcard).strictMono hij
  have hreindex : (∑ i, d (perm i)) = ∑ i, d i := perm.sum_comp d
  have hreindexSq : (∑ i, d (perm i) ^ 2) = ∑ i, d i ^ 2 :=
    perm.sum_comp (fun i => d i ^ 2)
  have hb := staircase_energy (d ∘ perm) hmono (hreindex.trans hs)
  exact hb.trans_eq hreindexSq

def crossPartGraph {V ι : Type*} (part : V → ι) : SimpleGraph V :=
  SimpleGraph.comap part (⊤ : SimpleGraph ι)

instance crossPartGraphDecidable {V ι : Type*} [DecidableEq ι] (part : V → ι) :
    DecidableRel (crossPartGraph part).Adj :=
  fun u v => inferInstanceAs (Decidable (part u ≠ part v))

theorem crossPartGraph_degree {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (part : V → ι) (u : V) :
    (crossPartGraph part).degree u = Fintype.card V -
      (Finset.univ.filter fun v => part v = part u).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hEq : (crossPartGraph part).neighborFinset u =
      (Finset.univ.filter fun v => part v = part u)ᶜ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_compl, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ne_comm
  rw [hEq, Finset.card_compl]

private theorem crossPartGraph_card {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (part : V → ι) :
    2 * (crossPartGraph part).edgeFinset.card +
      ∑ i : ι, (Finset.univ.filter fun v => part v = i).card ^ 2 = Fintype.card V ^ 2 := by
  classical
  let a : ι → ℕ := fun i => (Finset.univ.filter fun v => part v = i).card
  let n := Fintype.card V
  have cardinal (i : ι) : a i ≤ n := by
    exact Finset.card_filter_le Finset.univ _
  have levels : (∑ i : ι, a i) = n := by
    exact (Finset.card_eq_sum_card_fiberwise (f := part) (fun _ _ => Finset.mem_univ _)).symm
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp only [crossPartGraph_degree]
  change (∑ v : V, (n - a (part v))) + (∑ i : ι, a i ^ 2) = n ^ 2
  have reindex : (∑ v : V, (n - a (part v))) = ∑ i : ι, a i * (n - a i) := by
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (g := part) (t := Finset.univ) (s := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (fun v => n - a (part v))
    rw [← hfiber]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ v : V with part v = i, (n - a (part v))) = ∑ v : V with part v = i, (n - a i) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [(Finset.mem_filter.mp hv).2]
      _ = a i * (n - a i) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
  rw [reindex, ← Finset.sum_add_distrib]
  calc
    (∑ i : ι, (a i * (n - a i) + a i ^ 2)) = ∑ i : ι, a i * n := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.mul_sub_left_distrib, pow_two, Nat.sub_add_cancel]
      exact Nat.mul_le_mul_left _ (cardinal i)
    _ = n ^ 2 := by rw [← Finset.sum_mul, levels, pow_two]


theorem graph_edges_square_budget {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] (part : V → ι) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcross : ∀ ⦃u v⦄, G.Adj u v → part u ≠ part v) :
    2 * G.edgeFinset.card + (∑ i : ι, (Finset.univ.filter fun v => part v = i).card ^ 2)
      + 2 * ((crossPartGraph part).edgeFinset \ G.edgeFinset).card = Fintype.card V ^ 2 := by
  have hle : G ≤ crossPartGraph part := fun _ _ h => hcross h
  have he := Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hle)
  have hc := crossPartGraph_card part
  omega

private theorem twice_choose_two_add_self (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith

private theorem twice_sum_choose_two_add_sum (a : List ℕ) :
    2 * (a.map (fun x => x.choose 2)).sum + a.sum = (a.map fun x => x ^ 2).sum := by
  induction a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.mul_add]
      have h := twice_choose_two_add_self x
      omega

theorem benchmark_square_energy {n : ℕ} {edges : ℕ} {a : List ℕ} (hs : a.sum = n) :
    n.choose 2 - (a.map fun x => x.choose 2).sum < edges ↔
      n ^ 2 < 2 * edges + (a.map fun x => x ^ 2).sum := by
  have sum_bound : (a.map fun x => x.choose 2).sum ≤ (a.sum).choose 2 := by
    clear hs
    induction a with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := twice_choose_two_add_self x
      have hy := twice_choose_two_add_self xs.sum
      have hxy := twice_choose_two_add_self (x + xs.sum)
      have hprod := Nat.zero_le (x * xs.sum)
      zify at *
      nlinarith
  rw [hs] at sum_bound
  have hn := twice_choose_two_add_self n
  have ha := twice_sum_choose_two_add_sum a
  omega

theorem square_energy_translate {r : ℕ} (d : Fin r → ℤ) (q : ℤ) :
    (∑ i, (q + d i) ^ 2) = (∑ i, d i ^ 2) + 2 * q * (∑ i, d i) + (r : ℤ) * q ^ 2 := by
  calc
    (∑ i, (q + d i) ^ 2) = ∑ i, (d i ^ 2 + 2 * q * d i + q ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Finite words with adequate capacities lift to injective choices of each letter's representatives. -/
theorem finite_fiber_lift {A B C : Type*} [Fintype A] [Fintype B]
    (word : A → C) (label : B → C) [DecidableEq C]
    (capacity : ∀ l, (Finset.univ.filter fun j => word j = l).card ≤
        (Finset.univ.filter fun v => label v = l).card) :
    ∃ f : A ↪ B, ∀ j, label (f j) = word j := by
  classical
  let chooseRep (c : C) : {j // word j = c} ↪ {v // label v = c} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact capacity c))
  let lift (j : A) := (chooseRep (word j) ⟨j, rfl⟩).val
  have hLift (j : A) : label (lift j) = word j :=
    (chooseRep (word j) ⟨j, rfl⟩).property
  have hfibre (c : C) (x : {j // word j = c}) : lift x.val = (chooseRep c x).val := by
    obtain ⟨j, hj⟩ := x
    subst c
    rfl
  refine ⟨⟨lift, ?_⟩, hLift⟩
  intro j l h
  have hw : word j = word l := by rw [← hLift j, ← hLift l, h]
  have eq : chooseRep (word l) ⟨j, hw⟩ = chooseRep (word l) ⟨l, rfl⟩ := by
    apply Subtype.ext
    rw [← hfibre (word l) ⟨j, hw⟩, ← hfibre (word l) ⟨l, rfl⟩]
    exact h
  exact congrArg Subtype.val ((chooseRep (word l)).injective eq)

theorem finite_fiber_count_le {A B C : Type*} [Fintype A] [Fintype B]
    [DecidableEq C] (word : A → C) (label : B → C)
    (f : A ↪ B) (hl : ∀ j, label (f j) = word j) (c : C) :
    (Finset.univ.filter fun j => word j = c).card ≤
      (Finset.univ.filter fun v => label v = c).card := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_le_of_embedding ⟨
    (fun x => ⟨f x.val, (hl x.val).trans x.property⟩),
    fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩

/-- A degree-monotone path can be reversed and truncated to any smaller positive order. -/
theorem degree_path_bound_iff_no_increasing_embedding {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    (∀ (u v : V) (p : G.Walk u v), p.IsPath →
      ((p.support.IsChain fun a b => G.degree a ≤ G.degree b) ∨
        (p.support.IsChain fun a b => G.degree b ≤ G.degree a)) →
      p.support.length ≤ r) ↔
    ∀ f : Fin (r + 1) ↪ V, ¬ (∀ j : Fin r, G.Adj (f j.castSucc) (f j.succ)
      ∧ G.degree (f j.castSucc) ≤ G.degree (f j.succ)) := by
  constructor
  · intro bound f hf
    let l := List.ofFn f
    have hAdj : l.IsChain G.Adj := List.isChain_ofFn.mpr fun j hj => (hf ⟨j, by omega⟩).1
    have hmono : l.IsChain (fun a b => G.degree a ≤ G.degree b) :=
      List.isChain_ofFn.mpr fun j hj => (hf ⟨j, by omega⟩).2
    have hnodup : l.Nodup := by
      refine List.pairwise_ofFn.mpr fun i j hij h => ?_
      exact hij.ne (f.injective h)
    have hne : l ≠ [] := by simp [l]
    let p := SimpleGraph.Walk.ofSupport l hne hAdj
    have hSupp : p.support = l := SimpleGraph.Walk.support_ofSupport hne hAdj
    have hp : p.IsPath := p.isPath_def.mpr (by rwa [hSupp])
    have hbound := bound _ _ p hp (Or.inl (by rwa [hSupp]))
    rw [hSupp] at hbound
    simp [l] at hbound
  · intro forbid u v p hpath hdegree
    by_contra! hlen
    obtain ⟨vertices, hsize, hnodup, hAdj, hmono⟩ :
        ∃ l : List V, r + 1 ≤ l.length ∧ l.Nodup ∧ l.IsChain G.Adj ∧
          l.IsChain (fun a b => G.degree a ≤ G.degree b) := by
      rcases hdegree with h | h
      · exact ⟨p.support, hlen, hpath.support_nodup, p.isChain_adj_support, h⟩
      · refine ⟨p.reverse.support, ?_, (p.isPath_reverse_iff.mpr hpath).support_nodup,
          p.reverse.isChain_adj_support, ?_⟩
        · simpa [p.support_reverse] using hlen
        · rw [p.support_reverse, List.isChain_reverse]
          exact h
    let initial := vertices.take (r + 1)
    have hsize' : initial.length = r + 1 := by simp [initial, Nat.min_eq_left hsize]
    let f : Fin (r + 1) → V := fun i => initial[(Fin.cast hsize'.symm i).val]
    have hlist : initial = List.ofFn f := by
      apply List.ext_getElem
      · simp [hsize']
      · intro j hjp hjf
        rw [List.getElem_ofFn]
        rfl
    have hf : Function.Injective f := by
      intro i j hij
      have hp : initial.Nodup := hnodup.take
      rw [hlist] at hp
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim ((List.pairwise_ofFn.mp hp h) hij)
      · exact h
      · exact False.elim ((List.pairwise_ofFn.mp hp h) hij.symm)
    have hA := hAdj.take (r + 1)
    have hM := hmono.take (r + 1)
    change initial.IsChain _ at hA hM
    rw [hlist, List.isChain_ofFn] at hA hM
    exact forbid ⟨f, hf⟩ fun j => ⟨hA j.val (by omega), hM j.val (by omega)⟩

end D5.S3.Combinatorics.Graph.DegreeMonotone.CaroTuzaExceptionalOrderBounds
