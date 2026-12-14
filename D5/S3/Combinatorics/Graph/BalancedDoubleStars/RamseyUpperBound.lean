/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyUpperBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyUpperBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: none
   digest: A finite upper bound and a bound on the limiting balanced double-star Ramsey ratio. -/

module

public import D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit

/-!
# An upper bound for the balanced double-star Ramsey numbers

An avoiding coloring imposes a lower bound on the number of same-color
two-step paths between centers whose edge omits that color. Counting
those paths by their middle vertices gives a contradictory upper bound.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars

open Finset SimpleGraph

private theorem sum_color_degrees {n : Nat} (χ : TopEdgeLabeling (Fin n) (Fin 3))
    (x : Fin n) : (∑ c : Fin 3, (χ.labelGraph c).degree x) = n - 1 := by
  let U := univ.erase x
  have hdegree (c : Fin 3) :
      (χ.labelGraph c).degree x = ∑ y ∈ U, if (χ.labelGraph c).Adj x y then 1 else 0 := by
    rw [sum_boole, ← card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext y
    simp only [mem_neighborFinset, mem_filter, U, mem_erase, mem_univ, and_true]
    exact ⟨fun h => ⟨h.ne.symm, h⟩, And.right⟩
  simp_rw [hdegree]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ U, 1 := by
      apply sum_congr rfl
      intro y hy
      have hne := (mem_erase.mp hy).1.symm
      have hlabel (c : Fin 3) : (χ.labelGraph c).Adj x y ↔ χ.get x y hne = c := by
        rw [TopEdgeLabeling.labelGraph_adj]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hne, h⟩⟩
      simp_rw [hlabel]
      rw [sum_boole, show (univ.filter fun c => χ.get x y hne = c) =
        {χ.get x y hne} by ext c; simp [eq_comm]]
      simp
    _ = n - 1 := by simp [U]

private theorem high_omitted_neighbors_low {a n : Nat}
    {χ : TopEdgeLabeling (Fin n) (Fin 3)} (havoid : ¬ HasCopy a χ)
    {c : Fin 3} {x y : Fin n} (hxy : (χ.labelGraph c)ᶜ.Adj x y)
    (hx : 2 * a < (χ.labelGraph c)ᶜ.degree x) :
    (χ.labelGraph c)ᶜ.degree y ≤ a := by
  by_contra! hy
  let G := (χ.labelGraph c)ᶜ
  have hX : #(availableLeaves G x y) = G.degree x - 1 :=
    card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy)
  have hY : #(availableLeaves G y x) = G.degree y - 1 :=
    card_erase_of_mem ((G.mem_neighborFinset y x).mpr hxy.symm)
  have hU := card_le_card (subset_union_left
    (s₁ := availableLeaves G x y) (s₂ := availableLeaves G y x))
  change 2 * a < G.degree x at hx
  change a < G.degree y at hy
  exact havoid ((hasCopy_iff_leaf_counts χ).mpr
    ⟨c, x, y, hxy, by change a ≤ #(availableLeaves G x y); omega,
      by change a ≤ #(availableLeaves G y x); omega,
      by change 2 * a ≤ #(availableLeaves G x y ∪ availableLeaves G y x); omega⟩)

private theorem omitted_degree_bounds {a n : Nat} (horder : 5 * a < 2 * (n - 1))
    (hn : n < 4 * a + 2) {χ : TopEdgeLabeling (Fin n) (Fin 3)}
    (havoid : ¬ HasCopy a χ) (c : Fin 3) (x : Fin n) :
    a < (χ.labelGraph c)ᶜ.degree x ∧ (χ.labelGraph c)ᶜ.degree x ≤ 2 * a := by
  let G (c : Fin 3) := (χ.labelGraph c)ᶜ
  let low (c : Fin 3) := univ.filter (fun y : Fin n => (G c).degree y ≤ a)
  have hsum (y : Fin n) : (∑ d : Fin 3, (G d).degree y) = 2 * (n - 1) := by
    have hraw := sum_color_degrees χ y
    have hsplit (d : Fin 3) : (G d).degree y + (χ.labelGraph d).degree y = n - 1 := by
      have hdeg := (χ.labelGraph d).degree_lt_card_verts y
      simp only [Fintype.card_fin] at hdeg
      simp only [G, degree_compl, Fintype.card_fin]
      omega
    have h := sum_congr (s₁ := univ) rfl (fun d _ => hsplit d)
    rw [sum_add_distrib, hraw] at h
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega
  have hdisjoint {d e : Fin 3} (hde : d ≠ e) : Disjoint (low d) (low e) := by
    apply Finset.disjoint_left.mpr
    intro y hyd hye
    let D (f : Fin 3) := (G f).degree y
    have he : e ∈ univ.erase d := mem_erase.mpr ⟨hde.symm, mem_univ _⟩
    have hb (f : Fin 3) : D f ≤ n - 1 := by
      have h := (G f).degree_lt_card_verts y
      simp only [Fintype.card_fin] at h
      change (G f).degree y ≤ _
      omega
    have hrest := sum_le_sum (s := (univ.erase d).erase e) (fun f _ => hb f)
    simp only [sum_const, card_erase_of_mem he, card_erase_of_mem (mem_univ d),
      card_univ, Fintype.card_fin, smul_eq_mul] at hrest
    have h₁ := sum_erase_add univ D (mem_univ d)
    have h₂ := sum_erase_add (univ.erase d) D he
    simp only [low, mem_filter, mem_univ, true_and] at hyd hye
    change D d ≤ a at hyd
    change D e ≤ a at hye
    have ht : ∑ f, D f = 2 * (n - 1) := hsum y
    omega
  have hhigh {d e : Fin 3} {y z : Fin n} (hy : 2 * a < (G d).degree y)
      (hz : 2 * a < (G e).degree z) : d = e := by
    by_contra hde
    have hcard {f : Fin 3} {v : Fin n} (hv : 2 * a < (G f).degree v) :
        2 * a < #(low f) := by
      refine hv.trans_le ?_
      rw [← card_neighborFinset_eq_degree]
      apply card_le_card
      intro w hw
      exact mem_filter.mpr ⟨mem_univ _, high_omitted_neighbors_low havoid
        ((mem_neighborFinset _ _ _).mp hw) hv⟩
    have h := card_le_univ (s := low d ∪ low e)
    rw [card_union_of_disjoint (hdisjoint hde), Fintype.card_fin] at h
    have := hcard hy
    have := hcard hz
    omega
  have hex {d : Fin 3} {y : Fin n} (hy : (G d).degree y ≤ a) :
      ∃ e : Fin 3, e ≠ d ∧ 2 * a < (G e).degree y := by
    by_contra! h
    have he := sum_le_sum (s := univ.erase d) (fun e he => h e (mem_erase.mp he).1)
    simp only [sum_const, card_erase_of_mem (mem_univ d), card_univ,
      Fintype.card_fin, smul_eq_mul] at he
    have hsplit := sum_erase_add univ (fun e => (G e).degree y) (mem_univ d)
    have ht := hsum y
    omega
  have hlow (d : Fin 3) (y : Fin n) : a < (G d).degree y := by
    by_contra! hy
    obtain ⟨e, _, he⟩ := hex hy
    obtain ⟨z, hz⟩ := ((G e).degree_pos_iff_exists_adj y).mp (by omega : 0 < (G e).degree y)
    obtain ⟨f, hfe, hf⟩ := hex (high_omitted_neighbors_low havoid hz he)
    exact hfe (hhigh hf he)
  refine ⟨hlow c x, ?_⟩
  by_contra! hx
  change 2 * a < (G c).degree x at hx
  obtain ⟨y, hy⟩ := ((G c).degree_pos_iff_exists_adj x).mp (by omega : 0 < (G c).degree x)
  exact (not_lt_of_ge (high_omitted_neighbors_low havoid hy hx)) (hlow c y)

private theorem common_raw_neighbors_lower {a n : Nat}
    {χ : TopEdgeLabeling (Fin n) (Fin 3)} (havoid : ¬ HasCopy a χ)
    {c : Fin 3} {x y : Fin n} (hxy : (χ.labelGraph c)ᶜ.Adj x y)
    (hx : a < (χ.labelGraph c)ᶜ.degree x) (hy : a < (χ.labelGraph c)ᶜ.degree y) :
    n - 1 - 2 * a ≤ #((χ.labelGraph c).neighborFinset x ∩ (χ.labelGraph c).neighborFinset y) := by
  let G := χ.labelGraph c
  let U := availableLeaves Gᶜ x y ∪ availableLeaves Gᶜ y x
  let T := (univ.erase x).erase y
  have hX : #(availableLeaves Gᶜ x y) = Gᶜ.degree x - 1 :=
    card_erase_of_mem ((Gᶜ.mem_neighborFinset x y).mpr hxy)
  have hY : #(availableLeaves Gᶜ y x) = Gᶜ.degree y - 1 :=
    card_erase_of_mem ((Gᶜ.mem_neighborFinset y x).mpr hxy.symm)
  change a < Gᶜ.degree x at hx
  change a < Gᶜ.degree y at hy
  have hU : #U < 2 * a := by
    by_contra! h
    exact havoid ((hasCopy_iff_leaf_counts χ).mpr
      ⟨c, x, y, hxy, by change a ≤ #(availableLeaves Gᶜ x y); omega,
        by change a ≤ #(availableLeaves Gᶜ y x); omega, h⟩)
  have hsub : U ⊆ T := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨hzy, hadj⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨hzy, mem_erase.mpr
        ⟨((mem_neighborFinset _ _ _).mp hadj).ne.symm, mem_univ _⟩⟩
    · obtain ⟨hzx, hadj⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp hadj).ne.symm,
        mem_erase.mpr ⟨hzx, mem_univ _⟩⟩
  have he : T \ U = G.neighborFinset x ∩ G.neighborFinset y := by
    ext z
    by_cases hzx : z = x
    · subst z
      simp [T]
    by_cases hzy : z = y
    · subst z
      simp [T]
    simp [T, U, availableLeaves, SimpleGraph.compl_adj, hzx, hzy, Ne.symm hzx, Ne.symm hzy]
  have hcard := card_sdiff_add_card_eq_card hsub
  rw [he] at hcard
  have hT : #T = n - 2 := by simp [T, hxy.ne.symm, Nat.sub_sub]
  change _ ≤ #(G.neighborFinset x ∩ G.neighborFinset y)
  omega

private theorem sum_common_neighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (∑ y, #(G.neighborFinset x ∩ G.neighborFinset y)) =
      ∑ z ∈ G.neighborFinset x, G.degree z := by
  have h (y : V) : G.neighborFinset x ∩ G.neighborFinset y =
      (G.neighborFinset x).filter (G.Adj y) := by
    ext z
    simp
  have hcount (y : V) : #(G.neighborFinset x ∩ G.neighborFinset y) =
      ∑ z ∈ G.neighborFinset x, if G.Adj y z then 1 else 0 := by
    rw [sum_boole, h]
    rfl
  simp_rw [hcount]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp_rw [show ∀ y, G.Adj y z ↔ G.Adj z y from fun y => G.adj_comm y z]
  rw [sum_boole, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  rfl

private theorem sum_neighbor_degrees {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x, ∑ z ∈ G.neighborFinset x, G.degree z) = ∑ z, G.degree z ^ 2 := by
  simp_rw [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp_rw [show ∀ x, G.Adj x z ↔ G.Adj z x from fun x => G.adj_comm x z]
  rw [← sum_filter, ← neighborFinset_eq_filter]
  simp [pow_two]

private theorem color_path_demand {a n : Nat} {χ : TopEdgeLabeling (Fin n) (Fin 3)}
    (havoid : ¬ HasCopy a χ) (c : Fin 3)
    (hdeg : ∀ x, a < (χ.labelGraph c)ᶜ.degree x) (x : Fin n) :
    ((χ.labelGraph c)ᶜ).degree x * (n - 1 - 2 * a) ≤
      ∑ z ∈ (χ.labelGraph c).neighborFinset x, (χ.labelGraph c).degree z := by
  let G := χ.labelGraph c
  let k := n - 1 - 2 * a
  rw [← sum_common_neighbors]
  have h (y : Fin n) : (if Gᶜ.Adj x y then k else 0) ≤
      #(G.neighborFinset x ∩ G.neighborFinset y) := by
    split_ifs with hxy
    · exact common_raw_neighbors_lower havoid hxy (hdeg x) (hdeg y)
    · exact Nat.zero_le _
  calc
    Gᶜ.degree x * k = ∑ y, if Gᶜ.Adj x y then k else 0 := by
      rw [← sum_filter, ← neighborFinset_eq_filter]
      simp
    _ ≤ _ := sum_le_sum (fun y _ => h y)

private theorem square_sum_le {s : Nat} (d : Fin 3 → Nat)
    (hsum : ∑ c, d c = s) (hmin : ∀ c, s ≤ 4 * d c) :
    8 * (∑ c, d c ^ 2) ≤ 3 * s ^ 2 := by
  have hmax (c : Fin 3) : 4 * d c ≤ 2 * s := by
    have hrest := sum_le_sum (s := univ.erase c) (fun e _ => hmin e)
    rw [← mul_sum] at hrest
    simp only [sum_const, card_erase_of_mem (mem_univ c), card_univ,
      Fintype.card_fin, smul_eq_mul] at hrest
    have hsplit := sum_erase_add univ d (mem_univ c)
    omega
  have hchord (c : Fin 3) : 16 * d c ^ 2 + 2 * s ^ 2 ≤ 12 * s * d c := by
    have hl : (s : ℤ) ≤ 4 * (d c : ℤ) := by exact_mod_cast hmin c
    have hu : 4 * (d c : ℤ) ≤ 2 * (s : ℤ) := by exact_mod_cast hmax c
    have hm := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
    zify
    nlinarith only [hm]
  have hh := sum_le_sum (s := univ) (fun c _ => hchord c)
  simp only [sum_add_distrib, ← mul_sum, hsum] at hh
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hh
  rw [Nat.mul_assoc 12 s s, ← pow_two] at hh
  omega

/-- Every three-coloring at order `5 * a / 2 + 2` forces an ordinary
balanced double star with `a` leaves on each side and a common omitted color. -/
theorem ramsey_le_five_halves (a : Nat) (ha : 1 ≤ a) : ramsey a ≤ 5 * a / 2 + 2 := by
  apply ramsey_le_iff_forces.mpr
  intro χ
  by_contra havoid
  let n := 5 * a / 2 + 2
  let s := n - 1
  let k := s - 2 * a
  let G (c : Fin 3) := χ.labelGraph c
  let d (x : Fin n) (c : Fin 3) := (G c).degree x
  have hs : 5 * a < 2 * s := by dsimp [s, n]; omega
  have hn : n < 4 * a + 2 := by dsimp [n]; omega
  have hk : s ≤ 5 * k := by dsimp [k]; omega
  have hspos : 0 < s := by omega
  have hnpos : 0 < n := by dsimp [n]; omega
  have hsum (x : Fin n) : (∑ c, d x c) = s := sum_color_degrees χ x
  have hlow (c : Fin 3) (x : Fin n) : a < (G c)ᶜ.degree x :=
    (omitted_degree_bounds hs hn havoid c x).1
  have hsplit (c : Fin 3) (x : Fin n) : (G c)ᶜ.degree x + d x c = s := by
    have hdeg := (G c).degree_lt_card_verts x
    simp only [Fintype.card_fin] at hdeg
    change _ + (G c).degree x = _
    rw [degree_compl, Fintype.card_fin]
    dsimp [s]
    omega
  have hpath (c : Fin 3) (x : Fin n) : (G c)ᶜ.degree x * k ≤
      ∑ z ∈ (G c).neighborFinset x, d z c :=
    color_path_demand havoid c (hlow c) x
  have hmin (x : Fin n) (c : Fin 3) : s ≤ 4 * d x c := by
    have hcap (z : Fin n) : 5 * d z c ≤ 3 * s := by
      have hl := hlow c z
      have hb := hsplit c z
      have hs' : 2 * s ≤ 5 * (a + 1) := by dsimp [s, n]; omega
      omega
    have hupper : 5 * (∑ z ∈ (G c).neighborFinset x, d z c) ≤ d x c * (3 * s) := by
      rw [mul_sum]
      exact (sum_le_sum (fun z _ => hcap z)).trans_eq (by simp [d])
    have h := (Nat.mul_le_mul_left _ (hpath c x)).trans hupper
    have hleft := Nat.mul_le_mul_left ((G c)ᶜ.degree x) hk
    have hmul : (G c)ᶜ.degree x * s ≤ d x c * (3 * s) := by
      exact hleft.trans (by simpa only [Nat.mul_left_comm] using h)
    have hc := Nat.le_of_mul_le_mul_right (by simpa only [← Nat.mul_assoc] using hmul) hspos
    have := hsplit c x
    omega
  have hdemand (x : Fin n) : 2 * s * k ≤
      ∑ c, ∑ z ∈ (G c).neighborFinset x, d z c := by
    have h := sum_le_sum (s := univ) (fun c _ => hpath c x)
    rw [← sum_mul] at h
    have htotal := sum_congr (s₁ := univ) rfl (fun c _ => hsplit c x)
    rw [sum_add_distrib, hsum] at htotal
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at htotal
    rw [show (∑ c, (G c)ᶜ.degree x) = 2 * s by omega] at h
    exact h
  have htotal : n * (2 * s * k) ≤ ∑ x, ∑ c, d x c ^ 2 := by
    calc
      _ = ∑ _ : Fin n, 2 * s * k := by simp
      _ ≤ ∑ x, ∑ c, ∑ z ∈ (G c).neighborFinset x, d z c :=
        sum_le_sum (fun x _ => hdemand x)
      _ = _ := by
        rw [sum_comm, sum_comm (f := fun x c => d x c ^ 2)]
        apply sum_congr rfl
        intro c _
        exact sum_neighbor_degrees (G c)
  have hsupply : 8 * (∑ x : Fin n, ∑ c, d x c ^ 2) ≤ n * (3 * s ^ 2) := by
    rw [mul_sum]
    exact (sum_le_sum (fun x _ => square_sum_le (d x) (hsum x) (hmin x))).trans_eq (by simp)
  have hbound : 8 * (2 * s * k) ≤ 3 * s ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ hnpos
    simpa only [Nat.mul_left_comm] using (Nat.mul_le_mul_left 8 htotal).trans hsupply
  have hscale := Nat.mul_le_mul_left (16 * s) hk
  have hbound' := Nat.mul_le_mul_left 5 hbound
  nlinarith

/-- The real supremum in the balanced double-star Ramsey convergence theorem
is at most five halves. -/
theorem ramsey_ratio_sup_le_five_halves :
    sSup ((fun m : Nat => (↑(ramsey (m - 1) - 1) : ℝ) / m) '' Set.Ici 2) ≤ (5 : ℝ) / 2 := by
  apply csSup_le
  · exact ⟨_, 2, by simp, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    have hm' : 2 ≤ m := hm
    have hpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h := ramsey_le_five_halves (m - 1) (by omega)
    have hnat : 2 * (ramsey (m - 1) - 1) ≤ 5 * m := by omega
    have hreal : 2 * (↑(ramsey (m - 1) - 1) : ℝ) ≤ 5 * m := by exact_mod_cast hnat
    apply (div_le_iff₀ hpos).mpr
    linarith

end D5.S3.Combinatorics.Graph.BalancedDoubleStars
