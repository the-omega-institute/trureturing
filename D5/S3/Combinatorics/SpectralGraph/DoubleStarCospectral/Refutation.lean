/- GID: D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.claim; result=D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.result; claim=D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.claim
   digest: Two mutually nonisomorphic non-original cospectral mates for every double star with four leaves at one centre. -/

import D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral.Blowup

set_option autoImplicit false

namespace D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

/-- All positive divisors of 136 that can be sizes of vertex classes in a
40-vertex graph. -/
def smallDiv (i : Fin 6) : ℕ := (![1,2,4,8,17,34] : Fin 6 → ℕ) i

private theorem smallDiv_complete_fin : ∀ a : Fin 41, a.val ∣ 136 →
    ∃ i : Fin 6, smallDiv i = a.val := by decide

theorem smallDiv_complete (a : ℕ) (ha : a ≤ 40) (hd : a ∣ 136) :
    ∃ i : Fin 6, smallDiv i = a :=
  smallDiv_complete_fin ⟨a,by omega⟩ hd

private theorem p4_table : ∀ a b c d : Fin 6,
    smallDiv a + smallDiv b + smallDiv c + smallDiv d ≤ 40 →
    smallDiv a * smallDiv b + smallDiv b * smallDiv c + smallDiv c * smallDiv d = 39 →
    smallDiv a * smallDiv b * smallDiv c * smallDiv d = 136 →
    (smallDiv a = 4 ∧ smallDiv b = 1 ∧ smallDiv c = 1 ∧ smallDiv d = 34) ∨
    (smallDiv a = 34 ∧ smallDiv b = 1 ∧ smallDiv c = 1 ∧ smallDiv d = 4) := by
  decide

private theorem two_components_table : ∀ a b c d : Fin 6,
    smallDiv a + smallDiv b + smallDiv c + smallDiv d ≤ 40 →
    smallDiv a * smallDiv b + smallDiv c * smallDiv d = 39 →
    smallDiv a * smallDiv b * smallDiv c * smallDiv d ≠ 136 := by
  decide

private theorem product_divisors {a b c d : ℕ} (h : a*b*c*d=136) :
    a ∣ 136 ∧ b ∣ 136 ∧ c ∣ 136 ∧ d ∣ 136 := by
  exact ⟨⟨b*c*d,by simpa only [← mul_assoc] using h.symm⟩,
    ⟨a*c*d,by rw [← h]; ring⟩,⟨a*b*d,by rw [← h]; ring⟩,
    ⟨a*b*c,by rw [← h]; ring⟩⟩

/-- A blow-up of a four-vertex path with the edge and spectral-minor
invariants of this double star must be the original path blow-up. -/
theorem p4_unique (a b c d : ℕ) (hn : a+b+c+d ≤ 40)
    (he : a*b+b*c+c*d=39) (hq : a*b*c*d=136) :
    (a=4 ∧ b=1 ∧ c=1 ∧ d=34) ∨ (a=34 ∧ b=1 ∧ c=1 ∧ d=4) := by
  obtain ⟨ha,hb,hc,hd⟩ := product_divisors hq
  obtain ⟨i, rfl⟩ := smallDiv_complete a (by omega) ha
  obtain ⟨j, rfl⟩ := smallDiv_complete b (by omega) hb
  obtain ⟨k, rfl⟩ := smallDiv_complete c (by omega) hc
  obtain ⟨l, rfl⟩ := smallDiv_complete d (by omega) hd
  exact p4_table i j k l hn he hq

/-- A disjoint union of two complete bipartite graphs is impossible. -/
theorem two_components_impossible (a b c d : ℕ) (hn : a+b+c+d ≤ 40)
    (he : a*b+c*d=39) (hq : a*b*c*d=136) : False := by
  obtain ⟨ha,hb,hc,hd⟩ := product_divisors hq
  obtain ⟨i, rfl⟩ := smallDiv_complete a (by omega) ha
  obtain ⟨j, rfl⟩ := smallDiv_complete b (by omega) hb
  obtain ⟨k, rfl⟩ := smallDiv_complete c (by omega) hc
  obtain ⟨l, rfl⟩ := smallDiv_complete d (by omega) hd
  exact two_components_table i j k l hn he hq

/-- The last path-class size is determined by the edge equation. -/
def lastClass (a b c d : ℕ) : ℕ := (39 - a*b - (b+d)*c)/d

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem p5_table : ∀ (a c : Fin 41) (b d : Fin 6),
    let a := a.val
    let c := c.val
    let b := smallDiv b
    let d := smallDiv d
    let e := lastClass a b c d
    0 < a → 0 < c → 0 < e → a+b+c+d+e ≤ 40 →
    a*b+b*c+c*d+d*e = 39 → b*d*(a*c+a*e+c*e) = 136 →
    (a=2 ∧ b=1 ∧ c=2 ∧ d=1 ∧ e=33) ∨
    (a=33 ∧ b=1 ∧ c=2 ∧ d=1 ∧ e=2) := by
  decide

/-- The only five-vertex path blow-up with at most forty vertices and the
required two spectral invariants, up to reversing the path. -/
theorem p5_unique (a b c d e : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (he : 0<e) (hn : a+b+c+d+e ≤ 40)
    (hedge : a*b+b*c+c*d+d*e=39) (hq : b*d*(a*c+a*e+c*e)=136) :
    (a=2 ∧ b=1 ∧ c=2 ∧ d=1 ∧ e=33) ∨
    (a=33 ∧ b=1 ∧ c=2 ∧ d=1 ∧ e=2) := by
  have hbd : b ∣ 136 := ⟨d*(a*c+a*e+c*e),by rw [← hq]; ring⟩
  have hdd : d ∣ 136 := ⟨b*(a*c+a*e+c*e),by rw [← hq]; ring⟩
  obtain ⟨i, rfl⟩ := smallDiv_complete b (by omega) hbd
  obtain ⟨j, rfl⟩ := smallDiv_complete d (by omega) hdd
  have hsum : a*smallDiv i+(smallDiv i+smallDiv j)*c+smallDiv j*e=39 := by
    convert hedge using 1
    ring
  have helast : lastClass a (smallDiv i) c (smallDiv j) = e := by
    unfold lastClass
    have hs : 39-a*smallDiv i-(smallDiv i+smallDiv j)*c=smallDiv j*e := by omega
    rw [hs, Nat.mul_div_cancel_left _ hd]
  let aa : Fin 41 := ⟨a,by omega⟩
  let cc : Fin 41 := ⟨c,by omega⟩
  simpa [aa,cc,helast] using p5_table aa cc i j ha hc
    (by simpa [aa,cc,helast] using he) (by simpa [aa,cc,helast] using hn)
    (by simpa [aa,cc,helast] using hedge) (by simpa [aa,cc,helast] using hq)


end D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

namespace D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

open Matrix Finset

def reverseClass : Shape → Fin 6 → Fin 6
  | .single => ![1,0,2,3,4,5]
  | .twoEdges | .path4 => ![3,2,1,0,4,5]
  | .path5 => ![4,3,2,1,0,5]

lemma reverse_involutive (s : Shape) : ∀ i, reverseClass s (reverseClass s i) = i := by
  cases s <;> decide

lemma reverse_adj (s : Shape) : ∀ i j, s.adj (reverseClass s i) (reverseClass s j) = s.adj i j := by
  cases s <;> decide

lemma reverse_blow (s : Shape) (f : Fin 40 → Fin 6) :
    blowAdj s (reverseClass s ∘ f) = blowAdj s f := by
  ext i j
  simp [blowAdj,reverse_adj]

lemma reverse_size (s : Shape) (f : Fin 40 → Fin 6) (i : Fin 6) :
    classSize (reverseClass s ∘ f) i = classSize f (reverseClass s i) := by
  unfold classSize
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
  constructor <;> intro h
  · have he := congrArg (reverseClass s) h
    rwa [reverse_involutive] at he
  · rw [h,reverse_involutive]

def starSizes : Fin 6 → ℕ := ![4,1,1,34,0,0]
def mateSizes : Fin 6 → ℕ := ![2,1,2,1,33,1]

def HasShape (G : SimpleGraph (Fin 40)) (s : Shape) (w : Fin 6 → ℕ) : Prop :=
  ∃ f : Fin 40 → Fin 6, realAdj G = blowAdj s f ∧ ∀ i, classSize f i = w i

lemma hasShape_reverse (G : SimpleGraph (Fin 40)) (s : Shape) (f : Fin 40 → Fin 6)
    (hs : realAdj G = blowAdj s f) (w : Fin 6 → ℕ)
    (hw : ∀ i, classSize f i = w (reverseClass s i)) : HasShape G s w := by
  refine ⟨reverseClass s ∘ f,?_,?_⟩
  · rwa [reverse_blow]
  · intro i
    rw [reverse_size,hw,reverse_involutive]

/-- The spectral invariants and exact integer enumeration leave just the
original double star and one five-class path blow-up, up to reversal. -/
theorem normalized_shapes (G : SimpleGraph (Fin 40))
    (h : AreCospectral G (doubleStar 4 34)) :
    HasShape G .path4 starSizes ∨ HasShape G .path5 mateSizes := by
  obtain ⟨s,f,hrep,hallowed,hcover⟩ := representation_of_cospectral G h
  obtain ⟨hE,hQ⟩ := mass_invariants G h s f hrep
  have htotal : classSize f 0+classSize f 1+classSize f 2+classSize f 3+classSize f 4+classSize f 5=40 := by
    simpa [Fin.sum_univ_succ,add_assoc] using classSize_total f
  cases s with
  | single => simp [minorMass] at hQ
  | twoEdges =>
    simp only [edgeMass] at hE
    simp only [minorMass] at hQ
    have he : classSize f 0*classSize f 1+classSize f 2*classSize f 3=39 := by exact_mod_cast hE
    have hq : classSize f 0*classSize f 1*classSize f 2*classSize f 3=136 := by exact_mod_cast hQ
    exact (two_components_impossible _ _ _ _ (by omega) he hq).elim
  | path4 =>
    simp only [edgeMass] at hE
    simp only [minorMass] at hQ
    have he : classSize f 0*classSize f 1+classSize f 1*classSize f 2+
        classSize f 2*classSize f 3=39 := by exact_mod_cast hE
    have hq : classSize f 0*classSize f 1*classSize f 2*classSize f 3=136 := by exact_mod_cast hQ
    have hf4 : classSize f 4 = 0 := by
      apply classSize_zero
      intro x hx
      have he := hallowed x
      rw [hx] at he
      norm_num [Shape.active] at he
    rcases p4_unique _ _ _ _ (by omega) he hq with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · have hf5 : classSize f 5 = 0 := by omega
      left
      refine ⟨f,hrep,?_⟩
      intro i
      fin_cases i <;> first | exact a | exact b | exact c | exact d | exact hf4 | exact hf5
    · have hf5 : classSize f 5 = 0 := by omega
      left
      apply hasShape_reverse G .path4 f hrep starSizes
      intro i
      fin_cases i <;> first | exact a | exact b | exact c | exact d | exact hf4 | exact hf5
  | path5 =>
    simp only [edgeMass] at hE
    simp only [minorMass] at hQ
    have he : classSize f 0*classSize f 1+classSize f 1*classSize f 2+
        classSize f 2*classSize f 3+classSize f 3*classSize f 4=39 := by exact_mod_cast hE
    have hq : classSize f 1*classSize f 3*(classSize f 0*classSize f 2+
        classSize f 0*classSize f 4+classSize f 2*classSize f 4)=136 := by exact_mod_cast hQ
    have hp (i : Fin 6) (hi : i.val < 5) : 0 < classSize f i := classSize_pos f (hcover i hi)
    rcases p5_unique _ _ _ _ _ (hp 0 (by decide)) (hp 1 (by decide)) (hp 2 (by decide))
        (hp 3 (by decide)) (hp 4 (by decide)) (by omega) he hq with ⟨a,b,c,d,e⟩ | ⟨a,b,c,d,e⟩
    · have hf5 : classSize f 5 = 1 := by omega
      right
      refine ⟨f,hrep,?_⟩
      intro i
      fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e | exact hf5
    · have hf5 : classSize f 5 = 1 := by omega
      right
      apply hasShape_reverse G .path5 f hrep mateSizes
      intro i
      fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e | exact hf5

/-- Equal fiber sizes admit a bijection that carries each labeled vertex
into the corresponding class. -/
private theorem label_equiv (f g : Fin 40 → Fin 6) (h : ∀ i, classSize f i=classSize g i) :
    ∃ e : Fin 40 ≃ Fin 40, ∀ x, g (e x)=f x := by
  classical
  let equivFiber (i : Fin 6) : {x : Fin 40 // f x=i} ≃ {x : Fin 40 // g x=i} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype,classSize] using h i)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight equivFiber).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨e,?_⟩
  intro x
  exact (equivFiber (f x) ⟨x,rfl⟩).property

private lemma adj_iff_shape {G : SimpleGraph (Fin 40)} {s : Shape} {f : Fin 40 → Fin 6}
    (h : realAdj G = blowAdj s f) (u v : Fin 40) :
    G.Adj u v ↔ s.adj (f u) (f v) = true := by
  classical
  have he := congrFun (congrFun h u) v
  rw [realAdj_eq,SimpleGraph.adjMatrix_apply,blowAdj] at he
  by_cases hG : G.Adj u v <;> by_cases hS : s.adj (f u) (f v)=true <;> simp_all

/-- Two blow-ups of the same shape having equal class sizes are isomorphic. -/
theorem same_shape_iso (G H : SimpleGraph (Fin 40)) (s : Shape) (w : Fin 6 → ℕ)
    (hG : HasShape G s w) (hH : HasShape H s w) : Nonempty (G ≃g H) := by
  obtain ⟨f,hf,hsizef⟩ := hG
  obtain ⟨g,hg,hsizeg⟩ := hH
  obtain ⟨e,he⟩ := label_equiv f g (fun i => (hsizef i).trans (hsizeg i).symm)
  refine ⟨{toEquiv := e, map_rel_iff' := ?_}⟩
  intro u v
  rw [adj_iff_shape hg,adj_iff_shape hf,he,he]

lemma original_shape : HasShape (doubleStar 4 34) .path4 starSizes :=
  ⟨starLabel,star_adj_eq,star_class_sizes⟩

theorem only_other_shape (G : SimpleGraph (Fin 40))
    (h : AreCospectral G (doubleStar 4 34)) (hn : IsEmpty (G ≃g doubleStar 4 34)) :
    HasShape G .path5 mateSizes := by
  rcases normalized_shapes G h with hs | hs
  · obtain ⟨e⟩ := same_shape_iso G (doubleStar 4 34) .path4 starSizes hs original_shape
    exact (hn.false e).elim
  · exact hs

end D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

namespace D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral


namespace Refutation
/-- The conjecture of Barranca and Barrus in the conclusion of arXiv 2506.06934v1: for every
`k > 2` the double star `P2(4,k)` has two cospectral mates that are not isomorphic to each other,
that is, two graphs on the same `k + 6` vertices that have its spectrum, are not isomorphic to it
and are not isomorphic to one another. -/
def claim : Prop :=
  ∀ k : ℕ, 2 < k →
    ∃ G H : SimpleGraph (Fin (4 + k + 2)),
      AreCospectral G (doubleStar 4 k) ∧ AreCospectral H (doubleStar 4 k) ∧
        IsEmpty (G ≃g doubleStar 4 k) ∧ IsEmpty (H ≃g doubleStar 4 k) ∧ IsEmpty (G ≃g H)

/-- At k = 34, any two non-original cospectral graphs must be isomorphic. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨G,H,hG,hH,hnG,hnH,hnGH⟩ := h 34 (by decide)
  obtain ⟨e⟩ := same_shape_iso G H .path5 mateSizes
    (only_other_shape G hG hnG) (only_other_shape H hH hnH)
  exact hnGH.false e


end Refutation
end D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral
