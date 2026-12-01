/- Insert these declarations in GoodFormTransfer.lean in place of the docstring and declaration
   of `goodForms_inf_eigenPart_eq_bot`, immediately before `omit o o'`. The surrounding namespace,
   instances, and `include o o'` supply the existing transfer hypotheses. -/

/-- Under `HasGap` and `HasRigidLabels` on both sides, each Hecke eigensystem has the same
multiplicity in the good forms on V and on V'. -/
lemma goodForms_inf_eigenPart_finrank_eq (q : FinPlace D.E × ℕ → ℂ) :
    finrank ℂ (D.goodForms V ⊓ D.eigenPart V q : Submodule ℂ (D.principalForms V)) =
      finrank ℂ (D.goodForms V' ⊓ D.eigenPart V' q : Submodule ℂ (D.principalForms V')) := by
  let F := ((D.finite_eigenPart V ⊤).union (D.finite_eigenPart V' ⊤)).toFinset
  have hF (d : FinPlace D.E × ℕ → ℂ) :
      d ∈ F ↔ D.eigenPart V d ≠ ⊥ ∨ D.eigenPart V' d ≠ ⊥ := by
    simp only [F, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, top_inf_eq]
  obtain ⟨π, hπ⟩ := D.exists_hecke_proj_eigenPart q F
  have trace_proj {t} (W : Space D.E D.RowIndex t) [Module.Finite ℂ (D.principalForms W)]
      (hFW : ∀ d, D.eigenPart W d ≠ ⊥ → d ∈ F) :
      LinearMap.trace ℂ (D.goodForms W) (D.heckeOnGood W π) =
        (finrank ℂ (D.goodForms W ⊓ D.eigenPart W q : Submodule ℂ (D.principalForms W)) : ℂ) := by
    have hfix (y : D.principalForms W) (hy : y ∈ D.eigenPart W q) : π.1 W y = y := by
      simpa using
        hπ q (Finset.mem_insert_self q F) (V := W) y hy
    have hspan : (⊤ : Submodule ℂ (D.principalForms W)) ≤
        (D.eigenPart W q).comap (π.1 W) := by
      rw [← D.iSup_eigenPart W]
      refine iSup_le fun d y hy ↦ ?_
      change π.1 W y ∈ D.eigenPart W q
      by_cases hdq : d = q
      · subst d
        rw [hfix y hy]
        exact hy
      · by_cases hd : d ∈ F
        · have hzero : π.1 W y = 0 := by
            simpa [hdq] using hπ d (Finset.mem_insert_of_mem hd) (V := W) y hy
          rw [hzero]
          exact Submodule.zero_mem _
        · have hbot : D.eigenPart W d = ⊥ := by
            by_contra hne
            exact hd (hFW d hne)
          have hy0 : y = 0 := by
            simpa only [hbot, Submodule.mem_bot] using hy
          rw [hy0, map_zero]
          exact Submodule.zero_mem _
    let G := D.goodForms W
    let I := G ⊓ D.eigenPart W q
    have hProj : LinearMap.IsProj (I.comap G.subtype) (D.heckeOnGood W π) := by
      constructor
      · intro y
        change (D.heckeOnGood W π y).1 ∈ I
        refine ⟨(D.heckeOnGood W π y).2, ?_⟩
        change π.1 W y.1 ∈ D.eigenPart W q
        exact hspan (Submodule.mem_top : y.1 ∈ (⊤ : Submodule ℂ (D.principalForms W)))
      · intro y hy
        change y.1 ∈ I at hy
        apply Subtype.ext
        change π.1 W y.1 = y.1
        exact hfix y.1 hy.2
    have e : I.comap G.subtype ≃ₗ[ℂ] I :=
      Submodule.comapSubtypeEquivOfLe (show I ≤ G from inf_le_left)
    exact hProj.trace.trans (congrArg (fun n : ℕ ↦ (n : ℂ)) e.finrank_eq)
  have hV := trace_proj V fun d hd ↦ (hF d).2 (Or.inl hd)
  have hV' := trace_proj V' fun d hd ↦ (hF d).2 (Or.inr hd)
  apply Nat.cast_injective (R := ℂ)
  exact hV.symm.trans ((D.trace_heckeOnGood_eq o o' π).trans hV')

/-- Let V, V' satisfy `Data.HasRigidLabels` and have finite-dimensional spaces of forms of principal
level g. If no nonzero good form on V' lies in the q-part (Hecke eigensystem q), then no
nonzero good form on V does. -/
lemma goodForms_inf_eigenPart_eq_bot {q} (e : D.goodForms V' ⊓ D.eigenPart _ q = ⊥) :
    D.goodForms V ⊓ D.eigenPart V q = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  rw [D.goodForms_inf_eigenPart_finrank_eq (V := V) (V' := V') o o' q]
  exact Submodule.finrank_eq_zero.mpr e
