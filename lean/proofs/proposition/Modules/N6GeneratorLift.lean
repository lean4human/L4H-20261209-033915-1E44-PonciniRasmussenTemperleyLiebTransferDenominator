import Target

namespace PRDenominator

variable {K : Type} [Field K]

theorem lift_generators {n : ℕ} (beta : K) {A : Type} [Ring A] [Algebra K A]
    (g : Fin (n-1) → A)
    (hsq : ∀ i, g i^2 = beta • g i)
    (hadj : ∀ i j, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → g i * g j * g i = g i)
    (hdist : ∀ i j, (i.val + 1 < j.val ∨ j.val + 1 < i.val) → g i * g j = g j * g i) :
    ∃ φ : prTL n beta →ₐ[K] A, ∀ i : Fin (n-1), φ (prGenerator n beta i.val) = g i := by
  let F := FreeAlgebra.lift K g
  have hsub : prRelations n beta ⊆ TwoSidedIdeal.ker F := by
    intro r hr
    apply (TwoSidedIdeal.mem_ker F).mpr
    rcases hr with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp [F, hsq]
    · simp [F, hadj _ _ hij]
    · simp [F, hdist _ _ hij]
  let φ := Ideal.Quotient.liftₐ (prRelationIdeal n beta) F
    (fun _ hx => (TwoSidedIdeal.mem_ker F).mp ((TwoSidedIdeal.span_le.mpr hsub) hx))
  refine ⟨φ, fun i => ?_⟩
  have hi : prGenerator n beta i.val = (Ideal.Quotient.mkₐ K (prRelationIdeal n beta)) (FreeAlgebra.ι K i) := by
    simp only [prGenerator, dite_eq_left i.isLt, Ideal.Quotient.mkₐ_eq_mk]
  rw [hi]
  change (φ.comp (Ideal.Quotient.mkₐ K (prRelationIdeal n beta))) (FreeAlgebra.ι K i) = _
  dsimp only [φ]
  rw [Ideal.Quotient.liftₐ_comp]
  simp [F]

end PRDenominator
