import Target

open Polynomial
open scoped BigOperators Matrix

namespace PRDenominator

private theorem rootMultiplicity_two_base :
    rootMultiplicity (2 : ℂ) ((X : prFugacityPolynomial) ^ (2 * 6) - 4 ^ 6) = 1 := by
  let p : prFugacityPolynomial := X ^ (2 * 6) - 4 ^ 6
  have hroot : p.IsRoot (2 : ℂ) := by
    norm_num [p, IsRoot.def]
  have hderiv : ¬ p.derivative.IsRoot (2 : ℂ) := by
    norm_num [p, IsRoot.def, derivative_X_pow]
  have hp : p ≠ 0 := by
    intro hz
    simp [hz] at hderiv
  have hpos := (rootMultiplicity_pos hp).mpr hroot
  have hle : ¬ 1 < rootMultiplicity (2 : ℂ) p :=
    fun h => hderiv ((one_lt_rootMultiplicity_iff_isRoot hp).mp h).2
  change rootMultiplicity (2 : ℂ) p = 1
  omega

private theorem rootMultiplicity_squarefree_le_one {p : prFugacityPolynomial}
    (hp : Squarefree p) (z : ℂ) : rootMultiplicity z p ≤ 1 := by
  by_contra! h
  have hdvd : (X - C z) ^ 2 ∣ p :=
    pow_dvd_pow _ (by omega : 2 ≤ rootMultiplicity z p) |>.trans
      (pow_rootMultiplicity_dvd p z)
  exact not_isUnit_X_sub_C z (hp _ (by simpa only [pow_two] using hdvd))

/-- The six-strand factor in the conjecture gives at most a fifth-order root
at fugacity two. -/
theorem conjectured_denominator_six_rootMultiplicity_le_five
    {f p : prFugacityPolynomial} (hf : f ≠ 0)
    (hfac : f = (X ^ (2 * 6) - 4 ^ 6) ^ (6 - 2) * p) (hp : Squarefree p) :
    rootMultiplicity (2 : ℂ) f ≤ 5 := by
  let g : prFugacityPolynomial := X ^ (2 * 6) - 4 ^ 6
  have hg : g ≠ 0 := by
    intro he
    apply hf
    rw [hfac]
    change g ^ (6 - 2) * p = 0
    simp [he]
  have hgp (k : ℕ) : rootMultiplicity (2 : ℂ) (g ^ k) = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hg) hg), ih,
        rootMultiplicity_two_base]
  have hprod : g ^ (6 - 2) * p ≠ 0 := hfac ▸ hf
  rw [hfac]
  change rootMultiplicity (2 : ℂ) (g ^ (6 - 2) * p) ≤ 5
  rw [rootMultiplicity_mul hprod, hgp]
  have h := rootMultiplicity_squarefree_le_one hp 2
  omega

theorem polynomial_image_isUnit {S : Type} [CommRing S]
    (φ : prFugacityPolynomial →+* S) (ht : IsNilpotent (φ (X - C (2 : ℂ))))
    {p : prFugacityPolynomial} (hp : p.eval 2 ≠ 0) : IsUnit (φ p) := by
  have hdiv : X - C (2 : ℂ) ∣ p - C (p.eval 2) := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot.def]
  obtain ⟨q, hq⟩ := hdiv
  have hsplit : p = C (p.eval 2) + (X - C (2 : ℂ)) * q := by
    linear_combination hq
  have hunit : IsUnit (φ (C (p.eval 2))) :=
    ((isUnit_iff_ne_zero.mpr hp).map C).map φ
  have hnil : IsNilpotent (φ ((X - C (2 : ℂ)) * q)) := by
    obtain ⟨k, hk⟩ := ht
    exact ⟨k, by rw [map_mul, mul_pow, hk, zero_mul]⟩
  rw [hsplit, map_add]
  exact hnil.isUnit_add_left_of_commute hunit (Commute.all _ _)

private theorem mapMatrix_smul {R S ι : Type} [CommRing R] [CommRing S]
    [Fintype ι] [DecidableEq ι] (φ : R →+* S) (r : R) (M : Matrix ι ι R) :
    φ.mapMatrix (r • M) = φ r • φ.mapMatrix M :=
  Matrix.map_smul' φ r M φ.map_mul

/-- Transfer the frozen denominator identity down from the rational function
field to a coefficient ring, and then specialize to the desired quotient.
The lifted Hamiltonian may be a scalar multiple of the original one, provided
the scalar becomes a unit after specialization. -/
theorem local_span_of_reduced_denominator_scaled
    {R S ι : Type} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]
    (src : prFugacityPolynomial →+* R) (inc : R →+* prGenericField)
    (hinj : Function.Injective inc) (hsrc : inc.comp src = algebraMap _ _)
    (φ : R →+* S) (u scale : R) (hscale : IsUnit (φ scale)) (H T : Matrix ι ι R) (n : ℕ)
    (ρ : prTL n prGenericBeta →ₐ[prGenericField] Matrix ι ι prGenericField)
    (hH : inc.mapMatrix H = inc scale • ρ (prGenericHamiltonian n))
    (hT : ρ (prReducedTransfer n prGenericBeta (inc u)) = inc.mapMatrix T)
    {f : prFugacityPolynomial} (hf : prReducedDenominator n f) :
    (φ.comp src) f • φ.mapMatrix T ∈
      Submodule.span S (Set.range (fun k : ℕ => (φ.mapMatrix H) ^ (k + 1))) := by
  rcases hf with ⟨_, coefficients, _, hcoeff⟩
  have hm := congrArg ρ (hcoeff (inc u))
  simp only [map_sum, map_pow, map_smul, hT] at hm
  let D := (minpoly prGenericField (prGenericHamiltonian n)).natDegree
  let V := Submodule.span S (Set.range (fun k : ℕ => (φ.mapMatrix H) ^ (k + 1)))
  have hsrc_apply (p : prFugacityPolynomial) : inc (src p) = algebraMap _ _ p :=
    DFunLike.congr_fun hsrc p
  have heval (p : Polynomial prFugacityPolynomial) :
      inc (p.eval₂ src u) = p.eval₂ (algebraMap _ _) (inc u) := by
    rw [hom_eval₂, hsrc]
  have hinjM : Function.Injective (inc.mapMatrix : Matrix ι ι R →+* Matrix ι ι prGenericField) := by
    intro A B he
    ext i j
    exact hinj (congrFun (congrFun he i) j)
  have hpol : (scale ^ D * src f) • T =
      ∑ i, (scale ^ (D - (i.val + 1)) * (coefficients i).eval₂ src u) • H ^ (i.val + 1) := by
    apply hinjM
    simp only [mapMatrix_smul, map_sum, map_pow, map_mul, hsrc_apply, heval]
    rw [← smul_smul, hm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hik : i.val + 1 ≤ D := by
      have hi : i.val < D - 1 := i.isLt
      omega
    rw [hH, _root_.smul_pow, smul_smul, smul_smul]
    congr 1
    rw [mul_assoc, mul_comm ((coefficients i).eval₂ (algebraMap _ _) (inc u)), ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel hik]
  have hspec := congrArg (φ.mapMatrix : Matrix ι ι R →+* Matrix ι ι S) hpol
  have hv : (φ scale) ^ D • ((φ.comp src) f • φ.mapMatrix T) ∈ V := by
    rw [RingHom.comp_apply, smul_smul, ← map_pow, ← map_mul]
    rw [mapMatrix_smul, map_sum] at hspec
    rw [hspec]
    apply Submodule.sum_mem
    intro i _
    rw [mapMatrix_smul, map_pow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val, rfl⟩)
  obtain ⟨unit, hunit⟩ := hscale.pow D
  have hmem := V.smul_mem (↑(unit⁻¹) : S) hv
  rwa [← hunit, smul_smul, Units.inv_mul, one_smul] at hmem

end PRDenominator
