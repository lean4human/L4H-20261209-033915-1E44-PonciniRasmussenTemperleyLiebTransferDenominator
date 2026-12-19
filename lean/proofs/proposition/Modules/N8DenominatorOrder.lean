import N8CellCertificate
import N6TaylorData
import N6DenominatorAlgebra

open Polynomial
open scoped Matrix

namespace PRDenominator

private noncomputable abbrev eighthIdeal : Ideal prFugacityPolynomial :=
  Ideal.span { ((X : prFugacityPolynomial) - C (2 : ℂ)) ^ 8 }

private abbrev EighthQuotient := prFugacityPolynomial ⧸ eighthIdeal

private noncomputable def toEighthQuotient : prFugacityPolynomial →+* EighthQuotient :=
  Ideal.Quotient.mk eighthIdeal

private theorem toEighthQuotient_eq_zero (p : prFugacityPolynomial) :
    toEighthQuotient p = 0 ↔ (X - C (2 : ℂ)) ^ 8 ∣ p :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private noncomputable def residue : EighthQuotient →+* ℂ :=
  Ideal.Quotient.lift eighthIdeal (evalRingHom 2) (fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp)

private theorem residue_apply (p : prFugacityPolynomial) :
    residue (toEighthQuotient p) = p.eval 2 :=
  rfl

private noncomputable def parameter : EighthQuotient :=
  toEighthQuotient (X - C (2 : ℂ))

private theorem parameter_pow_eight : parameter ^ 8 = 0 := by
  rw [parameter, ← map_pow]
  exact (toEighthQuotient_eq_zero _).mpr dvd_rfl

private theorem parameter_isNilpotent : IsNilpotent parameter :=
  ⟨8, parameter_pow_eight⟩

private theorem residue_parameter : residue parameter = 0 := by
  simp [parameter, residue_apply]

private theorem toEighthQuotient_X :
    toEighthQuotient (X : prFugacityPolynomial) = 2 + parameter := by
  simp only [parameter, map_sub, map_ofNat]
  abel

private theorem isUnit_of_residue_ne_zero {x : EighthQuotient} (hx : residue x ≠ 0) :
    IsUnit x := by
  obtain ⟨p, rfl⟩ : ∃ p, toEighthQuotient p = x := Ideal.Quotient.mk_surjective x
  exact polynomial_image_isUnit toEighthQuotient parameter_isNilpotent hx

/-- Any six-strand denominator in the frozen sense has at least eight
factors of `X - 2`. -/
theorem denominator_six_rootMultiplicity_at_two_ge_eight {f : prFugacityPolynomial}
    (hf : prReducedDenominator 6 f) : 8 ≤ rootMultiplicity (2 : ℂ) f := by
  let inc : prFugacityPolynomial →+* prGenericField := algebraMap _ _
  let scale : prFugacityPolynomial := 16 * X ^ 4
  let H : PairingMatrix prFugacityPolynomial := pairingScaledHamiltonian X
  let T : PairingMatrix prFugacityPolynomial := pairingAdjacency X
  let t := parameter
  let a := (3072 : EighthQuotient) + 9728 * t + 13824 * t ^ 2
  let recip : EighthQuotient := toEighthQuotient (C ((256 : ℂ)⁻¹))
  let B : PairingMatrix EighthQuotient :=
    cellLeading EighthQuotient + (t * recip) • pairingHigherTerms t
  obtain ⟨ρ, hρ⟩ := pairing_representation prGenericBeta
  have hscale : IsUnit (toEighthQuotient scale) := by
    apply polynomial_image_isUnit toEighthQuotient parameter_isNilpotent
    norm_num [scale]
  have hH : inc.mapMatrix H = inc scale • ρ (prGenericHamiltonian 6) := by
    unfold H
    rw [pairingScaledHamiltonian_map]
    have hsc : inc scale = 16 * prGenericBeta ^ 4 := by
      rw [map_mul, map_pow, map_ofNat]
      rfl
    rw [hsc]
    exact pairing_scaled_hamiltonian_generic _ ρ hρ (RatFunc.algebraMap_ne_zero X_ne_zero)
  have hT : ρ (prReducedTransfer 6 prGenericBeta (inc 0)) = inc.mapMatrix T := by
    unfold T
    rw [map_zero, pairingAdjacency_map]
    exact (pairing_adjacency_generic _ ρ hρ).symm
  have hspan := local_span_of_reduced_denominator_scaled (RingHom.id _) inc
    (RatFunc.algebraMap_injective ℂ) rfl toEighthQuotient 0 scale hscale H T 6 ρ hH hT hf
  have hrecip : (256 : EighthQuotient) * recip = 1 := by
    change toEighthQuotient (C (256 : ℂ)) * toEighthQuotient (C ((256 : ℂ)⁻¹)) = 1
    rw [← map_mul, ← C_mul, mul_inv_cancel₀ (by norm_num), C_1, map_one]
  have hmatrix : toEighthQuotient.mapMatrix H = a • 1 + (256 * t ^ 2) • B := by
    unfold H
    rw [pairingScaledHamiltonian_map, toEighthQuotient_X, pairingScaledHamiltonian_at_two_add]
    dsimp only [a, B]
    congr 1
    simp only [smul_add, smul_smul]
    have h1 : t ^ 2 * 256 = 256 * t ^ 2 := mul_comm _ _
    have h2 : 256 * t ^ 2 * (t * recip) = t ^ 2 * t := by
      calc
        _ = t ^ 2 * t * ((256 : EighthQuotient) * recip) := by ring
        _ = _ := by rw [hrecip, mul_one]
    rw [h1, h2]
  have hBRes : residue.mapMatrix B = cellLeading ℂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, t, residue_parameter, cellLeading, RingHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_ofNat]
  have hTRes : residue.mapMatrix (toEighthQuotient.mapMatrix T) = cellTransferAtTwo ℂ := by
    unfold T
    rw [pairingAdjacency_map, pairingAdjacency_map, residue_apply, eval_X, pairingAdjacency_two]
  have hker := centered_hamiltonian_span_le_cellFourthFunctional_ker t a B parameter_pow_eight
  rw [hmatrix] at hspan
  have hz := LinearMap.mem_ker.mp (hker hspan)
  change cellFourthFunctional B (toEighthQuotient f • toEighthQuotient.mapMatrix T) = 0 at hz
  rw [map_smul, smul_eq_mul] at hz
  have hres : residue (cellFourthFunctional B (toEighthQuotient.mapMatrix T)) = -42 := by
    rw [cellFourthFunctional_map, hBRes, hTRes, cellFourthFunctional_leading_transfer]
  obtain ⟨unit, hunit⟩ := isUnit_of_residue_ne_zero (by rw [hres]; norm_num)
  have h0 := congrArg (· * (↑(unit⁻¹) : EighthQuotient)) hz
  rw [← hunit, mul_assoc, Units.mul_inv, mul_one, zero_mul] at h0
  have hm : f.Monic := hf.1
  exact (le_rootMultiplicity_iff hm.ne_zero).mpr ((toEighthQuotient_eq_zero _).mp h0)

end PRDenominator
