import N6Pairing

open scoped BigOperators Matrix

namespace PRDenominator

def pairingNat {R : Type} [CommRing R] (β : R) (j : ℕ) : PairingMatrix R :=
  if hj : j < 5 then pairingGenerator β ⟨j, hj⟩ else 0

def pairingTile {R : Type} [CommRing R] (β : R) (j : ℕ) : PairingMatrix R :=
  β • 1 - (2 : R) • pairingNat β j

def pairingScaledStrip {R : Type} [CommRing R] (β : R) (j : ℕ) : ℕ → PairingMatrix R
  | 0 => pairingNat β j
  | r + 1 =>
    pairingTile β (j+r+1) * pairingScaledStrip β j r * pairingTile β (j+r+1)

def pairingScaledHamiltonian {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range (5-j),
    ((4 : R)^k * β^(2*j)) • pairingScaledStrip β j (4-j-k)

def pairingAdjacency {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  ∑ j ∈ Finset.range 5, pairingNat β j

section Map

variable {R S : Type} [CommRing R] [CommRing S]

private theorem mapMatrix_smul (f : R →+* S) (c : R) (A : PairingMatrix R) :
    f.mapMatrix (c • A) = f c • f.mapMatrix A := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]

theorem pairingNat_map (f : R →+* S) (β : R) (j : ℕ) :
    f.mapMatrix (pairingNat β j) = pairingNat (f β) j := by
  by_cases hj : j < 5
  · ext i k
    by_cases hi : i = pairingImage ⟨j, hj⟩ k <;>
      simp [pairingNat, hj, pairingGenerator, weightedImage, RingHom.mapMatrix_apply,
        Matrix.map_apply, hi]
  · simp [pairingNat, hj]

theorem pairingScaledStrip_map (f : R →+* S) (β : R) (j r : ℕ) :
    f.mapMatrix (pairingScaledStrip β j r) = pairingScaledStrip (f β) j r := by
  have htile (i : ℕ) : f.mapMatrix (pairingTile β i) = pairingTile (f β) i := by
    unfold pairingTile
    simp only [map_sub, mapMatrix_smul, map_one, map_ofNat, pairingNat_map]
  induction r with
  | zero => exact pairingNat_map f β j
  | succ r ih =>
    simp only [pairingScaledStrip, map_mul, ih, htile]

theorem pairingScaledHamiltonian_map (f : R →+* S) (β : R) :
    f.mapMatrix (pairingScaledHamiltonian β) = pairingScaledHamiltonian (f β) := by
  simp only [pairingScaledHamiltonian, map_sum, mapMatrix_smul,
    map_mul, map_pow, map_ofNat, pairingScaledStrip_map]

theorem pairingAdjacency_map (f : R →+* S) (β : R) :
    f.mapMatrix (pairingAdjacency β) = pairingAdjacency (f β) := by
  simp only [pairingAdjacency, map_sum, pairingNat_map]

end Map

section Field

variable {K : Type} [Field K] [CharZero K] (β : K)
variable (ρ : prTL 6 β →ₐ[K] PairingMatrix K)
variable (hρ : ∀ i : Fin 5, ρ (prGenerator 6 β i.val) = pairingGenerator β i)
include hρ

omit [CharZero K] in
private theorem pairing_gen_map (j : ℕ) : ρ (prGenerator 6 β j) = pairingNat β j := by
  by_cases hj : j < 5
  · simpa only [pairingNat, dite_eq_left hj] using hρ ⟨j, hj⟩
  · simp [prGenerator, pairingNat, hj]

private theorem pairing_tile_map (hb : β ≠ 0) (j : ℕ) :
    β • ρ (prPlaquette 6 β (-2/β) j) = pairingTile β j := by
  have hβ : β * (-2/β) = -2 := by field_simp
  simp [prPlaquette, pairingTile, pairing_gen_map β ρ hρ, smul_add, smul_smul, hβ, sub_eq_add_neg]

private theorem pairing_strip_map (hb : β ≠ 0) (j r : ℕ) :
    β^(2*r) • ρ (prStrip 6 β (-2/β) j r) = pairingScaledStrip β j r := by
  induction r with
  | zero => simpa [prStrip, pairingScaledStrip] using pairing_gen_map β ρ hρ j
  | succ r ih =>
    simp only [pairingScaledStrip, prStrip, map_mul]
    rw [← pairing_tile_map β ρ hρ hb, ← ih]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [← pow_succ, ← pow_succ']
    congr 1

theorem pairing_scaled_hamiltonian_generic (hb : β ≠ 0) :
    pairingScaledHamiltonian β = (16 * β^4) • ρ (prPrincipalHamiltonian 6 β) := by
  let z := (-2 : K) / β
  have hz : z ≠ 0 := div_ne_zero (by norm_num) hb
  have hscale : 16 * β^4 * (z^4)⁻¹ = β^8 := by
    dsimp [z]
    field_simp
    ring
  change pairingScaledHamiltonian β = (16 * β^4) • ρ ((z^4)⁻¹ • prReducedTransfer 6 β z)
  rw [map_smul, smul_smul, hscale]
  unfold pairingScaledHamiltonian prReducedTransfer
  simp only [map_sum, map_smul, Finset.smul_sum, Nat.reduceSub, smul_smul]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  let r := 4-j-k
  have hsum : 2*j + 2*k + 2*r = 8 := by
    simp only [Finset.mem_range] at hj hk
    dsimp [r]
    omega
  have hpow : β^8 = β^(2*j) * β^(2*k) * β^(2*r) := by
    rw [← pow_add, ← pow_add, hsum]
  have hcoef : β^8 * z^(2*k) = (4^k * β^(2*j)) * β^(2*r) := by
    dsimp [z]
    rw [hpow, div_pow, pow_mul (-2 : K) 2]
    norm_num
    field_simp
  change (4^k * β^(2*j)) • pairingScaledStrip β j r =
    (β^8 * z^(2*k)) • ρ (prStrip 6 β z j r)
  rw [← pairing_strip_map β ρ hρ hb, smul_smul, hcoef]

omit [CharZero K] in
theorem pairing_adjacency_generic :
    pairingAdjacency β = ρ (prReducedTransfer 6 β 0) := by
  unfold pairingAdjacency prReducedTransfer
  simp only [map_sum, map_smul, Nat.reduceSub]
  apply Finset.sum_congr rfl
  intro j hj
  have h0 : 0 ∈ Finset.range (5-j) := by
    simp only [Finset.mem_range] at hj ⊢
    omega
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.mul_zero, pow_zero, one_smul, Nat.sub_zero]
    have hs (r : ℕ) : prStrip 6 β 0 j r = prGenerator 6 β j := by
      induction r with
      | zero => rfl
      | succ r ih => simp [prStrip, prPlaquette, ih]
    rw [hs, pairing_gen_map β ρ hρ]
  · intro k _ hk
    simp [zero_pow (by omega : 2*k ≠ 0)]
  · exact fun h => (h h0).elim

end Field

end PRDenominator
