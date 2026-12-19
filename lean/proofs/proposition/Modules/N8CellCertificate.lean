import N6CellData

open scoped BigOperators Matrix

namespace PRDenominator

private def offDiagonalEntries {S : Type} (M : Matrix (Fin 5) (Fin 5) S) : Fin 4 → S :=
  ![M 0 1, M 0 2, M 0 4, M 2 3]

private def powerMinor {S : Type} [CommRing S] (B : Matrix (Fin 5) (Fin 5) S)
    (i j k : Fin 4) : S :=
  let x := offDiagonalEntries B
  let y := offDiagonalEntries (B ^ 2)
  let z := offDiagonalEntries (B ^ 3)
  x i * (y j * z k - z j * y k) - y i * (x j * z k - z j * x k) +
    z i * (x j * y k - y j * x k)

/-- Take the determinant with columns given by the four selected entries of
(B,B^2,B^3,M), using cofactor expansion in its final column. -/
def cellFourthFunctional {S : Type} [CommRing S] (B : Matrix (Fin 5) (Fin 5) S) :
    Matrix (Fin 5) (Fin 5) S →ₗ[S] S where
  toFun M :=
    -powerMinor B 1 2 3 * M 0 1 + powerMinor B 0 2 3 * M 0 2 -
      powerMinor B 0 1 3 * M 0 4 + powerMinor B 0 1 2 * M 2 3
  map_add' A C := by
    simp only [Matrix.add_apply]
    ring
  map_smul' k A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem powerMinor_map {S K : Type} [CommRing S] [CommRing K] (f : S →+* K)
    (B : Matrix (Fin 5) (Fin 5) S) (i j k : Fin 4) :
    f (powerMinor B i j k) = powerMinor (f.mapMatrix B) i j k := by
  have hentry (M : Matrix (Fin 5) (Fin 5) S) (r : Fin 4) :
      f (offDiagonalEntries M r) = offDiagonalEntries (f.mapMatrix M) r := by
    fin_cases r <;> rfl
  simp only [powerMinor, map_add, map_sub, map_mul, hentry, map_pow f.mapMatrix]

theorem cellFourthFunctional_map {S K : Type} [CommRing S] [CommRing K] (f : S →+* K)
    (B M : Matrix (Fin 5) (Fin 5) S) :
    f (cellFourthFunctional B M) = cellFourthFunctional (f.mapMatrix B) (f.mapMatrix M) := by
  simp only [cellFourthFunctional, LinearMap.coe_mk, AddHom.coe_mk, _root_.map_add, _root_.map_sub,
    _root_.map_neg, _root_.map_mul, powerMinor_map]
  rfl

theorem cellFourthFunctional_leading_transfer (S : Type) [CommRing S] :
    cellFourthFunctional (cellLeading S) (cellTransferAtTwo S) = -42 := by
  norm_num [cellFourthFunctional, powerMinor, offDiagonalEntries, cellLeading, cellTransferAtTwo,
    pow_succ, Matrix.mul_apply,
    Fin.sum_univ_succ]

private theorem cellFourthFunctional_small_pow {S : Type} [CommRing S]
    (B : Matrix (Fin 5) (Fin 5) S) (k : ℕ) (hk : k < 4) :
    cellFourthFunctional B (B ^ k) = 0 := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · norm_num [cellFourthFunctional, Matrix.one_apply, Fin.ext_iff]
  all_goals
    simp [cellFourthFunctional, powerMinor, offDiagonalEntries]
    ring

/-- Every positive power of a quadratically centered Hamiltonian is killed
by the determinant modulo the eighth power of the parameter. -/
theorem cellFourthFunctional_centered_pow {S : Type} [CommRing S]
    (a b : S) (B : Matrix (Fin 5) (Fin 5) S) (hb : b ^ 4 = 0) (n : ℕ) :
    cellFourthFunctional B ((a • (1 : Matrix (Fin 5) (Fin 5) S) + b • B) ^ n) = 0 := by
  have hcomm : Commute (a • (1 : Matrix (Fin 5) (Fin 5) S)) (b • B) := by
    unfold Commute SemiconjBy
    simp [smul_smul, mul_comm]
  rw [add_comm, hcomm.symm.add_pow, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i < 4
  · have hcast (r : ℕ) (M : Matrix (Fin 5) (Fin 5) S) :
        M * (r : Matrix (Fin 5) (Fin 5) S) = r • M := by
      rw [nsmul_eq_mul]
      exact (Nat.cast_commute r M).eq.symm
    simp only [smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one,
      hcast, map_nsmul, map_smul, cellFourthFunctional_small_pow B i hi, smul_zero]
  · have hbi : b ^ i = 0 := pow_eq_zero_of_le (by omega) hb
    simp [smul_pow, hbi]

/-- The positive powers of the quadratically centered Hamiltonian span a
submodule inside the kernel of the determinant. -/
theorem centered_hamiltonian_span_le_cellFourthFunctional_ker {S : Type} [CommRing S]
    (t a : S) (B : Matrix (Fin 5) (Fin 5) S) (ht : t ^ 8 = 0) :
    Submodule.span S (Set.range (fun k : ℕ =>
      (a • (1 : Matrix (Fin 5) (Fin 5) S) + (256 * t ^ 2) • B) ^ (k + 1))) ≤
      (cellFourthFunctional B).ker := by
  have hb : ((256 : S) * t ^ 2) ^ 4 = 0 := by
    rw [mul_pow, ← pow_mul]
    change (256 : S) ^ 4 * t ^ 8 = 0
    rw [ht, mul_zero]
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact LinearMap.mem_ker.mpr (cellFourthFunctional_centered_pow a _ B hb (k+1))

end PRDenominator
