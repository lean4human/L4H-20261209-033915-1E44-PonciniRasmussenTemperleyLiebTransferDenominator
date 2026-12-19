import N6ScaledModel
import N6CellData

open scoped BigOperators Matrix

namespace PRDenominator


private theorem matrix_mul_fin_five {R : Type} [CommRing R] (A B : PairingMatrix R)
    (i j : Fin 5) : (A * B) i j =
      A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j + A i 4 * B 4 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.succ_zero_eq_one]
  exact add_assoc _ _ _ |>.symm.trans (by abel)

-- Expanding a single strip at a time keeps the matrix multiplication proofs local.
private def strip01 {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  !![0, 0, 0, 0, 0;
    4, 2 * β, 0, 4 - 2 * β ^ 2, 0;
    -2 * β, 0, 2 * β, 0, 4 - 2 * β ^ 2;
    -2 * β, -β ^ 2, 0, -2 * β + β ^ 3, 0;
    β ^ 2, 0, -β ^ 2, 0, -2 * β + β ^ 3]

private theorem strip01_eq {R : Type} [CommRing R] (β : R) :
    pairingScaledStrip β 0 1 = strip01 β := by
  simp only [pairingScaledStrip]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [strip01, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private def strip02 {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  !![8 * β, 16 - 4 * β ^ 2, 0, -8 * β + 4 * β ^ 3, 0;
    -4 * β ^ 2, -8 * β + 2 * β ^ 3, 0, 4 * β ^ 2 - 2 * β ^ 4, 0;
    2 * β ^ 3, 4 * β ^ 2, -8 * β + 6 * β ^ 3, -8 * β + 4 * β ^ 3, -4 * β ^ 2 + 2 * β ^ 4;
    2 * β ^ 3, 4 * β ^ 2 - β ^ 4, 0, -2 * β ^ 3 + β ^ 5, 0;
    -8 * β ^ 2 + β ^ 4, -16 * β + 4 * β ^ 3, 16 - 16 * β ^ 2 + 3 * β ^ 4, 16 - 8 * β ^ 2, 8 * β - 6 * β ^ 3 + β ^ 5]

private theorem strip02_eq {R : Type} [CommRing R] (β : R) :
    pairingScaledStrip β 0 2 = strip02 β := by
  rw [pairingScaledStrip, strip01_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [strip02, strip01, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private def strip03 {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  !![-32 * β + 16 * β ^ 3, -16 * β ^ 2 + 4 * β ^ 4, -32 * β + 8 * β ^ 3, 8 * β ^ 3 - 4 * β ^ 5, 16 * β ^ 2 - 8 * β ^ 4;
    64 - 32 * β ^ 2 + 4 * β ^ 4, 32 * β - 8 * β ^ 3 + 2 * β ^ 5, 64 - 8 * β ^ 4, -32 * β ^ 2 + 20 * β ^ 4 - 2 * β ^ 6, -64 * β + 48 * β ^ 3 - 8 * β ^ 5;
    -8 * β ^ 3 + 2 * β ^ 5, -4 * β ^ 4, -16 * β ^ 3 + 6 * β ^ 5, 8 * β ^ 3 - 4 * β ^ 5, 16 * β ^ 2 - 12 * β ^ 4 + 2 * β ^ 6;
    -64 * β + 40 * β ^ 3 - 6 * β ^ 5, -32 * β ^ 2 + 12 * β ^ 4 - β ^ 6, -96 * β + 56 * β ^ 3 - 8 * β ^ 5, 32 * β - 16 * β ^ 3 - 2 * β ^ 5 + β ^ 7, 64 - 48 * β ^ 2 + 8 * β ^ 4;
    32 * β ^ 2 - 16 * β ^ 4 + β ^ 6, 16 * β ^ 3 - 4 * β ^ 5, 48 * β ^ 2 - 24 * β ^ 4 + 3 * β ^ 6, -16 * β ^ 2 + 8 * β ^ 4, -32 * β + 24 * β ^ 3 - 6 * β ^ 5 + β ^ 7]

private theorem strip03_eq {R : Type} [CommRing R] (β : R) :
    pairingScaledStrip β 0 3 = strip03 β := by
  rw [pairingScaledStrip, strip02_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [strip03, strip02, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private def strip04 {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  !![-64 * β ^ 3 + 32 * β ^ 5, 64 * β ^ 2 - 32 * β ^ 4 + 4 * β ^ 6, 32 * β ^ 3 - 8 * β ^ 5, -32 * β ^ 3 + 24 * β ^ 5 - 4 * β ^ 7, -16 * β ^ 4 + 8 * β ^ 6;
    192 * β ^ 2 - 128 * β ^ 4 + 20 * β ^ 6, -128 * β + 32 * β ^ 3 + 8 * β ^ 5 + 2 * β ^ 7, -64 * β ^ 2 + 8 * β ^ 6, 128 * β ^ 2 - 128 * β ^ 4 + 36 * β ^ 6 - 2 * β ^ 8, 64 * β ^ 3 - 48 * β ^ 5 + 8 * β ^ 7;
    -384 * β + 288 * β ^ 3 - 56 * β ^ 5 + 2 * β ^ 7, 256 - 64 * β ^ 2 - 48 * β ^ 4 + 12 * β ^ 6, 128 * β - 32 * β ^ 5 + 6 * β ^ 7, -256 * β + 288 * β ^ 3 - 104 * β ^ 5 + 12 * β ^ 7, -128 * β ^ 2 + 112 * β ^ 4 - 28 * β ^ 6 + 2 * β ^ 8;
    -128 * β + 32 * β ^ 3 + 24 * β ^ 5 - 6 * β ^ 7, 192 * β ^ 2 - 144 * β ^ 4 + 28 * β ^ 6 - β ^ 8, 96 * β ^ 3 - 56 * β ^ 5 + 8 * β ^ 7, -128 * β + 128 * β ^ 3 - 32 * β ^ 5 - 2 * β ^ 7 + β ^ 9, -64 * β ^ 2 + 48 * β ^ 4 - 8 * β ^ 6;
    256 - 96 * β ^ 4 + 16 * β ^ 6 + β ^ 8, -512 * β + 448 * β ^ 3 - 128 * β ^ 5 + 12 * β ^ 7, -256 * β ^ 2 + 176 * β ^ 4 - 40 * β ^ 6 + 3 * β ^ 8, 256 - 256 * β ^ 2 + 80 * β ^ 4 - 8 * β ^ 6, 128 * β - 96 * β ^ 3 + 24 * β ^ 5 - 6 * β ^ 7 + β ^ 9]

private theorem strip04_eq_row0 {R : Type} [CommRing R] (β : R) (b : Fin 5) :
    (pairingScaledStrip β 0 4) 0 b = (strip04 β) 0 b := by
  rw [pairingScaledStrip, strip03_eq]
  fin_cases b <;>
    norm_num [strip04, strip03, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem strip04_eq_row1 {R : Type} [CommRing R] (β : R) (b : Fin 5) :
    (pairingScaledStrip β 0 4) 1 b = (strip04 β) 1 b := by
  rw [pairingScaledStrip, strip03_eq]
  fin_cases b <;>
    norm_num [strip04, strip03, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem strip04_eq_row2 {R : Type} [CommRing R] (β : R) (b : Fin 5) :
    (pairingScaledStrip β 0 4) 2 b = (strip04 β) 2 b := by
  rw [pairingScaledStrip, strip03_eq]
  fin_cases b <;>
    norm_num [strip04, strip03, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem strip04_eq_row3 {R : Type} [CommRing R] (β : R) (b : Fin 5) :
    (pairingScaledStrip β 0 4) 3 b = (strip04 β) 3 b := by
  rw [pairingScaledStrip, strip03_eq]
  fin_cases b <;>
    norm_num [strip04, strip03, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem strip04_eq_row4 {R : Type} [CommRing R] (β : R) (b : Fin 5) :
    (pairingScaledStrip β 0 4) 4 b = (strip04 β) 4 b := by
  rw [pairingScaledStrip, strip03_eq]
  fin_cases b <;>
    norm_num [strip04, strip03, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem strip04_eq {R : Type} [CommRing R] (β : R) :
    pairingScaledStrip β 0 4 = strip04 β := by
  ext a b
  fin_cases a
  · exact strip04_eq_row0 β b
  · exact strip04_eq_row1 β b
  · exact strip04_eq_row2 β b
  · exact strip04_eq_row3 β b
  · exact strip04_eq_row4 β b

private def strip11 {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  !![2 * β, 4 - 2 * β ^ 2, 0, -2 * β, 0;
    -β ^ 2, -2 * β + β ^ 3, 0, β ^ 2, 0;
    0, 0, -2 * β + β ^ 3, -2 * β, -β ^ 2;
    0, 0, 0, 0, 0;
    0, 0, 4 - 2 * β ^ 2, 4, 2 * β]

private theorem strip11_eq {R : Type} [CommRing R] (β : R) :
    pairingScaledStrip β 1 1 = strip11 β := by
  simp only [pairingScaledStrip]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [strip11, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private def strip12 {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  !![-8 * β + 6 * β ^ 3, -4 * β ^ 2 + 2 * β ^ 4, -8 * β + 4 * β ^ 3, 2 * β ^ 3, 4 * β ^ 2;
    16 - 16 * β ^ 2 + 3 * β ^ 4, 8 * β - 6 * β ^ 3 + β ^ 5, 16 - 8 * β ^ 2, -8 * β ^ 2 + β ^ 4, -16 * β + 4 * β ^ 3;
    0, 0, -2 * β ^ 3 + β ^ 5, 2 * β ^ 3, 4 * β ^ 2 - β ^ 4;
    0, 0, -8 * β + 4 * β ^ 3, 8 * β, 16 - 4 * β ^ 2;
    0, 0, 4 * β ^ 2 - 2 * β ^ 4, -4 * β ^ 2, -8 * β + 2 * β ^ 3]

private theorem strip12_eq {R : Type} [CommRing R] (β : R) :
    pairingScaledStrip β 1 2 = strip12 β := by
  rw [pairingScaledStrip, strip11_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [strip12, strip11, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private def strip13 {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  !![-16 * β ^ 3 + 6 * β ^ 5, 16 * β ^ 2 - 12 * β ^ 4 + 2 * β ^ 6, 8 * β ^ 3 - 4 * β ^ 5, -8 * β ^ 3 + 2 * β ^ 5, -4 * β ^ 4;
    48 * β ^ 2 - 24 * β ^ 4 + 3 * β ^ 6, -32 * β + 24 * β ^ 3 - 6 * β ^ 5 + β ^ 7, -16 * β ^ 2 + 8 * β ^ 4, 32 * β ^ 2 - 16 * β ^ 4 + β ^ 6, 16 * β ^ 3 - 4 * β ^ 5;
    -96 * β + 56 * β ^ 3 - 8 * β ^ 5, 64 - 48 * β ^ 2 + 8 * β ^ 4, 32 * β - 16 * β ^ 3 - 2 * β ^ 5 + β ^ 7, -64 * β + 40 * β ^ 3 - 6 * β ^ 5, -32 * β ^ 2 + 12 * β ^ 4 - β ^ 6;
    -32 * β + 8 * β ^ 3, 16 * β ^ 2 - 8 * β ^ 4, 8 * β ^ 3 - 4 * β ^ 5, -32 * β + 16 * β ^ 3, -16 * β ^ 2 + 4 * β ^ 4;
    64 - 8 * β ^ 4, -64 * β + 48 * β ^ 3 - 8 * β ^ 5, -32 * β ^ 2 + 20 * β ^ 4 - 2 * β ^ 6, 64 - 32 * β ^ 2 + 4 * β ^ 4, 32 * β - 8 * β ^ 3 + 2 * β ^ 5]

private theorem strip13_eq {R : Type} [CommRing R] (β : R) :
    pairingScaledStrip β 1 3 = strip13 β := by
  rw [pairingScaledStrip, strip12_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [strip13, strip12, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private def strip21 {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  !![-2 * β + β ^ 3, -β ^ 2, -2 * β, 0, 0;
    4 - 2 * β ^ 2, 2 * β, 4, 0, 0;
    0, 0, 0, 0, 0;
    0, 0, -2 * β, 2 * β, 4 - 2 * β ^ 2;
    0, 0, β ^ 2, -β ^ 2, -2 * β + β ^ 3]

private theorem strip21_eq {R : Type} [CommRing R] (β : R) :
    pairingScaledStrip β 2 1 = strip21 β := by
  simp only [pairingScaledStrip]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [strip21, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private def strip22 {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  !![-2 * β ^ 3 + β ^ 5, 4 * β ^ 2 - β ^ 4, 2 * β ^ 3, 0, 0;
    4 * β ^ 2 - 2 * β ^ 4, -8 * β + 2 * β ^ 3, -4 * β ^ 2, 0, 0;
    -8 * β + 4 * β ^ 3, 16 - 4 * β ^ 2, 8 * β, 0, 0;
    -8 * β + 4 * β ^ 3, 4 * β ^ 2, 2 * β ^ 3, -8 * β + 6 * β ^ 3, -4 * β ^ 2 + 2 * β ^ 4;
    16 - 8 * β ^ 2, -16 * β + 4 * β ^ 3, -8 * β ^ 2 + β ^ 4, 16 - 16 * β ^ 2 + 3 * β ^ 4, 8 * β - 6 * β ^ 3 + β ^ 5]

private theorem strip22_eq {R : Type} [CommRing R] (β : R) :
    pairingScaledStrip β 2 2 = strip22 β := by
  rw [pairingScaledStrip, strip21_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [strip22, strip21, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private def strip31 {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  !![0, 0, 0, 0, 0;
    β ^ 2, -2 * β + β ^ 3, -β ^ 2, 0, 0;
    -2 * β, 4 - 2 * β ^ 2, 2 * β, 0, 0;
    -2 * β, 0, 0, -2 * β + β ^ 3, -β ^ 2;
    4, 0, 0, 4 - 2 * β ^ 2, 2 * β]

private theorem strip31_eq {R : Type} [CommRing R] (β : R) :
    pairingScaledStrip β 3 1 = strip31 β := by
  simp only [pairingScaledStrip]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [strip31, pairingTile, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, matrix_mul_fin_five,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private def pairingHamiltonianEntries {R : Type} [CommRing R] (β : R) : PairingMatrix R :=
  !![48 * β ^ 5 + 8 * β ^ 7 + β ^ 9, 256 - 32 * β ^ 4 + β ^ 8, -128 * β + 32 * β ^ 3 + 8 * β ^ 5 - 2 * β ^ 7, -128 * β + 32 * β ^ 3 + 8 * β ^ 5 - 2 * β ^ 7, 64 * β ^ 2 - 32 * β ^ 4 + 4 * β ^ 6;
    512 + 128 * β ^ 2 - 128 * β ^ 4 + 8 * β ^ 6 + 2 * β ^ 8, 64 * β ^ 3 + 32 * β ^ 5 + 4 * β ^ 7 + 2 * β ^ 9, 256 - 64 * β ^ 4 + 16 * β ^ 6 - β ^ 8, 256 - 64 * β ^ 4 + 16 * β ^ 6 - β ^ 8, -256 * β + 192 * β ^ 3 - 48 * β ^ 5 + 4 * β ^ 7;
    -512 * β + 192 * β ^ 3 - 4 * β ^ 7, 256 + 64 * β ^ 2 - 96 * β ^ 4 + 20 * β ^ 6 - β ^ 8, 128 * β + 96 * β ^ 3 - 8 * β ^ 5 + 10 * β ^ 7 + 2 * β ^ 9, -384 * β + 288 * β ^ 3 - 72 * β ^ 5 + 6 * β ^ 7, 256 - 192 * β ^ 2 + 64 * β ^ 4 - 12 * β ^ 6 + β ^ 8;
    -512 * β + 192 * β ^ 3 - 4 * β ^ 7, 256 + 64 * β ^ 2 - 96 * β ^ 4 + 20 * β ^ 6 - β ^ 8, -384 * β + 288 * β ^ 3 - 72 * β ^ 5 + 6 * β ^ 7, 128 * β + 96 * β ^ 3 - 8 * β ^ 5 + 10 * β ^ 7 + 2 * β ^ 9, 256 - 192 * β ^ 2 + 64 * β ^ 4 - 12 * β ^ 6 + β ^ 8;
    512 + 128 * β ^ 2 - 128 * β ^ 4 + 8 * β ^ 6 + 2 * β ^ 8, -768 * β + 512 * β ^ 3 - 112 * β ^ 5 + 8 * β ^ 7, 512 - 320 * β ^ 2 + 96 * β ^ 4 - 20 * β ^ 6 + 2 * β ^ 8, 512 - 320 * β ^ 2 + 96 * β ^ 4 - 20 * β ^ 6 + 2 * β ^ 8, 256 * β + 32 * β ^ 5 + 3 * β ^ 9]

private theorem pairingScaledHamiltonian_entries_row0 {R : Type} [CommRing R] (β : R) (b : Fin 5) :
    (pairingScaledHamiltonian β) 0 b = (pairingHamiltonianEntries β) 0 b := by
  unfold pairingScaledHamiltonian
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceMul]
  simp only [strip01_eq, strip02_eq, strip03_eq, strip04_eq, strip11_eq,
    strip12_eq, strip13_eq, strip21_eq, strip22_eq, strip31_eq]
  simp only [pairingScaledStrip]
  fin_cases b <;>
    norm_num [pairingHamiltonianEntries, strip01, strip02, strip03, strip04, strip11,
      strip12, strip13, strip21, strip22, strip31, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem pairingScaledHamiltonian_entries_row1 {R : Type} [CommRing R] (β : R) (b : Fin 5) :
    (pairingScaledHamiltonian β) 1 b = (pairingHamiltonianEntries β) 1 b := by
  unfold pairingScaledHamiltonian
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceMul]
  simp only [strip01_eq, strip02_eq, strip03_eq, strip04_eq, strip11_eq,
    strip12_eq, strip13_eq, strip21_eq, strip22_eq, strip31_eq]
  simp only [pairingScaledStrip]
  fin_cases b <;>
    norm_num [pairingHamiltonianEntries, strip01, strip02, strip03, strip04, strip11,
      strip12, strip13, strip21, strip22, strip31, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem pairingScaledHamiltonian_entries_row2 {R : Type} [CommRing R] (β : R) (b : Fin 5) :
    (pairingScaledHamiltonian β) 2 b = (pairingHamiltonianEntries β) 2 b := by
  unfold pairingScaledHamiltonian
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceMul]
  simp only [strip01_eq, strip02_eq, strip03_eq, strip04_eq, strip11_eq,
    strip12_eq, strip13_eq, strip21_eq, strip22_eq, strip31_eq]
  simp only [pairingScaledStrip]
  fin_cases b <;>
    norm_num [pairingHamiltonianEntries, strip01, strip02, strip03, strip04, strip11,
      strip12, strip13, strip21, strip22, strip31, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem pairingScaledHamiltonian_entries_row3 {R : Type} [CommRing R] (β : R) (b : Fin 5) :
    (pairingScaledHamiltonian β) 3 b = (pairingHamiltonianEntries β) 3 b := by
  unfold pairingScaledHamiltonian
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceMul]
  simp only [strip01_eq, strip02_eq, strip03_eq, strip04_eq, strip11_eq,
    strip12_eq, strip13_eq, strip21_eq, strip22_eq, strip31_eq]
  simp only [pairingScaledStrip]
  fin_cases b <;>
    norm_num [pairingHamiltonianEntries, strip01, strip02, strip03, strip04, strip11,
      strip12, strip13, strip21, strip22, strip31, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem pairingScaledHamiltonian_entries_row4 {R : Type} [CommRing R] (β : R) (b : Fin 5) :
    (pairingScaledHamiltonian β) 4 b = (pairingHamiltonianEntries β) 4 b := by
  unfold pairingScaledHamiltonian
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceMul]
  simp only [strip01_eq, strip02_eq, strip03_eq, strip04_eq, strip11_eq,
    strip12_eq, strip13_eq, strip21_eq, strip22_eq, strip31_eq]
  simp only [pairingScaledStrip]
  fin_cases b <;>
    norm_num [pairingHamiltonianEntries, strip01, strip02, strip03, strip04, strip11,
      strip12, strip13, strip21, strip22, strip31, pairingNat, pairingGenerator,
      weightedImage, pairingImage, pairingLoops, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem pairingScaledHamiltonian_entries {R : Type} [CommRing R] (β : R) :
    pairingScaledHamiltonian β = pairingHamiltonianEntries β := by
  ext a b
  fin_cases a
  · exact pairingScaledHamiltonian_entries_row0 β b
  · exact pairingScaledHamiltonian_entries_row1 β b
  · exact pairingScaledHamiltonian_entries_row2 β b
  · exact pairingScaledHamiltonian_entries_row3 β b
  · exact pairingScaledHamiltonian_entries_row4 β b

/-- Terms of order at least three, after removing the common third power. -/
def pairingHigherTerms {R : Type} [CommRing R] (t : R) : PairingMatrix R :=
  !![11776 + 6752 * t + 2736 * t ^ 2 + 784 * t ^ 3 + 152 * t ^ 4 + 18 * t ^ 5 + t ^ 6, 1536 + 1088 * t + 448 * t ^ 2 + 112 * t ^ 3 + 16 * t ^ 4 + t ^ 5, -768 - 480 * t - 160 * t ^ 2 - 28 * t ^ 3 - 2 * t ^ 4, -768 - 480 * t - 160 * t ^ 2 - 28 * t ^ 3 - 2 * t ^ 4, 384 + 208 * t + 48 * t ^ 2 + 4 * t ^ 3;
    3840 + 2592 * t + 992 * t ^ 2 + 232 * t ^ 3 + 32 * t ^ 4 + 2 * t ^ 5, 14336 + 9504 * t + 4400 * t ^ 2 + 1400 * t ^ 3 + 292 * t ^ 4 + 36 * t ^ 5 + 2 * t ^ 6, 256 - 224 * t - 256 * t ^ 2 - 96 * t ^ 3 - 16 * t ^ 4 - t ^ 5, 256 - 224 * t - 256 * t ^ 2 - 96 * t ^ 3 - 16 * t ^ 4 - t ^ 5, 512 + 640 * t + 288 * t ^ 2 + 56 * t ^ 3 + 4 * t ^ 4;
    -2048 - 1120 * t - 336 * t ^ 2 - 56 * t ^ 3 - 4 * t ^ 4, 640 - 16 * t - 208 * t ^ 2 - 92 * t ^ 3 - 16 * t ^ 4 - t ^ 5, 16128 + 10784 * t + 4864 * t ^ 2 + 1484 * t ^ 3 + 298 * t ^ 4 + 36 * t ^ 5 + 2 * t ^ 6, 768 + 960 * t + 432 * t ^ 2 + 84 * t ^ 3 + 6 * t ^ 4, 384 + 464 * t + 304 * t ^ 2 + 100 * t ^ 3 + 16 * t ^ 4 + t ^ 5;
    -2048 - 1120 * t - 336 * t ^ 2 - 56 * t ^ 3 - 4 * t ^ 4, 640 - 16 * t - 208 * t ^ 2 - 92 * t ^ 3 - 16 * t ^ 4 - t ^ 5, 768 + 960 * t + 432 * t ^ 2 + 84 * t ^ 3 + 6 * t ^ 4, 16128 + 10784 * t + 4864 * t ^ 2 + 1484 * t ^ 3 + 298 * t ^ 4 + 36 * t ^ 5 + 2 * t ^ 6, 384 + 464 * t + 304 * t ^ 2 + 100 * t ^ 3 + 16 * t ^ 4 + t ^ 5;
    3840 + 2592 * t + 992 * t ^ 2 + 232 * t ^ 3 + 32 * t ^ 4 + 2 * t ^ 5, 512 + 1120 * t + 560 * t ^ 2 + 112 * t ^ 3 + 8 * t ^ 4, 1152 + 1136 * t + 656 * t ^ 2 + 204 * t ^ 3 + 32 * t ^ 4 + 2 * t ^ 5, 1152 + 1136 * t + 656 * t ^ 2 + 204 * t ^ 3 + 32 * t ^ 4 + 2 * t ^ 5, 17408 + 12416 * t + 6080 * t ^ 2 + 2016 * t ^ 3 + 432 * t ^ 4 + 54 * t ^ 5 + 3 * t ^ 6]

private theorem pairingScaledHamiltonian_at_two_add_row0 {R : Type} [CommRing R] (t : R) (b : Fin 5) :
    (pairingScaledHamiltonian (2+t)) 0 b = ((3072 + 9728*t + 13824*t^2) • (1 : PairingMatrix R) +
      t^2 • ((256 : R) • cellLeading R + t • pairingHigherTerms t)) 0 b := by
  rw [pairingScaledHamiltonian_entries]
  fin_cases b <;>
    norm_num [pairingHamiltonianEntries, pairingHigherTerms, cellLeading, Matrix.one_apply,
      Matrix.add_apply, Matrix.smul_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem pairingScaledHamiltonian_at_two_add_row1 {R : Type} [CommRing R] (t : R) (b : Fin 5) :
    (pairingScaledHamiltonian (2+t)) 1 b = ((3072 + 9728*t + 13824*t^2) • (1 : PairingMatrix R) +
      t^2 • ((256 : R) • cellLeading R + t • pairingHigherTerms t)) 1 b := by
  rw [pairingScaledHamiltonian_entries]
  fin_cases b <;>
    norm_num [pairingHamiltonianEntries, pairingHigherTerms, cellLeading, Matrix.one_apply,
      Matrix.add_apply, Matrix.smul_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem pairingScaledHamiltonian_at_two_add_row2 {R : Type} [CommRing R] (t : R) (b : Fin 5) :
    (pairingScaledHamiltonian (2+t)) 2 b = ((3072 + 9728*t + 13824*t^2) • (1 : PairingMatrix R) +
      t^2 • ((256 : R) • cellLeading R + t • pairingHigherTerms t)) 2 b := by
  rw [pairingScaledHamiltonian_entries]
  fin_cases b <;>
    norm_num [pairingHamiltonianEntries, pairingHigherTerms, cellLeading, Matrix.one_apply,
      Matrix.add_apply, Matrix.smul_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem pairingScaledHamiltonian_at_two_add_row3 {R : Type} [CommRing R] (t : R) (b : Fin 5) :
    (pairingScaledHamiltonian (2+t)) 3 b = ((3072 + 9728*t + 13824*t^2) • (1 : PairingMatrix R) +
      t^2 • ((256 : R) • cellLeading R + t • pairingHigherTerms t)) 3 b := by
  rw [pairingScaledHamiltonian_entries]
  fin_cases b <;>
    norm_num [pairingHamiltonianEntries, pairingHigherTerms, cellLeading, Matrix.one_apply,
      Matrix.add_apply, Matrix.smul_apply, Fin.ext_iff, smul_eq_mul] <;> ring

private theorem pairingScaledHamiltonian_at_two_add_row4 {R : Type} [CommRing R] (t : R) (b : Fin 5) :
    (pairingScaledHamiltonian (2+t)) 4 b = ((3072 + 9728*t + 13824*t^2) • (1 : PairingMatrix R) +
      t^2 • ((256 : R) • cellLeading R + t • pairingHigherTerms t)) 4 b := by
  rw [pairingScaledHamiltonian_entries]
  fin_cases b <;>
    norm_num [pairingHamiltonianEntries, pairingHigherTerms, cellLeading, Matrix.one_apply,
      Matrix.add_apply, Matrix.smul_apply, Fin.ext_iff, smul_eq_mul] <;> ring

theorem pairingScaledHamiltonian_at_two_add {R : Type} [CommRing R] (t : R) :
    pairingScaledHamiltonian (2+t) = (3072 + 9728*t + 13824*t^2) • (1 : PairingMatrix R) +
      t^2 • ((256 : R) • cellLeading R + t • pairingHigherTerms t) := by
  ext a b
  fin_cases a
  · exact pairingScaledHamiltonian_at_two_add_row0 t b
  · exact pairingScaledHamiltonian_at_two_add_row1 t b
  · exact pairingScaledHamiltonian_at_two_add_row2 t b
  · exact pairingScaledHamiltonian_at_two_add_row3 t b
  · exact pairingScaledHamiltonian_at_two_add_row4 t b

theorem pairingAdjacency_two (R : Type) [CommRing R] :
    pairingAdjacency (2 : R) = cellTransferAtTwo R := by
  unfold pairingAdjacency
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [cellTransferAtTwo, pairingNat, pairingGenerator, weightedImage, pairingImage,
      pairingLoops, Matrix.add_apply, Matrix.zero_apply, Fin.ext_iff]

end PRDenominator
