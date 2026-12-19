import N6GeneratorLift

open scoped BigOperators Matrix

namespace PRDenominator

abbrev PairingMatrix (R : Type) := Matrix (Fin 5) (Fin 5) R

/-- Reconnection by the five adjacent cup-cap generators, in basis order
(05)(14)(23), (05)(12)(34), (03)(12)(45), (01)(25)(34), (01)(23)(45). -/
def pairingImage : Fin 5 → Fin 5 → Fin 5 :=
  ![![4, 3, 4, 3, 4], ![1, 1, 2, 1, 2], ![0, 0, 4, 4, 4], ![1, 1, 1, 3, 3], ![4, 2, 2, 4, 4]]

/-- A loop contributes one factor of the fugacity. -/
def pairingLoops : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 0, 1, 1], ![0, 1, 1, 0, 0], ![1, 0, 0, 0, 1], ![0, 1, 0, 1, 0], ![0, 0, 1, 0, 1]]

def weightedImage {R : Type} [CommRing R] (β : R) (f : Fin 5 → Fin 5) (w : Fin 5 → ℕ) :
    PairingMatrix R :=
  fun i j => if i = f j then β ^ w j else 0

def pairingGenerator {R : Type} [CommRing R] (β : R) (i : Fin 5) : PairingMatrix R :=
  weightedImage β (pairingImage i) (pairingLoops i)

private theorem weightedImage_mul {R : Type} [CommRing R] (β : R) (f g : Fin 5 → Fin 5)
    (v w : Fin 5 → ℕ) :
    weightedImage β f v * weightedImage β g w =
      weightedImage β (fun j => f (g j)) (fun j => v (g j) + w j) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (g j)]
  · by_cases h : i = f (g j) <;> simp [weightedImage, h, pow_add]
  · intro k _ hk
    simp [weightedImage, hk]
  · simp

private theorem weightedImage_smul {R : Type} [CommRing R] (β : R) (f : Fin 5 → Fin 5)
    (w : Fin 5 → ℕ) :
    β • weightedImage β f w = weightedImage β f (fun j => w j + 1) := by
  ext i j
  by_cases h : i = f j <;> simp [weightedImage, h, Matrix.smul_apply, smul_eq_mul, pow_succ, mul_comm]

private theorem pairing_square_data :
    ∀ i j, pairingImage i (pairingImage i j) = pairingImage i j ∧
      pairingLoops i (pairingImage i j) + pairingLoops i j = pairingLoops i j + 1 := by decide

private theorem pairing_neighbor_data :
    ∀ i j : Fin 5, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → ∀ k : Fin 5,
      pairingImage i (pairingImage j (pairingImage i k)) = pairingImage i k ∧
        (pairingLoops i (pairingImage j (pairingImage i k)) + pairingLoops j (pairingImage i k)) +
          pairingLoops i k = pairingLoops i k := by decide

private theorem pairing_disjoint_data :
    ∀ i j : Fin 5, (i.val + 1 < j.val ∨ j.val + 1 < i.val) → ∀ k : Fin 5,
      pairingImage i (pairingImage j k) = pairingImage j (pairingImage i k) ∧
        pairingLoops i (pairingImage j k) + pairingLoops j k =
          pairingLoops j (pairingImage i k) + pairingLoops i k := by decide

private theorem pairing_sq {R : Type} [CommRing R] (β : R) (i : Fin 5) :
    pairingGenerator β i ^ 2 = β • pairingGenerator β i := by
  rw [pow_two, pairingGenerator, weightedImage_mul, weightedImage_smul]
  exact congrArg₂ (weightedImage β)
    (funext fun k => (pairing_square_data i k).1) (funext fun k => (pairing_square_data i k).2)

private theorem pairing_adj {R : Type} [CommRing R] (β : R) (i j : Fin 5)
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    pairingGenerator β i * pairingGenerator β j * pairingGenerator β i = pairingGenerator β i := by
  simp only [pairingGenerator, weightedImage_mul]
  exact congrArg₂ (weightedImage β)
    (funext fun k => (pairing_neighbor_data i j h k).1)
    (funext fun k => (pairing_neighbor_data i j h k).2)

private theorem pairing_disjoint {R : Type} [CommRing R] (β : R) (i j : Fin 5)
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    pairingGenerator β i * pairingGenerator β j = pairingGenerator β j * pairingGenerator β i := by
  simp only [pairingGenerator, weightedImage_mul]
  exact congrArg₂ (weightedImage β)
    (funext fun k => (pairing_disjoint_data i j h k).1)
    (funext fun k => (pairing_disjoint_data i j h k).2)

theorem pairing_representation {K : Type} [Field K] (β : K) :
    ∃ φ : prTL 6 β →ₐ[K] PairingMatrix K,
      ∀ i : Fin 5, φ (prGenerator 6 β i.val) = pairingGenerator β i :=
  lift_generators (n := 6) β (pairingGenerator β) (pairing_sq β) (pairing_adj β) (pairing_disjoint β)

end PRDenominator
