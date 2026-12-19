import Target

open scoped Matrix

namespace PRDenominator

/-- The second coefficient of the centered scaled six-strand Hamiltonian, divided by 256. -/
def cellLeading (K : Type) [Ring K] : Matrix (Fin 5) (Fin 5) K :=
  !![0, 4, -2, -2, 1;
    10, 4, 2, 2, 0;
    -6, 3, 8, 0, 1;
    -6, 3, 0, 8, 1;
    10, -2, 3, 3, 10]

/-- The reduced transfer element at fugacity two and spectral parameter zero. -/
def cellTransferAtTwo (K : Type) [Ring K] : Matrix (Fin 5) (Fin 5) K :=
  !![2, 1, 0, 0, 0;
    2, 4, 1, 1, 0;
    0, 1, 4, 0, 1;
    0, 1, 0, 4, 1;
    2, 0, 2, 2, 6]


end PRDenominator
