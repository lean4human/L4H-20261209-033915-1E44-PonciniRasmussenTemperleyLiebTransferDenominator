import Mathlib

open scoped BigOperators

/-- The two-sided relations of the Temperley–Lieb presentation (4.5)–(4.8).
Here index zero names the generator e₁. -/
def prRelations {R : Type} [CommRing R] (n : ℕ) (beta : R) :
    Set (FreeAlgebra R (Fin (n - 1))) :=
  let e := FreeAlgebra.ι R (X := Fin (n - 1))
  {r | (∃ i, r = e i ^ 2 - beta • e i) ∨
    (∃ i j, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      r = e i * e j * e i - e i) ∨
    (∃ i j, (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
      r = e i * e j - e j * e i)}

noncomputable abbrev prRelationIdeal {R : Type} [CommRing R] (n : ℕ) (beta : R) :=
  (TwoSidedIdeal.span (prRelations n beta)).asIdeal

noncomputable abbrev prTL {R : Type} [CommRing R] (n : ℕ) (beta : R) :=
  FreeAlgebra R (Fin (n - 1)) ⧸ prRelationIdeal n beta

noncomputable def prGenerator {R : Type} [CommRing R] (n : ℕ) (beta : R) (i : ℕ) : prTL n beta :=
  if h : i < n - 1 then Ideal.Quotient.mk (prRelationIdeal n beta) (FreeAlgebra.ι R ⟨i, h⟩)
  else 0

/-- The plaquette with the boundary interval from (4.25). -/
noncomputable def prPlaquette {R : Type} [CommRing R] (n : ℕ) (beta u : R) (i : ℕ) : prTL n beta :=
  1 + u • prGenerator n beta i

/-- Stack the upper row of (4.41) in decreasing generator order and reflect
it below the cup–cap e_(j+1). The interval has n-j-k strands. -/
noncomputable def prStrip {R : Type} [CommRing R] (n : ℕ) (beta u : R) (j : ℕ) : ℕ → prTL n beta
  | 0 => prGenerator n beta j
  | r + 1 =>
    let tile := prPlaquette n beta u (j + r + 1)
    tile * prStrip n beta u j r * tile

/-- The non-scalar part of (4.45) after removing the displayed prefactor. -/
noncomputable def prReducedTransfer {R : Type} [CommRing R] (n : ℕ) (beta u : R) : prTL n beta :=
  ∑ j ∈ Finset.range (n - 1), ∑ k ∈ Finset.range (n - 1 - j),
    u ^ (2 * k) • prStrip n beta u j (n - 2 - j - k)

noncomputable def prGeometricSum {R : Type} [CommRing R] (m : ℕ) (x : R) : R :=
  ∑ i ∈ Finset.range m, x ^ i

noncomputable def prTransfer {R : Type} [CommRing R] (n : ℕ) (beta u : R) : prTL n beta :=
  (beta * prGeometricSum (n + 1) (u ^ 2) + 2 * u * prGeometricSum n (u ^ 2)) •
    (1 : prTL n beta) +
  (u * (beta + 2 * u) * (2 + beta * u)) • prReducedTransfer n beta u

/-- The normalization in (4.74), evaluated at the reciprocal identity point.
For a complex specialization this formula is used only at beta ≠ 0. -/
noncomputable def prPrincipalHamiltonian {K : Type} [Field K] (n : ℕ) (beta : K) : prTL n beta :=
  let point := -2 / beta
  ((point ^ (n - 2))⁻¹) • prReducedTransfer n beta point

abbrev prFugacityPolynomial := Polynomial ℂ
abbrev prGenericField := RatFunc ℂ

noncomputable def prGenericBeta : prGenericField :=
  algebraMap prFugacityPolynomial prGenericField Polynomial.X

noncomputable def prGenericHamiltonian (n : ℕ) : prTL n prGenericBeta :=
  prPrincipalHamiltonian n prGenericBeta

/-- Equation (4.87) in the second branch after clearing the denominator and
removing the common prefactor. Each outer polynomial uses the variable u and
has coefficients in the complex polynomial ring in beta. -/
def prReducedDenominator (n : ℕ) (f : prFugacityPolynomial) : Prop :=
  let h := prGenericHamiltonian n
  let degree := (minpoly prGenericField h).natDegree
  f.Monic ∧
    ∃ coefficients : Fin (degree - 1) → Polynomial prFugacityPolynomial,
      (∀ b : ℂ, f.eval b = 0 →
        ∃ i, (coefficients i).map (Polynomial.evalRingHom b) ≠ 0) ∧
      ∀ u : prGenericField,
        (algebraMap prFugacityPolynomial prGenericField f) • prReducedTransfer n prGenericBeta u =
          ∑ i, (coefficients i).eval₂ (algebraMap prFugacityPolynomial prGenericField) u •
            h ^ (i.val + 1)

/-- Failure of a single polynomial expression valid for the whole transfer
family in the specialized Temperley–Lieb algebra. -/
def prExceptionalAtNonzero (n : ℕ) (beta : ℂ) (_ : beta ≠ 0) : Prop :=
  ¬ ∃ degree : ℕ, ∃ coefficients : Fin degree → Polynomial ℂ,
    ∀ u : ℂ, prTransfer n beta u =
      ∑ i, (coefficients i).eval u • prPrincipalHamiltonian n beta ^ i.val

/-- The even polynomial has no multiple complex roots. Degree zero is allowed. -/
def prEvenSquarefree (p : prFugacityPolynomial) : Prop :=
  (∀ b : ℂ, p.eval (-b) = p.eval b) ∧ Squarefree p

/-- Poncini–Rasmussen, Conjecture 4.20, with the denominator from (4.87). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ f p : prFugacityPolynomial, prReducedDenominator n f ∧
      f = ((Polynomial.X : prFugacityPolynomial) ^ (2 * n) - 4 ^ n) ^ (n - 2) * p ∧
      prEvenSquarefree p
