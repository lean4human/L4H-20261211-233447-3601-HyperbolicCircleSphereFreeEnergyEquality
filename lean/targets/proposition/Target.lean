import Mathlib

def wishpool_target_prop : Prop :=
  ∀ r : ℕ,
    let zeta : ℕ → ℝ := fun n => (riemannZeta (n : ℂ)).re
    let spherePolynomial : Polynomial ℝ :=
      (Finset.range (r + 1)).prod fun j =>
        Polynomial.X - Polynomial.C ((j : ℝ) ^ 2)
    let hyperbolicPolynomial : Polynomial ℝ :=
      (Finset.range r).prod fun j =>
        Polynomial.X + Polynomial.C (((j : ℝ) + 1 / 2) ^ 2)
    let volumeFactor : ℝ := (-1 : ℝ) ^ (r + 1) / (Nat.factorial (2 * r + 1) : ℝ)
    let zetaFactor : ℕ → ℝ := fun t => 1 - 1 / (2 : ℝ) ^ (2 * t)
    let circleFreeEnergy : ℝ :=
      -2 * volumeFactor *
        ((Finset.range (r + 1)).sum fun k =>
          hyperbolicPolynomial.coeff k * (Nat.factorial (2 * k + 1) : ℝ) /
            (2 * Real.pi) ^ (2 * k + 2) *
            (((Finset.Icc 1 k).sum fun m =>
                zetaFactor (k + 1 - m) * zeta (2 * m) * zeta (2 * (k - m) + 3))
              - zetaFactor (k + 1) / 2 * zeta (2 * k + 3)
              + 2 * zetaFactor (k + 1) * zeta (2 * k + 2) * Real.log 2))
    let gammaRatio : ℝ :=
      (Finset.range (2 * r + 1)).prod fun j => (1 / 2 : ℝ) - (r : ℝ) + (j : ℝ)
    let sphereFactorial : ℝ := (Nat.factorial (2 * r + 2) : ℝ)
    let sphereFreeEnergy : ℝ :=
      gammaRatio / (2 * sphereFactorial) * Real.log 2 +
        ((Finset.Icc 1 (r + 1)).sum fun k =>
          ((Finset.Icc k (r + 1)).sum fun n =>
            let risingFactorial : ℝ :=
              (Finset.range (2 * k)).prod fun j => ((2 * (n - k) + 1 + j : ℕ) : ℝ)
            (-1 : ℝ) ^ (k + 1) * spherePolynomial.coeff n * (1 - 2 ^ (2 * k)) *
              risingFactorial / (2 ^ (2 * k + 2 * n) * Real.pi ^ (2 * k) * sphereFactorial)) *
            zeta (2 * k + 1))
    circleFreeEnergy = sphereFreeEnergy
