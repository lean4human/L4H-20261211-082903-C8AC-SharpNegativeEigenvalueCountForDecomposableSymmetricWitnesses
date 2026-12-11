import Mathlib

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    let P : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      Matrix.of fun i j =>
        ((if i = j then (1 : ℂ) else 0) +
          (if i = j.swap then (1 : ℂ) else 0)) / 2
    let partialTranspose :=
      fun (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) =>
        Matrix.of fun (i j : Fin d × Fin d) => A (i.1, j.2) (j.1, i.2)
    ∃ (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
        (eigenvalues : (Fin d × Fin d) → ℝ)
        (negativeIndices : Finset (Fin d × Fin d)),
      let W := P * partialTranspose X * P
      X.IsHermitian ∧
        (∀ v : (Fin d × Fin d) → ℂ,
          0 ≤ Complex.re (Finset.sum (Finset.univ : Finset (Fin d × Fin d))
            (fun i => star (v i) * Matrix.mulVec X v i))) ∧
        P * X * P = X ∧
        W.IsHermitian ∧
        W.charpoly =
          Finset.prod (Finset.univ : Finset (Fin d × Fin d))
            (fun i => Polynomial.X - Polynomial.C (eigenvalues i : ℂ)) ∧
        (∀ i, i ∈ negativeIndices ↔ eigenvalues i < 0) ∧
        negativeIndices.card = d * (d - 1) / 2
