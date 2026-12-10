import Mathlib

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator BigOperators ComplexOrder

def renyiThreeDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ trace ρ = 1

noncomputable def renyiThreePartialTraceLeft {A B : Type*} [Fintype A]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b d => ∑ a, joint (a, b) (a, d)

noncomputable def renyiThreeCondDown {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (alpha : ℝ) (rho : Matrix (a × b) (a × b) ℂ) : ℝ :=
  let M := (1 : Matrix a a ℂ) ⊗ₖ
    ((renyiThreePartialTraceLeft rho) ^ ((1 - alpha) / (2 * alpha)))
  (1 / (1 - alpha)) * Real.log (RCLike.re (trace ((M * rho * M) ^ alpha)))

noncomputable def renyiThreeCqState {n : Type*} [Fintype n] [DecidableEq n]
    (s0 s1 : Matrix n n ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  (1 / 2 : ℂ) • (single 0 0 1 ⊗ₖ s0) + (1 / 2 : ℂ) • (single 1 1 1 ⊗ₖ s1)

noncomputable def renyiThreeCnotState {n1 n2 : Type*}
    [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    (s1 : Fin 2 → Matrix n1 n1 ℂ) (s2 : Fin 2 → Matrix n2 n2 ℂ) :
    Matrix ((Fin 2 × Fin 2) × (n1 × n2)) ((Fin 2 × Fin 2) × (n1 × n2)) ℂ :=
  ∑ z, ∑ x2, (1 / 4 : ℂ) •
    (single (z + x2, x2) (z + x2, x2) 1 ⊗ₖ (s1 z ⊗ₖ s2 x2))

noncomputable def renyiThreeTraceOutX2 {b : Type*}
    (t : Matrix ((Fin 2 × Fin 2) × b) ((Fin 2 × Fin 2) × b) ℂ) :
    Matrix (Fin 2 × b) (Fin 2 × b) ℂ :=
  fun (z, j) (z', j') => ∑ x2, t ((z, x2), j) ((z', x2), j')

noncomputable def renyiThreeBinaryEntropy (alpha p : ℝ) : ℝ :=
  (1 / (1 - alpha)) * Real.log (p ^ alpha + (1 - p) ^ alpha)

noncomputable def renyiThreeBinaryConvolution (p q : ℝ) : ℝ :=
  p * (1 - q) + (1 - p) * q

noncomputable def renyiThreeBinaryEntropyInv (alpha : ℝ) : ℝ → ℝ :=
  Function.invFunOn (renyiThreeBinaryEntropy alpha) (Set.Icc 0 (1 / 2))

/-- Hirche, Guan and Tomamichel, arXiv:2305.02589v1, Conjecture V.5 at order three. -/
noncomputable def wishpool_target_prop : Prop :=
  ∀ (n1 n2 : ℕ) (s1 : Fin 2 → Matrix (Fin n1) (Fin n1) ℂ)
    (s2 : Fin 2 → Matrix (Fin n2) (Fin n2) ℂ),
    (∀ x, renyiThreeDensity (s1 x)) → (∀ x, renyiThreeDensity (s2 x)) →
    let H1 := renyiThreeCondDown 3 (renyiThreeCqState (s1 0) (s1 1))
    let H2 := renyiThreeCondDown 3 (renyiThreeCqState (s2 0) (s2 1))
    let Hout := renyiThreeCondDown 3 (renyiThreeTraceOutX2 (renyiThreeCnotState s1 s2))
    (H1 + H2 ≤ Real.log 2 →
      Hout = renyiThreeBinaryEntropy 3
        (renyiThreeBinaryConvolution (renyiThreeBinaryEntropyInv 3 H1)
          (renyiThreeBinaryEntropyInv 3 H2))) ∧
    (Real.log 2 ≤ H1 + H2 →
      Hout = H1 + H2 - Real.log 2 + renyiThreeBinaryEntropy 3
        (renyiThreeBinaryConvolution (renyiThreeBinaryEntropyInv 3 (Real.log 2 - H1))
          (renyiThreeBinaryEntropyInv 3 (Real.log 2 - H2))))
