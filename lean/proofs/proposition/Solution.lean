-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Information.RenyiInformationCombiningOrderThree

open D5.S3.Quantum.Information.RenyiInformationCombiningOrderThree
  (condRenyiDown cqState tau traceOutX2 hRenyiInv)
open D5.S3.Quantum.Information.SLDSpectralEnergy (IsDensity)
open D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceLeft)
open D5.S3.Entropy.RenyiCombining.BinaryRenyiCombining (hRenyi bconv)

private theorem density_iff {n : Type*} [Fintype n] (s : Matrix n n ℂ) :
    renyiThreeDensity s ↔ IsDensity s := by
  rfl

private theorem partialTraceLeft_eq {a b : Type*} [Fintype a]
    (s : Matrix (a × b) (a × b) ℂ) :
    renyiThreePartialTraceLeft s = partialTraceLeft s := by
  rfl

private theorem condDown_eq {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (alpha : ℝ) (s : Matrix (a × b) (a × b) ℂ) :
    renyiThreeCondDown alpha s = condRenyiDown alpha s := by
  unfold renyiThreeCondDown condRenyiDown
  rw [partialTraceLeft_eq]

private theorem cqState_eq {n : Type*} [Fintype n] [DecidableEq n]
    (s0 s1 : Matrix n n ℂ) :
    renyiThreeCqState s0 s1 = cqState s0 s1 := by
  rfl

private theorem cnotState_eq {n1 n2 : Type*}
    [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    (s1 : Fin 2 → Matrix n1 n1 ℂ) (s2 : Fin 2 → Matrix n2 n2 ℂ) :
    renyiThreeCnotState s1 s2 = tau s1 s2 := by
  rfl

private theorem traceOutX2_eq {b : Type*}
    (s : Matrix ((Fin 2 × Fin 2) × b) ((Fin 2 × Fin 2) × b) ℂ) :
    renyiThreeTraceOutX2 s = traceOutX2 s := by
  rfl

private theorem binaryEntropy_eq (p : ℝ) :
    renyiThreeBinaryEntropy 3 p = hRenyi 3 p := by
  rfl

private theorem binaryEntropyInv_eq (H : ℝ) :
    renyiThreeBinaryEntropyInv 3 H = hRenyiInv 3 H := by
  -- The inverse takes the entire entropy function as an argument.
  have entropy_eq : renyiThreeBinaryEntropy 3 = hRenyi 3 :=
    funext binaryEntropy_eq
  unfold renyiThreeBinaryEntropyInv hRenyiInv
  rw [entropy_eq]

private theorem binaryConvolution_eq (p q : ℝ) :
    renyiThreeBinaryConvolution p q = bconv p q := by
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n1 n2 s1 s2 h1 h2
  have hs1 : ∀ x, IsDensity (s1 x) := fun x => (density_iff (s1 x)).mp (h1 x)
  have hs2 : ∀ x, IsDensity (s2 x) := fun x => (density_iff (s2 x)).mp (h2 x)
  dsimp only
  simp only [condDown_eq, cqState_eq, cnotState_eq, traceOutX2_eq,
    binaryEntropy_eq, binaryEntropyInv_eq, binaryConvolution_eq]
  exact D5.S3.Quantum.Information.RenyiInformationCombiningOrderThree.result
    n1 n2 s1 s2 hs1 hs2
