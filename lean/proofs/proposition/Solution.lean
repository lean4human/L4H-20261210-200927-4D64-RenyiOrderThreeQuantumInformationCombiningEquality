-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Information.RenyiInformationCombiningOrderThree

open D5.S3.Quantum.Information.RenyiInformationCombiningOrderThree
open D5.S3.Quantum.Information.SLDSpectralEnergy (IsDensity)
open D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceLeft)
open D5.S3.Entropy.RenyiCombining.BinaryRenyiCombining (hRenyi bconv)

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim, renyiThreeDensity, IsDensity,
    renyiThreeCondDown, condRenyiDown, renyiThreePartialTraceLeft, partialTraceLeft,
    renyiThreeCqState, cqState, renyiThreeCnotState, tau, renyiThreeTraceOutX2, traceOutX2,
    renyiThreeBinaryEntropyInv, hRenyiInv, renyiThreeBinaryEntropy, hRenyi,
    renyiThreeBinaryConvolution, bconv] using
    D5.S3.Quantum.Information.RenyiInformationCombiningOrderThree.result
