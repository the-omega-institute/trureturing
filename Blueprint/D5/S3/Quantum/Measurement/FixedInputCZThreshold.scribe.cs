using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement;

internal sealed class FixedInputCZThresholdDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/FixedInputCZThreshold.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When do two CZ truth tables certify entanglement of a fixed input?",
        H("A fixed two-qubit preparation"),
        Blocks(
            Node("complete", "Complete", "Trace-preserving Kraus amplitudes", "The stacked Kraus columns are orthonormal. Inputs are written in the XX basis. The output basis is the image of that basis under the ideal CZ.", DescribeRole.Definition),
            Node("probe", "success", "One measured success probability", "The squared modulus of the complete prepared-to-ideal-output matrix element is summed over Kraus outcomes. Each edge ray has squared norm two, so both normalization factors divide the amplitude by two.", DescribeRole.Definition),
            Node("score", "score", "Eight product probes", "The plus and minus superpositions on each of four square edges are the XZ and ZX preparations. Divide the sum of the eight success probabilities by four to obtain the sum of the two table means.", DescribeRole.Definition),
            Node("fixed", "fixedOutput", "Output of the bare input", "The first column of every Kraus matrix is the response to the fixed input |++>. Summing their outer products gives its density matrix in the physical graph basis.", DescribeRole.Definition),
            Node("sep", "Separable", "Two-qubit separability", "Each term in the convex mixture is a normalized product of computational-basis qubit kets. The productRay transform includes the minus sign of the controlled-Z phase on |11>.", DescribeRole.Definition),
            Node("cal", "calibration_exists", "Interior calibration", "An intermediate value argument provides positive amplitudes a, c, e satisfying the normalization and stationarity equations.", DescribeRole.Theorem),
            Node("threshold", "threshold", "Calibrated score", "The value is one fourth of the sum of the squares of a+c, 1+c and one half plus e. It is approximately 1.8140171629.", DescribeRole.Definition),
            Node("upper", "score_le", "An all-channel upper bound", "Expanding the signed probes cancels the cross terms. A weighted two-vector inequality controls each square edge. The weights meet on adjacent Kraus columns and yield a dual bound at fixed-input graph fidelity one half.", DescribeRole.Theorem),
            Node("attain", "attainer", "A channel attaining the bound", "One Kraus operator has diagonal a,c,c,1. Two further operators connect the fixed ray to its adjacent rays, each with forward amplitude one half and return amplitude e.", DescribeRole.Definition),
            Node("separable", "separable_fixed_input_sharp", "Sharp threshold for the fixed input", "Across all finite Kraus channels yielding a separable |++> output, the score has the stated greatest element. The three-operator channel attains it with an equal mixture of |0+>, |1->, |+0> and |-1>. A strictly larger observed population score forces entanglement of that single output. Sampling uncertainty must be handled when estimating this score.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
