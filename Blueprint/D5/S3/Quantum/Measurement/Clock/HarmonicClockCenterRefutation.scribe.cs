using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Clock;

internal sealed class HarmonicClockCenterRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four alternating corner rates of a square exclude every single flat sign preparation at its center when coherence is positive.",
        H("A held-out clock at the center of a harmonic square"),
        Blocks(
            Node("seed", "Seed", "Eight signs", "The first two arguments fix the first and third qubits. The last argument selects the middle qubit. Each Boolean value encodes a sign.", DescribeRole.Definition),
            Node("block", "block", "The four principal blocks", "In the flat signed state, pinching at rate η changes the outer product ssᵀ/8 into (ηI + (1−η)ssᵀ)/8. Holding the two spectator bits fixed selects one two-by-two principal block.", DescribeRole.Definition),
            Node("rate", "rate", "The calibrated population", "The zero-outcome row of the middle-qubit gate (3Z + 4X)/5 has entries 3/5 and 4/5. Contract this row with each block, sum the four outcomes and double the probability to obtain q. An agreeing sign pair contributes +1 to the sum of pair products and a disagreeing pair contributes −1.", DescribeRole.Definition),
            Node("profile", "profile", "The geometric prior", "The profile is c + lx + my + A(x²−y²) + 2Bxy. Averaging its four values at the square corners cancels every term except c, its value at the center.", DescribeRole.Definition),
            Node("claim", "claim", "Can one center preparation fit?", "Choose any linearly ordered field and 0 ≤ η < 1. At corners with equal coordinate signs use aligned pairs, and at the other corners use opposite signs in each pair. The claim asks whether some field, rate, five profile coefficients and single center preparation satisfy q² = 1−H at all five sites.", DescribeRole.Definition),
            Node("result", "result", "The center lies in a gap", "Put δ = 24(1−η)/25. The two extreme corner rates are 1+δ and 1−δ, so the square requires a center rate whose square is 1+δ². The four sign products allow only 1−δ, 1−δ/2, 1, 1+δ/2 and 1+δ. For 0 < δ ≤ 24/25 the required positive rate lies strictly between 1 and 1+δ/2. At full pinching each rate becomes 1 and the zero profile fits. The five-site test assumes a common calibration and a quadratic profile. It concerns single sign preparations.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
