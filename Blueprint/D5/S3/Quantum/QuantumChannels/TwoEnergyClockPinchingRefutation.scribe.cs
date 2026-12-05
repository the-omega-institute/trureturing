using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels;

internal sealed class TwoEnergyClockPinchingRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three occupied paths distinguish the complex coherence produced by a two-energy clock from positive scalar pinching.",
        H("Testing scalar pinching with a two-energy proper-time clock"),
        Blocks(
            Node("phase", "pathPhase", "Evolution along a path", "For a level with angular frequency ω = E/ℏ, clock evolution over proper time τ gives phase −ωτ. A path phase θ shifts both clock levels by the same angle. Frequencies and elapsed times are independent inputs.", DescribeRole.Definition),
            Node("clock", "clockGram", "Clock-state overlaps", "Tracing out a clock with energy populations p and 1−p gives a weighted sum of two phase products, one for each energy. Relative phase scans on a pair of balanced paths read the complex overlap. The two-path interference rule is due to Zych, Costa, Pikovski and Brukner, equations (3)–(5) of arXiv:1105.4531. Here the same rule is applied to three paths.", DescribeRole.Definition),
            Node("pinching", "pinchingGram", "Uniform pinching", "When all three incident amplitudes are nonzero, divide each outgoing path coherence by its incident value. Scalar pinching preserves each diagonal multiplier at one and makes each off-diagonal multiplier 1−η.", DescribeRole.Definition),
            Node("claim", "claim", "Matching every complex pair coherence", "The proposed match allows any two frequencies, any clock populations from zero to one, three proper times and arbitrary path rephasing. A positive pinching rate would have to match the entire three-by-three matrix.", DescribeRole.Definition),
            Node("result", "result", "A determinant obstruction", "The clock matrix is a sum of two outer products, so its determinant vanishes. The pinching determinant is η²(3−2η), strictly positive for 0<η≤1. The endpoint η=0 is attainable with equal proper times and equal path phases. The obstruction uses the full complex overlaps. Pairwise visibility magnitudes alone discard phase information.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
