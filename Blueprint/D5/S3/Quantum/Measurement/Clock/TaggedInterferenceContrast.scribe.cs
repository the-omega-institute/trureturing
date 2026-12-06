using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Clock;

internal sealed class TaggedInterferenceContrastDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Clock/TaggedInterferenceContrast.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much can two interference probabilities tell us about a binary preparation tag?",
        H("Sharp tagged-clock correlation from two probabilities"),
        Blocks(
            Node("branch", "Branch", "Amplitudes for one preparation flag",
                "For a clock involution X exchanging orthogonal rays u and v, decompose a purification at fixed flag into its two ray amplitudes and its positive and negative residual eigenspaces. Their squared norms are the corresponding probability masses. A complex environment uses its real inner product. The two residual spaces can be embedded in a common space by adding zero coordinates.",
                DescribeRole.Definition),
            Node("weight", "weight", "Probability of the flag",
                "The sum of the four squared norms gives the unnormalized flag weight. The two branches together have weight one.",
                DescribeRole.Definition),
            Node("readout", "readout", "Clock response in one branch",
                "The expectation of X in this branch is twice the real inner product of the exchanged amplitudes plus positive residual mass minus negative residual mass. Subtracting the two branch readouts gives the clock–flag correlation.",
                DescribeRole.Definition),
            Node("prob-u", "probU", "First interference probability",
                "Sum the squared amplitudes of the first ray across both flags. The measurement traces out the flag.",
                DescribeRole.Definition),
            Node("prob-v", "probV", "Second interference probability",
                "Sum the squared amplitudes of the second ray across both flags.",
                DescribeRole.Definition),
            Node("sharp", "sharp", "Universal bound and simultaneous balanced attainment",
                "Given measured probabilities p and q, the absolute correlation is at most 1−(√p−√q)². Cauchy–Schwarz bounds the two coherences by √(pq) before the residual probability 1−p−q is added. For p,q≥0 and p+q≤1 take x=√(p/2), y=√(q/2), z=√((1−p−q)/2). Opposite flags have amplitudes (x,y,z,0) and (x,−y,0,z). Each has mass one half, their unflagged readouts cancel, and the correlation reaches the bound. This construction covers zero probabilities and p+q=1. It proves sharpness from these two probabilities alone. The chamber application uses p=9/16 and q=1/16, giving correlation 3/4. Translating that value to a mass contrast requires independent source calibration and conditional independence.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string text, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), role);
}
