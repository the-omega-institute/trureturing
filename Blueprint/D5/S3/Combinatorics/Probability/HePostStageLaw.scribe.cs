using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;

internal sealed class HePostStageLawDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Probability/HePostStageLaw.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fair stage transitions and visit weights.",
        H("Fair stage transitions and visit weights"),
        Blocks(
            Node("q_renewal", "Renewal in fair probabilities", DescribeRole.Theorem,
                "Every length-n bit string has weight 2 to the power minus n. The weights multiply across the " +
                "last-empty split, giving the exact convolution of empty-queue probability with first-excursion visit " +
                "probability."),
            Node("hasSum_lengthMass_mul_exitMass", "Positive stage lengths", DescribeRole.Theorem,
                "At stage index h, the positive length l+1 has mass h to the power l divided by (h+1) to the power " +
                "l+2, conditional on the initial color. The initial length is one. Summing the binomial transition " +
                "weights over l gives the same law at index h+1 for each positive exit length. Exits of length zero " +
                "terminate the excursion. Summing the geometric law over positive lengths gives the survival " +
                "mass 1/(h+1) at stage h, also equal to one at h=0."),
            Node("hasSum_lengthMass_mul_visitMass", "One term of the visit series", DescribeRole.Theorem,
                "With a positive and b arbitrary, sum the binomial visit weights over starting lengths a+d. The factor " +
                "one half accounts for the fair initial color and the alternating stage colors. The result is h to the " +
                "power a−1 times (h+1) to the power b, divided by the product of (h+1) to the power a and (h+2) to the " +
                "power b+1."))));

    private static DocumentBlock Node(string name, string title, DescribeRole role, string prose) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            role);
}
