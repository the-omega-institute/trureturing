using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointGlobalFitDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointGlobalFit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The support triples determine the global two-moment pairing bound.",
        H("A sharp bound on the full support"),
        Blocks(Describe.Lean(
            DescribeId.Create("all-pairings-le-iff-triples"),
            DeclarationHandle.Create(Gid + ".all_pairings_le_iff_triples"),
            H("Uniform pairing bound and three-point tests"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "For a finite real measure, a continuous readout, a positive budget "
                    + "and a nonnegative tolerance, the uniform pairing bound is equivalent "
                    + "to requiring every ordered support triple's half-defect to meet "
                    + "the tolerance.")),
                Paragraph(Text(
                    "Two distinct support points bound the pair of affine coefficients "
                    + "in a compact set. The finite fitting theorem gives a nonempty "
                    + "intersection for every finite family of closed constraints. "
                    + "The resulting full-support affine fit cancels under the two "
                    + "moments and bounds the pairing. A violating triple gives a "
                    + "strict witness from its neighborhoods."))),
            DescribeRole.Theorem))));
}
