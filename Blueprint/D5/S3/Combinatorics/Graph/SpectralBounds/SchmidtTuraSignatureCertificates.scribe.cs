using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpectralBounds;

internal sealed class SchmidtTuraSignatureCertificatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact certificates for signature generators and their complement.",
        H("Checking signature certificates"),
        Blocks(
            Describe.Lean(DescribeId.Create("masked-inertia"),
                DeclarationHandle.Create(Prefix + "maskedInertia_sound"), H("Exact masked inertia"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Scale the odd coordinates by √2 to get an integral matrix. The certificate checks the two scaled inverse identities and the full diagonal congruence. Positive and negative diagonal weights give the two strict indices, with zero weights contributing to nullity. The mask uses zero entries at every unbounded coordinate."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("positive-complement"),
                DeclarationHandle.Create(Prefix + "complement_spec"), H("Complement of the upward cones"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start with every coordinate unbounded. A positive signature fails to dominate a generator exactly when at least one coordinate is below the corresponding generator entry. Intersect each existing box with those coordinate bounds and remove contained boxes. Induction gives the complete complement in the positive domain."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signature-certificate-soundness"),
                DeclarationHandle.Create(Prefix + "check_sound"), H("Soundness of the checker"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A successful check supplies positive generator sizes, pairwise incomparability, the exact generator inertia, the principal positive-index bound for each box and coverage of every positive signature outside the upward closure. The three- and four-level graph theorems consume these facts."))),
                DescribeRole.Theorem))));
}
