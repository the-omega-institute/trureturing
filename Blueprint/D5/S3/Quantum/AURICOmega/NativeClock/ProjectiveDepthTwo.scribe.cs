using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class ProjectiveDepthTwoSourceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/ProjectiveDepthTwo.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026primephasedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Depth discrimination for bilateral gates", H("Depth discrimination for bilateral gates"), Blocks(
            Result("independent-depth-limit", "distinctClock_endpoint_success", "Independent-side depth discrimination", "When the joint label weights approach the uniform pair law, the optimal success tends to seven eighths. The uniform two-step law and the endpoint decoder come from the frozen projective-depth results."),
            Result("repeated-depth-limit", "repeatedClock_endpoint_success", "Repeated-side depth discrimination", "When a shared label approaches the uniform side law, the optimal success tends to three quarters. The two preparations read the projective lines of the identity and the unit quaternion i."))));

    private static DocumentBlock Result(string id, string declaration, string title, string explanation) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Owner + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
