using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class ProjectiveDepthTwoSourceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/ProjectiveDepthTwo.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026primephasedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Depth discrimination for bilateral gates", H("Depth discrimination for bilateral gates"), Blocks(
            Result("independent-depth-limit", "distinctClock_endpoint_success", "Independent-side depth discrimination", "The joint label weights tend to the uniform pair law. The two routes have equal prior probabilities, and successive steps draw independently from the label law. For an observer that recovers whether either side lies in an axial projective class, both optimal success and the success of this decision tend to seven eighths. The strict limiting score gaps make the decision exactly optimal at all sufficiently large indices."),
            Result("repeated-depth-limit", "repeatedClock_endpoint_success", "Repeated-side depth discrimination", "The repeated clock supplies one shared label per step. The weight of each shared trigram label tends to one eighth. Successive steps draw independently. At equal depth priors, any observer that recovers the axial class predicate gives an optimum tending to three quarters. The fixed decision using that predicate has the same limit and is exactly optimal at all sufficiently large indices."))));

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
