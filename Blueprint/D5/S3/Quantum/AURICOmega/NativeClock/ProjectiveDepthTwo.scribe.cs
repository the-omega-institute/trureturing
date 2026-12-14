using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class ProjectiveDepthTwoSourceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/ProjectiveDepthTwo.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026primephasedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Depth discrimination for bilateral gates", H("Depth discrimination for bilateral gates"), Blocks(
            Result("two-step-classes", "productCount_eq", "The two-step class counts", "Count ordered products of trigrams in the quaternion classes."),
            Result("reset-axis-detector", "detectAxisSide_resetReadouts", "Two reset readouts detect an axis class", "The identity and the unit quaternion i give the two reset readings used in the source."),
            Result("independent-depth", "independent_depth_success", "Independent-side depth discrimination", "The two side laws give limiting optimal success seven eighths."),
            Result("repeated-depth", "repeated_depth_success", "Repeated-side depth discrimination", "The diagonal law gives limiting optimal success three quarters."))));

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
