using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class MomentumTransformDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/MomentumTransform.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Differentiation in the center coordinate of the one-mode Wigner transform.",
        H("MomentumTransform"),
        Blocks(
            Entry("relative-section-schwartz", "relative_section_schwartz", "Relative section schwartz",
                "Each relative-coordinate section of a jointly Schwartz kernel is Schwartz.", DescribeRole.Theorem),
            Entry("wigner-center-derivative", "wigner_center_derivative", "Wigner center derivative",
                "The derivative of the Wigner transform in the center coordinate is the transform of the kernel directional derivative along (1,1).", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
