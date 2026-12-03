using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuantitativeFillings;

internal sealed class StutterNormalizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Free removal of consecutive repeated indices", H("Free removal of consecutive repeated indices"),
        Blocks(Describe.Lean(DescribeId.Create("stutternormalization"),
            DeclarationHandle.Create("D5/S3/Topology/QuantitativeFillings/StutterNormalization.eraseStutters_deformation"),
            H("Free removal of consecutive repeated indices"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(LibraryNoteRef.Create(
                "D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic")),
            Blocks(Paragraph(Text("Every finite actual-face path admits a zero-triangle deformation to the path obtained by deleting equal consecutive vertices. Its length does not increase, both endpoints are retained, and the result has no stutter edges. Distinct indices of equal cover members remain distinct."))), DescribeRole.Theorem))));
}
