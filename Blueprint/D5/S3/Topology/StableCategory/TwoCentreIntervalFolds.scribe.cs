using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class TwoCentreIntervalFoldsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Protecting consecutive links and cap tips",
        H("Protecting consecutive links and cap tips"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fold-to-protected-link-interval"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/TwoCentreIntervalFolds.interval_folds"),
                H("Fold while retaining a protected pair or triple"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Choose a gap endpoint, fold it to an available centre, and repeat on the smaller support. After one deletion the unique-hole condition no longer applies."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fold-to-protected-cap-tips"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/TwoCentreIntervalFolds.tip_folds"),
                H("Fold while retaining both tips of a missing pivot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Treat the missing pivot as selected when looking for a gap outside the three positions of the cap. If the pivot is the only hole, use the distance-two fold. Each deletion fixes both tips and the retained centres."))),
                DescribeRole.Theorem))));
}
