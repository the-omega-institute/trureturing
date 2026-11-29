using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class CappedCycleTwoCentresDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/CappedCycleTwoCentres";
    private const string Library = "D5/L/Topology/trureturing2026trianglefreedualblocks";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Folds with two retained centres",
        H("Folds with two retained centres"),
        Blocks(
            Theorem("long-gap-fold-with-two-centres", "exists_centre_fold_of_two_missing_links",
                "A long gap permits a fold to a retained centre",
                "Two successive missing links make at most one cap through the endpoint able to retain both tips. Among two retained centres choose one different from that cap's omitted centre."),
            Theorem("distance-two-fold-at-isolated-pivot", "exists_distance_two_fold_of_sole_missing_pivot",
                "An isolated missing pivot permits a distance-two fold preserving both tips",
                "The centres of the two intervening caps are distinct. At least one survives, and the missing pivot is a missing tip of its cap. Fold the corresponding distance-two link to that centre while fixing both neighbours of the missing pivot."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string proof) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Library)),
            Blocks(Paragraph(Text(proof))),
            DescribeRole.Theorem);
}
