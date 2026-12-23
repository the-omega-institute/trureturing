using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences;

internal sealed class LinFuInversionSequencesMaximumSitesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Maximal sites of a 110 avoider correspond to the depth of the largest tree label.",
        H("Maximal entries and last depth"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-inversion-sequences-maximum-sites"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/MaximumSites.treeEquiv_maxCount"),
                H("Maximal entries and last depth"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A maximal site is a position i where the entry equals i in zero-based indexing. Growth tracks the sites together with the rightmost internal path of the tree. Their number equals the depth of the largest label."))),
                DescribeRole.Theorem)),
        []));
}
