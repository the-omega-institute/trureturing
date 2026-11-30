using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeSubcomplexGluingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSubcomplexGluing";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-covers from a relative subcone and its old complement",
        H("Two-covers from a relative subcone and its old complement"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-subcomplex-complement-two-cover"),
            DeclarationHandle.Create($"{Module}.two_cover_of_subcomplex_complement"),
            H("A fence on the old complement yields a categorical two-cover at depth two"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Let two subcomplexes have categorical relative-cone inclusions into the ambient relative cone. "
                + "Assume the inclusion of the old faces outside the first subcomplex is connected by comparisons of order maps to a map taking values in the second subcomplex. "
                + "Cut the complementary cone region to its outside supports and lift the comparisons to its exterior flags. "
                + "A second ordinary subdivision gives two categorical lower sets."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cyclic-stacked-twelve-stable-category-two"),
                DeclarationHandle.Create($"{Module}.cyclicStacked12_stable_category_two"),
                H("The twelve-vertex cyclic stacked base has stable category two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
                Blocks(Paragraph(Text(
                    "The retained tetrahedra are consecutive cyclic windows with one interior vertex omitted. "
                    + "The short-edge subcomplex folds to the cycle of even anchors. "
                    + "On the complementary old supports, the checked three rows end in that cycle. "
                    + "This gives the required two-cover at ordinary depth two. Facet avoidance supplies the lower bound at every depth."))),
                DescribeRole.Theorem))));
}
