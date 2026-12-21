using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset;

internal sealed class ProperOrderComplexShellingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/ProperOrderComplexShelling";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/wachs2006poset");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Shellability of the proper order complex.", "symbolic-finite-poset-proof"),
        H("Shellability of the proper order complex"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("properordercomplexshelling"),
                DeclarationHandle.Create(Module + ".properOrderComplex_shelling_of_rao"),
                H("Rooted recursive atom orders shell a finite graded proper part"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In a finite bounded partial order whose rank increases by one on each cover and whose top rank exceeds its bottom rank by at least two, deleting the endpoints identifies saturated paths with facets of the proper order complex.")),
                    Paragraph(Text("All such facets have cardinality equal to the rank difference minus one. The lexicographic path exchange induces the pairwise facet shelling criterion. For a chain complex carried by an order embedding whose image is the entire vertex region, transport the shelling along the induced facet equivalence.")),
                    Paragraph(Text("The empty-face completion adjoins the empty face to the set of nonempty chains. With no nonempty chains it has one facet of cardinality zero, and the exchange condition has no ordered pair to test."))),
                DescribeRole.Theorem))));
}
