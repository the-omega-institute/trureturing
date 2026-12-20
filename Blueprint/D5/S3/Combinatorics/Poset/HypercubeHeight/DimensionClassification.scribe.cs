using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.HypercubeHeight;

internal sealed class HypercubeHeightDimensionClassificationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionClassification";
    private static readonly LibraryNoteRef DimensionSource =
        LibraryNoteRef.Create("D5/L/Combinatorics/bastide2025cube");
    private static readonly LibraryNoteRef TrotterSource =
        LibraryNoteRef.Create("D5/L/Combinatorics/trotter1975embedding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Owner, "Classification at maximum Boolean 2-dimension", "evidence-not-specified-by-formal-manifest"),
        H("Classification at maximum Boolean 2-dimension"),
        Blocks(
            Describe.Lean(DescribeId.Create("vertical-prime"),
                DeclarationHandle.Create(Owner + ".chain_with_isolated_points_of_extremal_vertical_prime"),
                H("A chain and isolated points"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DimensionSource, TrotterSource),
                Blocks(Paragraph(Text("Parallel Pair nests maximal strict downsets. If all coincide and there is a strict comparable pair, the nonmaximal and maximal points form a nontrivial ordinal cut. With a least strict downset and a larger one, omitting a coordinate excludes two distinct strict supersets. The Two Down condition and the absence of a cut then force one nontrivial chain component and isolated points."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extremal-boolean-dimension"),
                DeclarationHandle.Create(Owner + ".extremalDimensionClassification"),
                H("Extremal 2-dimension"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DimensionSource),
                Blocks(Paragraph(Text("The known dimension classification states that a nonempty finite poset has 2-dimension equal to its cardinality precisely when it is an ordinal stack of the listed blocks. Split a nontrivial ordinal cut and apply induction to both summands. For an ordinal-prime poset use the antichain test or the chain and isolated points description with coordinate compression."))),
                DescribeRole.Theorem))));
}
