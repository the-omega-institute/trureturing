using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.HypercubeHeight;

internal sealed class HypercubeHeightDimensionBlocksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks";
    private static readonly LibraryNoteRef DimensionSource =
        LibraryNoteRef.Create("D5/L/Combinatorics/bastide2025cube");
    private static readonly LibraryNoteRef TrotterSource =
        LibraryNoteRef.Create("D5/L/Combinatorics/trotter1975embedding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Owner, "Boolean 2-dimension of the blocks", "evidence-not-specified-by-formal-manifest"),
        H("Boolean 2-dimension of the blocks"),
        Blocks(
            Describe.Lean(DescribeId.Create("dimension-ordinal-sum"),
                DeclarationHandle.Create(Owner + ".dimension_ordinalSum"),
                H("Dimension of an ordinal sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DimensionSource, TrotterSource),
                Blocks(Paragraph(Text("The full lower-image union and its complement in the upper images provide the two lower bounds. Disjoint optimal embeddings give equality when the lower summand has no greatest element."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("antichain-dimension"),
                DeclarationHandle.Create(Owner + ".admitsDimension_antichain_iff"),
                H("Antichains in the Boolean cube"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DimensionSource),
                Blocks(Paragraph(Text("By Sperner's bound an r-element antichain embeds in the n-cube precisely when r is at most the size of its middle layer. This isolates sizes two, three and four for nonempty antichains of extremal 2-dimension."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dimension-block-stack"),
                DeclarationHandle.Create(Owner + ".dimension_blockStack"),
                H("Extremal block stacks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DimensionSource, TrotterSource),
                Blocks(Paragraph(Text("The block list is A₃, A₄, C₂ disjoint from A₂ and Lₘ for m ≥ 2. Each block has dimension equal to its cardinality, including A₂ as L₂. Additivity gives the same equality for a finite ordinal stack, including the empty stack."))),
                DescribeRole.Theorem))));
}
