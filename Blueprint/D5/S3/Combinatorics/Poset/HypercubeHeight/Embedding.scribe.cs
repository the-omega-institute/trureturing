using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.HypercubeHeight;

internal sealed class HypercubeHeightEmbeddingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding";
    private static readonly LibraryNoteRef HeightSource =
        LibraryNoteRef.Create("D5/L/Combinatorics/flidr2025optimal");
    private static readonly LibraryNoteRef DimensionSource =
        LibraryNoteRef.Create("D5/L/Combinatorics/bastide2025cube");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Owner, "Induced embeddings in finite Boolean lattices", "evidence-not-specified-by-formal-manifest"),
        H("Induced embeddings in finite Boolean lattices"),
        Blocks(
            Describe.Lean(DescribeId.Create("height-bound"),
                DeclarationHandle.Create(Owner + ".hStar"),
                H("Least maximum image size"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(HeightSource),
                Blocks(Paragraph(Text("An admissible bound h requires a finite coordinate count n and an order embedding into the inclusion order on subsets of Fin n whose image sets all have size at most h. Principal downsets supply an embedding, and the minimum is attained. Restricting to the union of the images bounds the minimum ambient coordinate count by the size of that union."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("height-ordinal-sum"),
                DeclarationHandle.Create(Owner + ".height_ordinalSum"),
                H("Height of an ordinal sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(HeightSource, DimensionSource),
                Blocks(Paragraph(Text("For a nonempty upper summand and a lower summand with no greatest element, the minimum height is the lower summand's 2-dimension plus the upper summand's minimum height. Delete the union of all lower images in the lower-bound proof. On the constructive side use all lower coordinates in each upper image. An empty lower summand is allowed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("chain-suffix"),
                DeclarationHandle.Create(Owner + ".exists_chainSuffix"),
                H("Chain suffix decomposition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(HeightSource, DimensionSource),
                Blocks(Paragraph(Text("Repeatedly remove the greatest element while one exists. If the suffix has length t ≥ 1, the remainder R has no greatest element and may be empty."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("height-chain-isolated"),
                DeclarationHandle.Create(Owner + ".height_L"),
                H("Chain with one isolated point"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(HeightSource),
                Blocks(Paragraph(Text("The Lean block L k consists of a chain with k + 1 points and one isolated point. Its height is k + 1. Thus m = k + 2 in the size-indexed notation Lₘ and the first case L₂ is the two-element antichain."))),
                DescribeRole.Theorem))));
}
