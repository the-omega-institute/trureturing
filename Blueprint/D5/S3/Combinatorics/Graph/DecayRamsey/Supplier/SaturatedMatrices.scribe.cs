using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DecayRamsey.Supplier;

internal sealed class SaturatedMatricesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/SaturatedMatrices.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Ramsey/openai2026multicolortriangleramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Saturated matrices and stage Ramsey lower bounds.",
        H("Saturated matrices for the recursive stages"),
        Blocks(
            Describe.Lean(DescribeId.Create("saturated-matrix-existence"),
                DeclarationHandle.Create(Prefix + "exists_saturated_matrix_ceil"),
                H("Existence at the ceiling parameters"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For each alphabet size H at least two, there exists a saturated matrix with the ceiling-based width and row count. For every set of width plus one words, some row attains every symbol on that set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("recursive-palette-ramsey-bound"),
                DeclarationHandle.Create(Prefix + "recursivePaletteRamsey_exponential_bound"),
                H("The exponential bound at a recursive stage"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For H and a at least two with log H at most a, put k equal to H times a times the saturated-matrix row count. The k-color triangle Ramsey number is at least the k-th power of H divided by exp 4."))),
                DescribeRole.Theorem)),
        []));
}
