using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1122TransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1122Transfer";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first-repeat threshold equation.",
        H("The first-repeat threshold equation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("density-volterra"),
                DeclarationHandle.Create(Module + ".density_volterra"),
                H("Weighted insertion identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("Weight a length-m word with first repeat after d distinct positions by x to the m minus one times the polynomial u to the d times (1 minus u) to the m minus d minus one, divided by the two corresponding factorials. Splitting legal position sets into threshold-preserving, threshold-lowering, and all-distinct source cases gives the formal Volterra equation. The polynomial integral is taken from the new threshold to one, coefficient by coefficient."))),
                DescribeRole.Theorem))));
}
