using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1011111Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1011111";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Block-size characterization for 1111",
        H("Block-size characterization for 1111"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("avoids-1111-iff-block-card-le-three"),
                DeclarationHandle.Create(Module + ".avoids_1111_iff_block_card_le_three"),
                H("No block contains four labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(
                    Paragraph(Text("A scattered 1111 occurrence selects four ordered positions from one letter fiber. Conversely, any fiber with at least four positions supplies the increasing selection. In the exact-grade ballot model this bounds every block by three, including the case of the empty alphabet. Song’s Proposition 3.1 credits the bounded-block species to Cerbai et al., Example 4.1."))),
                DescribeRole.Theorem))));
}
