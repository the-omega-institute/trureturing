using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1122IntegralDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1122Integral";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Polynomial integration of divided powers.",
        H("Polynomial integration of divided powers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integrate-dividedpowers"),
                DeclarationHandle.Create(Module + ".integrate_dividedPowers"),
                H("Polynomial beta identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("Over a commutative rational algebra with unique division, integrate the product of the i-th divided power of the distance from a and the j-th divided power of the distance to b. The result is the divided power of b minus a of order i plus j plus one. The identity is polynomial, with evaluation at the two endpoints."))),
                DescribeRole.Theorem))));
}
