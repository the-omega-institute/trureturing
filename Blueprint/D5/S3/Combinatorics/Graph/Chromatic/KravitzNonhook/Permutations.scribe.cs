using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook;

internal sealed class PermutationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/kravitz2026epositive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Permutations contributing to a partition transfer",
        H("Permutations contributing to a partition transfer"),
        Blocks(
            Describe.Lean(DescribeId.Create("transfer"),
                DeclarationHandle.Create(Owner + ".transfer"),
                H("Transfer between two rows"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For an integer tuple, add one at l and subtract one at r."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("displaced"),
                DeclarationHandle.Create(Owner + ".displaced"),
                H("Required exponent vector"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At row i the required coloring exponent is λᵢ plus σ(i) minus i."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("contributing-permutations"),
                DeclarationHandle.Create(Owner + ".contributing_permutations"),
                H("Adjacent swaps in the transfer interval"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let λ be a weakly decreasing integer tuple on Fin n and let l < r. The transferred tuple adds one to row l and subtracts one from row r. Assume that the transferred tuple is weakly decreasing and that the original tuple is constant on the interval from l through r or that r = l + 1.")),
                    Paragraph(Text("The displacement tuple of σ has entries λᵢ + σ(i) − i. Its entries agree with the transferred tuple up to permutation exactly when σ swaps consecutive rows i and i + 1 for some l ≤ i < r. Prefix sums force σ to preserve every prefix outside the transfer interval. Inside a constant block the squared-sum identity forces precisely two moved rows."))),
                DescribeRole.Theorem))));
}
