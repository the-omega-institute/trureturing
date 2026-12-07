using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.OddIndependence;

internal sealed class OddCubeSyndromeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/caro2025oddindependencegrids");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Odd-independent sets from parity and syndrome in every compatible even cube.",
        H("The finite binary cube construction"),
        Blocks(
            Describe.Lean(DescribeId.Create("adjacency"),
                DeclarationHandle.Create(Prefix + "adj_iff_one_coordinate"),
                H("Adjacency in the binary cube"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Two words in (ℤ/2ℤ)ⁿ are adjacent if and only if there is a coordinate at which " +
                    "they differ and they agree at every other coordinate. The Hamming distance is the " +
                    "cardinality of the set of differing coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("existence"),
                DeclarationHandle.Create(Prefix + "exists_oddIndependent"),
                H("An odd-independent set of prescribed density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every even natural number n and every positive natural number r with " +
                        "2ʳ ≤ n, the binary n-cube has an odd-independent set B of size determined by " +
                        "2^(r+1) |B| = (2ʳ − 1) 2ⁿ. Odd independence requires independence and a finite, " +
                        "zero or odd number of selected neighbors at every vertex outside B.")),
                    Paragraph(Text(
                        "Label 2ʳ coordinates by the distinct binary r-words and give every remaining " +
                        "coordinate the zero label. The syndrome of a word is the sum of its coordinate " +
                        "labels at positions containing a one. Select the words of even parity and " +
                        "nonzero syndrome. Flipping a bit reverses parity and adds its label to the syndrome. " +
                        "An even word has no selected neighbors. For an odd word, the excluded flips are " +
                        "precisely the coordinates labeled by its syndrome. The selected neighbor count is " +
                        "2ʳ − 1 at syndrome zero and n − 1 otherwise.")),
                    Paragraph(Text(
                        "Unit words supply each pair consisting of parity one and any given syndrome. " +
                        "Adding the unit word with zero label supplies parity zero. The resulting " +
                        "surjective additive map has equally large fibers. Exactly 2ʳ − 1 of its 2^(r+1) " +
                        "outputs have parity zero and nonzero syndrome."))),
                DescribeRole.Theorem))));
}
