using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherValueBinaryCutoffsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/archer2024pattern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bit obstructions for the value-interval decoder characterize avoidance of decreasing triples and quadruples.",
        H("Decreasing-Pattern Cutoffs in Value-Side Bits"),
        Blocks(
            Paragraph(Text("Read the bits in position order. For a decoded permutation word, its cyclic successor "
                + "permutation maps each label to the next label in the word, sending the final label back to zero. "
                + "Adjacency in the bit obstructions is taken within the word.")),
            Node("low-run", "Low run obstruction", "ValueLongLow",
                "There is a pair of adjacent zeros with a one at some earlier position.", DescribeRole.Definition),
            Node("high-run", "High run obstruction", "ValueLongHigh",
                "There is a pair of adjacent ones followed at later positions by a zero and then a one. "
                + "The later zero and one may be separated from the pair and from each other.", DescribeRole.Definition),
            Node("three", "Avoidance of decreasing triples", "avoidsDecreasing_three_valueSideEquiv_iff",
                "Take an input to the value decoder, so its first bit is zero and some one precedes a zero. "
                + "The decoded word's successor permutation avoids decreasing triples exactly when both run "
                + "obstructions are absent and the final bit is zero.", DescribeRole.Theorem),
            Node("four", "Avoidance of decreasing quadruples", "avoidsDecreasing_four_valueSideEquiv_iff",
                "For the same decoder inputs, a decreasing quadruple occurs in the successor permutation exactly "
                + "when the final bit is one and at least one of the low and high run obstructions occurs.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("archer-value-cutoff-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
