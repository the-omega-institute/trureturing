using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven;

internal sealed class HardinSevenCertificateDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sparse successor certificates for height seven and width seven.",
        H("Seven-coordinate transfer certificates"),
        Blocks(
            Node("column-bag", "column_bag", "Successor multiplicities for every column",
                "Take any vector of 2187 class labels in Fin 50 and any table of 50 lists of those labels. "
                + "Suppose their ordered natural-number entries agree with the checked column class labels "
                + "and quotient rows. For every code from 0 through 2186, the multiset of labels of "
                + "its actual column successors is the checked row for its class, including all "
                + "multiplicities. For each coordinate the enumeration uses exactly the ternary digits "
                + "allowed by the horizontal and two diagonal bonds."),
            Node("word-bag", "word_bag", "Successor multiplicities for every proper word",
                "Take any vector of 2187 class labels in Fin 20 and any table of 20 lists of those labels. "
                + "Suppose their ordered natural-number entries agree with the checked word labels and "
                + "quotient rows. For every code whose decoded length-seven word is proper, the multiset "
                + "of labels of its actual proper successors under the two diagonal bonds is the checked "
                + "row for its class, including all multiplicities."),
            Node("word-powers", "word_power_table", "Initial vector, power steps and terminal relation",
                "Suppose the 20 quotient rows, the 21 integer vectors of length 20 and the 20 signed "
                + "lag coefficients agree entrywise and in order with the checked word data. The "
                + "vector at exponent zero is one in every coordinate. At every index from zero through "
                + "19 the next vector is the quotient matrix times the current vector. The vector at "
                + "index 20 is the sum of the coefficient at index j times the vector at index "
                + "19 minus j over all indices j from zero through 19."))));

    private static DocumentBlock Node(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
