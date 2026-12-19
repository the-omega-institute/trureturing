using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class MarkedGapDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/MarkedGap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Capped gaps characterize when ordered marked columns can be placed and transferred between homogeneous intervals.",
        H("Transfer of marks in a ladder run"),
        Blocks(
            Node("ladder-gap-realization", "Realizes", "Realization of a capped gap profile",
                "An interval of length N with a marked columns has a + 1 unmarked gaps, including the two end gaps when there are marks and the single whole-interval gap when there are none. Their lengths sum to N − a and clip entry by entry to the given profile at cap B.",
                DescribeRole.Definition),
            Node("ladder-gap-realization-criterion", "realizes_iff", "Exact interval-length criterion",
                "For a profile of a + 1 entries each at most B, realization at length N holds exactly when the sum of the entries plus a is at most N, with equality required if no entry reaches B. An entry equal to B can absorb all surplus columns.",
                DescribeRole.Theorem),
            Node("ladder-gap-transfer", "realizes_transfer", "Transfer between large intervals",
                "Realization is equivalent at any two lengths at least a + B(a + 1). At those lengths a realizable profile must contain a saturated gap. For cap three and at most three marks, length 15 on either side of the splitter suffices.",
                DescribeRole.Theorem),
            Node("ladder-gap-offsets", "realizes_iff_ordered_offsets", "Recover and construct marked offsets",
                "A realization yields a strictly increasing list of exactly a offsets in the half-open interval from zero to N. Each gap except the last ends at the next marked offset. Reading the gap lengths back from the offsets and clipping them recovers the input profile. Conversely, any such offsets give a realization. Zero-length gaps permit consecutive marks and marks in the first or last column. With no marks the gaps consist of the whole interval. Composing this equivalence with the transfer result constructs marks in the target interval. Preservation of the ladder support and exchange predicates is a separate graph statement.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string text, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), role);
}
