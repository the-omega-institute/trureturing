using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Cactus;

internal sealed class MarkedAttachmentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected induced set through a specified mark can be restricted to the two pieces of a one-vertex separation. Counting the inverse unions links the published one-root identities with a root at any vertex of the trunk.",
        H("Marked sets across one cut"),
        Blocks(
            Describe.Lean(DescribeId.Create("cactus-marked-sets"),
                DeclarationHandle.Create(Prefix + "MarkedSets"), H("Marked connected induced sets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each set lies in U, contains the specified marks, and induces a connected graph. The marks may be empty."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-one-cut"),
                DeclarationHandle.Create(Prefix + "OneCut"), H("One-vertex separation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both sides contain the cut vertex. The cut vertex is their unique common member, and each edge between sides has that vertex as an endpoint."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-marked-count"),
                DeclarationHandle.Create(Prefix + "marked_count"), H("Marked count at a cut"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite carrier and a nonempty mark set M contained in the left side, the union count is the left count plus the product of the right rooted excess and the left count with the cut vertex added to M. The two terms correspond to choosing the rooted singleton on the right or a larger rooted set."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-card-marked-root"),
                DeclarationHandle.Create(Prefix + "card_marked_root"), H("One marked vertex"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Requiring the singleton mark a gives exactly the rooted count at a."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-singleton-connected"),
                DeclarationHandle.Create(Prefix + "singleton_connected"), H("An induced singleton"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The subgraph induced on a singleton is connected because its sole vertex is reachable from itself."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-singleton-root"),
                DeclarationHandle.Create(Prefix + "singletonRoot"), H("The rooted singleton"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the root belongs to the allowed vertex set, the singleton through it is an element of the rooted counting family."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-rooted-pos"),
                DeclarationHandle.Create(Prefix + "rooted_pos"), H("A positive rooted count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finiteness and the rooted singleton give a positive cardinality whenever the root is in the allowed set."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-total-count"),
                DeclarationHandle.Create(Prefix + "total_count"), H("Total count at a cut"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a finite vertex type, the total count of the union plus one equals the sum of the two totals plus the product of the two rooted excesses. The extra one accounts for counting the cut singleton on both sides."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-connected-iff"),
                DeclarationHandle.Create(Prefix + "connected_iff"), H("Connectivity of a one-cut union"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The union induces a connected graph exactly when both pieces do. Restriction sends the opposite side of a walk to the cut vertex, and concatenation through that vertex gives the reverse implication."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-core-vertex"),
                DeclarationHandle.Create(Prefix + "coreVertex"), H("Transport to the ambient vertex type"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The inverse of an isomorphism from an induced subgraph sends the target vertex into the induced carrier. Its underlying vertex is the corresponding ambient vertex."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-marked-core-equiv"),
                DeclarationHandle.Create(Prefix + "markedCoreEquiv"), H("Transport of marked induced sets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Image and preimage under the induced-core isomorphism give inverse maps on connected sets containing the corresponding marks."))), DescribeRole.Definition)),
        []));
}
