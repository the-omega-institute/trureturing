using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutations;

internal sealed class BinaryRiseBoundDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Permutations/BinaryRiseBound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp number of rising Boolean edges of a permutation is a sum over complete cycles and maximal selected runs.",
        H("Rising Boolean Edges of a Permutation"),
        Blocks(
            Describe.Lean(DescribeId.Create("rising-boolean-edge"),
                DeclarationHandle.Create(Owner + "Rising"), H("Rising edge"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The label at the origin is false and the label at its successor is true."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("rising-edge-origins"),
                DeclarationHandle.Create(Owner + "successes"), H("Successful origins"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Keep precisely the selected origins whose directed edges rise."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("rising-edge-feasibility"),
                DeclarationHandle.Create(Owner + "feasible_iff"), H("Exact Boolean realization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A prescribed subset of selected origins is the exact set of successes for some Boolean labeling if and only if it is disjoint from its image under the permutation.")),
                    Paragraph(Text("A common element would require both labels at one point. For a disjoint set and image, give the prescribed origins label false and every other point label true."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("first-selected-orbit-exit"),
                DeclarationHandle.Create(Owner + "firstExit"), H("First exit time"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first iterate outside the selection gives the exit time. The definition assigns zero if there is no exit."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("selected-run-starts"),
                DeclarationHandle.Create(Owner + "starts"), H("Open run starts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A run starts at a selected point whose predecessor is unselected. On a finite carrier the run exits, since continuing around its orbit reaches that unselected predecessor."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("selected-orbit-run"),
                DeclarationHandle.Create(Owner + "run"), H("Open run"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The run consists of forward iterates of its start strictly before the first exit. Its length counts selected points."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("full-selected-cycles"),
                DeclarationHandle.Create(Owner + "fullCycles"), H("Complete selected cycles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The complete cycles are the nontrivial cycle factors whose entire supports lie in the selection."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("binary-rising-edge-capacity"),
                DeclarationHandle.Create(Owner + "capacity"), H("Sum over cycles and runs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each complete cycle contributes the floor of half its length. Each open run contributes the ceiling of half its length."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sharp-rising-edge-count"),
                DeclarationHandle.Create(Owner + "sharp_successes"), H("Sharp count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On a finite carrier the sum over cycles and runs bounds every Boolean labeling and is attained by some Boolean labeling. Fixed points contribute zero.")),
                    Paragraph(Text("In an orbit that is only partially selected, follow predecessors from each selected point until the first missing point. Its successor is the unique run start. This partitions the moved points of the selection into disjoint complete cycles and open runs. Every successor that remains selected stays in its part.")),
                    Paragraph(Text("The successful origins and their successors are disjoint and have equal size. On a cycle they lie in that cycle. On a run they lie in the run together with its first unselected successor. These inclusions give the local cardinality bounds. Even positions in the numbered cycle or run attain the bound. On a cycle choose only the first twice-floor-half-length positions before selecting even positions, so the closing edge also respects independence. The resulting selections combine over the parts."))),
                DescribeRole.Theorem))));
}
