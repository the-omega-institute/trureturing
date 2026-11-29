using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay;

internal sealed class DataDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Data";
    private const string Digest =
        "Decode packed quadratic frontier pairs and compose checked intervals.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Decoding and joining increment–halt replay chunks"),
        Blocks(
            Paragraph(Text("Each encoded pair holds two three-coordinate scores over the integral quadratic "
                    + "ring. An encoded hint proposes a bucket index for the checker to verify.")),
            Describe.Lean(
                DescribeId.Create("concretelabelorder"),
                DeclarationHandle.Create(Module + ".concreteLabelOrder"),
                H("Hint slots match compiler branch order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At each phase the slot mapping agrees with the full enumeration of outgoing "
                    + "branches."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("checkchunk-join"),
                DeclarationHandle.Create(Module + ".checkChunk_join"),
                H("Consecutive checked intervals join"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two accepted intervals that meet at an index give acceptance of their concatenation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("checklayer-of-chunks"),
                DeclarationHandle.Create(Module + ".checkLayer_of_chunks"),
                H("Complete buckets imply the original layer verdict"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The decoded point lookups agree with the materialized frontiers used by the layer "
                    + "checker."))),
                DescribeRole.Theorem))));
}
