using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset;

internal sealed class SaganIntervalCoverPathsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/IntervalCoverPaths";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/sagansundaram2026orderedsetpartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite closed interval's maximal chains have unique ascending listings by covers.",
        H("Maximal chains and ascending cover paths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("interval-max-chain-cover-path"),
                DeclarationHandle.Create(Module + ".intervalMaxChain_iff"),
                H("Maximal chains as cover paths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let x ≤ y in a finite partial order. A set is maximal among chains in [x,y] exactly when it is the vertex set of a unique ascending cover path from x to y.")),
                    Paragraph(Text("Maximality inserts both endpoints. Every vertex with a strict successor in the chain has a least strict successor. An element strictly between consecutive vertices would be comparable with all chain vertices and could be inserted. An ascending cover path conversely permits no insertion between consecutive vertices or at either endpoint."))),
                DescribeRole.Theorem))));
}
