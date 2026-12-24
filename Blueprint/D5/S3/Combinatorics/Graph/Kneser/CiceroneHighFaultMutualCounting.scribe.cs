using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class CiceroneHighFaultMutualCountingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kneser/CiceroneHighFaultMutualCounting.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact count of selected pairs under the threshold-two triple condition.",
        H("The threshold-two extremal count"),
        Blocks(
            Describe.Lean(DescribeId.Create("kneser-high-fault-mutual-value"),
                DeclarationHandle.Create(Prefix + "mutualValue"),
                H("The cardinality function"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("In the range n≥7 and 2r+3≤n, the value is n−1+r if n≥2r+5 and n+r at n=2r+3 or 2r+4. The exceptions are 10 when r=1 and n is 7, 8, or 9, 11 when r=2 at those same orders, 15 when r=3 and n is 9, 10, 11, or 12, and 16 when (n,r)=(11,4)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("kneser-high-fault-mutual-count"),
                DeclarationHandle.Create(Prefix + "mutual_exact"),
                H("Maximum number of selected pairs"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For natural numbers n and r with n≥7 and 2r+3≤n, select a family of pairs of ground points. Every triple containing at least two selected pairs must be disjoint from at most r selected pairs. Among these families, the greatest attainable cardinality is mutualValue(n,r).")),
                    Paragraph(Text("A vertex of sufficiently high degree forces every active triple to contain it and bounds the residual matching. For lower maximum degree, counting incidences between pairs of neighbors and residual edges yields the upper bound. Stars with leaf matchings and cliques with an optional disjoint edge supply attainment. The original-graph mutual maximum uses this theorem with the mutual shortest-path bridge."))),
                DescribeRole.Theorem))));
}
