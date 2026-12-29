using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class KaroEdgeCirclingBoundDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMatchings/karo2023edgecircling");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/Graph/Coloring/KaroEdgeCirclingBound",
            "Karo's common-endpoint condition can be met with at most the floor of 3k/2 marks.",
            "evidence-not-specified-by-formal-manifest"),
        H("The edge circling bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("karo-edge-circling-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Coloring/KaroEdgeCirclingBound.result"),
                H("Marks with a common endpoint for each edge"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For each natural number k, the graph is a finite set of strictly ascending pairs of vertices in Fin k. The missing-label function takes values in Fin 3 and the two labels present on an edge are the two values different from its missing label. A legal mark consists of an edge and a label present on it. Marks on incident edges make the corresponding labels visible at a vertex. The predicate Valid requires that every mark be legal and that each edge have a common endpoint at which both its labels are visible.")),
                    Paragraph(Text("Choose a maximal matching among the edges missing label 2 and mark both labels on its edges. Extend to a maximal set in which every mark occupies its two endpoint-label slots and no slot is shared. At this stage each edge sees each of its labels at some endpoint.")),
                    Paragraph(Text("Divide the unused slots that admit legal marks into the label-2 class and the class for labels 0 and 1. Fill the smaller class at a cost of at most one mark per slot. Edges carrying label 2 have one required label in each class. By saturation, one endpoint sees the label from the class left unfilled. That endpoint sees both labels after the repair. Edges missing label 2 keep their matching witnesses. Each mark before repair occupies two slots, and the repair costs at most half the unused usable slots."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("karo-edge-circling"),
                    ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var k = F.Id("k");
        var e = F.Id("e");
        var edges = F.Id("E");
        var marks = F.Id("C");
        var missing = F.Id("m");
        var vertices = Call("Fin", k);
        var labels = Call("Fin", F.D(3));
        var pairs = F.Seq(vertices, F.Sp, F.Times, F.Sp, vertices);
        var markDomain = Call("Finset", F.Seq(
            F.Open, pairs, F.Close, F.Sp, F.Times, F.Sp, labels));
        return F.Disp(F.Seq(
            F.Forall, F.Sp, k, F.Sp, F.InMacro, F.Sp, F.Mathbb, F.Grp(F.Id("N")), F.Comma, F.Sp,
            F.Forall, F.Sp, edges, F.Sp, F.InMacro, F.Sp, Call("Finset", pairs), F.Comma, F.Sp,
            F.Open, F.Forall, F.Sp, e, F.Sp, F.InMacro, F.Sp, edges, F.Comma, F.Sp,
            Call("fst", e), F.Sp, F.Lt, F.Sp, Call("snd", e), F.Close, F.Sp, F.Implies, F.Sp,
            F.Forall, F.Sp, missing, F.Sp, F.Colon, F.Sp, pairs, F.Sp, F.To, F.Sp, labels,
            F.Comma, F.Sp, F.Exists, F.Sp, marks, F.Sp, F.InMacro, F.Sp, markDomain, F.Comma, F.Sp,
            Call("Valid", edges, missing, marks), F.Sp, F.Land, F.Sp,
            F.D(2), F.Sp, F.Cdot, F.Sp, Call("card", marks), F.Sp, F.Leq, F.Sp,
            F.D(3), F.Sp, F.Cdot, F.Sp, k));
    }
}
