using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class EstradaMorenoMultisetAntidimensionRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/estradamorenoetal2025multisetanonymity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected ten-vertex graph has a singleton distance-multiset class outside every nonempty proper set.",
        H("A graph with multiset antidimension one"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("estrada-moreno-multiset-antidimension-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("The proposed lower bound of two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The second question in §6 of arXiv:2507.08433v1 asks whether the maximum "
                    + "attainable minimum class size κ(G) is at least two for every connected graph G. "
                    + "Section 3.1 supplies the order restriction of at least three vertices. "
                    + "Fin n labels the vertices of each finite simple graph. "
                    + "A nonempty proper set S qualifies when every vertex "
                    + "outside S belongs to a class of size at least two. Two outside vertices "
                    + "share a class when their multisets of shortest-path distances to S agree."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("estrada-moreno-multiset-antidimension-refutation"),
                DeclarationHandle.Create(Owner + "result"),
                H("A ten-vertex counterexample"),
                StatementSource.FromAuthor(Disp(new Formula.Not(FormulaDsl.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Join vertex 0 to vertices 1 through 5. Add the path 1–2–3–4–5 "
                        + "and the edges 3–6, 4–7, 5–8, and 8–9. Each off-diagonal "
                        + "distance entry has a neighboring entry one smaller toward its target. "
                        + "Following these decreases reaches the target and proves connectedness. "
                        + "The edge bound gives the opposite inequality along any walk, "
                        + "so the entries are the graph's actual shortest-path distances.")),
                    Paragraph(Text(
                        "The finite check covers all 1,022 nonempty proper sets. For each one, "
                        + "some outside vertex differs from every other outside vertex in at least "
                        + "one distance multiplicity. Its class has size one, so no set attains "
                        + "a minimum class size of two."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("estrada-moreno-2025-multiset-antidimension-refutation"),
                    ResolutionKind.Refuted))),
        []));
}
