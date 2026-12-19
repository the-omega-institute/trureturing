using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus;

internal sealed class ClassificationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification.";
    private static readonly LibraryNoteRef Yoshida =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every isolate-free six-edge graph on more than five vertices has equal ordinary and target Ramsey numbers.",
        H("Yoshida’s six-edge Ramsey question"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-edge-ramsey-classification"),
                DeclarationHandle.Create(Module + "classify"),
                H("Exact orders by isomorphism class"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Yoshida),
                Blocks(
                    Paragraph(Text(
                        "Every finite simple graph with no isolated vertices, six edges, and more than five " +
                        "vertices is isomorphic to the decoded graph in a unique row of the threshold table. " +
                        "That row gives both least positive forcing orders.")),
                    Paragraph(Text(
                        "The table pairs each label from the checked 62-class census with a common order. " +
                        "A proof for each pair identifies the two minima for the decoded representative. " +
                        "Completeness and pairwise nonisomorphism come from the census. Graph isomorphism " +
                        "preserves both forcing predicates at every host order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-edge-ramsey-orders-agree"),
                DeclarationHandle.Create(Module + "ramsey_orders_agree"),
                H("Equality of the ordinary and target Ramsey numbers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Yoshida),
                Blocks(
                    Paragraph(Text(
                        "The question following Theorem 1.2 in Yoshida’s paper asks whether any isolate-free " +
                        "six-edge graph on more than five vertices has a larger target Ramsey number. " +
                        "The common least positive order supplied by the unique census row rules out every " +
                        "such counterexample.")),
                    Paragraph(Text(
                        "Under Definition 1.1, a red–blue coloring of the complete host forces the target " +
                        "when it contains six monochromatic links with one through six edges, respectively. " +
                        "The links have disjoint edge sets. They may share vertices and choose their colors " +
                        "independently. Each link embeds as an ordinary subgraph of the next abstract graph, " +
                        "and the last link is isomorphic to the target."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("yoshida-six-edge-target-ramsey"),
                    ResolutionKind.Refuted))),
        []));
}
