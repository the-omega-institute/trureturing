using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexDeletion;

internal sealed class DabrowskiIndependentFeedbackDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/VertexDeletion/DabrowskiIndependentFeedback";
    private const string Slug = "dabrowski-et-al-2024-open-problem-2";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A claw-free near-bipartite line graph has feedback minima four and five.",
        H("Dabrowski et al., Open Problem 2"),
        Blocks(Describe.Lean(
            DescribeId.Create("dabrowski-independent-feedback"),
            DeclarationHandle.Create(Owner + ".openProblem2"),
            H("A strict price of independence in a claw-free graph"),
            StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(Exists, Sp, Open, FormulaDsl.Id("G"), Colon, Sp, Word("SimpleGraph"), Sp,
                    Open, Word("Fin"), Sp, D(1, 4), Close, Close, Sp,
                    Open, FormulaDsl.Id("m"), Comma, Sp, FormulaDsl.Id("n"), Colon, Sp, Mathbb, Grp(FormulaDsl.Id("N")), Close, Comma),
                Seq(Neg, Sp, Word("InducedClaw"), Open, FormulaDsl.Id("G"), Close, Sp, Land,
                    Sp, Open, Exists, Sp, FormulaDsl.Id("S"), Colon, Sp, Word("Finset"), Sp,
                    Open, Word("Fin"), Sp, D(1, 4), Close, Comma, Sp,
                    Word("IsIndependentFeedback"), Open, FormulaDsl.Id("G"), Comma, Sp, FormulaDsl.Id("S"), Close, Close, Sp, Land),
                Seq(Word("IsLeast"), Open, Word("feedbackSizes"), Open, FormulaDsl.Id("G"), Close, Comma,
                    Sp, FormulaDsl.Id("m"), Close, Sp, Land),
                Seq(Word("IsLeast"), Open, Word("independentFeedbackSizes"), Open, FormulaDsl.Id("G"), Close,
                    Comma, Sp, FormulaDsl.Id("n"), Close, Sp, Land, Sp, FormulaDsl.Id("m"), Sp, FormulaDsl.Lt, Sp, FormulaDsl.Id("n"))
            ]))),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/GraphMatchings/dabrowski2024priceofindependence")),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "InducedClaw(G) means that the Mathlib star on Fin 4 centered at 0 has an "
                    + "induced embedding into G. A feedback set has an acyclic induced complement. "
                    + "IsIndependentFeedback also requires that the deleted vertices form an "
                    + "independent set. The two size sets contain precisely the finite cardinalities "
                    + "of deletions satisfying their respective predicates.")),
                Paragraph(DefinitionDsl.Text(
                    "Use the path on vertices 0 through 10 with added edges (1,10), (2,7), (3,9), "
                    + "and (6,10), and take its line graph. Label the path edges 0 through 9 in order "
                    + "and the added edges 10 through 13 in the displayed order. The neighbors of "
                    + "an edge split according to its two endpoints, so three pairwise nonadjacent "
                    + "neighbors cannot occur.")),
                Paragraph(DefinitionDsl.Text(
                    "Deleting {10,11,12,13} gives the ordinary upper bound. Deleting {0,2,4,6,9} "
                    + "gives the independent upper bound. Each surviving induced graph embeds into "
                    + "a path. Any feedback set must meet every certified cycle. The complete bounded "
                    + "search on seven triangle supports rejects budget 3. On those supports and "
                    + "six longer cycle supports, with independence required, it rejects budget 4. "
                    + "Thus the two least sizes are 4 and 5."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(ProblemSlugRef.Create(Slug), ResolutionKind.Proved)))));

    private static Formula Word(string name) =>
        new Formula.NamedConstant(FormulaIdentifier.Create(name));
}
