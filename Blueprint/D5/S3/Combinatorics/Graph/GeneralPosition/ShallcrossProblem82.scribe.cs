using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GeneralPosition;

internal sealed class ShallcrossProblem82Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/shallcross2025mobileposition");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An eight-vertex graph has a largest feasible team of three robots, but two robots cover it in six moves and three need seven. Both position rules give the same result.",
        H("Fastest ordinary coverage and largest teams"),
        Blocks(
            Describe.Lean(DescribeId.Create("shallcross-fastest-claim"),
                DeclarationHandle.Create(Owner + "claim"), H("The fastest-team claim"),
                StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Problem 8.2 asks “Is the fastest solution always attained by a configuration with the largest number of robots?” For a rule R, P(R) says that for every finite connected simple graph G and every largest feasible team size m, there is an ordinary covering run with m robots that takes at most as many moves as every covering run of every team size. The displayed disjunction asks whether either of the two rules has that property.")),
                    Paragraph(Text("Under Definitions 2.1–2.3, a move takes one robot along an edge to a vacant vertex, preserving general position or mutual visibility. The visited set begins with the initial occupied vertices and accumulates all occupied vertices. A team size is feasible if some run of that size visits the whole graph. The initial configuration is free and a tie qualifies. Ordinary coverage requires a visit by some robot at each vertex. The completely mobile variant asks for each robot to visit every vertex and has its own timing question."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("shallcross-fastest-refutation"),
                DeclarationHandle.Create(Owner + "result"), H("Refutation under both position rules"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Seq(Open, ClaimBody(), Close)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The eight-vertex witness and cut-vertex argument are due to GPT Pro. The graph has edges ab, bc, ca, ax, xp, xy, yq, yr. Shortest paths are unique, so the same occupied sets satisfy both rules.")),
                    Paragraph(Text("For legal moves of at least three robots, two properties are invariant: having at most one robot in the set {y, q, r}, and having exactly three robots with b and c occupied. A visit to y forces the first property. A visit to x with that property forces the second. Thus every covering team of size at least three has size three, and b and c stay occupied.")),
                    Paragraph(Text("The third robot can start at any of a, x, p, y, q, r. A certified search propagates its position and a bit mask of all visited vertices. Legal successors include each newly occupied vertex in the mask. Deduplication compares both components. None of the states through six moves covers the graph. The route a → x → p → x → y → q → y → r covers it in seven moves with b and c fixed.")),
                    Paragraph(Text("Two robots visit at most two vertices initially and at most one new vertex per move, so at least six moves are needed. Starting at b and q, move the first robot along b → c → a → x → p and then the second along q → y → r. This covers all eight vertices in six moves, so a largest team is strictly slower under each rule."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("shallcross-et-al-2025-fastest-mobile-position-coverage"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula ClaimBody() =>
        new Formula.Logic(
            new Formula.Apply(F.Id("P"), [F.Id("gp")]), FormulaLogicOperator.Or,
            new Formula.Apply(F.Id("P"), [F.Id("mv")]));
}
