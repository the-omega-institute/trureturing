using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class JoinAdjacencyDimensionSevenDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    private static Formula S => F.Id("s");
    private static Formula Depth => F.Id("d");
    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Sq(Formula value) => Pow(value, D(2));
    private static Formula Err => Par(Add(D(5, 1, 2), Mul(D(3, 8), Depth)));
    private static Formula C => Div(D(1), D(2, 0));
    private static Formula ES => Seq(new Formula.Subscript(F.Id("E"), D(7)), Par(S));
    private static Formula Ratio => Div(ES, Sq(S));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The seven-adjacency join excess has quadratic leading coefficient one twentieth.",
        H("The quadratic coefficient of the seven-adjacency join excess"),
        Blocks(
            Node("RealExcessValues", "Eligible excesses", StatementSource.WithoutFormula(),
                "For each natural budget s, take the real differences between the 7-adjacency dimension of the single-vertex join and that of the base graph. The base graphs are all finite simple graphs of positive order whose base dimension is at most s and whose join admits a 7-adjacency generator. Disconnected graphs are included. Adjacency distance is zero at equality, one on edges and two otherwise. Both dimensions of every eligible graph are finite. Write E₇(s) for the real supremum of these excesses, with value zero for the empty set.",
                DescribeRole.Definition),
            Node("source_excess_bounds", "Finite bounds at every budget",
                StatementSource.FromAuthor(Disp(FiniteBounds())),
                "For the upper bound, retain a minimum generator of size t. A deficient off-basis vertex with five nonneighbors is repaired by adding that vertex. Two such five-point sets share at most one point, so each consumes ten distinct unordered pairs of basis vertices. The basis and smaller deficiencies collectively require at most 12t+7 further additions, including the apex. The lower bound realizes a depth-d packing on 42 times the integer part of s/42 points, discarding blocks with repeated gadget indices. Each discarded block can be charged to a distinct pair within a gadget, with 861 possible charges per gadget."),
            Node("source_excess_ratio_bounds", "Normalized bounds at positive budgets",
                StatementSource.FromAuthor(Disp(NormalizedBounds())),
                "Divide the two finite bounds by the squared positive budget. For each fixed depth the lower error vanishes at large budgets, while the depth term gives the coefficient (1 − 5⁻ᵈ)/20."),
            Node("tendsto_source_excess_ratio", "The leading coefficient is one twentieth",
                StatementSource.FromAuthor(Disp(Equal(Seq(Lim, Underscore,
                    Grp(Seq(S, To, Infty)), Sp, Ratio), C))),
                "The upper estimate tends to 1/20. For any real threshold below 1/20, first choose a depth whose lower coefficient exceeds the threshold, then take the budget large enough for the remaining error to vanish. The resulting limit answers the leading-constant question in Section 9 for k = 7.",
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khan-hayat-haidar-2026-seven-adjacency-leading-constant"),
                    ResolutionKind.Proved)))));

    private static Formula FiniteBounds()
    {
        var lower = Le(Sq(S), Add(Add(Mul(D(2, 0), ES), Mul(Err, S)), Div(Sq(S), Pow(D(5), Depth))));
        var upper = Le(Mul(D(2, 0), ES), Add(Add(Sq(S), Mul(D(2, 4, 0), S)), D(1, 4, 0)));
        return All(And(lower, upper));
    }

    private static Formula NormalizedBounds()
    {
        var coefficient = Div(Subtract(D(1), Pow(Par(Div(D(1), D(5))), Depth)), D(2, 0));
        var lower = Le(Subtract(coefficient, Div(Err, Mul(D(2, 0), S))), Ratio);
        var upper = Le(Ratio, Add(Add(C, Div(D(1, 2), S)), Div(D(7), Sq(S))));
        var positive = Seq(S, Sp, Gt, Sp, D(0));
        return All(new Formula.Logic(positive, FormulaLogicOperator.Implies, Par(And(lower, upper))));
    }

    private static Formula Equal(Formula a, Formula b) => Seq(a, Sp, Eq, Sp, b);
    private static Formula And(Formula a, Formula b) => Seq(Par(a), Sp, Land, Sp, Par(b));
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Pow(Formula a, Formula b) => Seq(a, Caret, Grp(b));
    private static Formula Add(Formula a, Formula b) => Seq(a, Sp, Plus, Sp, b);
    private static Formula Subtract(Formula a, Formula b) => Seq(a, Sp, Minus, Sp, b);
    private static Formula Mul(Formula a, Formula b) => Seq(a, Sp, b);
    private static Formula Le(Formula a, Formula b) => Seq(a, Sp, Leq, Sp, b);
    private static Formula All(Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("s"), Nat,
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("d"), Nat, body));

    private static DocumentBlock Node(string name, string title, StatementSource statement,
        string explanation, DescribeRole role = DescribeRole.Theorem, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("seven-adjacency-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), statement,
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(explanation))), role, resolution);
}
