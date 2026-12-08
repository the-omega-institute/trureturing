using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class MojallalQuestion61BoundedDegreeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/mojallal2026two");

    private static readonly Formula R = F.Id("r");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Graph = Call("ConnectorPath", R);
    private static readonly Formula Vertices = Call("ConnectorPathVertex", R);
    private static readonly Formula Fractional = Call("fractionalZeroForcing", Graph);
    private static readonly Formula Nullity = Call("maxSymNullity", Graph);
    private static readonly Formula Order = new Formula.Relation(Call("card", Vertices),
        FormulaRelationOperator.Equal, Multiply(Num(69), R));
    private static readonly Formula Degree = All("x", Vertices, Le(Call("degree", Graph, F.Id("x")), Num(70)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fractional zero forcing minus maximum nullity is unbounded on connected graphs of degree at most seventy.",
        H("Mojallal’s Question 6.1 with bounded degree"),
        Blocks(
            Paragraph(Text("Question 6.1 asks whether fractional zero forcing minus maximum nullity is "
                + "unbounded over finite connected simple graphs. Section 5 establishes the disconnected "
                + "case. The single-apex construction in issue 41847 gives a gap of at least t/3 − 1 on "
                + "t copies of D, with apex degree 17t. The connector path gives unboundedness with a "
                + "fixed degree cap of 70.")),
            Describe.Lean(DescribeId.Create("connector-path"), DeclarationHandle.Create(Owner + "ConnectorPath"),
                H("Four copies at each connector"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Index the connectors by Fin r and join successive indices. At each "
                    + "connector place four disjoint copies of the seventeen-vertex graph D and join the "
                    + "connector to every vertex of its four copies. The only remaining edges are those "
                    + "internal to a copy. The vertex type is the disjoint sum of Fin r and "
                    + "Fin r × Fin 4 × Fin 17. For positive r, each vertex is reachable from the first connector."))),
                DescribeRole.Definition),
            Node("connector-path-degree", "connectorPath_degree_le", "Pointwise degree bound",
                All("r", Nat, Degree),
                "A connector has sixty-eight neighbors in copies and at most two on the path. "
                + "Each copy vertex has at most eighteen neighbors by counting its connector and "
                + "bounding its same-copy neighbors by the number of vertices in D."),
            Node("fractional-lower-bound", "connectorPath_fractional_lower", "Fractional zero forcing lower bound",
                All("r", Nat, Le(new Formula.Fraction(Multiply(Num(40), R), Num(3)), Fractional)),
                "A lifted support stays a fort. Outside vertices in its copy see the original neighbors, "
                + "the attached connector sees the entire support of size at least two, and every other "
                + "vertex sees zero. The ten indexed inequalities, including the two root-and-b entries, "
                + "sum to at least ten. Each vertex is counted at most three times, so nonnegative "
                + "weights contribute at least ten thirds per copy. Summing over four copies per connector "
                + "and including the nonnegative connector weights gives the fractional lower bound 40r/3."),
            Node("maximum-nullity-bound", "connectorPath_max_nullity_upper", "Maximum real symmetric nullity",
                All("r", Nat, Le(Nullity, Multiply(Num(13), R))),
                "For a real symmetric matrix with arbitrary diagonal and exact off-diagonal edge "
                + "support, deleting connector rows and columns leaves a principal submatrix with 4r "
                + "diagonal blocks on D. The seed proof combines two invertible seven-by-seven minors "
                + "with interior rows. Transposing the first using symmetry makes the lower-left cross "
                + "block zero. Each block has rank at least fourteen by d_rank_lower. Block rank "
                + "additivity and submatrix rank monotonicity give full rank at least 56r. Rank–nullity "
                + "on 69r vertices bounds every admissible nullity by 13r. The adjacency matrix supplies "
                + "an admissible realization, and the possible nullities are integers between zero and "
                + "69r. Their supremum is therefore a maximum."),
            Describe.Lean(DescribeId.Create("connected-bounded-degree-gap"),
                DeclarationHandle.Create(Owner + "connected_bounded_degree_gap_unbounded"),
                H("An unbounded gap with a fixed degree bound"), StatementSource.FromAuthor(Disp(Endpoint())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("With nullity cast to the reals before subtraction, the two bounds give "
                        + "a gap of at least r/3, or the vertex count divided by 207. For any real L, "
                        + "choose a natural n greater than three times L and set r to n plus one. "
                        + "The same positive r witnesses connectivity, order, degree and the strict gap.")),
                    Paragraph(
                        Ref("D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61LPAttainment.fractionalZeroForcing_attained"),
                        Text(" identifies the fractional value with the minimum in Equation (2.1). "
                            + "The least degree cap allowing an unbounded gap and the exact values "
                            + "of both parameters on this family remain undetermined here."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mojallal-2026-connected-fractional-zero-forcing-gap"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string declaration, string title, Formula statement, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula Endpoint()
    {
        Formula gap = new Formula.Binary(Fractional, FormulaBinaryOperator.Subtract,
            Seq(Open, Nullity, Sp, Colon, Sp, Real, Close));
        Formula strictGap = Less(F.Id("L"), gap);
        Formula conditions = And(Less(Num(0), R),
            And(Call("Connected", Graph), And(Order, And(Seq(Open, Degree, Close), strictGap))));
        return All("L", Real,
            new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("r"), Nat, conditions));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula Multiply(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
}
