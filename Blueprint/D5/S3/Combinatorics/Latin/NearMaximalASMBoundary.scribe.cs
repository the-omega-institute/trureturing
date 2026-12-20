using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Latin;

internal sealed class NearMaximalASMBoundaryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Latin/NearMaximalASMBoundary.";
    private static readonly LibraryNoteRef Fischer =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/fischer2018enumeration");
    private static readonly LibraryNoteRef ABF =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/ayyerbehrendfischer2020extreme");
    private static readonly LibraryNoteRef Gangl =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/gangl2026alternating");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Corner deletion gives equal four-statistic counts on the two near-maximal edge slices.",
        H("Near-maximal edge fibers for alternating sign arrays"),
        Blocks(
            Paragraph(Text("Fischer Section 8 records Behrend's four-statistic conjecture. For matrices the boundaries are the greatest all-zero upper corner sizes, as in Gangl Section 1. For triangles they count consecutive all-zero columns from each end. An exact zero margin forces a nonzero in the corresponding extreme column, which locates the unique top-row one. This uses signed alternation and unit row sums.")),
            Node("asm-delete", "Matrix corner deletion", "asm_delete_corner", Deletion(false),
                "The side parameter selects the right edge when true and the left edge when false. ASMEdge selects ASMRight or ASMLeft. Deletion removes the first row and the selected extreme column. The deleted column is zero below its top entry. The remaining rows have signed entries, alternating nonzero entries and sum one. Every retained column keeps its sum and alternation. The minus-one count is unchanged. In the inversion sum the removed one contributes zero on the left and n on the right, since each of the n lower rows contributes its full signed sum on the right."),
            Node("ast-delete", "Triangle corner deletion", "ast_delete_corner", Deletion(true),
                "ASTEdge selects ASTRight or ASTLeft by the same convention. In zero-based coordinates the order n triangle retains the entries at row i plus one and column j plus one of the order n plus one triangle. The two outer columns are zero below the first row. Deletion preserves signed alternation, unit row sums, triangular support and the topmost-nonzero column condition. The triangle weight sums agree with those on the zero-padded rectangle. The minus-one count stays fixed and inversion decreases by shift, which is n on the right and zero on the left."),
            Node("counts", "Equality of the two exact edge fiber counts", "nearBoundary_counts", Counts(),
                "For ASM and AST the order-two zero-zero fibers are empty because both extreme top entries would have to equal one. For order n at least three, deletion reduces the opposite margin from n minus two to n minus three. The margin on the deletion side is now zero or one. Insertion reverses deletion in each family, so the smaller weighted fiber splits into the smaller near-maximal slice and a maximal slice with sum equal to its order minus one. The maximalBoundaryFiberEquiv identifies the maximal summands. Induction identifies the near-maximal summands at the same shifted integer inversion value. This gives equal finite cardinalities for each exact pair of edges and both integer weights.",
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("behrend-fischer-2018-near-maximal-edge-four-statistic-asm-ast"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, Formula formula, string prose,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("near-maximal-asm-boundary-" + id),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Fischer, ABF, Gangl), Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem, resolution);

    private static Formula V(string name) => F.Id(name);
    private static Formula Nat() => new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
    private static Formula Integers() => Seq(Mathbb, Grp(V("Z")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Eqn(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Leq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
        new Formula.Logic(Paren(a), op, Paren(b));
    private static Formula And(Formula a, Formula b) => Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);

    private static Formula Deletion(bool triangle)
    {
        var side = triangle ? "AST" : "ASM";
        var x = V(triangle ? "T" : "A");
        var deleted = triangle ? Call("deleteASTCorner", x) : Call("deleteASMCorner", V("right"), x);
        var n = V("n");
        var order = Add(n, D(1));
        var mu = triangle ? "triangleMinusOnes" : "minusOnes";
        var inv = triangle ? "triangleInversion" : "inversion";
        var result = And(Call("Is" + side, deleted),
            And(Eqn(Call(mu, deleted), Call(mu, x)),
                Eqn(Call(inv, deleted), Sub(Call(inv, x), Call("shift", V("right"), n)))));
        var law = All(triangle ? "T" : "A", Call("Grid", order, triangle ? Call("width", order) : order),
            Imp(Call("Is" + side, x),
                Imp(Call("ExactSize", Call(side + "Edge", V("right"), x), D(0)), result)));
        return All("n", Nat(), All("right", new Formula.NamedConstant(FormulaIdentifier.Create("Bool")),
            triangle ? Imp(Leq(D(1), n), law) : law));
    }

    private static Formula Fiber(string name) => Call(name, V("n"), V("l"), V("r"), V("m"), V("k"));
    private static Formula Counts()
    {
        var n = V("n");
        var l = V("l");
        var r = V("r");
        var edge = Sub(n, D(2));
        var margins = Logic(And(Eqn(l, D(0)), Eqn(r, edge)), FormulaLogicOperator.Or,
            And(Eqn(l, edge), Eqn(r, D(0))));
        var equality = Eqn(Call("NatCard", Fiber("ASTFiber")), Call("NatCard", Fiber("ASMFiber")));
        return All("n", Nat(), All("l", Nat(), All("r", Nat(),
            Imp(Leq(D(2), n), Imp(margins, All("m", Integers(), All("k", Integers(), equality)))))));
    }
}
