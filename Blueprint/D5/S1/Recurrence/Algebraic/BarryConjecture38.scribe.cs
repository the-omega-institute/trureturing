using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Algebraic;

internal sealed class BarryConjecture38Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Algebraic/BarryConjecture38.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barry2026sprugnoligroup");

    private static readonly Formula K = F.Id("K");
    private static readonly Formula M = F.Id("M");
    private static readonly Formula inverse = F.Id("N");
    private static readonly Formula A = F.Id("A");
    private static readonly Formula B = F.Id("B");
    private static readonly Formula Z = F.Id("Z");
    private static readonly Formula n = F.Id("n");
    private static readonly Formula i = F.Id("i");
    private static readonly Formula j = F.Id("j");
    private static readonly Formula m = F.Id("m");
    private static readonly Formula r = F.Id("r");
    private static readonly Formula x = F.Id("x");
    private static readonly Formula g = F.Id("g");
    private static readonly Formula f1 = new Formula.Subscript(F.Id("f"), D(1));
    private static readonly Formula f2 = new Formula.Subscript(F.Id("f"), D(2));
    private static readonly Formula nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula matrix = Seq(nat, Sp, To, Sp, nat, Sp, To, Sp, K);
    private static readonly Formula series = Seq(K, OpenBracket, OpenBracket, x, CloseBracket, CloseBracket);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Barry's two-striped production with even stripe sum forces the Sprugnoli column form.",
        H("Barry's Conjecture 38 on Sprugnoli production"),
        Blocks(
            Paragraph(Text("Barry's journal article defines the Sprugnoli set in Definition 3 on page 5, "
                + "displays its production matrix in (10) on page 20, and states the sufficiency "
                + "conjecture on page 27. All indices start at zero. Let K be an arbitrary field, "
                + "let M be a matrix over K, and let A, B and Z be formal power series over K. "
                + "The notation coeff(n,S) denotes the coefficient of degree n in S.")),
            Node("lower-triangular", "Lower triangularity", "LowerTriangular",
                IffOf(Call("LowerTriangular", M), All(Seq(n, Comma, j), nat,
                    Implies(Lt(n, j), Equal(At(M, n, j), D(0))))),
                "Entries strictly above the main diagonal vanish.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("production", "The stripes of equation (10)", "production",
                All(Seq(i, Comma, j), nat, Equal(P(i, j), If(Equal(j, D(0)), Coeff(i, Z),
                    If(Lt(Add(i, D(1)), j), D(0), Coeff(Subtract(Add(i, D(1)), j),
                        If(Equal(Call("mod", j, D(2)), D(1)), A, B)))))),
                "The zeroth column uses Z. For positive columns the A stripe occupies odd column "
                + "indices, and the B stripe occupies even column indices. In particular the "
                + "B stripe begins at row one in column two. Subtraction is in the natural numbers.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("row-production", "Production and the shifted matrix", "FollowsProduction",
                IffOf(Call("FollowsProduction", M, A, B, Z),
                    All(Seq(n, Comma, j), nat, Equal(At(M, Add(n, D(1)), j),
                        RowSum(Multiply(At(M, n, i), P(i, j)))))),
                "The source defines P as the inverse of M times M with row zero deleted. "
                + "Multiplying by M gives the displayed row recurrence. The sum stops at n "
                + "because row n of M vanishes beyond column n.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("sprugnoli", "The column representation in Definition 3", "IsSprugnoli",
                IffOf(Call("IsSprugnoli", M), Sprugnoli()),
                "The constant coefficient of g is nonzero. Both f₁ and f₂ have order one, "
                + "and f₂ has zero coefficients in every even degree.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "Conjecture 38", "result", Result(),
                "The right-inverse identity gives a nonzero diagonal. The first two diagonal "
                + "production equations then give nonzero constant terms of A and B. Write "
                + "Aₑ and Aₒ for the series of even and odd coefficients, and similarly for B "
                + "and Z. The even sum assumption gives Bₒ = −Aₒ. Let V be the compositional "
                + "inverse of t divided by Aₑ(t)Bₑ(t) + tAₒ(t)². With H = V(x²), "
                + "the identity H = x²(Aₑ(H)Bₑ(H) + H Aₒ(H)²) constructs the even column "
                + "ratio with quadratic coefficient A(0)B(0). Put R = xAₑ(H)/(1 − xAₒ(H)) "
                + "and G = M(0,0)/(1 − x(Zₑ(H) + R Zₒ(H))). The denominators are units. "
                + "The resulting identities for H, R and G make the columns GHᵐ and GRHᵐ "
                + "satisfy the finite row recurrence. The first row agrees with M, so induction "
                + "identifies every row. The witnesses are G, R and the coefficient shift H/x. "
                + "This construction works in characteristic two.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("barry-2026-sprugnoli-production-conjecture-38"),
                    ResolutionKind.Proved))
        )));

    private static DocumentBlock Node(string id, string title, string name, Formula formula,
        string prose, DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(Paragraph(Text(prose))),
            role, resolution);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula At(Formula value, Formula row, Formula col) =>
        new Formula.Apply(value, [row, col]);
    private static Formula P(Formula row, Formula col) => Call("production", A, B, Z, row, col);
    private static Formula All(Formula name, Formula type, Formula body) =>
        Seq(Forall, Sp, name, Colon, Sp, type, Comma, Sp, body);
    private static Formula Some(Formula name, Formula type, Formula body) =>
        Seq(Exists, Sp, name, Colon, Sp, type, Comma, Sp, body);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula IffOf(Formula left, Formula right) => Seq(left, Sp, Iff, Sp, right);
    private static Formula Implies(Formula left, Formula right) => Seq(Par(left), Sp, To, Sp, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula If(Formula test, Formula yes, Formula no) => Call("ite", test, yes, no);
    private static Formula Coeff(Formula degree, Formula value) => Call("coeff", degree, value);
    private static Formula And(params Formula[] terms) =>
        terms.Aggregate((left, right) => Seq(left, Sp, Land, Sp, Par(right)));
    private static Formula RowSum(Formula term) =>
        Seq(new Formula.Subscript(Sum, Seq(D(0), Sp, Le, Sp, i, Sp, Le, Sp, n)), Sp, Par(term));

    private static Formula Sprugnoli()
    {
        var power = new Formula.Power(Par(Multiply(x, f2)), m);
        return Some(Seq(g, Comma, f1, Comma, f2), series, And(
            NotEqual(Coeff(D(0), g), D(0)), Equal(Coeff(D(0), f1), D(0)),
            NotEqual(Coeff(D(1), f1), D(0)), Equal(Coeff(D(0), f2), D(0)),
            NotEqual(Coeff(D(1), f2), D(0)),
            All(r, nat, Equal(Coeff(Multiply(D(2), r), f2), D(0))),
            All(Seq(n, Comma, m), nat, Equal(At(M, n, Multiply(D(2), m)),
                Coeff(n, Multiply(g, power)))),
            All(Seq(n, Comma, m), nat, Equal(At(M, n, Add(Multiply(D(2), m), D(1))),
                Coeff(n, Multiply(Multiply(g, f1), power))))));
    }

    private static Formula Result() =>
        Seq(Forall, Sp, Call("Field", K), Comma, Sp,
            All(M, matrix, All(Seq(A, Comma, B, Comma, Z), series, Implies(And(
                Call("LowerTriangular", M),
                Some(inverse, matrix, All(Seq(n, Comma, j), nat,
                    Equal(RowSum(Multiply(At(M, n, i), At(inverse, i, j))),
                        If(Equal(n, j), D(1), D(0))))),
                Call("FollowsProduction", M, A, B, Z),
                All(r, nat, Equal(Coeff(Add(Multiply(D(2), r), D(1)), Add(A, B)), D(0)))),
                Call("IsSprugnoli", M)))));
}
