using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;

internal sealed class ProjectiveMultiplierTransportDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/SubspaceCodes/ProjectiveMultiplierTransport";
    private const string Digest = "Projective changes of multiplier preserve scalar-intersection dimensions.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Projective transport of scalar intersections"), Blocks(
            Node("multiplierSubspace", "The scalar-intersection subspace", DescribeRole.Definition,
                OverFields(All("U", Call("Submodule", X("F"), X("K")), All("z", X("K"),
                    Eq(V(X("z")), Call("inf", X("U"),
                        Call("comap", X("U"), Call("mulLeft", X("F"), X("z")))))))),
                "For a subspace U of the field extension K/F, V(z) consists of the vectors x in U for which zx is also in U. It is U intersected with the preimage of U under multiplication by z."),
            Node("projectiveMultiplierEquiv", "The denominator transport", DescribeRole.Definition,
                OverData(Seq(Transport(), Colon, Sp,
                    Call("LinearEquiv", X("F"), V(X("z")), V(Beta())))),
                "Let d = ae − bc, u = cz + e, and t = (az + b)/u, with the coefficients embedded from F into K. When d and u are nonzero, multiplication by u restricts to an F-linear equivalence V(z) to V(t). Its inverse is multiplication by u inverse. For y = ux, one has ty = a(zx) + bx. Conversely, ay − c(ty) = dx and e(ty) − by = d(zx). Closure under F-linear combinations and cancellation of the nonzero F-scalar d recover x and zx in U."),
            Node("projective_multiplier_transport", "The multiplication formula and dimension invariance",
                DescribeRole.Theorem, OverData(And(
                    All("x", V(X("z")),
                        Eq(Call("coe", App(Transport(), X("x"))),
                            Mul(Denominator(), Call("coe", X("x"))))),
                    Eq(Call("finrank", X("F"), V(X("z"))),
                        Call("finrank", X("F"), V(Beta()))))),
                "The restricted equivalence sends x to (cz + e)x, so these scalar-intersection subspaces have equal finrank throughout each defined projective change of multiplier. The statement needs no finiteness assumption; for infinite-dimensional spaces finrank uses the library convention. In a finite extension this is the ordinary dimension equality. This is a reduction of the multiplier search associated with the cyclic orbit-code existence question in arXiv:2501.03802v1, Section 9(2), https://arxiv.org/html/2501.03802v1#S9. It does not establish existence of the codes in the remaining cases."))));

    private static DocumentBlock Node(string name, string title, DescribeRole role,
        Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create("projective-multiplier-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Gid + "." + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula OverFields(Formula body) =>
        All("F", Word("Type"), Seq(OpenBracket, Call("Field", X("F")), CloseBracket, Sp,
            All("K", Word("Type"), Seq(OpenBracket, Call("Field", X("K")), CloseBracket, Sp,
                OpenBracket, Call("Algebra", X("F"), X("K")), CloseBracket, Sp, body))));

    private static Formula OverData(Formula body) => OverFields(
        All("U", Call("Submodule", X("F"), X("K")), All("z", X("K"),
            All("a", X("F"), All("b", X("F"), All("c", X("F"), All("e", X("F"),
                Imp(Ne(Sub(Mul(X("a"), X("e")), Mul(X("b"), X("c"))), D(0)),
                    Imp(Ne(Denominator(), D(0)), body)))))))));

    private static Formula Denominator() =>
        Add(Call("smul", X("c"), X("z")), Call("algebraMap", X("F"), X("K"), X("e")));
    private static Formula Beta() => new Formula.Fraction(
        Add(Call("smul", X("a"), X("z")), Call("algebraMap", X("F"), X("K"), X("b"))),
        Denominator());
    private static Formula V(Formula z) => Call("multiplierSubspace", X("U"), z);
    private static Formula Transport() =>
        Call("projectiveMultiplierEquiv", X("U"), X("z"), X("a"), X("b"), X("c"), X("e"));
    private static Formula X(string name) => F.Id(name);
    private static Formula Word(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
