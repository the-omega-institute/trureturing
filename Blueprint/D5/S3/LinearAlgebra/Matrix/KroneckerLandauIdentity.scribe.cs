using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class KroneckerLandauIdentityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/KroneckerLandauIdentity";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("A0"), a2 = F.Id("A1"), b = F.Id("B0"), b2 = F.Id("B1"), one = F.Id("I");
        Formula setting = Paren(Plus(C("tensor", a, Plus(b, b2)), C("tensor", a2, Minus(b, b2))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Landau's identity for the square of a two-setting operator built from four matrix involutions, over every commutative ring.",
            H("Landau's identity over a commutative ring"),
            Blocks(
                Paragraph(Text("The entries lie in any commutative ring: a type with operations and a congruence relation up to which the ring laws hold. The matrices A0 and A1 are square of size n, and B0 and B1 are square of size m. The Kronecker product is written tensor(M, N), I is the identity matrix, and commutator(M, N) is MN − NM.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorem below applies its proof.")),
                Law("kronecker-landau-identity", "landau_identity", "The square of the two-setting operator",
                    All(Vars(a, a2, b, b2), If(And(Eq(Sq(a), one), Eq(Sq(a2), one), Eq(Sq(b), one), Eq(Sq(b2), one)), Eq(Sq(setting), Minus(Times(D(4), C("tensor", one, one)), C("tensor", C("commutator", a, a2), C("commutator", b, b2)))))),
                    "The equation holds entry by entry. The matrices need not be self-adjoint, and the ring need not be ordered.",
                    "This is Omega.RangeMatrix.landau_identity."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Sq(Formula term) => new Formula.Power(term, D(2));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
