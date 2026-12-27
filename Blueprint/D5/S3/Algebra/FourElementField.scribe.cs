using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class FourElementFieldDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/FourElementField";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula omega = F.Id("w");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The field with four elements in two-bit coordinates, with addition computed on each bit.",
            H("The field with four elements in bits"),
            Blocks(
                Paragraph(Text("The four elements are 0, 1, w and w + 1, and they have the codes 0, 1, 2 and 3. The code of a is twice the bit high(a) plus the bit low(a), and element(g, p) is the element with the high bit g and the low bit p.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("four-element-field-laws", "field_laws", "The field laws",
                    And(F.Id("ringLaws"), All(a, Same(Eq(Times(a, C("inv", a)), D(1)), Not(Eq(a, D(0))))), All(a, Same(Eq(Pow(a, D(3)), D(1)), Not(Eq(a, D(0))))), Eq(Pow(omega, D(2)), Add(omega, D(1)))),
                    "The statement ringLaws says that addition and multiplication satisfy the laws of a commutative ring with zero 0 and one 1, in which every element is its own negative. The second part gives an inverse of every nonzero element. The third says that the nonzero elements are the roots of a³ = 1.",
                    "The last equation and the ring laws determine the whole multiplication table.",
                    "This combines ringLaws, mul_inv_iff, cube_eq_one_iff and two_mul_two of Omega.F4."),
                Law("four-element-field-addition", "addition_is_bitwise", "Addition is exclusive or on the codes",
                    All(Vars(a, b), And(Eq(C("code", a), Add(Times(D(2), C("high", a)), C("low", a))), Eq(Add(a, b), C("element", C("xor", C("high", a), C("high", b)), C("xor", C("low", a), C("low", b)))))),
                    "The operation xor is addition modulo two. There is no carry from the low bit to the high bit.",
                    "This combines Omega.F4.code_eq_bits and Omega.F4.add_eq_bits."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Paren(body));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula term, Formula exponent) => new Formula.Power(term, exponent);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
