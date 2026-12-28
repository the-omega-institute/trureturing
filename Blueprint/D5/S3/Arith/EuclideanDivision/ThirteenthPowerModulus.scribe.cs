using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.EuclideanDivision;

internal sealed class ThirteenthPowerModulusDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/EuclideanDivision/ThirteenthPowerModulus";

    public DocumentDefinition Create()
    {
        Formula g = F.Id("g");
        Formula n = F.Id("n");
        Formula modulus = D(2, 7, 3, 0);
        Formula difference = Minus(Pow(n, D(1, 3)), n);
        return DocumentDefinition.Create(ScribeNode.Create(
            "The moduli g with n^13 ≡ n (mod g) for all integers n are the divisors of 2730 = 2*3*5*7*13.",
            H("The moduli of the thirteenth power"),
            Blocks(
                Paragraph(Text("The letter g stands for a natural number and n for an integer. The number 2730 is the product of the primes 2, 3, 5, 7 and 13. Zero divides only zero.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorem below applies its proofs.")),
                Law("thirteenth-power-moduli", "thirteenth_power_moduli", "The divisors of 2730 and no other moduli",
                    And(All(g, Same(All(n, C("divides", g, difference)), C("divides", g, modulus))),
                        All(n, C("divides", modulus, difference)),
                        All(g, If(All(n, C("divides", g, difference)), Le(g, modulus)))),
                    "The number g = 0 is included in the equivalence. It fails on both sides.",
                    "These are Omega.Arithmetic.PowerThirteen.pow_thirteen_modulus_iff and pow_thirteen_modulus_max."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
