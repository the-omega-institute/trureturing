using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.EuclideanDivision;

internal sealed class BaseExpansionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/EuclideanDivision/BaseExpansion";

    public DocumentDefinition Create()
    {
        Formula i = F.Id("i");
        Formula k = F.Id("k");
        Formula s = F.Id("s");
        Formula big = F.Id("B");
        Formula number = F.Id("N");
        Formula count = F.Id("K");
        Formula zeroDigit = C("list", D(0));
        Formula expansion = C("expansion", big, number);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Repeated division by a base of at least two gives the unique finite digit expansion.",
            H("Digit expansions by repeated division"),
            Blocks(
                Paragraph(Text("All letters stand for natural numbers, except that s is a finite list of natural numbers. Divide a number N repeatedly by the base B, with remainder. The number left after i divisions is Q(i), with Q(0) = N, and the remainder of Q(i) on division by B is the digit d(i). The number of divisions that take N to zero is K. When the base and the number vary, these are written Q(B, N, i), d(B, N, i) and K(B, N).")),
                Paragraph(Text("A list of digits starts with the lowest one. The number value(B, s) is the sum of its entries weighted by the powers of B, and below(B, s) says that all entries are smaller than B. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("digit-count", "digit_count", "The number of digits",
                    All(Vars(big, number, count), If(And(Le(D(2), big), Lt(D(0), number), Eq(count, C("K", big, number))), And(
                        All(k, Same(And(Le(Pow(big, C("pred", k)), number), Lt(number, Pow(big, k))), Eq(k, count))),
                        All(i, And(Eq(C("Q", big, number, i), C("quot", number, Pow(big, i))), Same(Lt(D(0), C("Q", big, number, i)), Lt(i, count))))))),
                    "Here pred(k) is k - 1 for k > 0 and pred(0) = 0, and quot(a, b) is the quotient of a by b, rounded down. The number of digits is thus characterized by powers of B, without a logarithm.",
                    "These are Omega.Arithmetic.limb_count_iff, limbQuotient_eq_quotient_pow and limbQuotient_pos_iff_lt_count."),
                Law("digits-reconstruct", "digits_reconstruct", "The digits give back the number",
                    All(Vars(big, number, count), If(And(Le(D(2), big), Eq(count, C("K", big, number))), And(All(i, Lt(C("d", big, number, i), big)),
                        Eq(number, Grp(Seq(Sum, Underscore, Grp(i, Sp, F.Lt, Sp, count), Sp, Times(C("d", big, number, i), Pow(big, i))))),
                        If(Lt(D(0), number), Lt(D(0), C("d", big, number, C("pred", count))))))),
                    "The last clause says that the top digit is not zero. For N = 0 there are no divisions, and the sum is empty.",
                    "These are Omega.Arithmetic.limbDigit_lt, limb_reconstruct and limb_digits."),
                Law("digit-expansion-unique", "expansion_unique", "Every number has exactly one digit expansion",
                    All(Vars(big, number), If(Le(D(2), big), And(
                        All(s, Same(And(C("below", big, s), Grp(Seq(Open, Or(Eq(s, zeroDigit), C("properTop", s)), Close)), Eq(C("value", big, s), number)), Eq(s, expansion))),
                        If(Lt(D(0), number), And(Eq(C("length", expansion), C("K", big, number)),
                            All(i, If(Lt(i, C("K", big, number)), Eq(C("entry", expansion, i), C("d", big, number, i)))))),
                        Eq(C("expansion", big, D(0)), zeroDigit)))),
                    "Here list(0) is the list with the single entry 0, and properTop(s) says that s is not empty and that its last entry, the top digit, is not zero. For N > 0 the expansion consists of the K successive remainders.",
                    "These are Omega.Arithmetic.limbExpansion_unique, limbExpansion_of_pos, limbs_spec and limbExpansion_zero."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
