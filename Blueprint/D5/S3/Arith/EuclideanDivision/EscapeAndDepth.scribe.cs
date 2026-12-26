using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.EuclideanDivision;

internal sealed class EscapeAndDepthDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/EuclideanDivision/EscapeAndDepth";

    public DocumentDefinition Create()
    {
        Formula s = F.Id("s");
        Formula p = F.Id("p");
        Formula c = F.Id("c");
        Formula d = F.Id("d");
        Formula q = F.Id("q");
        Formula n = F.Id("N");
        Formula product = C("prod", s);
        Formula witness = new Formula.Binary(product, FormulaBinaryOperator.Add, D(1));
        Formula member = C("mem", p, s);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Exact conditions for a prime divisor outside a list and for a quarter depth to meet a bound.",
            H("Prime escape and quarter depth as equivalences"),
            Blocks(
                Paragraph(Text("All letters stand for natural numbers, except that s is a finite list of natural numbers. The product prod(s) of the empty list is 1, and mem(p, s) says that p occurs in s. A number is prime when it is greater than 1 and its only divisors are 1 and itself. The remainder of a on division by b is written rem(a, b).")),
                Paragraph(Text("The quarter depth quarterDepth(c, d, p, q) starts from the threshold 4dp and multiplies it by 4 until it exceeds cq. Its value is the number of multiplications, with cq as an upper limit on that number.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("prime-escape-iff-product-positive", "prime_escape_iff_prod_pos", "When a prime escapes the list",
                    All(s, Same(Some(p, And(C("prime", p), C("divides", p, witness), new Formula.Not(member))),
                        Lt(D(0), product))),
                    "The entries of s need not be prime. If 0 occurs in s, the successor of the product is 1, which has no prime divisor.",
                    "This is Omega.Arithmetic.prime_escape_iff_prod_pos. The implication from right to left is the theorem euclid_prime_escape of the module on the arithmetic horizon."),
                Law("list-product-successor-remainder", "remainder_succ_prod_eq_one", "Members of the list leave remainder one",
                    All(Vars(s, p), If(And(Lt(D(1), p), member), Eq(C("rem", witness, p), D(1)))),
                    "The product may be zero, and p need not be prime.",
                    "This is Omega.Arithmetic.NatList.remainder_succ_prod_eq_one."),
                Law("quarter-depth-at-most-iff", "quarter_depth_le_iff", "The quarter depth is the least sufficient depth",
                    All(Vars(c, d, p, q, n), If(And(Lt(D(0), d), Lt(D(0), p)),
                        Same(Le(C("quarterDepth", c, d, p, q), n),
                            Lt(Times(c, q), Times(Times(d, p), new Formula.Power(D(4), new Formula.Binary(n, FormulaBinaryOperator.Add, D(1)))))))),
                    "For positive d and p the quarter depth is therefore the least N with cq < dp·4^(N+1). No condition is placed on c or q.",
                    "This is Omega.Arithmetic.quarterDepth_integer_iff. The implication from left to right is the theorem quarterDepth_integer_sound of the module on the arithmetic horizon."))));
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
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
