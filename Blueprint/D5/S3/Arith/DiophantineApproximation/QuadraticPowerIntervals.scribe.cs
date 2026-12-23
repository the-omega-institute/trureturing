using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.DiophantineApproximation;

internal sealed class QuadraticPowerIntervalsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals";

    private static readonly Formula A = F.Id("a"), B = F.Id("b"), C = F.Id("c"), Radicand = F.Id("D"),
        N = F.Id("n"), K = F.Id("k");

    public DocumentDefinition Create()
    {
        Formula even = Mul(D(2), N);
        Formula one = Add(even, D(1)), two = Add(even, D(2)), three = Add(even, D(3));
        Formula norm = And(
            Equal(Add(Square(P(even)), Pow(C, one)), Mul(Radicand, Square(Q(even)))),
            Equal(Add(Mul(Radicand, Square(Q(one))), Pow(C, two)), Square(P(one))));
        Formula cross = And(
            Equal(Add(Mul(P(even), Q(one)), Mul(B, Pow(C, one))), Mul(P(one), Q(even))),
            Equal(Add(Mul(P(two), Q(one)), Mul(B, Pow(C, two))), Mul(P(one), Q(two))));
        Formula stage = And(And(Less(D(0), Q(even)), Less(D(0), Q(one))),
            And(And(Less(Mul(P(even), Q(two)), Mul(P(two), Q(even))),
                And(Less(Mul(P(two), Q(three)), Mul(P(three), Q(two))),
                    Less(Mul(P(three), Q(one)), Mul(P(one), Q(three))))),
                And(Less(Square(P(even)), Mul(Radicand, Square(Q(even)))),
                    Less(Mul(Radicand, Square(Q(one))), Square(P(one))))));
        Formula lower = Mul(Mul(Mul(D(2), A), Square(B)),
            Pow(Paren(Add(Mul(D(4), Square(A)), C)), K));
        Formula product = Mul(Q(K), Q(Add(K, D(1))));
        Formula modulus = And(AtMost(lower, product),
            Iff(Equal(lower, product),
                Or(AtMost(K, D(1)), Or(Equal(A, D(0)), Equal(C, D(0))))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Consecutive powers of a + b√D bound strictly nested rational intervals around √D exactly when a and D b² − a² are positive; the widths are exact and the geometric modulus is sharp.",
            H("Nested rational intervals from powers of a quadratic number"),
            Blocks(
                Paragraph(Text("Fix natural numbers D, a, b, c with a² + c = D b². Define natural sequences by p_0 = a, q_0 = b, p_{k+1} = a p_k + D b q_k and q_{k+1} = b p_k + a q_k, so that p_k + q_k √D = (a + b√D)^{k+1}, and write x_k = p_k / q_k. All statements are equalities and inequalities between natural numbers; an inequality between fractions is written after cross multiplication. The choice D = 2, a = b = c = 1 gives the Pell sequence 1/1, 3/2, 7/5, 17/12. The choice a = b = 1, c = D − 1 is available for every D ≥ 2.")),
                Paragraph(Text("The equation a² + c = D b² says that the norm of a + b√D is −c, hence at most 0; no assumption that D is not a square is used. Both sequences satisfy X_{k+2} = 2a X_{k+1} + c X_k, with nonnegative coefficients. Therefore x_{k+2} is a weighted average of x_{k+1} and x_k, which is the source of the nesting.")),
                Law("quadratic-power-norm", "norm_alternates", "The norm alternates in sign",
                    Given("n", norm),
                    "In signed form this is p_k² − D q_k² = (−c)^{k+1}. The step computes p_{k+1}² = m + c D q_k² and D q_{k+1}² = m + c p_k² with the same mixed term m = a p_k p_{k+1} + a D q_k q_{k+1}, so each step multiplies the difference by c and exchanges its sides."),
                Law("quadratic-power-cross", "cross_determinant_alternates", "Consecutive cross products",
                    Given("n", cross),
                    "In signed form this is p_{k+1} q_k − p_k q_{k+1} = b c (−c)^k. When the denominators are positive, the distance between x_k and x_{k+1} is exactly b c^{k+1} / (q_k q_{k+1}). The induction uses the common two-step recurrence: the term with coefficient 2a cancels, and the remaining term reverses the two factors."),
                Law("quadratic-power-nesting", "strict_nesting_iff", "Strict nesting and the enclosed square root",
                    Given(null, Iff(All("n", stage), And(Less(D(0), A), Less(D(0), C)))),
                    "At stage n the left side states x_{2n} < x_{2n+2} < x_{2n+3} < x_{2n+1} together with x_{2n}² < D < x_{2n+1}², and records that the denominators are positive. The intervals [x_{2n}, x_{2n+1}], [x_{2n+2}, x_{2n+1}] and [x_{2n+2}, x_{2n+3}] are therefore strictly nested, and each step moves exactly one endpoint. Sufficiency combines the cross products with the two-step recurrence. For necessity, the inequality x_0 < x_2 already forces 2 a b c to be nonzero. If a = 0, the denominators with odd index vanish; if c = 0, every x_k with a nonzero denominator has square D and the intervals are single points."),
                Law("quadratic-power-modulus", "sharp_denominator_modulus", "A sharp modulus for the widths",
                    Given("k", modulus),
                    "The factor in the formal statement is (a + a)(a + a) + c = 4a² + c. It arises from q_{k+1} ≥ 2a q_k, which gives q_{k+2} ≥ (4a² + c) q_k. For positive a and c the width of the interval at index k is thus at most c^{k+1} / (2ab (4a² + c)^k), with equality exactly for k = 0 and k = 1. For D = 2 and a = b = c = 1 the widths are 1/(q_k q_{k+1}) ≤ 1/(2·5^k).")
            )));
    }

    private static Formula P(Formula k) => new Formula.Subscript(F.Id("p"), k);
    private static Formula Q(Formula k) => new Formula.Subscript(F.Id("q"), k);
    private static Formula Pow(Formula x, Formula k) => new Formula.Power(x, k);
    private static Formula Square(Formula x) => Pow(x, D(2));
    private static Formula Paren(Formula x) => Seq(Open, x, Close);
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula Equal(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Less(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.LessThan, y);
    private static Formula AtMost(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula Or(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Or, y);
    private static Formula Iff(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Iff, y);

    private static Formula All(string variable, Formula body) => new Formula.Bind(FormulaQuantifier.ForAll,
        FormulaIdentifier.Create(variable), F.Id("Nat"), body);

    private static Formula Given(string? index, Formula body)
    {
        Formula relation = Equal(Add(Square(A), C), Mul(Radicand, Square(B)));
        Formula conclusion = index is null ? body : All(index, body);
        return Disp(new Formula.BindMany(FormulaQuantifier.ForAll,
            [Bound("D"), Bound("a"), Bound("b"), Bound("c")],
            new Formula.Logic(relation, FormulaLogicOperator.Implies, conclusion)));
    }

    private static Formula.BoundVariable Bound(string name) =>
        new(FormulaIdentifier.Create(name), F.Id("Nat"));

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        string commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(statement), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(commentary))), DescribeRole.Theorem);
}
