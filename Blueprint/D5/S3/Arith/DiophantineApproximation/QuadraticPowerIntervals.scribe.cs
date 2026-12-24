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
        Formula inside = And(Less(D(0), A), Less(Square(A), Mul(Radicand, Square(B))));
        Formula move = Less(Mul(P(even), Q(two)), Mul(P(two), Q(even)));
        Formula initial = Mul(Mul(D(2), A), Square(B));
        Formula lower = Mul(initial, Pow(Paren(Add(Mul(D(4), Square(A)), C)), K));
        Formula upper = Mul(Mul(initial, Paren(Add(Mul(D(4), Square(A)), C))), Pow(Paren(Add(Mul(D(4), Square(A)), Mul(D(2), C))), K));
        Formula product = Mul(Q(K), Q(Add(K, D(1))));
        Formula modulus = And(AtMost(lower, product),
            Iff(Equal(lower, product),
                Or(AtMost(K, D(1)), Or(Equal(A, D(0)), Equal(C, D(0))))));
        Formula next = Mul(Q(Add(K, D(1))), Q(Add(K, D(2))));
        Formula ceiling = And(AtMost(next, upper),
            Iff(Equal(next, upper),
                Or(AtMost(K, D(1)), Or(Equal(A, D(0)), Equal(C, D(0))))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "For all natural D, a, b, consecutive powers of a + b√D bound strictly nested rational intervals around √D exactly when a > 0 and a² < D b², and any single stage decides this. The widths are exact and lie between two explicit geometric bounds.",
            H("Nested rational intervals from powers of a quadratic number"),
            Blocks(
                Paragraph(Text("Fix natural numbers D, a, b. Define natural sequences by p_0 = a, q_0 = b, p_{k+1} = a p_k + D b q_k and q_{k+1} = b p_k + a q_k, so that p_k + q_k √D = (a + b√D)^{k+1}, and write x_k = p_k / q_k. All statements are equalities and inequalities between natural numbers; an inequality between fractions is written after cross multiplication. The choice D = 2, a = b = c = 1 gives the Pell sequence 1/1, 3/2, 7/5, 17/12. The choice a = b = 1 works for every D ≥ 2.")),
                Paragraph(Text("When a² ≤ D b², write c = D b² − a², stated without subtraction as a² + c = D b²; then a + b√D has norm −c. This equation is the hypothesis of all theorems below except the nesting theorem. No assumption that D is not a square is used. Under the hypothesis both sequences satisfy X_{k+2} = 2a X_{k+1} + c X_k, with nonnegative coefficients. Therefore x_{k+2} is a weighted average of x_{k+1} and x_k, which is the source of the nesting.")),
                Law("quadratic-power-norm", "norm_alternates", "The norm alternates in sign",
                    Given("n", norm),
                    "In signed form this is p_k² − D q_k² = (−c)^{k+1}; the two conjuncts are the cases k = 2n and k = 2n + 1. This is the multiplicativity of the norm on powers of a + b√D; it serves the nesting theorem below. The hypothesis cannot be dropped: the first conjunct at n = 0 is the hypothesis itself. The step computes p_{k+1}² = m + c D q_k² and D q_{k+1}² = m + c p_k² with the same mixed term m = a p_k p_{k+1} + a D q_k q_{k+1}, so each step multiplies the difference by c and exchanges its sides."),
                Law("quadratic-power-cross", "cross_determinant_alternates", "Consecutive cross products",
                    Given("n", cross),
                    "In signed form this is p_{k+1} q_k − p_k q_{k+1} = b c (−c)^k; the two conjuncts are the cases k = 2n and k = 2n + 1. It serves the nesting theorem below. The hypothesis is needed: for D = 2, a = b = 1 the first conjunct at n = 0 reads 2 + c = 3, which forces c = 1. When the denominators are positive, the distance between x_k and x_{k+1} is exactly b c^{k+1} / (q_k q_{k+1}). The induction uses the common two-step recurrence: the term with coefficient 2a cancels, and the remaining term reverses the two factors."),
                Law("quadratic-power-nesting", "strict_nesting_iff", "Any single stage decides the infinite nested chain",
                    Disp(Every(All("n", And(Iff(move, inside), Iff(stage, inside))))),
                    "Stage n states x_{2n} < x_{2n+2} < x_{2n+3} < x_{2n+1} together with x_{2n}² < D < x_{2n+1}², and records that the denominators are positive. The intervals [x_{2n}, x_{2n+1}], [x_{2n+2}, x_{2n+1}] and [x_{2n+2}, x_{2n+3}] are therefore strictly nested, and each step moves exactly one endpoint. No relation between a² and D b² is assumed. Since the condition on the right does not mention n, one upward move x_{2n} < x_{2n+2} at any index, or one stage, forces every stage; if the condition fails, no stage holds. The positivity of q_{2n} is implied by the upward move and is listed for readability. Necessity rests on p_{k+2} q_k − p_k q_{k+2} = 2ab(D q_k² − p_k²): the two cross products share a term, and if D b² ≤ a² then D q_k² ≤ p_k² for every k by induction. Sufficiency takes c = D b² − a² > 0 and combines the cross products with the two-step recurrence and the positivity of every denominator. Both conditions are needed. For D = 2, a = 0, b = 1 the denominator q_1 is 0; for D = 1, a = 2, b = 1 the sequence begins 2, 5/4, 14/13 and decreases. The equality case a² = D b² gives a constant value whenever the denominator is nonzero. These examples are elementary hand calculations."),
                Law("quadratic-power-modulus", "sharp_denominator_modulus", "Lower bound for the denominator product",
                    Given("k", modulus),
                    "The formal statement writes 4a² + c as (a + a)(a + a) + c. The bound arises from q_{k+1} ≥ 2a q_k, which gives q_{k+2} ≥ (4a² + c) q_k. For positive a and c the width of the interval at index k is thus at most c^{k+1} / (2ab (4a² + c)^k), with equality exactly for k = 0 and k = 1. For a > 0 the bound is sharp in the following sense: among geometric lower bounds with the initial constant 2ab² that hold from k = 0 on, none has a base larger than 4a² + c, because equality holds at k = 1. For a = 0 the constant 2ab² is zero and every base works. The hypothesis is needed: for D = 2, a = b = 1 the correct c is 1, and with c = 2 the bound at k = 1 would read 12 ≤ 10. The base is not the asymptotic growth factor. For D = 2 and a = b = c = 1 the widths satisfy 1/(q_k q_{k+1}) ≤ 1/(2·5^k), while the products are 2, 10, 60, 348, 2030 and their successive ratios tend to (1 + √2)² ≈ 5.828; the limit is a classical fact not formalized here."),
                Law("quadratic-power-upper", "denominator_product_upper_bound", "Upper bound for the denominator product",
                    Given("k", ceiling),
                    "The formal statement writes 4a² + c as (a + a)(a + a) + c and 4a² + 2c as (a + a)(a + a) + (c + c). The first step from q_0 q_1 to q_1 q_2 has the exact factor 4a² + c. For every later step, one application of the recurrence inside itself gives q_{k+3} = (4a² + c) q_{k+1} + c (2a q_k), and 2a q_k ≤ q_{k+1} gives the factor 4a² + 2c. This factor is attained at k = 0, where q_3 = (4a² + 2c) q_1, so no smaller factor bounds q_{k+3} / q_{k+1} at every k when a, c > 0. With the lower bound, the width at index k + 1 lies between c^{k+2} / (2ab (4a² + c)(4a² + 2c)^k) and c^{k+2} / (2ab (4a² + c)^{k+1}) when a and c are positive. For D = 2 and a = b = c = 1 this reads 10·5^k ≤ q_{k+1} q_{k+2} ≤ 10·6^k. The hypothesis is needed: for D = 2, a = b = 1 and c = 0 the bound at k = 0 would read 10 ≤ 8.")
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

    private static Formula Every(Formula body) => new Formula.BindMany(FormulaQuantifier.ForAll,
        [Bound("D"), Bound("a"), Bound("b")], body);

    private static Formula Given(string index, Formula body)
    {
        Formula relation = Equal(Add(Square(A), C), Mul(Radicand, Square(B)));
        Formula conclusion = All(index, body);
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
