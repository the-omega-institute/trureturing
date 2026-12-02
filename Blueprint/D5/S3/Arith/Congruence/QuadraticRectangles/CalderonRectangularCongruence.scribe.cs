using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Congruence.QuadraticRectangles;

internal sealed class CalderonRectangularCongruenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Calderon's rectangular ratios satisfy the adjacent-scale congruence and converge in the integral order.",
        H("Calderon's Inert Quadratic Rectangular Congruence"),
        Blocks(
            Describe.Lean(DescribeId.Create("calderon-quadratic-order-embedding"), Handle("intoK"),
                H("Embedding of the integral order"),
                StatementSource.FromAuthor(Disp(Parameters(Call("hasType", Call("intoK", P, T, N),
                    Call("RingHom", Call("R", P, T, N), Call("K", P, T, N))), false))),
                AssessedProvenance.FromRepo(Note),
                Blocks(Paragraph(Text("For a prime p and integers T,N, R is the adjoin-root ring of X^2-TX+N over the p-adic integers. K is the quadratic algebra of the same polynomial over the p-adic field. The map uses the existing coordinate equivalence and includes each coordinate into the field. It is injective and sends the distinguished root to omega. Under Admissible, a square root of the discriminant in the p-adic field would be integral and would reduce to a square root modulo p. Completing the square then excludes a root of X^2-TX+N in the p-adic field, so K is a field."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("calderon-source-ratio"), Handle("sourceRatio"),
                H("Rectangular ratio in the basis (1, omega)"),
                StatementSource.FromAuthor(Disp(Parameters(Coordinates(new Formula.Relation(
                    Call("sourceRatio", P, T, N, V("A"), V("B"), V("C"), V("D")),
                    FormulaRelationOperator.Equal, Ratio())), true))),
                AssessedProvenance.FromLiterature(Note),
                Blocks(Paragraph(Text("Equation (6.2) uses the fixed ordered basis (1, omega). The numerator subtracts n+m*omega from A+B*omega with 0 <= n < C and 0 <= m < D. The denominator uses 1 <= n <= C and 1 <= m <= D. Lean implements the latter by adding one to each Fin coordinate. The prime instance and Admissible provide the field operations used by the quotient. Every denominator factor has positive first coordinate."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("calderon-padic-order-convergence"), Handle("padicOrder_tendsto_iff"),
                H("Convergence in the integral order"),
                StatementSource.FromAuthor(Disp(Parameters(
                    All("f", Call("Function", Nat, Order), All("l", Order,
                        Logic(Tends(V("f"), V("l")), FormulaLogicOperator.Iff, EventualDivisibility()))), false))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every prime p and integers T,N, take the topology induced by the two p-adic coordinates in the chosen basis. A sequence f tends to l precisely when for each n, all sufficiently late differences f(k)-l are divisible by p^n in R."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("calderon-conjecture-64"), Handle("conjecture64"),
                H("Conjecture 6.4"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Note),
                Blocks(
                    Paragraph(Text("The source fixes integers T,N, a prime p > 5, negative discriminant T^2-4N, p not dividing the discriminant, and Legendre symbol -1. The four natural coordinates satisfy A >= C >= 1 and B >= D >= 1. The difference clause starts at k=1 and the lift is defined for every k, including zero. The map intoK is injective, so the difference witness gives divisibility of the difference of the integral lifts.")),
                    Paragraph(Text("Calderon's Section 6.1 sketches the Newton-identity and translated-block reduction from the two reciprocal moments. Reversing the two numerator indices gives the translate by (A-C,B-D) of the positive denominator grid. Counting the simultaneous coordinate multiples of p gives integral lifts. The adjacent-scale recurrence cancels the common powers of p, leaving products of units. Both frozen moment bounds give the p^(3k) congruence on each translated unit block. Tiling the filtered rectangles and telescoping the differences give the claimed congruence and a Cauchy sequence in both complete p-adic coordinates.")),
                    Paragraph(Text("For (T,N)=(0,1) and omega=i, the inert primes in scope are p > 5 with p congruent to 3 modulo 4. The Gaussian congruence and convergence are Calderon's Theorem 1.2 and Corollary 6.2. Lemma 2.1, Lemmas 3.2 and 3.3, and equation (3.8) supply the Gaussian antecedents for integrality, translated blocks and cancellation."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("calderon-2026-quadratic-order-rectangular-congruence"),
                    ResolutionKind.Proved)))));

    private static Formula Ratio()
    {
        Formula n = V("n"), m = V("m"), w = V("omega");
        Formula alpha = Binary(V("A"), FormulaBinaryOperator.Add, Binary(V("B"), FormulaBinaryOperator.Multiply, w));
        Formula grid = Binary(n, FormulaBinaryOperator.Add, Binary(m, FormulaBinaryOperator.Multiply, w));
        return new Formula.Fraction(
            Seq(new Formula.Subscript(F.Prod, Call("zeroBasedGrid", n, m, V("C"), V("D"))),
                Sp, Open, Binary(alpha, FormulaBinaryOperator.Subtract, grid), Close),
            Seq(new Formula.Subscript(F.Prod, Call("positiveGrid", n, m, V("C"), V("D"))),
                Sp, Open, grid, Close));
    }

    private static Formula Coordinates(Formula body) =>
        All("A", Nat, All("B", Nat, All("C", Nat, All("D", Nat, body))));
    private static Formula Statement()
    {
        Formula k = V("k"), l = V("l"), w = V("w");
        Formula difference = Sub(Ratio(k), Ratio(Sub(k, Num(1))));
        Formula modulus = new Formula.Power(Call("castR", P),
            new Formula.Binary(Num(3), FormulaBinaryOperator.Multiply, k));
        Formula step = All("k", Nat, Logic(
            new Formula.Relation(Num(1), FormulaRelationOperator.LessThanOrEqual, k),
            FormulaLogicOperator.Implies, Exists("w", Order,
                Eq(difference, Call("intoK", P, V("T"), V("N"), new Formula.Binary(modulus, FormulaBinaryOperator.Multiply, w))))));
        Formula lifts = Exists("f", Call("Function", Nat, Order), Exists("l", Order,
            Logic(All("k", Nat, Eq(Ratio(k), Call("intoK", P, V("T"), V("N"), Call("f", k)))),
                FormulaLogicOperator.And, Tends(V("f"), l))));
        Formula bounds = Logic(Logic(Le(Num(1), V("C")), FormulaLogicOperator.And, Le(Num(1), V("D"))),
            FormulaLogicOperator.And, Logic(Le(V("C"), V("A")), FormulaLogicOperator.And, Le(V("D"), V("B"))));
        Formula claim = Logic(bounds, FormulaLogicOperator.Implies, Logic(step, FormulaLogicOperator.And, lifts));
        return Parameters(All("A", Nat, All("B", Nat, All("C", Nat, All("D", Nat, claim)))), true);
    }

    private static Formula EventualDivisibility() =>
        All("n", Nat, Exists("j", Nat, All("k", Nat, Logic(Le(V("j"), V("k")), FormulaLogicOperator.Implies,
            new Formula.Relation(new Formula.Power(Call("castR", P), V("n")),
                FormulaRelationOperator.Divides, Sub(Call("f", V("k")), V("l")))))));
    private static Formula Parameters(Formula body, bool admissible) =>
        All("p", Nat, Seq(OpenBracket, Call("Fact", Call("Prime", P)), CloseBracket, Comma, Sp,
            All("T", new Formula.Integers(), All("N", new Formula.Integers(), admissible
                ? Seq(OpenBracket, Call("Fact", Call("Admissible", P, V("T"), V("N"))),
                    CloseBracket, Comma, Sp, body)
                : body))));
    private static Formula Ratio(Formula k)
    {
        Formula scale = new Formula.Power(P, k);
        return Call("sourceRatio", P, V("T"), V("N"), Multiply(scale, V("A")), Multiply(scale, V("B")),
            Multiply(scale, V("C")), Multiply(scale, V("D")));
    }
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Tends(Formula f, Formula l) =>
        Call("Tendsto", f, V("atTop"), Call("nhds", Call("padicOrderTopology", P, V("T"), V("N")), l));
    private static Formula Bind(FormulaQuantifier q, string name, Formula type, Formula body) =>
        new Formula.Bind(q, FormulaIdentifier.Create(name), type, body);
    private static Formula All(string name, Formula type, Formula body) => Bind(FormulaQuantifier.ForAll, name, type, body);
    private static Formula Exists(string name, Formula type, Formula body) => Bind(FormulaQuantifier.Exists, name, type, body);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), op, Seq(Open, b, Close));
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [..args]);
    private static Formula P => V("p");
    private static Formula T => V("T");
    private static Formula N => V("N");
    private static Formula Binary(Formula a, FormulaBinaryOperator op, Formula b) =>
        new Formula.Binary(a, op, b);
    private static Formula Nat => new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
    private static Formula Order => Call("R", P, V("T"), V("N"));
    private static DeclarationHandle Handle(string name) => DeclarationHandle.Create(
        "D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence." + name);
    private static LibraryNoteRef Note => LibraryNoteRef.Create("D5/L/QuadraticForms/calderon2026rectangular");
}
