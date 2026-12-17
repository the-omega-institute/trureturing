using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.SymmetricDiophantine;

internal sealed class MiskaUlasLargestCoordinateBoundDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/miskaulas2022sigma");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Miska–Ulas quartic bounds the largest coordinate of every positive, nondecreasing integer tuple of length n ≥ 4 that satisfies σ₃ = σₙ.",
        H("The largest-coordinate bound of Miska–Ulas Conjecture 4.8"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("miska-ulas-largest-coordinate-le"),
                DeclarationHandle.Create("D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargestCoordinateBound.largest_coordinate_le"),
                H("The largest coordinate is at most the proposed quartic"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The conclusion is the second inequality on p. 16 of arXiv:2203.03942v1. The tuple uses zero-based Fin n indices, so the last index has value n − 1. The entries are positive and nondecreasing. The two equalities identify the same natural number m with the evaluations of the third and nth elementary symmetric polynomials. The bound is evaluated over ℚ.")),
                    Paragraph(Text("Write the last two entries as c ≤ d and let Z be the preceding multiset of length N = n − 2. Set A = ∏Z − σ₁(Z), B = σ₂(Z), and C = σ₃(Z). The equation gives Acd = B(c + d) + C and Ac − B ≥ 1. For N ≥ 32, shifted elementary symmetric sums bound d when A ≤ N². For A > N², estimates based on the maximum prefix entry bound B/(A max Z) away from one at each order and control d.")),
                    Paragraph(Text("For 4 ≤ n ≤ 33, a certificate checks nondecreasing prefixes. The ratio σ₃/σₙ is nonincreasing in each positive coordinate, so the least admissible completion supplies a pruning bound. At the final two entries, (Ac − B)(Ad − B) = B² + AC gives the exact divisibility check. Lean verifies every finite-order certificate using decidability.")),
                    Paragraph(Text("The separate degree-six bound on m has a counterexample at n = 11. The counterexample family attains the quartic for every n ≥ 4."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("miska-ulas-2022-conjecture-4-8-largest-coordinate"),
                    ResolutionKind.Proved))),
        [DocumentEdge.NarrativeReference.ToDocument(GidRef.Create("D5/S3/Arith/MiskaUlasSigmaThreeBound"))]));

    private static Formula Named(string name) => Seq(Operatorname,
        Grp(Seq([.. name.Split('.').SelectMany((part, index) =>
            index == 0 ? new[] { F.Id(part) } : new[] { Dot, F.Id(part) })])));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Named(name), [.. args]);
    private static Formula App(Formula function, Formula argument) => new Formula.Apply(function, [argument]);
    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, variable, Colon, Sp, type, Comma, Sp, body);
    private static Formula Arrow(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula Equal(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Leq(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Nats() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Rats() => Seq(Mathbb, Grp(F.Id("Q")));
    private static Formula Cast(Formula value) => Parenthesized(Seq(value, Colon, Sp, Rats()));
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Sub(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Mul(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula value, byte exponent) => new Formula.Power(value, D(exponent));
    private static Formula Elementary(Formula n, Formula x, Formula degree) =>
        Call("MvPolynomial.eval", x, Call("MvPolynomial.esymm", Call("Fin", n), Nats(), degree));

    private static Formula Statement()
    {
        Formula n = F.Id("n"), x = F.Id("X"), i = F.Id("i"), m = F.Id("m"), nq = Cast(n);
        Formula quartic = Add(Sub(Add(Sub(Mul(D(2, 7), Pow(nq, 4)),
            Mul(D(1, 9, 0), Pow(nq, 3))), Mul(D(4, 7, 1), Pow(nq, 2))),
            Mul(D(5, 0, 0), nq)), D(2, 1, 6));
        Formula lastIndex = Seq(Langle, Sp, Sub(n, D(1)), Rangle);
        Formula conclusion = Leq(Cast(App(x, lastIndex)),
            Mul(new Formula.Fraction(D(1), D(1, 2)), Parenthesized(quartic)));
        Formula positive = All(i, Call("Fin", n),
            new Formula.Relation(D(0), FormulaRelationOperator.LessThan, App(x, i)));
        return All(n, Nats(), Arrow(Leq(D(4), n),
            All(x, Seq(Call("Fin", n), Sp, To, Sp, Nats()), Arrow(positive, Arrow(Call("Monotone", x),
                All(m, Nats(), Arrow(Equal(m, Elementary(n, x, D(3))),
                    Arrow(Equal(m, Elementary(n, x, n)), conclusion))))))));
    }
}
