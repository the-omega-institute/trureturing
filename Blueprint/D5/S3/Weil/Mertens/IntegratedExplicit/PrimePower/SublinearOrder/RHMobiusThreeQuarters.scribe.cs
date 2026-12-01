using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder;

internal sealed class RHMobiusThreeQuartersDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/Mertens/IntegratedExplicit/PrimePower/SublinearOrder/RHMobiusThreeQuarters";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A three-quarter exponent for the signed RH prime window",
        H("Balance the damped degree prefix against the high-frequency tail"),
        Blocks(
        Describe.Lean(DescribeId.Create("rh-mobius-prime-window-three-quarters"),
            DeclarationHandle.Create(Owner + ".prime_window_mobius_three_quarters_of_rh"),
            H("The signed prime-window bound with arbitrary exponent slack"), StatementSource.FromAuthor(WindowEstimate()), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("The window estimate takes its RH argument from the frozen theorem D5/S3/Zeros/GRH.riemannHypothesis, which puts every nontrivial zero in the spectral primitives on the critical line. The window discrepancy is the integral of "
                    + "max(−primeTail(x),0)/sqrt(x) on [a,B] minus 2 log(B/a). The tail primeTail(x) integrates "
                    + "(θ(t)−t)/t² over t>x, where θ(t) sums log p over primes p≤t.")),
                Paragraph(Text("The zero series use all actual nontrivial zero occurrences, "
                    + "each repeated according to its analytic multiplicity. The ordinary primitive P(x) "
                    + "is the real part of the sum of exp(i Im(ρ) log x)/(ρ(1−ρ)i Im(ρ)). "
                    + "The degree-n root primitive Pₙ(x) is the real part of the sum of "
                    + "2n² x^(ρ/n−1/2)/(ρ(n−ρ)(n−2ρ)), for x>0.")),
                Paragraph(Text("The signed residual E(m,a,B) subtracts P(B)−P(a) from the "
                    + "window discrepancy and then subtracts both signed correction sums. "
                    + "For 3≤n≤m, the first sum uses −2 μ(n)n²/((n−1)(n−2)) multiplied by "
                    + "a^(1/n−1/2)−B^(1/n−1/2). For 2≤n≤m and 2n<m+1, the second sum "
                    + "uses −μ(n) multiplied by Pₙ(B)−Pₙ(a).")),
                Paragraph(Text("Write q=m+1 and η=min(ε/3,1/12). The ordinary Möbius prefix exponent 1/2+η controls the "
                    + "arithmetic and near-range terms. The normalized omitted density for u≥q has three costs: "
                    + "q^(1/2+η)(H+1)^(1/2+η), (H+1)^(1+η), and q H^(η−1/2).")),
                Paragraph(Text("Take H=floor(q^(1/2)). The upper bound for H+1 controls the first two costs. The lower "
                    + "bound H≥q^(1/2)/2 controls the negative power. They are bounded by constants times "
                    + "q^(3/4+2η), independent of u.")),
                Paragraph(Text("Integrate the density against exp(−(1/2−1/q)u) between log a and log B. This gives the "
                    + "original endpoint gap for every allowed real pair a≤B, with value zero at equality."))),
            DescribeRole.Theorem))));

    private static Formula Bind(FormulaQuantifier quantifier, string name, string domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), F.Seq(F.Mathbb, F.Grp(F.Id(domain))), body);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula WindowEstimate()
    {
        var m = F.Id("m");
        var a = F.Id("a");
        var b = F.Id("B");
        var t = F.Id("T");
        var k = F.Id("K");
        var residual = new Formula.FunctionCall(FormulaIdentifier.Create("E"), [m, a, b]);
        var rate = Subtract(new Formula.Fraction(F.D(1), Add(m, F.D(1))),
            new Formula.Fraction(F.D(1), F.D(2)));
        var gap = Subtract(new Formula.Power(a, rate), new Formula.Power(b, rate));
        var epsilon = F.Id("epsilon");
        var exponent = Add(new Formula.Fraction(F.D(3), F.D(4)), epsilon);
        var coefficient = Multiply(k, new Formula.Power(m, exponent));
        var bound = Le(new Formula.Absolute(residual), Multiply(coefficient, gap));
        var positive = new Formula.Relation(F.D(0), FormulaRelationOperator.LessThan, k);
        var windows = Bind(FormulaQuantifier.ForAll, "a", "R",
            Bind(FormulaQuantifier.ForAll, "B", "R", Imp(And(Le(t, a), Le(a, b)), bound)));
        var orders = Bind(FormulaQuantifier.ForAll, "m", "N", Imp(Le(F.D(2), m), windows));
        var constants = Bind(FormulaQuantifier.Exists, "T", "R",
            Bind(FormulaQuantifier.Exists, "K", "R", And(And(Le(F.D(2), t), positive), orders)));
        var slack = new Formula.Relation(F.D(0), FormulaRelationOperator.LessThan, epsilon);
        return F.Disp(Imp(F.Id("RH"),
            Bind(FormulaQuantifier.ForAll, "epsilon", "R", Imp(slack, constants))));
    }
}
