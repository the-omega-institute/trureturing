using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PrimeProducts;

internal sealed class MarquesTrojovskyConjectureTwoDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/marquestrojovsky2025bonse");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The tail thresholds in Marques–Trojovský Conjecture 2 tend to minus one.",
        H("Marques–Trojovský Conjecture 2"),
        Blocks(
            Definition("primeCount", "Inclusive prime count",
                "For real t, π(t) counts primes with real cast at most t. Lean uses the real cast of Nat.primeCounting at the natural floor of t."),
            Definition("primeAt", "One-based prime index",
                "For each positive natural j, p(j) is Nat.nth Nat.Prime at j minus one. The one-based sequence starts at p(1) = 2."),
            Definition("k", "The Bonse exponent",
                "For a natural n and real x, the exponent is n minus π(n) plus π(n)/π(log n) minus x times π(π(n)). The paper uses natural n at least eight."),
            Definition("E", "The logarithmic error",
                "For a natural n and real x, E(n,x) is θ(p(n)) minus k(n,x) times log p(n+1). Here θ(t) sums log p over primes p at most the real cutoff t."),
            Definition("alpha", "The positivity threshold",
                "Equation (6.2) gives alpha(n) = −E(n,0)/(π(π(n)) log p(n+1)). The slope π(π(n)) log p(n+1) is positive for n at least eight, so this quotient is the infimum of the real x with E(n,x) > 0."),
            Definition("A", "The supremum over the integer tail",
                "Equation (6.4) takes the supremum of alpha(n) over every natural n at least m, for m at least eight. This set contains alpha(m), and convergence of alpha gives an upper bound. Its real supremum agrees with the paper's extended-real supremum."),
            Definition("correction", "The logarithmic correction",
                "For a natural m, the correction is log log m divided by log m. It tends to zero as m tends to infinity."),
            Describe.Lean(DescribeId.Create("marques-trojovsky-conjecture-two-claim"),
                DeclarationHandle.Create(Module + ".claim"), H("The printed Conjecture 2"),
                StatementSource.FromAuthor(Disp(Equal(F.Id("claim"), Parenthesized(Claim())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Section 8, p. 22 of arXiv:2511.13691v1. The eventual equality ranges over natural m tending to infinity and so applies on an eventual subset of m at least eight. The little-o relation compares real sequences on the same filter."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marques-trojovsky-conjecture-two-refutation"),
                DeclarationHandle.Create(Module + ".printedConjecture_refuted"), H("The conjecture is false"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The frozen classical "), Ref("D5/S3/Zeros/GRH.riemannHypothesis"),
                        Text(" supplies the RH parameter in Schoenfeld's bound for ψ at real cutoffs at least 5000. The ψ–θ comparison gives θ(t) − t = o(t/log t). The inclusive Abel identity then gives π(t) = t/log t + t/(log t)^2 + o(t/(log t)^2). Its integral term is t/(log t)^2 + 2t/(log t)^3 + o(t/(log t)^3).")),
                    Paragraph(Text("At the exact next prime p(n+1), π(p(n+1)) equals n+1 and θ(p(n+1)) − θ(p(n)) equals log p(n+1). These identities replace θ(p(n)) with (n − T(p(n+1))) log p(n+1), where T is the Abel integral. Write y = log n and z = log y. After multiplication by y²/n and subtraction of z, π(n)/π(log n) tends to −1 and π(n) − T(p(n+1)) tends to zero. The scaled denominator π(π(n)) tends to one. Thus alpha(n) tends to −1.")),
                    Paragraph(Text("An eventually uniform upper bound on all alpha(n) for n at least m, together with alpha(m) as a lower bound, gives A(m) tending to −1. Both the printed correction and its little-o remainder tend to zero. The conjecture would give A(m) tending to −2, contrary to uniqueness of real limits."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string name, string heading, string description) =>
        Describe.Lean(DescribeId.Create("marques-trojovsky-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(description))), DescribeRole.Definition);

    private static Formula Claim()
    {
        Formula kappa = F.Id("kappa");
        Formula remainder = F.Id("e");
        Formula m = F.Id("m");
        Formula real = F.Id("Real");
        Formula atTop = F.Id("atTop");
        Formula correction = Call("correction", m);
        Formula asymptotic = Call("IsLittleO", atTop, remainder, F.Id("correction"));
        Formula equality = Equal(Call("A", m),
            Add(Add(Seq(Minus, Num(2)), Multiply(kappa, correction)), Call("e", m)));
        Formula onTail = Call("Eventually", atTop,
            Parenthesized(Seq(m, Sp, Mapsto, Sp, equality)));
        return new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("kappa"), real,
            And(Lt(Num(0), kappa),
                new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("e"),
                    new Formula.TypeArrow(F.Id("Nat"), real), And(asymptotic, onTail))));
    }
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
}
