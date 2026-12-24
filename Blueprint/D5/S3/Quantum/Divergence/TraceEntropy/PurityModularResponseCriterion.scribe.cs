using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.TraceEntropy;

internal sealed class PurityModularResponseCriterionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First-order purity loss determines first-order modular energy exactly when the nonzero reference populations take at most two values.",
        H("When purity loss determines modular energy to first order"),
        Blocks(
            Define("population", "population", "Populations of an amplitude vector",
                "For a real amplitude vector a on a finite index set, the population of level i is the squared amplitude at i divided by the sum of all squared amplitudes. These are the diagonal entries of the fully pinched normalized density."),
            Define("deficit", "deficit", "Purity deficit",
                "One minus the sum of the squared populations, that is, one minus the trace of the square of the diagonal density."),
            Define("modular-mean", "modularMean", "Expectation of fixed level energies",
                "The populations of a weighted by a fixed real energy K at each level."),
            Define("purity-response", "purityResponse", "First variation of the purity deficit",
                "The derivative at t = 0 of the purity deficit along the straight amplitude path m + t v."),
            Define("modular-response", "modularResponse", "First variation of the modular energy",
                "The derivative at t = 0 of the expectation of the fixed energies K along the straight amplitude path m + t v. The energies do not vary with t."),
            Define("occupied-values", "occupiedValues", "Values of the occupied populations",
                "The set of population values of the seed m at the levels where its amplitude is nonzero."),
            Describe.Lean(
                DescribeId.Create("purity-modular-response-criterion"),
                DeclarationHandle.Create(Module + "purity_modular_response_criterion"),
                H("At most two occupied populations"),
                StatementSource.FromAuthor(Criterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the index set be finite and let m be a nonzero real amplitude vector, with populations p and with S the set of values of p at the levels where m is nonzero. "
                        + "The energy K at such a level is minus the logarithm of its population. At a level where m vanishes, K is an arbitrary real number. "
                        + "In the formula, Delta G is the purity response and Delta M the modular response, both functions of the direction v, which ranges over all real vectors.")),
                    Paragraph(Text(
                        "Write q for the derivative of the populations at t = 0. It sums to zero and vanishes at the empty levels. Conversely, every such q arises from some direction v. "
                        + "The purity response is minus twice the sum of q times p, and the modular response is the sum of q times K, so the choice of K at the empty levels does not matter.")),
                    Paragraph(Text(
                        "Suppose three levels carry distinct populations x, y and z. The rate q with entries z - y, x - z and y - x at these levels sums to zero and leaves the purity stationary to first order. "
                        + "Its modular response is the negative of the sum (z - y) log x + (x - z) log y + (y - x) log z. This sum is nonzero, since strict concavity of the logarithm prevents three points of its graph from being collinear. "
                        + "Thus the second condition fails, and the first fails with it.")),
                    Paragraph(Text(
                        "If only two values x and y occur, then K is an affine function of p on the occupied levels, and the zero sum of q removes its constant term. This gives the stated constant, "
                        + "which is positive because the logarithm increases. Moving weight from a level with population x to one with population y changes the purity at first order, so no other constant works.")),
                    Paragraph(Text(
                        "The same transfer of weight changes the modular energy at first order, because the logarithm is injective. "
                        + "Hence the purity response vanishes in every direction exactly when one value occurs, and so does the modular response. In that case every constant works.")),
                    Paragraph(Text(
                        "The bound two cannot be raised: every seed with three or more occupied values violates both conditions. The hypothesis that m is nonzero excludes the seed that defines no density. "
                        + "The concavity mechanism is known, and the criterion is an elementary first-order form of it. Berry and Sanders, in Bounds on general entropy measures (arXiv:quant-ph/0305059, Lemma 4), "
                        + "show that stationary points of the Shannon entropy at fixed sum of squares have at most two distinct nonzero probabilities. "
                        + "Dall'Arno and Buscemi, in Tradeoff relations between accessible information, informational power, and purity (arXiv:1801.05185, Lemma 2), "
                        + "show that extrema of the von Neumann entropy at fixed purity have at most two distinct nonzero eigenvalues."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Define(string id, string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))),
            DescribeRole.Definition);

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Criterion()
    {
        var m = F.Id("m");
        var k = F.Id("K");
        var p = F.Id("p");
        var i = F.Id("i");
        var v = F.Id("v");
        var c = F.Id("c");
        var x = F.Id("x");
        var y = F.Id("y");
        var s = F.Id("S");
        Formula Sub(Formula a) => Seq(a, Underscore, Grp(i));
        Formula gain = new Formula.Apply(Seq(Delta, Sp, F.Id("G")), [v]);
        Formula modular = new Formula.Apply(Seq(Delta, Sp, F.Id("M")), [v]);
        Formula kappa = Seq(Frac, Grp(Apply("log", x), Minus, Apply("log", y)),
            Grp(D(2), Open, x, Minus, y, Close));
        Formula proportional = Seq(Forall, Sp, v, Comma, Sp, modular, Eq, c, Sp, gain);
        Formula few = Seq(Apply("card", s), Sp, Le, Sp, D(2));
        Formula one = Seq(Apply("card", s), Sp, Le, Sp, D(1));
        return Disp(new Formula.Aligned([
            Seq(m, Sp, Neq, Sp, D(0), Sp, Land, Sp, Open, Forall, Sp, i, Comma, Sp, Sub(m), Sp, Neq, Sp, D(0), Sp,
                Rightarrow, Sp, Sub(k), Eq, Minus, Apply("log", Sub(p)), Close, Sp, Rightarrow),
            Seq(Open, Open, Exists, Sp, c, Comma, Sp, proportional, Close, Sp, Leftrightarrow, Sp, few, Close, Sp, Land),
            Seq(Open, Open, Forall, Sp, v, Comma, Sp, gain, Eq, D(0), Sp, Rightarrow, Sp, modular, Eq, D(0), Close, Sp,
                Leftrightarrow, Sp, few, Close, Sp, Land),
            Seq(Open, Forall, Sp, x, Comma, Sp, y, Comma, Sp, x, Sp, Neq, Sp, y, Sp, Land, Sp, s, Eq,
                OpenBrace, x, Comma, Sp, y, CloseBrace, Sp, Rightarrow, Sp, D(0), Sp, Lt, Sp, kappa, Sp, Land, Sp,
                Forall, Sp, c, Comma, Sp, Open, Open, proportional, Close, Sp, Leftrightarrow, Sp, c, Eq, kappa, Close, Close, Sp, Land),
            Seq(Open, Open, Forall, Sp, v, Comma, Sp, gain, Eq, D(0), Close, Sp, Leftrightarrow, Sp, one, Close, Sp, Land),
            Seq(Open, Open, Forall, Sp, v, Comma, Sp, modular, Eq, D(0), Close, Sp, Leftrightarrow, Sp, one, Close),
        ]));
    }
}
