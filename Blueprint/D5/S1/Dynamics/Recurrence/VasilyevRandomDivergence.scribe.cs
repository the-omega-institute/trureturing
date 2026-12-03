using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Recurrence;

internal sealed class VasilyevRandomDivergenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Dynamics/Recurrence/VasilyevRandomDivergence";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/vasilyev2026upordown");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Above the Bernoulli drift threshold, the up-down map almost surely has a divergent orbit.",
        H("Divergent orbits of random up-down maps"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("vasilyev-random-positive-vertices"),
                DeclarationHandle.Create(Module + ".Positive"),
                H("Positive vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The graph has one vertex for each positive integer."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("vasilyev-random-site-law"),
                DeclarationHandle.Create(Module + ".siteLaw"),
                H("Independent labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For p in the closed unit interval, take the product over all positive "
                    + "vertices of the Bernoulli law on Booleans with mass p at true. "
                    + "The random set consists of the vertices labeled true."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("vasilyev-random-site-map"),
                DeclarationHandle.Create(Module + ".positiveSiteMap"),
                H("The up-down map"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Restrict the set map to the positive integers. At x it takes the ceiling "
                    + "of 3x/2 if x is labeled true and the ceiling of x/2 otherwise. "
                    + "Both steps preserve positivity."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("vasilyev-random-divergence-limit"),
                DeclarationHandle.Create(Module + ".divergence_probability_tendsto_one"),
                H("Divergence probability from a large start"),
                StatementSource.FromAuthor(Disp(LimitStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Fix p strictly above log base 3 of 2 in the closed unit interval. "
                        + "For each deterministic positive start x + 1, consider the probability "
                        + "that the orbit tends to infinity. This probability tends to one as x tends to infinity. "
                        + "Here I is the closed unit interval, P is the positive integers, succVertex(x) "
                        + "is x + 1 as a member of P, and val takes the underlying number of a subtype element.")),
                    Paragraph(Text(
                        "The first repeated vertex has the same distribution of stopping words as in the "
                        + "model with a fresh independent label at each step. Each first-repeat word tests "
                        + "distinct vertices, so its site and time cylinders have equal probability.")),
                    Paragraph(Text(
                        "For a block of length n with a up steps and initial vertex y, multiplying the "
                        + "endpoint by 2 to the power n gives 3 to the power a times y plus a nonnegative "
                        + "remainder at most 3 to the power n minus 2 to the power n. A return requires "
                        + "negative log gain and y below 3 to the power n. Positive drift gives a contracting "
                        + "exponential moment. A geometric bound controls the failure of a growing prefix "
                        + "envelope, and on that envelope the required return length grows with the starting "
                        + "vertex and the block position. Summing the return bounds gives a probability "
                        + "tending to zero. An orbit of distinct natural numbers tends to infinity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("vasilyev-random-divergence-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Almost-sure existence of a divergent orbit"),
                StatementSource.FromAuthor(Disp(ExistenceStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Question 7.8 asks whether the random sets of Proposition 3.9(b) with "
                        + "p strictly above log base 3 of 2 almost surely give a map with a divergent orbit "
                        + "from some positive integer. Proposition 3.9(b) specifies p in the open "
                        + "unit interval. The theorem also includes p = 1.")),
                    Paragraph(Text(
                        "The existence event contains the divergence event from each deterministic positive "
                        + "start. Its probability is therefore at least the limit of those individual "
                        + "probabilities, which is one."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("vasilyev-2026-random-divergence-question-7-8"),
                    ResolutionKind.Proved)))));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Vertices => F.Id("P");
    private static Formula Labels => new Formula.TypeArrow(Vertices, F.Id("Bool"));
    private static Formula AtTop => Call("atTop");

    private static Formula LimitStatement()
    {
        Formula p = F.Id("p"), x = F.Id("x");
        Formula start = Call("succVertex", x);
        Formula probability = Probability(p, Diverges(start));
        return Supercritical(Call("Tendsto", LambdaOf("x", Naturals, probability),
            AtTop, Call("nhds", D(1))));
    }

    private static Formula ExistenceStatement() =>
        Supercritical(new Formula.Relation(
            Probability(F.Id("p"), new Formula.Bind(FormulaQuantifier.Exists,
                FormulaIdentifier.Create("x"), Vertices, Diverges(F.Id("x")))),
            FormulaRelationOperator.Equal, D(1)));

    private static Formula Supercritical(Formula body)
    {
        Formula threshold = new Formula.Fraction(Call("log", D(2)), Call("log", D(3)));
        Formula premise = new Formula.Relation(threshold, FormulaRelationOperator.LessThan,
            Call("val", F.Id("p")));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("p"), F.Id("I"),
            new Formula.Logic(premise, FormulaLogicOperator.Implies, body));
    }

    private static Formula Probability(Formula p, Formula predicate) =>
        new Formula.Apply(Call("siteLaw", p),
            [Seq(OpenBrace, F.Id("s"), Colon, Sp, Labels, Sp, Mid, Sp, predicate, CloseBrace)]);

    private static Formula Diverges(Formula start)
    {
        Formula orbit = Call("val", Call("iterate", Call("positiveSiteMap", F.Id("s")), F.Id("n"), start));
        return Call("Tendsto", LambdaOf("n", Naturals, orbit), AtTop, AtTop);
    }

    private static Formula LambdaOf(string name, Formula type, Formula body) =>
        Seq(LambdaLower, Sp, Parenthesized(Seq(F.Id(name), Colon, Sp, type)),
            Sp, Mapsto, Sp, Parenthesized(body));

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);

    private static Formula Call(string name, params Formula[] arguments) =>
        arguments.Length == 0
            ? Seq(Operatorname, Grp(F.Id(name)))
            : new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
