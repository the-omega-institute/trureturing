using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaAnalytic;

internal sealed class GaoHurwitzLowerBoundRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/ZetaAnalytic/GaoHurwitzLowerBoundRefutation";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Zeros/gao2026hurwitzdigamma");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Gao's strict lower bound fails at one half for a positive integer Hurwitz parameter.",
        H("A counterexample to Gao's Hurwitz zeta inequality"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Module + ".claim"),
                H("Gao's Conjecture 2"), StatementSource.FromAuthor(Disp(Claim())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("For every positive real parameter q, Fq(s) = ζ(s,q) − ψ(1−s) "
                        + "on I = (0,1), where ζ is the classical Hurwitz zeta function and ψ is "
                        + "the digamma function. The Hurwitz value is obtained from the parameter "
                        + "r = q − m in (0,1], where m = ⌈q⌉ − 1, by subtracting the first m terms "
                        + "of the Dirichlet series at r. This gives the series at q for Re(s) > 1 "
                        + "and its analytic continuation away from s = 1.")),
                    Paragraph(Text("Fq(0) uses the same expression at zero. The finite limit L "
                        + "is taken from the left at one. The chord C(q,L,s) is "
                        + "Fq(0) + (L − Fq(0))s. Best possible means that this chord is "
                        + "pointwise at most every affine upper bound a + bs on I."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("The strict lower bound fails"), StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At s = 1/2 and q = 1 + N² for a positive natural number N, "
                        + "the Hurwitz shift subtracts the sum of 1/√j for j from 1 through N² "
                        + "from F₁(1/2). Each summand is at least 1/N, so the sum is at least N.")),
                    Paragraph(Text("Choose N > max(0, F₁(1/2) − 1/2). Then q is positive and "
                        + "Fq(1/2) ≤ F₁(1/2) − N < 1/2, contradicting the strict lower "
                        + "inequality in the conjecture."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("gao-2026-hurwitz-zeta-digamma-lower-bound"), ResolutionKind.Refuted)))));

    private static Formula Claim()
    {
        var q = F.Id("q");
        var s = F.Id("s");
        var limit = F.Id("L");
        var a = F.Id("a");
        var b = F.Id("b");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var interval = F.Id("I");
        var function = new Formula.Subscript(F.Id("F"), q);
        var value = new Formula.Apply(function, [s]);
        var chord = Call("C", q, limit, s);
        var affine = new Formula.Binary(a, FormulaBinaryOperator.Add,
            new Formula.Binary(b, FormulaBinaryOperator.Multiply, s));
        var leftLimit = Seq(new Formula.Subscript(Lim, Seq(s, To, new Formula.Power(D(1), Minus))),
            Sp, value, Sp, Eq, Sp, limit);
        var strictBounds = All("s", interval, new Formula.RelationChain(FormulaRelationOperator.LessThan,
            [s, value, chord]));
        var affineUpperBound = All("s", interval, new Formula.Relation(value,
            FormulaRelationOperator.LessThanOrEqual, affine));
        var chordUpperBound = All("s", interval, new Formula.Relation(chord,
            FormulaRelationOperator.LessThanOrEqual, affine));
        var optimality = new Formula.BindMany(FormulaQuantifier.ForAll,
            [new(FormulaIdentifier.Create("a"), reals), new(FormulaIdentifier.Create("b"), reals)],
            Par(new Formula.Logic(Par(affineUpperBound), FormulaLogicOperator.Implies, Par(chordUpperBound))));

        return new Formula.Aligned([
            Seq(F.Id("claim"), Sp, Amp, Iff, Sp, Forall, Sp, q, Sp, InMacro, Sp, reals,
                Comma, Sp, D(0), Lt, q, Sp, Implies),
            Seq(Amp, Quad, Par(Call("StrictConvexOn", interval, function)), Sp, Land, Sp,
                Par(Call("StrictMonoOn", interval, function)), Sp, Land),
            Seq(Amp, Quad, Open, Exists, Sp, limit, Sp, InMacro, Sp, reals, Comma, Sp,
                leftLimit, Sp, Land, Sp, Par(strictBounds), Sp, Land),
            Seq(Amp, Quad, Par(optimality), Close),
        ]);
    }

    private static Formula Par(Formula body) => Seq(Open, body, Close);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula All(string variable, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(variable), domain, body);
}
