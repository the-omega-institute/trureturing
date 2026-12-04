using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions.PrimeDigitProducts;

internal sealed class PrimeDigitProblemOneDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation";
    private const string Problem = "gonzalez-robert-hussain-ward-white-2025-problem-1";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Analysis/gonzalezroberthussainwardwhite2025primecf");

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula ClaimBody()
    {
        var n = F.Id("n");
        var d = F.Id("d");
        var x = F.Id("x");
        var k = F.Id("k");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var scale = Seq(SigmaLower, Open, n, Close);
        var sum = Call("S", n, x);
        var maximum = Call("M", n, x);
        return Seq(Exists, Sp, SigmaLower, Colon, Sp, naturals, To, Sp,
            Seq(reals, Underscore, Grp(Seq(Gt, D(0)))), Comma, Sp,
            Exists, Sp, d, Gt, Sp, D(0), Comma, Sp,
            Call("InMeasure", Seq(n, Comma, x, Mapsto, Sp, Frac, Grp(sum), Grp(scale)), d), Land, Sp,
            Exists, Sp, k, Gt, Sp, D(0), Comma, Sp,
            Call("AlmostEverywhere", Seq(x, Comma, n, Mapsto, Sp,
                Frac, Grp(Seq(sum, Minus, maximum)), Grp(scale)), k));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "No positive normalization satisfies both limits in the printed Problem 1.",
        H("The single-digit trim of adjacent prime products"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Module + ".claim"),
                H("The existence statement in arXiv v1"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Operatorname, Grp(F.Id("claim"))), Iff, Sp, Open, ClaimBody(), Close))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("For irrational x in (0, 1), the selected digit equals its continued-fraction digit when prime and equals zero otherwise. S(n, x) sums n adjacent products through the product of selected digits n and n + 1. M(n, x) is the greatest single selected digit among the first n.")),
                    Paragraph(Text("InMeasure denotes convergence as n tends to infinity in restricted Lebesgue measure. AlmostEverywhere denotes convergence as n tends to infinity for Lebesgue-almost every x. The two positive real limits d and k are independently quantified."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("The normalization does not exist"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Open, ClaimBody(), Close))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the reference scale A(n) = n(log log n)² for n at least three. The fixed upper tail at 400 A(n) has Lebesgue measure at most one quarter eventually. A positive limit d in measure then forces the proposed scale to be at most 800 A(n)/d eventually.")),
                    Paragraph(Text("Two-digit cylinder lower bounds and prime reciprocal estimates give a divergent event-mass series at every positive integer multiple of the reference scale. Uniform inverse-branch distortion gives infinitely many such adjacent-product excursions almost surely. A positive adjacent product increases the single-digit-trimmed sum by at least half that product. An almost-sure positive finite limit would instead bound these jumps at the reference scale."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create(Problem), ResolutionKind.Refuted)))));
}
