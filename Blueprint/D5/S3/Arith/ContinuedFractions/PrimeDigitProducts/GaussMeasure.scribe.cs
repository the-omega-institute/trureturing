using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions.PrimeDigitProducts;

internal sealed class PrimeDigitGaussMeasureDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure";
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula FracOver(Formula denominator) => Seq(Frac, Grp(D(1)), Grp(denominator));

    public DocumentDefinition Create()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var s = F.Id("s");
        var x = F.Id("x");
        var q = F.Id("q");
        var law = F.Id("G");
        var cylinder = Call("C", a, b);
        var logTwo = Seq(Log, Sp, D(2));
        var inverseVolume = FracOver(Seq(q, Open, q, Plus, a, Close));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Gauss invariance and two-digit cylinders",
            H("Gauss invariance and two-digit cylinders"),
            Blocks(
                Describe.Lean(DescribeId.Create("gauss-measure-preserving"), DeclarationHandle.Create(Module + ".gauss_measurePreserving"),
                    H("Invariance of Gauss measure"),
                    StatementSource.FromAuthor(Disp(Call("MeasurePreserving", F.Id("T"), law, law))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("T is the Gauss map. The measure G has density 1/((1+x) log 2) on (0, 1) with respect to Lebesgue measure."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("gauss-measure-lebesgue-bounds"), DeclarationHandle.Create(Module + ".gaussMeasure_lebesgue_bounds"),
                    H("Comparison with Lebesgue measure"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, s, Comma, Sp, Call("MeasurableSet", s), Implies, Sp,
                    Seq(Call("OfReal", FracOver(Seq(D(2), logTwo))), Cdot, Sp, Call("Lebesgue", s)),
                    Le, Sp, Call("G", s), Le, Sp,
                    Seq(Call("OfReal", FracOver(logTwo)), Cdot, Sp, Call("Lebesgue", s))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Lebesgue(s) is the Lebesgue measure of s restricted to (0, 1). OfReal is the map from the reals to the extended nonnegative reals."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("cylinder-two-volume"), DeclarationHandle.Create(Module + ".cylinder_two_volume"),
                    H("Exact volume of a two-digit cylinder"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, a, Comma, b, InMacro, Sp, Naturals, Comma, Sp,
                    D(0), Lt, Sp, a, Land, Sp, D(0), Lt, Sp, b, Implies, Sp,
                    Call("Volume", cylinder), Eq, Sp, Call("OfReal", inverseVolume)))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("C(a, b) is the cylinder of the raw digit word [a, b]. Set q = ab + 1 in the real numbers."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("cylinder-two-mass"), DeclarationHandle.Create(Module + ".cylinder_two_mass"),
                    H("Two-digit Gauss mass bounds"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, a, Comma, b, InMacro, Sp, Naturals, Comma, Sp,
                    D(0), Lt, Sp, a, Land, Sp, D(0), Lt, Sp, b, Implies, Sp,
                    Call("OfReal", Seq(FracOver(Seq(Open, D(1), Plus, FracOver(a), Close, logTwo)),
                        Cdot, Sp, inverseVolume)),
                    Le, Sp, Call("G", cylinder), Le, Sp,
                    Call("OfReal", Seq(FracOver(logTwo), Cdot, Sp, inverseVolume))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Here q = ab + 1. On the cylinder, x ≤ 1/a, which gives the stated lower density bound."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("two-prime-event-mass"), DeclarationHandle.Create(Module + ".two_prime_event_mass"),
                    H("Mass of a prime-selected digit pair"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, a, Comma, b, InMacro, Sp, Naturals, Comma, Sp,
                        Call("Prime", a), Land, Sp, Call("Prime", b), Implies, Sp,
                        Call("G", Seq(OpenBrace, x, Bar, Sp, Call("SelectedDigit", D(0), x), Eq, Sp, a,
                            Land, Sp, Call("SelectedDigit", D(1), x), Eq, Sp, b, CloseBrace)),
                        Eq, Sp, Call("G", cylinder)))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("SelectedDigit uses zero-based indices and replaces each nonprime raw digit by zero. G is the Gauss measure and C(a, b) is the raw cylinder."))),
                    DescribeRole.Theorem))));
    }
}
