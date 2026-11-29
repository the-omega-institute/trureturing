using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Hyperbolic;

internal sealed class BariczBhayoVuorinenArcsinhTuranDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/bariczbhayovuorinen2015generalizedinverse");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An entropy gap proves the strict unit-step Turán inequality for generalized arcsinh.",
        H("Strict Turán inequality for generalized arcsinh"), Blocks(
            Describe.Lean(DescribeId.Create("arcsinh-turan-result"),
                DeclarationHandle.Create("D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhTuran.result"),
                H("The unit-step Turán inequality"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The result is the Turán inequality in Filomat Conjecture 2.4. For p>0, arcsinhₚ(x) is the integral of (1+tᵖ)^(−1/p) from 0 to x.")),
                    Paragraph(Text("The change of variables t=exp(s) gives a kernel on s≤log(x). Weighted arithmetic–geometric mean bounds the kernel's logarithm by an affine function of s minus binary entropy divided by p. Choosing the equality weight at the interpolated point yields a positive correction from strict convexity of the reciprocal parameter.")),
                    Paragraph(Text("Prékopa–Leindler bounds the geometric mean of the endpoint integrals by the integral of the penalized kernel. The penalty is strict on the half-line of integration, which has positive measure. At the midpoint of p−1 and p+1, squaring the resulting strict inequality gives the claimed formula."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("baricz-bhayo-vuorinen-2015-arcsinh-turan"),
                    ResolutionKind.Proved)))));

    private static Formula Arcsinh(Formula p, Formula x) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id("arcsinh"))), [p, x]);

    private static Formula ResultFormula()
    {
        var p = F.Id("p");
        var x = F.Id("x");
        return Seq(Forall, Sp, p, Comma, x, InMacro, Mathbb, Grp(F.Id("R")), Comma, Quad,
            D(1), Lt, p, Comma, Quad, D(0), Lt, x, Lt, D(1), Quad, Rightarrow, Quad,
            new Formula.Power(Arcsinh(p, x), D(2)), Gt,
            Arcsinh(Seq(p, Minus, D(1)), x), Arcsinh(Seq(p, Plus, D(1)), x));
    }
}
