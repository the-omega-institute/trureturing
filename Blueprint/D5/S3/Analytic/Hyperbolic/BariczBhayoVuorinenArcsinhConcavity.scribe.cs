using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Hyperbolic;

internal sealed class BariczBhayoVuorinenArcsinhConcavityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/bariczbhayovuorinen2015generalizedinverse");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rational midpoint comparison disproves ordinary parameter concavity of generalized arcsinh.",
        H("Generalized arcsinh fails parameter concavity near zero"), Blocks(
            Describe.Lean(DescribeId.Create("generalized-arcsinh-integral"),
                DeclarationHandle.Create(Prefix + "arcsinh"), H("The generalized inverse hyperbolic sine"),
                StatementSource.FromAuthor(Disp(IntegralFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For positive p and x the integral uses real powers and integrates with respect to length on [0,x]. The journal gives this defining formula on 0<x<1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("arcsinh-parameter-concavity-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("The journal's strict concavity sentence"),
                StatementSource.FromAuthor(Disp(new Formula.Relation(F.Id("claim"), FormulaRelationOperator.Equal, ClaimFormula()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Conjecture 2.4, p. 306, asserts “For x ∈ (0, 1) fixed, the function p ↦ arcsinhₚ(x) is strictly concave on (0, ∞).” The function varies in p with x fixed."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("arcsinh-parameter-concavity-refuted"),
                DeclarationHandle.Create(Prefix + "result"), H("A reversed midpoint inequality at x = 1/4"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For p,x>0, put m=min(x,1). On [0,m], the base 1+tᵖ is at most 2. For t>0, the square (t^(p/2)−1)² gives 1+tᵖ≥2t^(p/2). Raising both bounds to the negative exponent −1/p reverses the inequalities. Integration gives m·2^(−1/p)≤arcsinhₚ(x)≤2√x·2^(−1/p). The upper bound integrates t^(−1/2) over (0,x).")),
                    Paragraph(Text("At x=1/4 the value at p=1/12 is at most 1/4096. The value at p=1/8 is at least 1/1024. The value at p=1/24 is nonnegative, so their average is at least 1/2048. The endpoint average exceeds the midpoint value by at least 1/4096, contrary even to non-strict concavity.")),
                    Paragraph(Text("The journal also states the unit-step Turán inequality for p>1 and 0<x<1. The arXiv v1 ordinary-concavity sentence concerns p>1. Both assertions lie outside the scope of this refutation."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("baricz-bhayo-vuorinen-2015-arcsinh-concavity"),
                    ResolutionKind.Refuted)))));

    private static Formula Arcsinh(Formula p, Formula x) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id("arcsinh"))), [p, x]);

    private static Formula IntegralFormula()
    {
        var p = F.Id("p");
        var t = F.Id("t");
        var x = F.Id("x");
        var exponent = new Formula.Fraction(new Formula.Negate(D(1)), p);
        var integrand = new Formula.Power(
            Seq(Open, D(1), Plus, new Formula.Power(t, p), Close), exponent);
        return new Formula.Relation(Arcsinh(p, x), FormulaRelationOperator.Equal,
            Seq(Int, Underscore, Grp(D(0)), Caret, Grp(x), Sp, integrand, Thin, F.Id("d"), t));
    }

    private static Formula ClaimFormula()
    {
        var p = F.Id("p");
        var x = F.Id("x");
        return Seq(Forall, Sp, x, InMacro, Open, D(0), Comma, D(1), Close, Comma, Sp,
            p, Mapsto, Arcsinh(p, x), Quad, F.Text, Grp(F.Id("strictly"), Sp, F.Id("concave"), Sp, F.Id("on")),
            Quad, Open, D(0), Comma, Infty, Close);
    }
}
