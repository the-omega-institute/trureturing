using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingAFiveMahlerOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/AFiveMahlerOrder.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding’s original modulus-five series has least homogeneous 2-Mahler order twelve.",
        H("The Mahler order of Ding’s modulus-five indicator series"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("modulus-five-observation"),
                DeclarationHandle.Create(Prefix + "observation"),
                H("Observation at a common dilation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At level s the row indexed by i ranges over 0 ≤ i ≤ s. "
                    + "It is the output row c multiplied on the right by M(x^(2^j)) for "
                    + "j = i, …, s − 1 in increasing order. The empty product gives c."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("modulus-five-operator"),
                DeclarationHandle.Create(Prefix + "aFiveOperator"),
                H("Signed-minor operator"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each i = 0, …, 12 delete row i of the level-twelve "
                    + "observation matrix and multiply the resulting determinant by (−1)^i. "
                    + "These are the coefficients cᵢ(x) of the exact operator, acting on "
                    + "the left of the iterates of T with Tf(x) = f(x²)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("modulus-five-order"),
                DeclarationHandle.Create(Prefix + "ding_q5_a_five"),
                H("Least homogeneous order twelve"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let A₅ be the ordinary generating series of the original "
                        + "modulus-five sequence in Equation (10.1). For every k ≥ 0, "
                        + "take p₀, …, pₖ in ℚ(x) with pₖ ≠ 0. If the following identity "
                        + "holds in ℚ((x)), then k ≥ 12.")),
                    Paragraph(Math(F.Disp(MahlerEquation("p", F.Id("k"))))),
                    Paragraph(Text("The same lower bound holds for coefficients in ℚ[x] "
                        + "and the identity in ℚ[[x]]. The polynomial coefficients from "
                        + "aFiveOperator have c₁₂ ≠ 0 and satisfy the identity")),
                    Paragraph(Math(F.Disp(MahlerEquation("c", F.D(1, 2))))),
                    Paragraph(Text("in ℚ[[x]]. They also give order twelve in ℚ((x)). "
                        + "A common nonzero denominator takes a rational-function equation "
                        + "back to a polynomial equation of the same order.")),
                    Paragraph(Text("At the common dilation 2¹¹, polynomial independence "
                        + "of the twelve digit series follows by taking sections modulo 2¹¹. "
                        + "The level-eleven observation determinant evaluates to 53 at x = 2 "
                        + "modulo 101. The adjugate then gives independence of the first twelve "
                        + "scalar dilations.")),
                    Paragraph(Text("Adjoin a zero first column to the level-twelve observation "
                        + "matrix to form a square matrix pad with determinant zero. The first "
                        + "row of adj(pad) consists of the signed minors. The identity "
                        + "adj(pad) · pad = det(pad) I = 0 shows that this row annihilates "
                        + "the remaining columns, giving the operator identity. "
                        + "Its top coefficient is the product of the "
                        + "level-eleven observation determinant and the determinant of "
                        + "M(x^(2^11)). The factors at x = 2 modulo 101 are 53 and 26, giving 65.")),
                    Paragraph(Text("This settles the modulus-five minimal-equation clause "
                        + "of Question 5. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1"))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-original-indicator-mahler-order-modulus-five"),
                    ResolutionKind.Proved)))));

    private static Formula MahlerEquation(string coefficient, Formula last)
    {
        var i = F.Id("i");
        var x = F.Id("x");
        return F.Seq(F.Sum, F.Underscore, F.Grp(i, F.Eq, F.D(0)), F.Caret, F.Grp(last), F.Thin,
            F.Id(coefficient), F.Underscore, F.Grp(i), F.Open, x, F.Close, F.Thin,
            F.Id("A"), F.Underscore, F.D(5), F.Open,
            new Formula.Power(x, new Formula.Power(F.D(2), i)), F.Close, F.Sp, F.Eq, F.Sp, F.D(0));
    }
}
