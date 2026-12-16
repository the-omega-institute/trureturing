using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingAFourMahlerOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding’s original modulus-four indicator series has least homogeneous 2-Mahler order eleven.",
        H("The Mahler order of Ding’s modulus-four indicator series"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("original-modulus-four-series"),
                DeclarationHandle.Create(Prefix + "aFourSeries"),
                H("Ordinary generating series"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each coefficient is the rational cast of the corresponding "
                    + "term of Ding’s original modulus-four indicator recurrence."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("original-modulus-four-operator"),
                DeclarationHandle.Create(Prefix + "aFourOperator"),
                H("Signed-minor operator"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficient at index i is the determinant of the "
                    + "level-eleven observation matrix with row i deleted, multiplied by (−1)^i. "
                    + "Cofactor expansion gives the polynomial row relation."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("original-modulus-four-order"),
                DeclarationHandle.Create(Prefix + "ding_q5_a_four"),
                H("Least homogeneous order eleven"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let A₄(x) = ∑ₙ≥₀ a₄(n)xⁿ ∈ ℚ[[x]] be the ordinary generating series "
                        + "of Ding’s original modulus-four indicator sequence, with coefficients cast to ℚ.")),
                    Paragraph(Text("For every k ∈ ℕ and all polynomials p₀, …, pₖ ∈ ℚ[x] with pₖ ≠ 0, "
                        + "the following identity in ℚ[[x]] implies k ≥ 11.")),
                    Paragraph(Math(F.Disp(MahlerEquation("p", F.Id("k"))))),
                    Paragraph(Text("Order 11 is attained by aFourOperator. Its coefficients "
                        + "cᵢ = aFourOperator(i) ∈ ℚ[x] for i = 0, …, 11 satisfy c₁₁ ≠ 0 "
                        + "and the following identity in ℚ[[x]].")),
                    Paragraph(Math(F.Disp(MahlerEquation("c", F.D(1, 1))))),
                    Paragraph(Text("The digit series satisfy V₉ = xV₆ with zero-based indices. "
                        + "Deleting coordinate nine gives an eleven-coordinate system with transition "
                        + "matrix B whose entries are integer polynomials of degree at most three. "
                        + "Its determinant evaluates to 1 at x = 0 and 62 at x = 5 modulo 101. "
                        + "Thus det B is a nonzero nonunit in ℚ[x], and B is invertible over ℚ(x).")),
                    Paragraph(Text("The 44 × 44 coefficient matrix for degrees through three has "
                        + "determinant 84 modulo 101. For D > 3, right multiplication by B followed "
                        + "by even and odd sections sends a relation of degree at most D to two "
                        + "relations of degree at most floor((D + 3)/2). The two sections determine "
                        + "the product row, and the adjugate identity with det B ≠ 0 makes right "
                        + "multiplication by B injective on ℚ[x]¹¹. The degree-three test therefore "
                        + "gives polynomial independence in every degree.")),
                    Paragraph(Text("Sections modulo 1024 preserve independence at the common "
                        + "dilation. The level-ten observation determinant is 83 at x = 2 modulo 101. "
                        + "This excludes all orders through ten. The top cofactor is the negative "
                        + "product of that determinant and the determinant of B at the last substitution. "
                        + "It evaluates to 5 at x = 2 modulo 101.")),
                    Paragraph(Text("The result addresses the modulus-four minimal-equation clause "
                        + "of Question 5. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1"))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-original-indicator-mahler-order-modulus-four"),
                    ResolutionKind.Proved)))));

    private static Formula MahlerEquation(string coefficient, Formula last)
    {
        var i = F.Id("i");
        var x = F.Id("x");
        return F.Seq(F.Sum, F.Underscore, F.Grp(i, F.Eq, F.D(0)), F.Caret, F.Grp(last), F.Thin,
            F.Id(coefficient), F.Underscore, F.Grp(i), F.Open, x, F.Close, F.Thin,
            F.Id("A"), F.Underscore, F.D(4), F.Open,
            new Formula.Power(x, new Formula.Power(F.D(2), i)), F.Close, F.Sp, F.Eq, F.Sp, F.D(0));
    }
}
