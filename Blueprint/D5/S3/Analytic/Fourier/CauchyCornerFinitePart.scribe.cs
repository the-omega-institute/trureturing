using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerFinitePartDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict increase and a finite logarithmic part for the symmetric Cauchy corner.",
        H("The logarithmic finite part of the symmetric Cauchy corner"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-finite-part"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerFinitePart.cauchy_corner_finite_part"),
            H("Integrated increment, strict growth, and convergence"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "On complex Lebesgue L² of the real line, Cᵣ has kernel "
                    + "1/(1 − i(x + y)) on (0, r) × (0, r) and zero elsewhere. "
                    + "The centered norm F(r) subtracts ½ log(1 + 2r) from the full "
                    + "trace norm of Cᵣ. Its increment from r to R is at least the "
                    + "integral of h(x) = 1/√(1 + 4x²) − 1/(1 + 2x). The statement "
                    + "includes the zero corner and the finite limit in [0, √2].")),
                Paragraph(Text(
                    "The projections onto (0, r) and (r, R) give a lower bound on "
                    + "the full trace norm by the sum of the two compressed norms. "
                    + "For the second block, multiply by the phase of 1 − 2ix. "
                    + "The rotated Laplace factorization identifies the weighted "
                    + "operator as a product of two Hilbert–Schmidt factors. "
                    + "Real polarization of the squared column sums makes its real "
                    + "trace an integral of the mixed features. Scalar Fubini and "
                    + "the pointwise feature identity give the reciprocal diagonal "
                    + "modulus as the shell density. Trace duality then gives the "
                    + "shell norm bound.")),
                Paragraph(Text(
                    "Subtracting the integral of 1/(1 + 2x) gives the centered "
                    + "increment. The density difference is positive for x > 0, "
                    + "so strict growth also holds from r = 0. The symmetric square "
                    + "comparison bounds the increasing centered norm above by √2.")),
                Paragraph(Text(
                    "The source-equivalence registration observes the centered norm "
                    + "as a function of radius in the limit clause. Shifting this "
                    + "observed function by 3 moves its unique limit above √2 "
                    + "and violates the registered law.")),
                Paragraph(Text("Proof source "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10092#issuecomment-7647247132"))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-corner-finite-part-improved"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCornerFinitePart.cauchy_corner_finite_part_improved"),
                H("Improved upper endpoint of the centered limit"),
                StatementSource.FromAuthor(Disp(ImprovedStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At regularizer a = 1 the absolute logarithmic error bound "
                        + "applies to F(r) for every r ≥ 0. As r tends to infinity, "
                        + "the existing finite-part convergence transfers this uniform "
                        + "upper bound to the same limit d. The finite-part convergence "
                        + "theorem supplies the lower endpoint 0.")),
                    Paragraph(Text(
                        "The elementary upper-bound note is associated with "
                        + "https://github.com/the-omega-institute/trureturing-requests/issues/2022. "
                        + "See the finite-part proof in the book source at "
                        + "https://github.com/the-omega-institute/trureturing-books/issues/10092#issuecomment-7647247132"))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var r = F.Id("r");
        var upper = F.Id("R");
        var x = F.Id("x");
        var d = F.Id("d");
        var f0 = Seq(F.Id("F"), Open, D(0), Close);
        var fr = Seq(F.Id("F"), Open, r, Close);
        var fR = Seq(F.Id("F"), Open, upper, Close);
        var density = Seq(Int, Underscore, Grp(r), Caret, Grp(upper), Sp,
            F.Id("h"), Open, x, Close, Sp, F.Id("d"), x);
        return Seq(f0, Eq, D(0), Comma, Quad,
            D(0), Le, Sp, r, Le, Sp, upper, Implies, Sp, density, Le, Sp, fR, Minus, fr, Comma, Quad,
            D(0), Le, Sp, r, Lt, upper, Implies, Sp, fr, Lt, fR, Comma, Quad,
            Exists, Sp, d, InMacro, OpenBracket, D(0), Comma, Sqrt, Grp(D(2)),
            CloseBracket, Comma, Sp, Seq(F.Id("F"), Open, r, Close), To, Sp, d,
            Sp, Open, r, To, Infty, Close);
    }

    private static Formula ImprovedStatement()
    {
        var d = F.Id("d");
        var r = F.Id("r");
        var bound = Multiply(Seq(Sqrt, Grp(D(2))), Seq(Open, D(1), Minus,
            new Formula.Fraction(Call("exp", Seq(Minus, D(2))), D(2)), Close));
        return Seq(Exists, Sp, d, InMacro, OpenBracket, D(0), Comma, bound,
            CloseBracket, Comma, Sp, Call("finitePart", r), To, Sp, d,
            Sp, Open, r, To, Infty, Close);
    }
}
