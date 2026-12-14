using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class HilbertGramRatioDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative determinants of unit-interval monomial Gram matrices.",
        H("Normalized Hilbert Gram determinants"),
        Blocks(Describe.Lean(
            DescribeId.Create("normalized-gram-ratio"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/HilbertGramRatio.normalized_gram_ratio"),
            H("Exact positive normalization"),
            StatementSource.FromAuthor(Disp(Ratio())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "For each n ≥ 0 let c be the consecutive exponent list c(i) = i "
                    + "for zero-based indices. The mixed Gram matrix H(b,c) has entry "
                    + "1/(b(i)+c(j)+1), the integral of the corresponding product of monomials "
                    + "over the unit interval. In the displayed equality, R(b) is "
                    + "det H(b,c) divided by det H(c,c). For every strictly increasing list b "
                    + "of n nonnegative integer exponents, R(b) is strictly positive and "
                    + "satisfies the displayed identity. For the degree-zero list b = c, "
                    + "R(b) = 1, including the empty list.")),
                Paragraph(Text(
                    "Apply the additive Cauchy determinant formula to both determinants. "
                    + "The fixed column Vandermonde cancels. Divide the remaining row gaps "
                    + "and pairing denominators factor by factor. All gaps in the numerator "
                    + "and denominator are positive on increasing index pairs, and the pairing "
                    + "denominators are positive for all pairs.")),
                Paragraph(Text(
                    "For the determinant calculation in equation (6), read the partition "
                    + "from its smallest part to its largest. The shape (2) increases only the "
                    + "last exponent by two. The shape (1,1) increases the last two exponents "
                    + "by one and requires n ≥ 2. Row factors at unchanged exponents and gap "
                    + "factors between two unchanged exponents are one. For (2), only the "
                    + "gaps ending at the last index and the last row's denominators contribute. "
                    + "For (1,1), the gap between the two shifted indices stays one. The two gap "
                    + "ratios at each earlier index telescope, as do the two shifted row factors "
                    + "in each column. These give determinant products for both second-degree "
                    + "shapes. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10404"
                    + "#issuecomment-7687311586"))),
            DescribeRole.Theorem))));

    private static Formula Ratio()
    {
        var i = F.Id("i");
        var j = F.Id("j");
        var n = F.Id("n");
        var b = F.Id("b");
        var bi = new Formula.FunctionCall(FormulaIdentifier.Create("b"), [i]);
        var bj = new Formula.FunctionCall(FormulaIdentifier.Create("b"), [j]);
        var ratio = new Formula.FunctionCall(FormulaIdentifier.Create("R"), [b]);
        var index = Seq(D(0), Le, Sp, i, Lt, j, Lt, n);
        var square = Seq(D(0), Le, Sp, i, Comma, j, Lt, n);
        var gaps = new Formula.Fraction(Seq(bj, Minus, bi), Seq(j, Minus, i));
        var rows = new Formula.Fraction(Seq(i, Plus, j, Plus, D(1)), Seq(bi, Plus, j, Plus, D(1)));
        return Seq(ratio, Eq, Seq(Prod, Underscore, Grp(index), Sp, gaps),
            Sp, Seq(Prod, Underscore, Grp(square), Sp, rows));
    }
}
