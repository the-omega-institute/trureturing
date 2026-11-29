using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanDyadicQuadratureDocument : IScribeDocumentDefinition
{
    private static Formula DyadicFactor => Seq(
        Open, Frac, Grp(D(1)), Grp(D(2)), Close, Caret, Grp(F.Id("L")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Polynomial integration over dyadic blocks bounds the weighted reciprocal-cell error.",
        H("Dyadic quadrature for reciprocal cells"),
        Blocks(
            Paragraph(Text(
                "After the change of variables x = 1/u, a cell from j to j+1 has density "
                + "1/u^2 in the positive half-line integral. The exact prefix sums the weighted "
                + "cell integrals from j = 1 through 2^L - 1. On the block from 2^s to 2^(s+1), "
                + "the quadrature replaces the density by its degree 2L + 3 polynomial in "
                + "1 - u/b_s, where b_s = (3/2) 2^s.")),
            Describe.Lean(
                DescribeId.Create("dyadic-weighted-prefix-error"),
                DeclarationHandle.Create("D5/S3/Observer/Hilbert/NymanDyadicQuadrature.dyadic_weighted_prefix_error"),
                H("Uniform error over the dyadic prefix"),
                StatementSource.FromAuthor(Disp(Seq(
                    Lvert, Sp, F.Id("E"), Underscore, Grp(F.Id("L")), Open, F.Id("w"), Close,
                    Minus, F.Id("Q"), Underscore, Grp(F.Id("L")), Open, F.Id("w"), Close, Rvert,
                    Le, Frac, Grp(D(8)), Grp(D(9)), Open, D(1), Minus, DyadicFactor, Close, DyadicFactor))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "E_L(w) denotes the exact prefix and Q_L(w) its polynomial quadrature. "
                        + "The weight w can differ from cell to cell. On each retained unit interval "
                        + "it is integrable and bounded by one in absolute value almost everywhere.")),
                    Paragraph(Text(
                        "On each block the expansion variable has absolute value at most "
                        + "1/3. The inverse-square power series coefficient at n is n+1, "
                        + "which is bounded by 2^n. The resulting geometric majorant bounds "
                        + "the unit-cell error by 2^(-L)/b_s^2. Each block has 2^s cells and "
                        + "the finite sum of 2^s/b_s^2 over the blocks equals (8/9)(1 - 2^(-L)).")),
                    Paragraph(Text(
                        "In the zero-tail Nyman basis, Gram and anchor weights on each cell "
                        + "are respectively a constant residue product and a residue times "
                        + "the unit-cell coordinate. This estimate covers the quadrature error "
                        + "on the retained prefix. Bounds for the omitted cells and bit "
                        + "complexity of the rational solve are separate steps."))),
                DescribeRole.Theorem)),
        []));
}
