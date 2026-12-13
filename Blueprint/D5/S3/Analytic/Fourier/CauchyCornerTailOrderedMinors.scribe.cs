using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerTailOrderedMinorsDocument : IScribeDocumentDefinition
{
    private const string Declaration =
        "D5/S3/Analytic/Fourier/CauchyCornerTailOrderedMinors.cauchy_corner_tail_ordered_minors_pos";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict ordered minors of the continued half-line Cauchy kernel.",
        H("Strict ordered minors of the continued Cauchy tail"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-tail-ordered-minors-pos"),
            DeclarationHandle.Create(Declaration),
            H("Strict positivity in every finite order"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "The matrix is indexed by Fin(k) on both axes, and its entry is the "
                    + "Lebesgue integral over w > 0. In the physical half-line composition, "
                    + "write v = N + w and continue the shift to a = i(N−δ), with δ real. "
                    + "Then u + v + ia = u + w + δ and x + v − ia = 2N + x + w − δ. "
                    + "The coordinate bounds are strict for both tuples. The boundary value "
                    + "δ = 0 is included, and at k = 0 the empty determinant is 1. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7674053114 "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/2053")),
                Paragraph(Text(
                    "Set Aᵢ = U(i) + δ and Cⱼ = 2N + X(j) − δ. Both arrays are positive "
                    + "and strictly increasing. For every pair of indices the integrand is "
                    + "bounded above by (w + min(Aᵢ, Cⱼ))⁻² on w > 0. This translated "
                    + "reciprocal square is integrable, including at δ = 0 since U(i) > 0.")),
                Paragraph(Text(
                    "Transpose the second finite Cauchy matrix so both determinants use "
                    + "the integration coordinates as columns. Expand both determinants "
                    + "on the full product of positive half-lines. Each term is absolutely "
                    + "integrable by the product of the one-coordinate bounds. Product "
                    + "integration sends the term indexed by σ and τ to the product of "
                    + "integrated entries at row σ(a) and column τ(a), with the two signs. "
                    + "Reindex a by i = τ(a). The resulting row permutation σ τ⁻¹ has "
                    + "sign equal to the product of the two signs. Summing over σ gives "
                    + "the integrated determinant for each τ, producing the factor k!. "
                    + "This proves the full-cube form of the classical continuous composition "
                    + "identity (Karlin, Lemma 0.1, equation (0.4), p. 34). "
                    + "https://www.ams.org/tran/1964-111-01/S0002-9947-1964-0168010-2/S0002-9947-1964-0168010-2.pdf#page=2")),
                Paragraph(Text(
                    "Apply the finite algebraic Cauchy determinant formula to the two "
                    + "factors. Their product has positive denominator and numerator "
                    + "V(A)V(C)V(W)², where V is the product of the differences at "
                    + "increasing pairs of indices. This gives nonnegativity on the full "
                    + "product domain, including coincident integration coordinates. On "
                    + "the box 2i + 1 < wᵢ < 2i + 2 for the zero-based indices i, W is "
                    + "strictly increasing, so the integrand is strictly positive. Every "
                    + "interval has length one, and the product box has mass one. Hence "
                    + "the integral is positive, and the factorial identity yields strict "
                    + "positivity of the integrated kernel minor. The theorem supplies "
                    + "the ordered-minor input to the source's exterior operator argument. "
                    + "https://github.com/the-omega-institute/trureturing/blob/a466eb97b730abe70c418674680c60dae7be5d1f/D5/S3/Arith/Lattices/HilbertSmith/CauchyDeterminant.lean#L85"))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(Formula variables, Formula domain, Formula body) =>
        Seq(Forall, Sp, Open, variables, Colon, Sp, domain, Close, Comma, Sp, body);

    private static Formula Statement()
    {
        var m = F.Id("m");
        var n = F.Id("N");
        var delta = DeltaLower;
        var k = F.Id("k");
        var u = F.Id("U");
        var x = F.Id("X");
        var i = F.Id("i");
        var j = F.Id("j");
        var w = F.Id("w");
        var ui = Call("U", i);
        var xj = Call("X", j);
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var indices = Call("Fin", k);
        var tuple = new Formula.TypeArrow(indices, reals);
        var denominator = Multiply(
            Seq(Open, ui, Plus, w, Plus, delta, Close),
            Seq(Open, Multiply(D(2), n), Plus, xj, Plus, w, Minus, delta, Close));
        var entry = Seq(Int, Underscore, Grp(D(0)), Caret, Grp(Infty), Sp,
            new Formula.Fraction(D(1), denominator), Sp, F.Id("d"), w);
        var matrix = Seq(OpenBracket, entry, CloseBracket, Underscore,
            Grp(i, Comma, j, Sp, InMacro, Sp, indices));
        var boundsU = All(i, indices, Seq(D(0), Lt, Sp, ui, Lt, Sp, m));
        var boundsX = All(j, indices, Seq(D(0), Lt, Sp, xj, Lt, Sp, m));
        return All(Seq(m, Comma, n, Comma, delta), reals,
            Seq(D(0), Lt, Sp, m, Implies, Sp, D(0), Lt, Sp, n, Implies, Sp,
                D(0), Le, Sp, delta, Implies, Sp, delta, Lt, Sp, n, Implies, Sp,
                All(k, naturals, All(Seq(u, Comma, x), tuple,
                    Seq(Call("StrictMono", u), Implies, Sp, Call("StrictMono", x), Implies, Sp,
                        Open, boundsU, Close, Implies, Sp, Open, boundsX, Close, Implies, Sp,
                        D(0), Lt, Sp, Call("det", matrix))))));
    }
}
