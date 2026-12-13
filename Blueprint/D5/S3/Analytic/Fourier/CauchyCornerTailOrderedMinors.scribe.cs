using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerTailOrderedMinorsDocument : IScribeDocumentDefinition
{
    private const string Declaration =
        "D5/S3/Analytic/Fourier/CauchyCornerTailOrderedMinors.cauchy_corner_tail_minor_factorization";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Vandermonde factorization of the continued half-line Cauchy kernel minors.",
        H("Vandermonde factorization of half-line Cauchy minors"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-tail-minor-factorization"),
            DeclarationHandle.Create(Declaration),
            H("Exact factorization in every finite order"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "The entries are Lebesgue integrals over w > 0. Here V(Y) is "
                    + "orderedDifferences, the product of Y(j) − Y(i) over i < j. "
                    + "The determinant has the same sign as V(A)V(C) in every ordering, "
                    + "so it is positive exactly when V(A)V(C) > 0. A repeated offset "
                    + "in either array makes the determinant zero. At k = 0 the empty "
                    + "determinant and the coefficient J are both 1.")),
                Paragraph(Text(
                    "For each entry the positive offsets bound the integrand above by "
                    + "(w + min(Aᵢ, Cⱼ))⁻², which is integrable on the half-line. A zero "
                    + "offset produces a pole at the lower endpoint, and a negative "
                    + "offset produces a pole inside the integration domain. The other "
                    + "reciprocal factor has a finite nonzero limit at a simple pole. "
                    + "The absolute integrand therefore grows like the reciprocal "
                    + "distance to the pole, or the inverse square of that distance "
                    + "for coincident poles. Both bounds give divergent local integrals.")),
                Paragraph(Text(
                    "For the physical half-line composition, write v = N + w and set "
                    + "a = i(N−δ), with δ real and i the imaginary unit. Then "
                    + "u + v + ia = u + w + δ and x + v − ia = 2N + x + w − δ. "
                    + "For strictly increasing arrays U and X, substitute Aᵢ = U(i) + δ "
                    + "and Cⱼ = 2N + X(j) − δ. These shifts preserve strict increase, "
                    + "so both Vandermonde factors are positive. "
                    + "Whenever both shifted arrays are positive, the physical minor satisfies")),
                new DocumentBlock.DisplayFormula(Disp(PhysicalMinor())),
                Paragraph(Text(
                    "In the source geometry, m,N > 0, 0 ≤ δ < N and all coordinates "
                    + "lie in (0,m). More generally, if N > 0, 0 ≤ δ ≤ N, U(i) > 0 "
                    + "and X(j) ≥ 0, then Aᵢ ≥ U(i) > 0 and Cⱼ ≥ N > 0. This covers "
                    + "δ = 0, the first column X₁ = 0 when k ≥ 1, and the center δ = N, "
                    + "including X₁ = 0 at the center. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7674053114 "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/2053#issuecomment-7675609700")),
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
                    "Apply the finite Cauchy determinant formula to both factors to "
                    + "extract the constant V(A)V(C). The remaining integrand is "
                    + "nonnegative even when W has coincident coordinates. To bound it, "
                    + "take both reference arrays equal to (i + 1)ε with zero-based i, "
                    + "where ε is obtained by taking the minimum of 1 and all offsets, "
                    + "then dividing by k + 1. "
                    + "The reference offsets are positive, strictly increasing and no "
                    + "larger than the original offsets. Their smaller denominator gives "
                    + "an integrable majorant by the composition formula, since the "
                    + "reference Vandermonde product is positive. This comparison also "
                    + "proves absolute integrability when the original offsets repeat. "
                    + "https://github.com/the-omega-institute/trureturing/blob/a466eb97b730abe70c418674680c60dae7be5d1f/D5/S3/Arith/Lattices/HilbertSmith/CauchyDeterminant.lean#L85")),
                Paragraph(Text(
                    "On the box 2i + 1 < wᵢ < 2i + 2 the coordinates W are strictly "
                    + "increasing and the reduced integrand is strictly positive. The "
                    + "box has mass one, so its contribution to the normalized integral "
                    + "is strictly positive. Integrating the product formula and dividing "
                    + "by k! gives the determinant identity."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(Formula variables, Formula domain, Formula body) =>
        Seq(Forall, Sp, Open, variables, Colon, Sp, domain, Close, Comma, Sp, body);

    private static Formula Statement()
    {
        var k = F.Id("k");
        var a = F.Id("A");
        var c = F.Id("C");
        var i = F.Id("i");
        var j = F.Id("j");
        var w = F.Id("w");
        var ai = Call("A", i);
        var cj = Call("C", j);
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var indices = Call("Fin", k);
        var tuple = new Formula.TypeArrow(indices, reals);
        var positiveA = All(i, indices, Seq(D(0), Lt, Sp, ai));
        var positiveC = All(j, indices, Seq(D(0), Lt, Sp, cj));
        var coefficient = Call("J", a, c);
        var minor = Minor(i, j, w, indices, Seq(ai, Plus, w), Seq(cj, Plus, w));
        return All(k, naturals, All(Seq(a, Comma, c), tuple,
            Seq(Open, positiveA, Close, Implies, Sp, Open, positiveC, Close, Implies, Sp,
                Open, D(0), Lt, Sp, coefficient, Sp, Land, Sp, minor, Sp, Eq, Sp,
                Multiply(Multiply(Call("V", a), Call("V", c)), coefficient), Close,
                Comma, Quad, F.Text, Grp(F.Id("where")), Sp,
                coefficient, Sp, Eq, Sp, Coefficient(k, i, j))));
    }

    private static Formula Coefficient(Formula k, Formula i, Formula j)
    {
        var W = F.Id("W");
        var wj = Call("W", j);
        var domain = Seq(Open, D(0), Comma, Infty, Close, Caret, Grp(k));
        var denominator = Seq(Prod, Underscore, Grp(i, Comma, j, InMacro, Call("Fin", k)), Sp,
            Multiply(Seq(Open, Call("A", i), Plus, wj, Close),
                Seq(Open, Call("C", i), Plus, wj, Close)));
        return Seq(new Formula.Fraction(D(1), Seq(k, Bang)), Sp, Int, Underscore, Grp(domain),
            Sp, new Formula.Fraction(Seq(Call("V", W), Caret, Grp(D(2))), denominator),
            Sp, F.Id("d"), W);
    }

    private static Formula PhysicalMinor()
    {
        var i = F.Id("i");
        var j = F.Id("j");
        var w = F.Id("w");
        var n = F.Id("N");
        var delta = DeltaLower;
        return Seq(D(0), Lt, Sp, Minor(i, j, w, Call("Fin", F.Id("k")),
            Seq(Call("U", i), Plus, w, Plus, delta),
            Seq(Multiply(D(2), n), Plus, Call("X", j), Plus, w, Minus, delta)));
    }

    private static Formula Minor(Formula i, Formula j, Formula w, Formula indices,
        Formula left, Formula right)
    {
        var denominator = Multiply(
            Seq(Open, left, Close), Seq(Open, right, Close));
        var entry = Seq(Int, Underscore, Grp(D(0)), Caret, Grp(Infty), Sp,
            new Formula.Fraction(D(1), denominator), Sp, F.Id("d"), w);
        var matrix = Seq(OpenBracket, entry, CloseBracket, Underscore,
            Grp(i, Comma, j, Sp, InMacro, Sp, indices));
        return Call("det", matrix);
    }
}
