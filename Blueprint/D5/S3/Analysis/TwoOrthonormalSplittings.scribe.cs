using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class TwoOrthonormalSplittingsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/TwoOrthonormalSplittings.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/chistyakovgotze2011characterization");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A measurable sum of functions of the two coordinates is also such a sum in a second orthonormal basis with "
            + "different axes exactly when it is a multiple of the squared length plus an affine function.",
        H("Sums over the Coordinates in Two Orthonormal Bases"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-orthonormal-splittings-affine-quadratic"),
                DeclarationHandle.Create(Module + "two_splittings_iff_sq_add_affine"),
                H("Two splittings leave the squared length"),
                StatementSource.FromAuthor(SplittingFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Measurable means Borel measurable. Nothing is assumed about ψ₁ and ψ₂. When c² + s² = 1, the "
                        + "numbers cx - sy and sx + cy are the coordinates of (x, y) in a second orthonormal basis. The "
                        + "normalization is not needed: the statement holds for all nonzero c and s.")),
                    Paragraph(Text(
                        "For real u and v the step (su, cu) leaves cx - sy unchanged, and the step (cv, -sv) leaves "
                        + "sx + cy unchanged. The mixed second difference of the right-hand side along these two steps "
                        + "is therefore zero. On the left it is a second difference of φ₁ that depends on x only, plus "
                        + "a second difference of φ₂ that depends on y only, so neither depends on its base point. As c "
                        + "and s are nonzero, every pair of steps occurs. Hence "
                        + "B(a, b) = φ₁(a + b) - φ₁(a) - φ₁(b) + φ₁(0) is symmetric and additive in each variable. A "
                        + "measurable additive function on the line is linear, so B(a, b) = 2k·ab. What remains of φ₁ "
                        + "after subtracting kx² and φ₁(0) is additive and measurable, hence of the form px. The same "
                        + "holds for φ₂, and the relation for u = v = 1 shows that both functions have the same k.")),
                    Paragraph(Text(
                        "Conversely, put u = cx - sy, v = sx + cy and r = c² + s², which is not zero. Then "
                        + "u² + v² = r(x² + y²), cu + sv = rx and cv - su = ry. So k(x² + y²) + px + qy + d is the sum "
                        + "of ψ₁(u) = (ku² + (pc - qs)u)/r + d and ψ₂(v) = (kv² + (ps + qc)v)/r.")),
                    Paragraph(Text(
                        "The following remarks are elementary and are not part of the Lean statement. "
                        + "If exactly one of c and s is zero, both sides split along the same axes and φ₁ and φ₂ are "
                        + "arbitrary. Measurability of φ₁ alone is not enough: for a discontinuous additive α, "
                        + "the choice ψ₁(z) = α(z) and ψ₂(w) = -α(cw/s) gives φ₁ = 0 and φ₂(y) = -α(y/s) when "
                        + "c² + s² = 1.")),
                    Paragraph(Text(
                        "The result is known in substance. For continuous functions near the origin the "
                        + "forward implication is the case of two linear forms of Lemma 4.1 of Chistyakov and Götze (arXiv:1110.1527), a paper that refers "
                        + "for such results to the book of Kagan, Linnik and Rao on characterization problems in "
                        + "mathematical statistics. That equation is the one behind the Darmois-Skitovich "
                        + "characterization of the normal law."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-orthonormal-splittings-rotation-invariance"),
                DeclarationHandle.Create(Module + "abs_sum_rotation_invariant_iff"),
                H("Invariance under one rotation"),
                StatementSource.FromAuthor(RotationFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Only the values of f on the half-line t ≥ 0 enter, so measurability is required of f(|x|) as a "
                        + "function of x, and the conclusion concerns t ≥ 0. One rotation suffices, and it need not have "
                        + "infinite order: a rotation by 45 or 60 degrees already forces the square.")),
                    Paragraph(Text(
                        "If the sum is invariant, the preceding theorem applies with φ₁(x) = φ₂(x) = f(|x|) and gives "
                        + "2f(t) = 2kt² + (p + q)t + d at the point (t, t) with t ≥ 0, and 2f(t) = 2kt² - (p + q)t + d at "
                        + "the point (-t, -t). Adding the two removes the linear term. Conversely, c² + s² = 1 gives "
                        + "(cx - sy)² + (sx + cy)² = x² + y².")),
                    Paragraph(Text(
                        "For c = 0 or s = 0 the rotation is a multiple of a quarter turn, and every f satisfies the "
                        + "invariance. Some regularity is needed as well: for a discontinuous additive function g the "
                        + "function f(t) = g(t²) gives f(|x|) + f(|y|) = g(x² + y²), which is invariant under every "
                        + "rotation. This remark is not part of the Lean statement.")),
                    Paragraph(Text(
                        "For continuous f the local form of the forward implication follows from the same Lemma 4.1. "
                        + "The case f(t) = tᵖ, in any dimension and for all linear maps, is discussed in section 2 of "
                        + "Aaronson (arXiv:quant-ph/0401062): for p ≠ 2 only products of permutation and diagonal "
                        + "matrices preserve the sum of the p-th powers."))),
                DescribeRole.Theorem))));

    private static readonly Formula x = F.Id("x");
    private static readonly Formula y = F.Id("y");
    private static readonly Formula c = F.Id("c");
    private static readonly Formula s = F.Id("s");
    private static readonly Formula k = F.Id("k");
    private static readonly Formula p = F.Id("p");
    private static readonly Formula q = F.Id("q");
    private static readonly Formula d = F.Id("d");
    private static readonly Formula t = F.Id("t");
    private static readonly Formula f = F.Id("f");

    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Sub(Formula symbol, byte index) => Seq(symbol, Underscore, Grp(D(index)));

    private static Formula Squared(Formula value) => Seq(value, Caret, Grp(D(2)));

    private static Formula At(Formula function, Formula argument) => Seq(function, Open, argument, Close);

    private static Formula AtAbs(Formula argument) => Seq(f, Open, Lvert, Sp, argument, Rvert, Close);

    private static Formula First() => Seq(c, x, Minus, s, y);

    private static Formula Second() => Seq(s, x, Plus, c, y);

    private static Formula Nonzero(Formula value) => Seq(value, Sp, Neq, Sp, D(0));

    private static Formula Word(params Formula[] words) => Seq(F.Text, Grp([Sp, .. words]));

    private static Formula SplittingFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, Sub(Varphi, 1), Comma, Sub(Varphi, 2), Colon,
            Reals(), To, Sp, Reals(), Comma, Sp, Forall, Sp, c, Comma, s, InMacro, Sp, Reals(), Colon),
        Seq(Nonzero(c), Sp, Land, Sp, Nonzero(s), Sp, Land, Sp, Sub(Varphi, 1), Comma, Sub(Varphi, 2),
            Word(F.Id("measurable")), Sp, Implies),
        Seq(Open, Open, Exists, Sp, Sub(Psi, 1), Comma, Sub(Psi, 2), Colon, Reals(), To, Sp, Reals(), Comma, Sp,
            Forall, Sp, x, Comma, y, InMacro, Sp, Reals(), Comma, Sp,
            At(Sub(Varphi, 1), x), Plus, At(Sub(Varphi, 2), y), Eq,
            At(Sub(Psi, 1), First()), Plus, At(Sub(Psi, 2), Second()), Close),
        Seq(Iff, Sp, Open, Exists, Sp, k, Comma, p, Comma, q, Comma, d, InMacro, Sp, Reals(), Comma, Sp,
            Forall, Sp, x, Comma, y, InMacro, Sp, Reals(), Comma, Sp,
            At(Sub(Varphi, 1), x), Plus, At(Sub(Varphi, 2), y), Eq,
            k, Open, Squared(x), Plus, Squared(y), Close, Plus, p, x, Plus, q, y, Plus, d, Close, Close),
    ]));

    private static Formula RotationFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, f, Colon, Reals(), To, Sp, Reals(), Comma, Sp,
            Forall, Sp, c, Comma, s, InMacro, Sp, Reals(), Colon),
        Seq(Squared(c), Plus, Squared(s), Eq, D(1), Sp, Land, Sp, Nonzero(c), Sp, Land, Sp, Nonzero(s), Sp, Land, Sp,
            Open, x, Mapsto, Sp, AtAbs(x), Close, Word(F.Id("measurable")), Sp, Implies),
        Seq(Open, Open, Forall, Sp, x, Comma, y, InMacro, Sp, Reals(), Comma, Sp,
            AtAbs(First()), Plus, AtAbs(Second()), Eq, AtAbs(x), Plus, AtAbs(y), Close),
        Seq(Iff, Sp, Open, Exists, Sp, k, Comma, d, InMacro, Sp, Reals(), Comma, Sp,
            Forall, Sp, t, InMacro, Sp, Reals(), Comma, Sp, D(0), Le, Sp, t, Sp, Implies, Sp,
            At(f, t), Eq, k, Squared(t), Plus, d, Close, Close),
    ]));
}
