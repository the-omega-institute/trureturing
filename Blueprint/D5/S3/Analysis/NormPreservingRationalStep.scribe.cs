using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class NormPreservingRationalStepDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/NormPreservingRationalStep.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coprime real polynomials P and Q satisfy |P(iy)| = |Q(iy)| at infinitely many real y exactly when "
            + "P(X) = Q(-X) or P(X) = -Q(-X); without coprimality, common factors are the only further freedom.",
        H("Real Polynomials of Equal Modulus on the Imaginary Axis"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("norm-preserving-rational-step-coprime"),
                DeclarationHandle.Create(Module + "norm_eq_on_imaginary_axis_tfae_of_isCoprime"),
                H("Coprime numerator and denominator"),
                StatementSource.FromAuthor(CoprimeFormula()),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/Analysis/jaweckisingh2023unitaryrational")),
                Blocks(
                    Paragraph(Text(
                        "P and Q are coprime polynomials with real coefficients and i is the imaginary unit. The four "
                        + "conditions are equivalent. No condition Q ≠ 0 is needed: if Q = 0, coprimality makes P a "
                        + "nonzero constant and all four conditions fail.")),
                    Paragraph(Text(
                        "Since P is real, the conjugate of P(iy) is P(-iy), so |P(iy)|² is the value of P(X)P(-X) at "
                        + "iy, and likewise for Q. Equality at infinitely many y makes two polynomials agree at "
                        + "infinitely many points, which gives the second condition. In the second condition P divides "
                        + "Q(X)Q(-X) and is coprime to Q, so it divides Q(-X); in the same way Q(-X) divides P. Hence "
                        + "P = k·Q(-X) with a real constant k, and substitution gives k² = 1 unless Q = 0. The "
                        + "third condition gives |P(iy)| = |Q(-iy)| = |Q(iy)| for every real y.")),
                    Paragraph(Text(
                        "Let A be the generator of a plane rotation, with eigenvalues ±iω and ω ≠ 0. A numerical step "
                        + "x ↦ Q(hA)⁻¹P(hA)x, defined when Q(ihω) ≠ 0, preserves the norm exactly when |P(ihω)| = |Q(ihω)|. With Q = 1 the third "
                        + "condition leaves only P = 1 and P = -1, so a nonconstant polynomial step preserves the norm "
                        + "for at most finitely many step sizes h. It can do so for some of them: "
                        + "1 + z + z²/2 + z³/6 has modulus 1 at z = i√3.")),
                    Paragraph(Text(
                        "Coprimality is needed for the third condition only. For P = (X-1)(X-2) and Q = (X-1)(X+2) the "
                        + "other three conditions hold and the third fails.")),
                    Paragraph(Text(
                        "For complex coefficients, with Q(-X) replaced by the polynomial Q†(z) = conj(Q(-conj z)) and the "
                        + "sign by a constant of modulus one, the equivalence of the last two conditions is Proposition "
                        + "2.1 of Jawecki and Singh (arXiv:2312.13809), stated there for rational functions. The proof here is "
                        + "self-contained and does not factor the polynomials over the complex numbers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("norm-preserving-rational-step-general"),
                DeclarationHandle.Create(Module + "norm_eq_on_imaginary_axis_tfae"),
                H("Arbitrary real polynomials and a finite test"),
                StatementSource.FromAuthor(GeneralFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "P and Q are arbitrary polynomials with real coefficients, deg is the degree with the zero "
                        + "polynomial given degree 0, and |s| is the number of elements of the finite set s. The four "
                        + "conditions are equivalent. In particular max(deg P, deg Q) + 1 coincidences at nonnegative y "
                        + "already give equality on the whole imaginary axis. If the sign of y is not restricted, "
                        + "2·max(deg P, deg Q) + 1 coincidences suffice, because they have at least "
                        + "max(deg P, deg Q) + 1 different absolute values and the modulus at iy depends only on |y|. "
                        + "Neither count can be lowered in general: P = X and Q = 1 have degree at most 1, and their "
                        + "moduli agree exactly at y = 1 and y = -1.")),
                    Paragraph(Text(
                        "Since |P(-iy)| = |P(iy)|, a set of coincidences may be joined with its reflection. From more than "
                        + "max(deg P, deg Q) nonnegative points this gives more than 2·max(deg P, deg Q) points, as only "
                        + "y = 0 is its own reflection. P(X)P(-X) and Q(X)Q(-X) have degree at most "
                        + "2·max(deg P, deg Q), so they agree. If Q = 0, the second condition forces P = 0. Otherwise "
                        + "divide P and Q by their greatest common divisor G. The factor G(X)G(-X) cancels from the "
                        + "second condition, and the quotients S and T are coprime, so the coprime case gives "
                        + "T = S(-X) or T = -S(-X).")),
                    Paragraph(Text(
                        "The corresponding fact for the unit circle is classical in phase retrieval: polynomials of "
                        + "equal modulus there differ, up to trivial factors, by reflecting some of their zeros (for "
                        + "example Beinert, Information and Inference 6 (2017) 213-224, Theorem 2.2). No priority is "
                        + "claimed for the version stated here."))),
                DescribeRole.Theorem))));

    private static readonly Formula P = F.Id("P");
    private static readonly Formula Q = F.Id("Q");
    private static readonly Formula G = F.Id("G");
    private static readonly Formula T = F.Id("S");
    private static readonly Formula X = F.Id("X");
    private static readonly Formula y = F.Id("y");
    private static readonly Formula s = F.Id("s");

    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula At(Formula polynomial, params Formula[] argument) =>
        Seq([polynomial, Open, .. argument, Close]);

    private static Formula Reflect(Formula polynomial) => At(polynomial, Minus, X);

    private static Formula Modulus(Formula polynomial) =>
        Seq(Lvert, Sp, At(polynomial, F.Id("i"), y), Rvert);

    private static Formula EqualAt() => Seq(Modulus(P), Eq, Modulus(Q));

    private static Formula EqualProducts() =>
        Seq(At(P, X), Sp, Reflect(P), Eq, At(Q, X), Sp, Reflect(Q));

    private static Formula EqualEverywhere() =>
        Seq(Forall, Sp, y, Sp, InMacro, Sp, Reals(), Comma, Sp, EqualAt());

    private static Formula Polynomials() =>
        Seq(P, Comma, Sp, Q, Sp, InMacro, Sp, Reals(), OpenBracket, X, CloseBracket);

    private static Formula CoprimeFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, Polynomials(), Sp, F.Text, Grp(Sp, F.Id("coprime")), Colon, Sp,
            Lvert, OpenBrace, y, Sp, InMacro, Sp, Reals(), Sp, Mid, Sp, EqualAt(), CloseBrace, Rvert, Eq, Infty),
        Seq(Iff, Sp, EqualProducts()),
        Seq(Iff, Sp, Open, P, Eq, Reflect(Q), Sp, Lor, Sp, P, Eq, Minus, Reflect(Q), Close),
        Seq(Iff, Sp, Open, EqualEverywhere(), Close),
    ]));

    private static Formula Degree(Formula polynomial) =>
        Seq(Operatorname, Grp(F.Id("deg")), Sp, polynomial);

    private static Formula GeneralFormula() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, Polynomials(), Colon, Sp,
            Open, Exists, Sp, s, Sp, Subset, Sp, Reals(), Sp, F.Text, Grp(Sp, F.Id("finite")), Comma, Sp,
            Max, Open, Degree(P), Comma, Sp, Degree(Q), Close, Sp, Lt, Sp, Lvert, Sp, s, Rvert, Sp, Land, Sp,
            Forall, Sp, y, Sp, InMacro, Sp, s, Comma, Sp, Open, D(0), Sp, Le, Sp, y, Sp, Land, Sp,
            EqualAt(), Close, Close),
        Seq(Iff, Sp, EqualProducts()),
        Seq(Iff, Sp, Open, Exists, Sp, G, Comma, Sp, T, Sp, InMacro, Sp, Reals(), OpenBracket, X, CloseBracket,
            Comma, Sp, P, Eq, At(G, X), Sp, At(T, X), Sp, Land, Sp,
            Open, Q, Eq, At(G, X), Sp, Reflect(T), Sp, Lor, Sp,
            Q, Eq, Minus, At(G, X), Sp, Reflect(T), Close, Close),
        Seq(Iff, Sp, Open, EqualEverywhere(), Close),
    ]));
}
