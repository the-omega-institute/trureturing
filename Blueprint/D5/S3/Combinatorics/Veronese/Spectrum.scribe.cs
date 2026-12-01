using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;
using Prose = StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Veronese;

internal sealed class SpectrumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Veronese/Spectrum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/alvarezmontaner2019generating");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Veronese determining matrix has a simple positive real spectrum.",
        H("Simple positive spectrum of the Veronese determining matrix"),
        Blocks(
            Paragraph(Prose.Text(
                "For b ≥ 2 and natural m,r with d=m−r−1 ≥ 1, let U be the determiningMatrix "
                + "whose one-based entry in row i and column j is the coefficient of "
                + "z^(r(b−1)+bi−j) in (1+z+⋯+z^(b−1))^m. The theorem below gives the "
                + "same d roots over the reals and after complexification.")),
            Describe.Lean(
                DescribeId.Create("veronese-determining-matrix-simple-positive-spectrum"),
                DeclarationHandle.Create(Prefix + "determiningMatrix_charpoly_eq_prod_X_sub_C"),
                H("Positive simple roots and real and complex factorizations"),
                StatementSource.FromAuthor(Disp(Seq(
                    Root(D(1)), Gt, Dot, Dot, Dot, Gt, Root(F.Id("d")), Gt, D(0), Quad,
                    Factorization(F.Id("R"), F.Id("U"), Root(F.Id("i"))), Quad,
                    Factorization(F.Id("C"), Complexify(F.Id("U")), Complexify(Root(F.Id("i"))))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Prose.Text(
                        "There is a strictly decreasing family of d positive real numbers "
                        + "λ₁>⋯>λ_d>0. The real characteristic polynomial is the product "
                        + "of the linear factors X−λᵢ, and the characteristic polynomial of "
                        + "the matrix obtained by applying Complex.ofRealHom entrywise is the "
                        + "product of X−λᵢ viewed in ℂ. The strict order makes every root distinct, "
                        + "so each occurs with algebraic multiplicity one. When d=1 the statement "
                        + "is the one positive scalar factor supplied by the positive diagonal entry.")),
                    Paragraph(Prose.Text(
                        "The proof starts with the full coefficient matrix. Finite knot deletion "
                        + "of divided-difference windows gives total nonnegativity, while the "
                        + "coefficient-decimation operator is polynomial dilation with positive "
                        + "diagonal factors b,b²,…,b^(m−1). Complementary-minor identities then "
                        + "give positive principal minors for every trailing block. Positive adjacent "
                        + "entries and Schur-complement reduction give the required adjacent bordered "
                        + "minors. Every compound is primitive because collision-free adjacent moves "
                        + "connect its subset indices and the diagonal is positive.")),
                    Paragraph(Prose.Text(
                        "Over ℂ, triangularization and the exterior-power coordinate calculation "
                        + "identify the roots of each compound with products of distinct positions "
                        + "in the list of roots of U, retaining multiplicities. Perron–Frobenius gives "
                        + "one positive, algebraically simple strictly dominant product at each order "
                        + "from 1 to d. A tie "
                        + "between consecutive moduli would give two dominant compound roots, so the "
                        + "moduli are strictly ordered. The positive prefix products at successive "
                        + "orders yield the positive real roots by successive ratios.")),
                    Paragraph(Prose.Text(
                        "For the source question, take b=p with p prime, retain the source's positive "
                        + "integers r,m with r+1<m, and set d=m−r−1. With one-based indices the "
                        + "Lean indices have values a=i−1 and c=j−1. The coefficient argument "
                        + "b(r+a+1)−(r+c+1) is exactly r(p−1)+pi−j. Thus the "
                        + "theorem applies to the original matrix U. At m=r+2 its sole entry "
                        + "equals the coefficient of z^(p−1) by digit complementation, so it is "
                        + "binomial(p+m−2,m−1). The coefficient-matrix theorem also permits composite "
                        + "bases and r=0.")),
                    Paragraph(Prose.Text(
                        "Àlvarez Montaner posed the distinct-eigenvalue question in §5 after the "
                        + "determining matrix and its complexity recurrence in §4.3 and Theorem 4.4. "
                        + "Enescu–Yao use the same determining matrix and treat the scalar endpoint "
                        + "and the dominant Perron root. Holte's carries matrix, the Diaconis–Fulman "
                        + "carries analysis, and Brenti–Welker's coefficient-decimation diagonalization "
                        + "supply full-matrix context. Jia's discrete-spline total-positivity theorem "
                        + "and the oscillation criterion of Gantmacher–Krein and Pinkus supply general "
                        + "matrix precedents. The contribution here is the checked application to the "
                        + "original trailing principal block for all admissible parameters. Priority "
                        + "for this application remains undetermined."))),
                DescribeRole.Theorem))));

    private static Formula Root(Formula index) => new Formula.Subscript(LambdaLower, index);

    private static Formula Complexify(Formula value) => new Formula.Apply(Iota, [value]);

    private static Formula Factorization(Formula field, Formula matrix, Formula root) =>
        Seq(new Formula.Apply(
                new Formula.Subscript(Seq(Operatorname, Grp(F.Id("charpoly"))), Seq(Mathbb, Grp(field))),
                [matrix]),
            Eq, new Formula.Subscript(Prod, Seq(F.Id("i"), Eq, D(1))), Caret, Grp(F.Id("d")), Sp,
            Open, F.Id("X"), Minus, root, Close);
}
