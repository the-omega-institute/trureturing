using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Repulsion;

internal sealed class CauchyGramBoundDocument : IScribeDocumentDefinition
{
    private static Formula Id(string s) => F.Id(s);
    private static Formula Call(string s, params Formula[] xs) =>
        Seq(Id(s), Open, Join(xs), Close);
    private static Formula Join(Formula[] xs) => xs.Length switch {
        0 => Seq(), 1 => xs[0],
        _ => Seq(xs[0], Comma, Sp, Join(xs[1..])) };
    private static Formula All(string s, Formula type, Formula body) =>
        Seq(Forall, Sp, Id(s), InMacro, Sp, type, Comma, Sp, body);
    private static Formula Real => Seq(Mathbb, Grp(Id("R")));
    private static Formula Complex => Seq(Mathbb, Grp(Id("C")));
    private static Formula Fin => Call("Fin", Id("n"));
    private static Formula Family(Formula target) => Seq(Open, Fin, To, Sp, target, Close);
    private static Formula Index(string name, string index) => Seq(Id(name), Underscore, Grp(Id(index)));
    private static Formula Energy => Call("E", Id("c"));
    private static Formula Row => Seq(D(3), Sum, Underscore, Grp(Id("s"), InMacro, Sp, Fin), Sp,
        Open, Index("x", "r"), Minus, Index("x", "s"), Close,
        Caret, Grp(Minus, D(2)), Le, Sp, Id("K"), Caret, Grp(D(2)));
    private static Formula Hypotheses => Seq(
        Call("Injective", Id("x")), Land, Sp, D(0), Le, Sp, Id("K"), Land, Sp,
        Open, All("r", Fin, Row), Close);
    private static Formula Bound => Seq(
        Lvert, Sp, Int, Underscore, Grp(Id("a")), Caret, Grp(Id("b")), Sp,
        Vert, Sp, Call("S", Id("x"), Id("c"), Id("t")), Vert, Caret, Grp(D(2)), Sp, Id("dt"),
        Minus, Open, Id("b"), Minus, Id("a"), Close, Energy, Rvert, Sp,
        Le, D(2), Id("K"), Energy);
    private static Formula Statement => All("n", Seq(Mathbb, Grp(Id("N"))),
        All("x", Family(Real), All("K", Real, All("c", Family(Complex),
        All("a", Real, All("b", Real, Seq(Open, Hypotheses, Close, Rightarrow, Sp, Bound)))))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inverse-square Cauchy rows control exponential Gram energy in every finite dimension.",
        H("Cauchy Control of Exponential Gram Energy"),
        Blocks(
            Paragraph(Text(
                "For n natural, real frequencies x indexed by Fin n, complex coefficients c, "
                + "and real t, write S(x,c,t)=sum_j c_j exp(i*x_j*t), where i is the imaginary unit, "
                + "and E(c)=sum_j |c_j|^2. Every sum ranges over Fin n. Reciprocals are totalized: "
                + "0^(-1)=0, so the diagonal term in each inverse-square row is zero.")),
            Describe.Lean(
                DescribeId.Create("inverse-square-exponential-gram-bound"),
                DeclarationHandle.Create("D5/S3/Zeros/Repulsion/CauchyGramBound.exponential_gram_distortion_le"),
                H("One common coefficient family on every oriented interval"),
                StatementSource.FromAuthor(Disp(Statement)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let A_rs=(x_r-x_s)^(-1), B_rs=A_rs^2, r_r=sum_s A_rs and "
                        + "s_r=sum_s B_rs, with R=diag(r) and T=diag(s). Partial fractions with "
                        + "both diagonal corrections give A^2=RA-AR-T-2B. The matrix H=-i*A "
                        + "is Hermitian. Its commutator expectation vanishes on every eigenvector, "
                        + "and symmetry and nonnegative entries of B give the eigenvalue estimate "
                        + "theta^2 <= K^2 under the stated row hypothesis. Consequently this bounds "
                        + "the Euclidean operator norm of A by K. The spectral argument also covers "
                        + "the empty index set without choosing a maximum.")),
                    Paragraph(Text(
                        "For v_r(t)=c_r exp(i*x_r*t), the off-diagonal Gram integral is exactly "
                        + "i*(v(b)^*A*v(b)-v(a)^*A*v(a)). This follows by integrating each complex "
                        + "exponential and retaining the diagonal contribution (b-a)*E(c). "
                        + "Modulation preserves E(c), so the quadratic-form bound at the two "
                        + "endpoints proves the displayed constant 2K. No ordering of a and b "
                        + "and no positive lower bound on n or E(c) is needed.")),
                    Paragraph(Text(
                        "The same coefficients occur in the integral and in both endpoint forms. "
                        + "This estimate supplies frequency-family Gram control for subsequent "
                        + "zero-cluster arguments. A separation-to-row packing bound, derivative "
                        + "envelopes, actual zero-jet realization and arithmetic remainder bounds "
                        + "remain separate mathematical inputs. The estimate alone determines "
                        + "neither zeta-zero multiplicities nor their pair correlation."))),
                DescribeRole.Theorem))));
}
