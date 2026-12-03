using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Repulsion;

internal sealed class SeparatedCauchyGramDocument : IScribeDocumentDefinition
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
    private static Formula Hypotheses => Seq(
        D(0), Lt, Sp, Id("delta"), Land, Sp,
        Open, All("r", Fin, All("s", Fin,
            Seq(Id("r"), Neq, Sp, Id("s"), Rightarrow, Sp, Id("delta"), Le, Sp,
                Lvert, Sp, Index("x", "r"), Minus, Index("x", "s"), Rvert))), Close);
    private static Formula Bound => Seq(
        Lvert, Sp, Int, Underscore, Grp(Id("a")), Caret, Grp(Id("b")), Sp,
        Vert, Sp, Call("S", Id("x"), Id("c"), Id("t")), Vert, Caret, Grp(D(2)), Sp, Id("dt"),
        Minus, Open, Id("b"), Minus, Id("a"), Close, Energy, Rvert, Sp,
        Le, Seq(Frac, Grp(D(2), Pi), Grp(Id("delta"))), Energy);
    private static Formula Statement => All("n", Seq(Mathbb, Grp(Id("N"))),
        All("x", Family(Real), All("delta", Real, All("c", Family(Complex),
        All("a", Real, All("b", Real, Seq(Open, Hypotheses, Close, Rightarrow, Sp, Bound)))))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pairwise separation controls exponential Gram energy uniformly in every finite dimension.",
        H("Separated Frequencies and Exponential Gram Energy"),
        Blocks(
            Paragraph(Text(
                "For n natural, real frequencies x indexed by Fin n, complex coefficients c, "
                + "and real t, write S(x,c,t)=sum_j c_j exp(i*x_j*t), where i is the imaginary unit, "
                + "and E(c)=sum_j |c_j|^2. Every sum ranges over Fin n, pi denotes the circle "
                + "constant, and delta is a positive separation between every pair of distinct frequencies.")),
            Describe.Lean(
                DescribeId.Create("separated-exponential-gram-bound"),
                DeclarationHandle.Create("D5/S3/Zeros/Repulsion/SeparatedCauchyGram.exponential_gram_distortion_of_separated"),
                H("One common coefficient family on every oriented interval"),
                StatementSource.FromAuthor(Disp(Statement)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix one frequency and partition its neighbors into those on the left "
                        + "and those on the right. On either side, divide each positive distance "
                        + "by delta and assign its natural-number floor. Every assigned integer is "
                        + "positive. Two distances in the same half-open bin [k,k+1) differ by "
                        + "less than one, contradicting separation for distinct neighbors. Thus "
                        + "the bin map is injective on each side separately.")),
                    Paragraph(Text(
                        "Replacing each scaled distance by its floor increases its reciprocal "
                        + "square. Injectivity bounds each finite side sum by the complete Basel "
                        + "series pi^2/6. Adding both sides gives sum_j (x_i-x_j)^(-2) at most "
                        + "pi^2/(3*delta^2), with the totalized diagonal reciprocal equal to zero. "
                        + "The inverse-square Cauchy-row theorem then applies with K=pi/delta "
                        + "and yields the displayed error constant 2*pi/delta.")),
                    Paragraph(Text(
                        "The coefficients are the same throughout the integral and its diagonal "
                        + "energy. The estimate allows empty families, zero coefficient energy "
                        + "and either orientation of the endpoints. Applied to a selected finite "
                        + "family of distinct zero ordinates, it requires that family's actual "
                        + "positive separation. It proves no separation or simplicity assertion "
                        + "for zeta zeros. Polynomial envelopes and their derivative terms require "
                        + "additional estimates."))),
                DescribeRole.Theorem))));
}
