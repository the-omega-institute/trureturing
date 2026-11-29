using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData;

internal sealed class SquaredMultiplicityTailDocument : IScribeDocumentDefinition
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
    private static Formula Statement => All("Z", Id("ZeroData"), All("K", Real,
        Seq(D(4), Le, Sp, Id("K"), Rightarrow, Sp,
            Call("T", Id("Z"), Id("K")), Le, Sp, Call("ofReal", Call("B", Id("K"))))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An unconditional explicit tail bound for squared analytic multiplicities of distinct nontrivial zeta zeros.",
        H("Squared-Multiplicity Zero Tail"),
        Blocks(
            Paragraph(Text(
                "Let Z be a duplicate-free exhaustive presentation of the actual nontrivial "
                + "zeta zeros rho(Z,k), with their exact analytic multiplicities m(Z,k). "
                + "Write T(Z,K) for the sum in the extended nonnegative reals of "
                + "ofReal(m(Z,k)^2/|rho(Z,k)|^2) over |Im rho(Z,k)|>K. "
                + "The boundary is excluded. Put L(K)=log(K+3) and "
                + "B(K)=16384*(L(K)^2/K^2+(L(K)^2+2*L(K)+2)/K). "
                + "The map ofReal embeds a nonnegative real into the extended nonnegative reals.")),
            Describe.Lean(
                DescribeId.Create("actual-squared-multiplicity-tail"),
                DeclarationHandle.Create("D5/S3/Weil/ZeroData/SquaredMultiplicityTail.actual_squared_multiplicity_tail"),
                H("A bound uniform in the real cutoff and zero presentation"),
                StatementSource.FromAuthor(Disp(Statement)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For u>=4, the half-window (u,u+1] with real part at least 1/2 "
                        + "has total analytic multiplicity at most 64*log(u+3). "
                        + "For nonnegative weights the sum of their squares is at most "
                        + "the square of their sum. The same-height mirror maps the left half "
                        + "injectively into the right half and preserves multiplicity. "
                        + "Conjugation transports the negative ordinate window into the positive "
                        + "one. Therefore any finite subset of the absolute-height cell "
                        + "u<|Im rho|<=u+1 has total squared multiplicity at most "
                        + "4*(64*log(u+3))^2. First bound every reciprocal norm-square "
                        + "by 1/u^2: the mirror need not preserve the norm off the critical line.")),
                    Paragraph(Text(
                        "Set f(x)=log(x+3)^2/x^2 and "
                        + "F(x)=(log(x+3)^2+2*log(x+3)+2)/x. "
                        + "The inequality log(x+4)<=log(x+3)+1/(x+3) and an exact "
                        + "rational expansion prove f(x+1)+F(x+1)<=F(x) for x>0. "
                        + "Put L=log(x+3), M=L+1/(x+3), and P(y)=y^2+2*y+2. "
                        + "The envelope residual F(x)-P(M)/(x+1)-M^2/(x+1)^2 "
                        + "has numerator (x+3)^2*L^2 "
                        + "+2*(2*x+3)*(x+3)*L+5*x^2+22*x+18 "
                        + "over the positive denominator x*(x+1)^2*(x+3)^2. "
                        + "Finite telescoping gives sum_(j<N) f(K+j)<=f(K)+F(K). "
                        + "Partition each finite zero subset into the endpoint-correct "
                        + "absolute-height cells, and apply this bound. Bounded nonnegative "
                        + "finite sums yield real tail summability and then the extended inequality.")),
                    Paragraph(Text(
                        "No RH assumption, simplicity assumption or finite numerical zero "
                        + "certificate is used. The estimate controls omitted squared-multiplicity "
                        + "mass; it does not prove a small global Burnol-Li defect, simplicity "
                        + "or vertical repulsion. The constant is conservative. The local Jensen "
                        + "input and exact analytic multiplicities are those of the cited "
                        + "ExplicitLargeHeightZeroCount and ZeroDataNonemptyIffInfinite sources."))),
                DescribeRole.Theorem))));
}
