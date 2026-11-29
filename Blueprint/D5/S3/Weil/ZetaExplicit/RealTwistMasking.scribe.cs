using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaExplicit;

internal sealed class RealTwistMaskingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZetaExplicit/RealTwistMasking.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real twisted zeros can mask scalar oscillation",
        H("A centered finite spectral family"),
        Blocks(
            Describe.Lean(DescribeId.Create("scalar-four-zero-error"),
                DeclarationHandle.Create(Owner + "scalarError"), H("The scalar error"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real frequency tau and logarithmic coordinate t, put c=tau²+3/16, "
                    + "q=c²+tau²/4, a=c/q and b=tau/(2q). The scalar error is "
                    + "E(t)=2[e^(−t/4)(a cos(tau t)−b sin(tau t)) "
                    + "+e^(−3t/4)(a cos(tau t)+b sin(tau t))−a e^(−t)]. "
                    + "Its four modes have abscissas 3/4 and 1/4 and ordinates ±tau."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("centered-twisted-error"),
                DeclarationHandle.Create(Owner + "twistedError"), H("The twisted error"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Put H(t)=(64/7)[e^(−t/8)+e^(−7t/8)−e^(−t)] and "
                    + "r(t)=E(t)−H(t)+e^(−t). The two real twisted roots are 7/8 and 1/8. "
                    + "The final e^(−t) is the endpoint contribution of the literal minus one "
                    + "in the centered logarithmic derivative."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("signed-logarithmic-derivative"),
                DeclarationHandle.Create(Owner + "signedLogDerivative"), H("The signed pole expansion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write rho=3/4+i tau and sigma=1/4+i tau. Define D(s) as "
                    + "1/(s−7/8)+1/(s−1/8)−1/(s−rho)−1/(s−conj(rho)) "
                    + "−1/(s−sigma)−1/(s−conj(sigma))−1. The corresponding root sets "
                    + "are stable under conjugation and reflection about 1/2."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("real-twist-masking-countermodel"),
                DeclarationHandle.Create(Owner + "real_twist_masking_countermodel"),
                H("All numerical upper bounds coexist with unbounded scalar samples"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every positive integer k take tau=k pi/log 2. For every t≥0, "
                        + "r(t)≤−4e^(−t/8) and |r(t)|≤23e^(−t/8). For all real phi≥1, "
                        + "T≥B≥0 and x,y≥0, one has B(r(x)/phi−r(y)/phi)+T r(y)≤0. "
                        + "The same functions satisfy, for Re(s)>7/8 and s≠1, the exact identity "
                        + "integral from 0 to infinity of r(t)e^((1−s)t) dt "
                        + "=(D(s)/s−D(1))/(s−1).")),
                    Paragraph(Text(
                        "Define U(X)=X E(log X)+1 for X≥1. With n=2^j, the ratio "
                        + "U(n⁶)/n³ tends to positive infinity as j tends to infinity. "
                        + "Indeed tau(6j log 2)=2 pi(3kj), so both sine terms vanish and "
                        + "both cosine terms equal one. Since a>0 and a≤1/4, the ratio is "
                        + "at least 2a exp((6j log 2)/4), which tends to infinity.")),
                    Paragraph(Text(
                        "For tau≥2 and t≥0 the two coefficients lie between zero and 1/4. The triangle "
                        + "inequality gives |E(t)|≤3e^(−t/8), while H(t)≥8e^(−t/8). "
                        + "Thus the real twisted roots dominate all scalar oscillations in the "
                        + "one-sided numerical error. Rewriting the two-scale expression as "
                        + "(B/phi)r(x)+(T−B/phi)r(y) proves its sign for the entire family.")),
                    Paragraph(Text(
                        "These are finite spectral functions, not Dirichlet L-functions. "
                        + "No Euler product, nonnegative arithmetic coefficients, gamma factor or "
                        + "CM geometric realization is asserted. The result isolates the loss "
                        + "of real-axis sign information when using the numerical two-scale "
                        + "inequality obtained from A/B/C as a black box; it does not refute RH or remove the "
                        + "auxiliary-twist zero selection in the arithmetic proof."))), DescribeRole.Theorem))));
}
