using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class BalazardFilteredGramDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/BalazardFilteredGram.";
    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula C => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Sub(Formula f, Formula i) => Seq(f, Underscore, Grp(i));
    private static Formula M => F.Id("M");
    private static Formula Z => F.Id("z");
    private static Formula App(Formula f, Formula x) => Seq(f, Open, x, Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The logarithmic Balazard rank-one correction preserves a uniform finite Gram bound.",
        H("The finite Balazard dual Gram"),
        Blocks(
            Paragraph(Text(
                "For m at least one, put eta_m = (m+1) log(m+1) - 2m log m "
                + "+ (m-1) log(m-1), with the last summand taken as zero when m=1. "
                + "Thus eta_1 = 2 log 2. For M natural and a complex sequence z, set "
                + "A_M(z) = sum from j=1 to M of |z_j| squared. Set Q_M(z) equal to "
                + "the sum from j=0 to M of |z_(j+1)-z_j| squared, plus the squared "
                + "absolute value of the sum from j=1 to M of eta_j z_j.")),
            Describe.Lean(
                DescribeId.Create("balazard-finite-gram-sixtyfour-fifteenths"),
                DeclarationHandle.Create(Prefix + "balazard_gram_le_sixtyfour_fifteenths"),
                H("Uniform bound with both endpoints"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, M, InMacro, Sp, N, Comma, Sp,
                    Forall, Sp, Z, Colon, N, To, Sp, C, Comma, Sp,
                    Sub(Z, D(0)), Eq, D(0), Land, Sp,
                    Sub(Z, Seq(M, Plus, D(1))), Eq, D(0), Sp, Rightarrow, Sp,
                    App(Sub(F.Id("Q"), M), Z), Le, Sp,
                    Seq(Frac, Grp(D(6, 4)), Grp(D(1, 5))), App(Sub(F.Id("A"), M), Z)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The difference energy is the quadratic form of the tridiagonal matrix "
                    + "L_M with diagonal 2 and adjacent entries -1. The second term is "
                    + "the concrete rank-one form eta eta*. The bound therefore states "
                    + "L_M + eta eta* <= (64/15) I. For M=1 the difference energy contains "
                    + "two copies of |z_1| squared; for M=0 it vanishes. Both endpoint "
                    + "conditions are necessary: at M=0, setting either z_0 or z_1 "
                    + "equal to one and the other equal to zero gives positive "
                    + "difference energy and zero coefficient energy.")),
                    Paragraph(Text(
                    "Use r=3/5 and the finite alternating filter T_K(e,n)=sum for k<K of "
                    + "(-r)^k e_(n+k). For 1<=n<=M+1 the coefficients a_n=T_(M+18-n)(eta,n) satisfy "
                    + "a_n+r*a_(n+1)=eta_n for 1<=n<=M, and each coefficient retains at least seventeen filter terms. "
                    + "A directed fourteen-term estimate gives a_1<=115762/100000. "
                    + "For n>=2 a paired rational barrier gives a_n<=(5001/5000) "
                    + "times (5/(8n-3)-1/(48n^3)). A complete finite rational telescope "
                    + "bounds the sum of the latter squares by 75334796981/230784712704. "
                    + "The resulting value of r*sum a_n^2 is at most "
                    + "26710822896871313429/26711193600000000000, strictly less than one. "
                    + "The finite exact-recurrence factorization then gives the result."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The logarithmic correction comes from the jump-functional dual system "
                + "in Michel Balazard, An arithmetical function related to Baez-Duarte's "
                + "criterion for the Riemann hypothesis, arXiv:1812.04309v1, Proposition 2. "
                + "The coefficient estimates above give the uniform finite bound directly.")),
            Paragraph(Text(
                "This is a finite quadratic-form estimate. Applying it to the actual half-line "
                + "L2 Nyman synthesis also requires the inner-product and jump-readout "
                + "identities for the dual vectors. The full synthesis coercivity bound "
                + "with coefficient (64/pi^2)*N additionally requires Jordan complete-jump "
                + "arithmetic and a limiting argument.")))));
}
