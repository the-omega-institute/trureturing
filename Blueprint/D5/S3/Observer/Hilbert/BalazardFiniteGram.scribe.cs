using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class BalazardFiniteGramDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/BalazardFiniteGram.";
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
                DescribeId.Create("balazard-finite-gram-five"),
                DeclarationHandle.Create(Prefix + "balazard_gram_le_five"),
                H("Uniform bound with both endpoints"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, M, InMacro, Sp, N, Comma, Sp,
                    Forall, Sp, Z, Colon, N, To, Sp, C, Comma, Sp,
                    Sub(Z, D(0)), Eq, D(0), Land, Sp,
                    Sub(Z, Seq(M, Plus, D(1))), Eq, D(0), Sp, Rightarrow, Sp,
                    App(Sub(F.Id("Q"), M), Z), Le, Sp,
                    D(5), App(Sub(F.Id("A"), M), Z)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The difference energy is the quadratic form of the tridiagonal matrix "
                    + "L_M with diagonal 2 and adjacent entries -1. The second term is "
                    + "the concrete rank-one form eta eta*. The bound therefore states "
                    + "L_M + eta eta* <= 5 I. For M=1 the difference energy contains "
                    + "two copies of |z_1| squared; for M=0 it vanishes. Both endpoint "
                    + "conditions are necessary: at M=0, setting either z_0 or z_1 "
                    + "equal to one and the other equal to zero gives positive "
                    + "difference energy and zero coefficient energy.")),
                    Paragraph(Text(
                    "A two-block decomposition of twice the logarithmic linear form uses "
                    + "the coefficients eta_j-eta_(j+1) and eta_j, paired respectively "
                    + "with z_j and z_j+z_(j-1). The latter block runs through j=M+1. "
                    + "Positivity, monotonicity and eta_m <= m/(m*m-1) for m >= 2 give a telescoping "
                    + "tail. Together with eta_1 <= 7/5 and 1/2 <= eta_2 <= 3/5, "
                    + "the eta square sum is at most 141/50, and the squared-difference "
                    + "sum is at most 117/100. "
                    + "Their sum is 399/100 < 4. Finite Cauchy-Schwarz and the "
                    + "parallelogram identity finish the estimate."))),
                DescribeRole.Theorem),

            Paragraph(Text(
                "For real m>=2 define L4(m)=1/m+1/(6m^3)+1/(15m^5)+1/(28m^7), "
                + "and U4(m)=L4(m)+1/(45m^7(m^2-1)). These are lower and upper "
                + "bounds for the same logarithmic eta_m. The geometric expansion of "
                + "2(1-t)m/(m^2-t^2) leaves the nonnegative remainder "
                + "2(1-t)t^8/(m^7(m^2-t^2)); its integral is at most the added U4 term.")),
            Describe.Lean(
                DescribeId.Create("balazard-eta-one"),
                DeclarationHandle.Create(Prefix + "eta_one"),
                H("The first logarithmic coordinate"),
                StatementSource.FromAuthor(Disp(Seq(
                    Sub(F.Id("eta"), D(1)), Eq, D(2), F.Id("log"), Open, D(2), Close))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The term (m-1)log(m-1) is zero at m=1."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("balazard-eta-nonnegative"),
                DeclarationHandle.Create(Prefix + "eta_nonneg"),
                H("Nonnegative logarithmic coordinates"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("m"), InMacro, Mathbb, Grp(F.Id("R")), Comma,
                    F.Id("m"), Ge, D(1), Sp, Rightarrow, Sp, D(0), Le, Sp,
                    Sub(F.Id("eta"), F.Id("m"))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The integral kernel is nonnegative on the unit interval."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("balazard-eta-step"),
                DeclarationHandle.Create(Prefix + "eta_antitone_step"),
                H("A decreasing logarithmic step"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("m"), InMacro, Mathbb, Grp(F.Id("R")), Comma,
                    F.Id("m"), Ge, D(1), Sp, Rightarrow, Sp,
                    Sub(F.Id("eta"), Seq(F.Id("m"), Plus, D(1))), Le, Sp,
                    Sub(F.Id("eta"), F.Id("m"))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Compare the two integral kernels at the same t in (0,1)."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("balazard-eta-four-moments"),
                DeclarationHandle.Create(Prefix + "eta_four_term_bounds"),
                H("Four directed polynomial moments"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("m"), InMacro, Mathbb, Grp(F.Id("R")), Comma,
                    F.Id("m"), Ge, D(2), Sp, Rightarrow, Sp,
                    App(F.Id("L4"), F.Id("m")), Le, Sp, Sub(F.Id("eta"), F.Id("m")), Land, Sp,
                    Sub(F.Id("eta"), F.Id("m")), Le, Sp, App(F.Id("U4"), F.Id("m"))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Integrate the four polynomial moments and bound the complete positive remainder."))),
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
                + "with coefficient (75/pi^2)*N additionally requires Jordan complete-jump "
                + "arithmetic and a limiting argument.")))));
}
