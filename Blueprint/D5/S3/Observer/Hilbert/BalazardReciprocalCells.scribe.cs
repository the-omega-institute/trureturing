using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class BalazardReciprocalCellsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/BalazardReciprocalCells.";
    private static Formula Sub(Formula f, Formula i) => Seq(f, Underscore, Grp(i));
    private static Formula N => F.Id("N");
    private static Formula C => F.Id("c");
    private static Formula J => F.Id("J");
    private static Formula M => F.Id("m");
    private static Formula App(Formula f, Formula x) => Seq(f, Open, x, Close);
    private static Formula NormSq(Formula x) => Seq(Vert, Sp, x, Vert, Caret, Grp(D(2)));
    private static Formula Jump => App(Sub(J, M), C);
    private static Formula Synthesis => App(Sub(F.Id("V"), N), C);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The complete divisor-jump energy is controlled by the actual half-line Nyman norm.",
        H("Nyman jump energy from reciprocal cells"),
        Blocks(
            Paragraph(Text(
                "Let H be complex L2 on the positive half-line with Lebesgue measure, "
                + "rho_n(x)=fract(1/(n*x)), and V_N c=sum from n=1 to N of c_n rho_n. "
                + "For m at least one, J_m(c) is the normalized divisor jump "
                + "(sum of c_n over 1<=n<=N and n dividing m)/m. "
                + "The Lean definition jumpReadout also takes the value zero at m=0.")),
            Describe.Lean(
                DescribeId.Create("nyman-complete-jump-energy"),
                DeclarationHandle.Create(Prefix + "synthesis_jump_energy"),
                H("Convergence and the constant-five bound"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, N, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
                    Forall, Sp, C, InMacro, Sp, Mathbb, Grp(F.Id("C")), Caret, Grp(N), Comma, Sp,
                    Operatorname, Grp(F.Id("Summable")), Open,
                    M, Mapsto, NormSq(App(Sub(J, Seq(M, Plus, D(1))), C)), Close, Land, Sp,
                    Sum, Underscore, Grp(M, Eq, D(1)), Caret, Grp(Infty), Sp,
                    NormSq(Jump), Le, Sp, D(5), NormSq(Synthesis)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The convergence assertion and estimate hold for every complex coefficient "
                        + "vector, including the empty synthesis N=0. They require no spectral "
                        + "lower bound or Riemann hypothesis.")),
                    Paragraph(Text(
                        "Write I_m=(1/(m+1),1/m], k=1_(1,infinity)/x, and "
                        + "eta_m=(m+1)log(m+1)-2m log(m)+(m-1)log(m-1), "
                        + "with the last summand zero at m=1, so eta_1=2log2. "
                        + "The first dual vector is q_1=-2*1_I_1+2*log(2)*k. For m>=2, "
                        + "q_m=(m-1)*1_I_(m-1)-(m+1)*1_I_m+eta_m*k. "
                        + "Literal cell integration gives inner(q_m,rho_n)=1_(n divides m)/m. "
                        + "For m>=2 the remaining term is "
                        + "(floor(m/n)-floor((m-1)/n))/m. The m=1 calculation uses only I_1 "
                        + "and the common reciprocal tail.")),
                    Paragraph(Text(
                        "For a finite packet with z_0=z_(M+1)=0, the sum z_m q_m has a constant value "
                        + "j*z_(j+1)-(j+1)*z_j on I_j and reciprocal tail "
                        + "(sum eta_m*z_m)/x. Its cell energies telescope to the Dirichlet "
                        + "difference energy with both endpoints retained. The finite logarithmic "
                        + "Balazard Gram bound therefore gives norm(sum z_m*q_m)^2 "
                        + "at most 5*sum |z_m|^2. Finite synthesis-analysis duality bounds every "
                        + "partial sum of |inner(q_m,V_N c)|^2 by 5*norm(V_N c)^2. "
                        + "Nonnegativity then gives convergence and the complete sum estimate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nyman-complete-jump-energy-sixtyfour-fifteenths"),
                DeclarationHandle.Create(Prefix + "synthesis_jump_energy_sixtyfour_fifteenths"),
                H("The constant sixty-four fifteenths"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, N, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
                    Forall, Sp, C, InMacro, Sp, Mathbb, Grp(F.Id("C")), Caret, Grp(N), Comma, Sp,
                    Operatorname, Grp(F.Id("Summable")), Open,
                    M, Mapsto, NormSq(App(Sub(J, Seq(M, Plus, D(1))), C)), Close, Land, Sp,
                    Sum, Underscore, Grp(M, Eq, D(1)), Caret, Grp(Infty), Sp,
                    NormSq(Jump), Le, Sp, Seq(Frac, Grp(D(6, 4)), Grp(D(1, 5))), NormSq(Synthesis)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The literal finite logarithmic Gram estimate with constant 64/15 "
                        + "bounds the same reciprocal-cell dual packets. For the finite "
                        + "readouts b_m=inner(q_m,f), set W=sum b_m*q_m. Conjugate-linearity "
                        + "in the first inner-product variable gives inner(W,f)=sum |b_m|^2. "
                        + "Cauchy-Schwarz and the packet norm bound yield every partial-sum "
                        + "estimate with constant 64/15. Nonnegative partial sums then give "
                        + "summability and the full series bound for the actual synthesis. "
                        + "The first vector, both zero endpoints and N=0 are retained.")),
                    Paragraph(Text(
                        "The constant-five inequality follows by numerical weakening. "
                        + "The estimate controls the actual positive-half-line jump energy; "
                        + "it makes no claim of density, an optimal constant or target approximation."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The jump-functional dual system is due to Michel Balazard, "
                + "An arithmetical function related to Baez-Duarte's criterion for the "
                + "Riemann hypothesis, arXiv:1812.04309v1, Proposition 2. "
                + "The normalization here uses an inner product conjugate-linear in its first "
                + "argument. The coefficient coercivity estimate additionally needs the complete "
                + "Jordan arithmetic identity; no eigenvalue or density conclusion is asserted here.")))));
}
