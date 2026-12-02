using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.BurnolGram;

internal sealed class CosineJetWeilRealizationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/BurnolGram/CosineJetWeilRealization.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cosine and scale derivative act on one compact smooth seed. Closed binomial derivative bounds control every iterate and the complete omitted Weil sum.",
        H("Cosine-Jet Tests and Their Complete Weil Gram"),
        Blocks(
            Describe.Lean(DescribeId.Create("cosine-jet-weil-pencil"),
                DeclarationHandle.Create(Prefix + "pencil"), H("The differential translation pencil"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real a and kappa, Df(u)=f(u-a)+f(u+a)+kappa·a·(f'(u+a)-f'(u-a)). "
                    + "The opposite derivative shifts preserve evenness. Smoothness and compact support are part of the actual Weil test bundle; no distributional test or formal multiplier substitutes for a function."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cosine-jet-weil-symbol"),
                DeclarationHandle.Create(Prefix + "symbol"), H("The complex-frequency multiplier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With the kernel exp(-izu), the multiplier is Q(z)=2·cos(a·z)-2·kappa·a·z·sin(a·z). "
                    + "A translation contributes exp(-iaz), and differentiation contributes iz. Thus the scale derivative has the displayed minus sign. "
                    + "Q is even and commutes with complex conjugation."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cosine-jet-weil-krylov-test"),
                DeclarationHandle.Create(Prefix + "krylovTest"), H("One seed and its operator iterates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The r-th test is D applied r times to b, with the zero iterate equal to b. Its transform is Q(z)^r times the transform of b. "
                    + "The seed is fixed across the entire finite Gram family."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cosine-jet-weil-jet-l1"),
                DeclarationHandle.Create(Prefix + "jetL1"), H("Actual derivative seminorms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The s-th seminorm is the integral of the norm of the actual s-th derivative of b. These are finite because b is compact and smooth."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cosine-jet-weil-binomial-budget"),
                DeclarationHandle.Create(Prefix + "binomialJetBudget"), H("A finite closed derivative budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "B_r(s)=2^r times the sum, for j from zero through r, of binomial(r,j)·abs(kappa·a)^j·jetL1(b,s+j). "
                    + "It requires only derivatives through s+r of the fixed seed. The budget counts derivative growth explicitly."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cosine-jet-weil-decay-budget"),
                DeclarationHandle.Create(Prefix + "decayBudget"), H("A derived two-jet coefficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "C_r=exp((R+r·abs(a))/2)·(B_r(0)+B_r(2)). Under the stated support premise it is nonnegative and bounds both conjugate transform readings by C_r/(1+Re(z)^2) throughout abs(Im(z)) at most one half. "
                    + "The radius grows with the iteration count; no fixed unit window is assumed."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cosine-jet-weil-support-binomial-jets"),
                DeclarationHandle.Create(Prefix + "krylov_support_and_binomial_jets"),
                H("All derivatives at every iteration depth"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If the support of b lies in [-R,R], the support of D^r b lies in [-(R+r·abs(a)),R+r·abs(a)], and jetL1(D^r b,s) is at most B_r(s) for every natural s. "
                    + "Translation preserves each L1 norm. The triangle inequality gives the one-step factor 2·(L_s+abs(kappa·a)·L_(s+1)); Pascal's identity turns its repeated application into the closed binomial sum. "
                    + "There is no nonzero-scale, real-seed or positivity hypothesis. At a=0 the operator is twice the identity and the budget is exact."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cosine-jet-weil-full-gram-tail"),
                DeclarationHandle.Create(Prefix + "full_gram_hankel_and_rational_tail"),
                H("Actual complete moments with an explicit tail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Assume the topological support of b lies in [-R,R]. Write F_b for the Fourier-Laplace transform of b, z_n=-i·(rho_n-1/2) for the actual spectral parameter of a nontrivial zero, and m_n for its analytic multiplicity. "
                        + "For indices r,s from zero through K, the actual full Weil Gram entry is the complete sum of m_n·F_b(z_n)·conj(F_b(conj(z_n)))·Q(z_n)^(r+s). "
                        + "Every analytic multiplicity and conjugate spectral reading is retained. The zero divisor satisfies sum_n m_n/(1+Re(z_n)^2)^2 < infinity unconditionally, by the existing finite-head and fourth-moment tail theorem. "
                        + "The existing absolute mixed summability theorem applies to these actual compact smooth tests.")),
                    Paragraph(Text(
                        "Put f_r=D^r b. The (r,s) mixed head over E is the sum, for n in E, of mixedWeilSummand Z f_s f_r n: its first test is f_s and its conjugated test is f_r. "
                        + "For any natural T at least five and finite E containing the symmetric spectral cutoff at T+1, the norm of the difference from this exact mixed head is at most C_r·C_s·rationalFourthMomentTail(T). "
                        + "The unconditional critical strip supplies the two conjugate closed-strip bounds. Their product is compared to the existing ordinate fourth moment, then summed over the entire complement. No unknown operator norm or assumed tail estimate remains.")),
                    Paragraph(Text(
                        "On the arithmetic side, the full form includes both pole terms. "
                        + "For a real seed the conjugate-node weight is F_b(z_n)^2, which can be negative or complex away from the real spectral axis. Replacing it with an absolute square would change the form. "
                        + "One may choose b to be any positive convolution power of a fixed seed; its transform then raises that seed's transform to the corresponding power. "
                        + "The full Gram is Hermitian by the general full-Weil theorem. An arbitrary finite E need not give a Hermitian head. Neither complete positivity nor a negative direction is asserted here."))), DescribeRole.Theorem)), []));
}
