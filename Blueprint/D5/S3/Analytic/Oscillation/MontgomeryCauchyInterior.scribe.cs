using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Oscillation;

internal sealed class MontgomeryCauchyInteriorDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Analytic/Oscillation/MontgomeryCauchyInterior";

    private static readonly LibraryNoteRef PairCorrelation =
        LibraryNoteRef.Create("D5/L/Weil/baluyotgoldstonsuriajayaturnagebutterbaugh2024paircorrelation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed Cauchy series and its positive cutoff have close interior energies.",
        H("Interior comparison with the full signed Cauchy series"),
        Blocks(
            Describe.Lean(DescribeId.Create("signed-cauchy-cutoff-energy"),
                DeclarationHandle.Create(Owner + ".signed_cauchy_cutoff_energy"),
                H("Uniform interior energy comparison for capped coefficients"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(
                    Paragraph(Text("Take a locally finite spectrum of distinct positive ordinates with cumulative "
                        + "positive integer multiplicity N. Assume N(u + 1) − N(u) ≤ A log(u + 3) for every u ≥ 0 "
                        + "with one fixed A ≥ 1, and N(u)/(u log u) → 1/(2π). For each ordinate γ "
                        + "take independent complex coefficients a and b, each of norm at most its multiplicity. "
                        + "Use the density pγ(t) = 1/(π(1 + (t − γ)²)). The series Q contains the terms "
                        + "a pγ(t) + b p−γ(t), and P contains the terms a pγ(t) with γ ≤ T. "
                        + "The series of norms of the paired terms is summable at every t. Partial sums indexed "
                        + "by finite subsets converge uniformly on every bounded closed interval. For every T ≥ 2 a constant depending only on the "
                        + "spectrum bounds the absolute difference of the squared-norm integrals on [0,T] "
                        + "by that constant times log(T + 3)³.")),
                    Paragraph(Text("Group omitted positive centers up to 2T by unit distance from T, "
                        + "and reflected centers up to height 2T by unit distance from zero. "
                        + "The two resulting bounds decay as 1/(1 + T − t) and 1/(1 + t). "
                        + "For greater absolute heights, the inverse-square tail bound gives a contribution "
                        + "of order log(T + 3)/T. Splitting P at t gives a uniform bound of order log(T + 3). "
                        + "Integrating the two endpoint majorants gives one additional logarithm."),
                        Ref("D5/S3/Analytic/Oscillation/OrdinateCounting"),
                        Ref("D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization"))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-montgomery-full-zero-energy"),
                DeclarationHandle.Create(Owner + ".actual_montgomery_full_zero_energy"),
                H("The Montgomery pair sum and the full zero energy"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(
                    Paragraph(Text("For T ≥ 2 and x ≥ 1 let F sum over ordered pairs of positive "
                        + "ordinate values γ, γ′ in (0,T], including the diagonal. Each summand is "
                        + "cos((γ − γ′) log x) times 4/(4 + (γ − γ′)²) and the product of the "
                        + "two analytic multiplicities. For a nontrivial zeta zero write ρ = 1/2 + δ + iγ. "
                        + "Sum 2 x^(δ + iγ)/(1 + ((t − γ) + iδ)²) over the whole zero set with analytic "
                        + "multiplicity. Write L for its squared-norm integral on [0,T]. Then the "
                        + "absolute difference between F and L/(2π) is at most C log(T + 3)³, "
                        + "with C independent of both x and T.")),
                    Paragraph(Text("The frozen riemannHypothesis theorem in D5.S3.Zeros.GRH sets δ = 0 "
                        + "at every zero. In Lemma 4 of Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh, "
                        + "arXiv:2306.04799v1, equations (2.12)–(2.13), this gives 2π pγ(t) exp(iγ log x) "
                        + "for the whole-zero summand before multiplying by the analytic multiplicity. "
                        + "Conjugation identifies the negative ordinates with the positive ordinates "
                        + "and preserves analytic multiplicities. Apply the signed interior comparison and "
                        + "the exterior localization of the finite sum. The prime-side mean square requires "
                        + "an estimate for the corresponding explicit-formula expression."),
                        Ref("D5/S3/Zeros/GRH"),
                        Ref("D5/S3/Weil/ZeroData/UnconditionalCanonicalZeroData"),
                        Ref("D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization"))),
                DescribeRole.Theorem))));
}
