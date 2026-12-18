using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Bessel;

internal sealed class FixedOrderAsymptoticDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Bessel/FixedOrderAsymptotic";
    private const string Digest =
        "The fixed real order modified Bessel integral has its Gaussian leading coefficient at positive infinity.";
    private static readonly LibraryNoteRef Dlmf =
        LibraryNoteRef.Create("D5/L/Asymptotics/nist2026dlmfbesselkintegral");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Large-argument asymptotic of the modified Bessel integral"),
        Blocks(Describe.Lean(
            DescribeId.Create("fixed-order-bessel-k-leading"),
            DeclarationHandle.Create(Gid + ".fixed_order_besselK_leading"),
            H("Gaussian leading coefficient for every fixed real order"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Dlmf),
            Blocks(
                Paragraph(Text(
                    "Fix any real order ν. As the real argument z tends to positive infinity, "
                    + "√z exp(z) Kν(z) tends to √(π/2). Here Kν uses the integral of "
                    + "exp(−z cosh(t)) cosh(νt) over positive t. This is the leading term of DLMF 10.40.2 on the positive real axis.")),
                Paragraph(Text(
                    "Substituting t = y/√z and factoring out exp(−z) gives a rescaled integrand. "
                    + "The identity cosh(t)−1 = 2 sinh(t/2)² and the derivative of sinh at zero "
                    + "give pointwise convergence to exp(−y²/2). For z ≥ 1 and y > 0, "
                    + "cosh(t) ≥ 1+t²/2 and |ν|y ≤ y²/4+ν² give the integrable bound "
                    + "exp(ν²) exp(−y²/4). Dominated convergence reduces the limit to the "
                    + "half-line Gaussian integral. The order remains fixed throughout the limit."))),
            DescribeRole.Theorem))));
}
