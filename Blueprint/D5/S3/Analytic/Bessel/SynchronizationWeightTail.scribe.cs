using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Bessel;

internal sealed class SynchronizationWeightTailDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Bessel/SynchronizationWeightTail";
    private const string Digest =
        "The positive-lag tail of the synchronization weight is a scaled first-order modified Bessel integral.";
    private static readonly LibraryNoteRef Dlmf =
        LibraryNoteRef.Create("D5/L/Asymptotics/nist2026dlmfbesselkintegral");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "noncomputational-analytic-estimate"),
        H("Exact tail of the synchronization weight"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("synchronization-weight"),
                DeclarationHandle.Create(Gid + ".synchronizationWeight"),
                H("Weight defined by the speed integral"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Dlmf),
                Blocks(Paragraph(Text(
                    "For positive speed cap B and positive lag t, the weight is 2/π times the "
                    + "integral of √(B²+u²) exp(−t√(B²+u²)) over u > 0."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("synchronization-weight-tail"),
                DeclarationHandle.Create(Gid + ".synchronizationWeight_tail"),
                H("Tail integral beyond a positive lag threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Dlmf),
                Blocks(
                    Paragraph(Text(
                        "For B > 0 and R > 0 the weight is integrable on t > R, "
                        + "and its integral there is (2B/π) K₁(BR). Here K₁ is the "
                        + "first-order modified Bessel function given by its hyperbolic integral.")),
                    Paragraph(Text(
                        "First integrate the nonnegative speed-lag kernel in t. "
                        + "The speed factor cancels and the resulting exponential is dominated "
                        + "by exp(−Ru) for u > 0. This proves joint integrability and permits the "
                        + "change of order. Substituting u = B sinh(v) gives √(B²+u²) = B cosh(v) "
                        + "and the Jacobian B cosh(v). The transformed kernel is integrable by "
                        + "the Gaunt module's Bessel-kernel lemma at order one. Factoring out B "
                        + "gives the first-order Bessel integral."))),
                DescribeRole.Theorem))));
}
