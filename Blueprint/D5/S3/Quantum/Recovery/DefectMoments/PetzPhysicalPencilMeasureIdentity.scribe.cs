using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.DefectMoments;

internal sealed class PetzPhysicalPencilMeasureIdentityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalPencilMeasureIdentity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The physical pencil has the compact Helstrom measure.",
        H("The physical pencil has the compact Helstrom measure"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exists-physicalpencilmeasure-eq-compacthelstrommeasure"),
                DeclarationHandle.Create(Module + ".exists_physicalPencilMeasure_eq_compactHelstromMeasure"),
                H("The spectral-measure identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "For arbitrary finite retained and environment index types, let X and R be positive semidefinite joint "
                        + "matrices, 1≤B, and R≤B X. The measure on [0,1] obtained by integrating the actual normalized filled-pencil "
                        + "spectral tests equals the pushforward by u↦u/B of H(u) du on [0,B], where H is the right partial-trace Helstrom gap. "
                        + "Its total mass is the Lebesgue integral over v>0 of the squared norm of the normalized residual. For every "
                        + "continuous real f on [0,1], the real quadratic form of f(U(v)) on that residual is integrable over v>0, and "
                        + "its integral equals the integral of f against the common measure. The transforms agree via the interior "
                        + "trace-log loss at t=s/(B+s) for s>0. This covers singular references, zero mass, and empty factors."))),
                DescribeRole.Theorem))));
}
