using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.ProjectiveSimulation;

internal sealed class CovarianceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/ProjectiveSimulation/Covariance.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Resource/routhorodeckibhattacharya2026projectivesimulation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projective-simulation covariance.",
        H("Projective-simulation covariance"),
        Blocks(
            Describe.Lean(DescribeId.Create("covariance-outcomecovariance"),
                DeclarationHandle.Create(Prefix + "outcomeCovariance"), H("Covariance of encoded outcomes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For each pair of coordinates, subtract the product of the two probability marginals from every joint probability and sum against the two encoded coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("covariance-projective-covariance-bound"),
                DeclarationHandle.Create(Prefix + "projective_covariance_bound"), H("Covariance bound for projective simulation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For any finite label set, common encoding in three real coordinates and nonnegative diameter upper bound D, any joint distribution produced by independently mixed projective-simulable qubit measurements on a shared two-qubit state has a square-root singular-value sum at most D/2. The local trace norms are bounded by convexity. The centered Pauli matrix is contractive, and finite Schatten Hölder bounds the product."))),
                DescribeRole.Theorem))));
}
