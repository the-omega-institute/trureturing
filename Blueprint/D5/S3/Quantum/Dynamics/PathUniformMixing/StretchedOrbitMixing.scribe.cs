using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class StretchedOrbitMixingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Native path mixing from stretched orbit moments.",
        H("Native path mixing from stretched orbit moments"),
        Blocks(
            Describe.Lean(DescribeId.Create("mixing-of-stretched-phase-moments"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedOrbitMixing.mixing_of_stretched_phase_moments"),
                H("Native path mixing from stretched orbit moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any odd modulus q, consider a finite probability law on the closure of the strictly positive phase orbit of the folded path frequencies.")),
                    Paragraph(Text("If its nonconjugate moments vanish and every off-diagonal conjugate moment equals −λ/(q−1) for λ > 1, positive-time convex transfer and the native projector criterion give the uniform average J/N, where N = q−1. Its times are distinct and positive, its weights are positive with total one, and its support lies between one and (N/2)² + 1."))),
                DescribeRole.Theorem))));
}
