using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class PositiveTimeConvexityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite positive-time laws from stretched moments.",
        H("Finite positive-time laws from stretched moments"),
        Blocks(
            Describe.Lean(DescribeId.Create("exists-positive-time-law-of-stretch"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveTimeConvexity.exists_positive_time_law_of_stretch"),
                H("Finite positive-time laws from stretched moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A continuous moment map has finitely many real coordinates. Suppose zero belongs to the intrinsic interior of the closed convex hull of its strictly positive time values.")),
                    Paragraph(Text("If a finite probability law on the positive orbit closure gives a moment vector equal to a stretch factor greater than one times the target, the target is attained at distinct strictly positive times with positive weights of total one. The support is at most one more than the number of moment coordinates."))),
                DescribeRole.Theorem))));
}
