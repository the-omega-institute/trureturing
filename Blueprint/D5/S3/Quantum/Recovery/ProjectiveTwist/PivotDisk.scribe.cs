using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class PivotDiskDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact oriented pivot-disk feasibility",
        H("Exact oriented pivot-disk feasibility"), Blocks(
            Describe.Lean(DescribeId.Create("positive-pivot-disk-feasibility"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PivotDisk.pivot_feasibility"),
                H("Two remaining moments admit a positive Hermitian form exactly under the pivot-disk predicate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix the two pivot diagonal moments. Positivity then defines an open disk for the complex pivot overlap. Two additional intensity equations become real lines in this disk. Independent lines determine a single point tested by a denominator-cleared quadratic comparison. Dependent lines must be consistent and have strictly subradius distance from the disk center. Tangency is excluded because the twist must be invertible. The physical projective chart and the recovery pencil are separate consumers."))),
                DescribeRole.Theorem))));
}
