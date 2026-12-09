using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class ReflectedEffectDisksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact disk test for the reflected calibrated effect",
        H("An exact disk test for the reflected calibrated effect"), Blocks(
            Describe.Lean(DescribeId.Create("reflected-coherent-effect-disks"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/ReflectedEffectDisks.coherent_effect_gate"),
                H("Both positivity tests reduce to two disks and one interval"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Remove each saturated rank-one direction, then subtract the two common null directions to test only the retained principal pair. A literal coherent Gram entry replaces the final phase product. Both disks include their semidefinite boundaries. The calibrated row equations remain inputs, and no feasible physical twist is asserted."))), DescribeRole.Theorem))));
}
