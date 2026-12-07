using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class ClosedNormalProbeDisplacementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single integer commutator witness gives the displacement of every based probe.",
        H("Probe displacement of a closed word of normal factors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("closed-normal-probe-displacement"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/ClosedNormalProbeDisplacement.closed_normal_probe_displacement"),
                H("The guard-square remainder controls all probes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The ordered factors of a closed normal word multiply to an integer quaternion. "
                        + "The closed-word congruence gives one scalar term and one integer remainder.")),
                    Paragraph(Text("To compare the cleared transported probe with the norm-scaled probe, commute the probe past the word before multiplying by the conjugate. "
                        + "The scalar term commutes with every probe, so the same remainder supplies the commutator in each comparison."))),
                DescribeRole.Theorem))));
}
