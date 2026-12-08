using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class RebitOutputDiskDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attainable one-site readout after a normalized-square step.",
        H("A sharp one-rebit output disk"),
        Blocks(
            Describe.Lean(DescribeId.Create("reaches-iff-disk"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.reaches_iff_disk"),
                H("The reachable X and Z components form a closed disk"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take at least two rebits and fix all initial real rank-one product statistics "
                        + "to those of the uniform state. Positive semidefiniteness and those statistics "
                        + "give trace one. Keep the computational diagonal, multiply off-diagonal entries "
                        + "by c, and divide the square by its trace.")),
                    Paragraph(Text(
                        "With m the dimension of one block conditioned on the first bit, the exact "
                        + "radius in the X and Z plane is c²(m−2)/(4+c²(m−2)). The two-rebit case and "
                        + "zero retention both give the origin. The formula holds for all real c. "
                        + "A dephasing mixture uses c between zero and one.")),
                    Paragraph(Text(
                        "Apply the paired purity bound to the two conditional blocks. Squared "
                        + "cross-block entries cancel in the Z numerator and enter the denominator. "
                        + "The bound is attained by one rank-two Wootters block and one uniform block. "
                        + "Their product statistics agree with the uniform state. Mix the attaining "
                        + "state with the uniform state to fill the radii, and conjugate by a real "
                        + "orthogonal matrix on the first site to obtain every direction. The Wootters "
                        + "states are from Entanglement Sharing in Real-Vector-Space Quantum Theory, "
                        + "equations (21)–(24), DOI 10.1007/s10701-010-9488-1."))),
                DescribeRole.Theorem)),
        []));
}
