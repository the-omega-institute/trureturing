using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class RebitFiniteDiskDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact attainable two-level readout with an arbitrary finite spectator.",
        H("The parity-dependent disk"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("reaches-iff-parity-disk"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitFiniteDisk.reaches_iff_parity_disk"),
                H("The finite spectator determines the sharp radius"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take two real two-level factors and a nonempty finite spectator of dimension n. " +
                        "The input is positive semidefinite, and its quadratic form on each three-factor " +
                        "product vector is the product of the three squared norms. In this scaling the " +
                        "diagonal entries are one. Retain the diagonal, multiply each off-diagonal " +
                        "entry by the real coefficient c, and normalize the square by its trace.")),
                    Paragraph(Text(
                        "On the first two-level factor, the attainable X and Z readings fill precisely " +
                        "the closed disk of radius c²η/(2n+c²η), where η is n minus its remainder " +
                        "modulo two. The output set is the origin for c = 0 and for n = 1.")),
                    Paragraph(Text(
                        "The two conditional blocks obey the same rectangular skew-purity bound. " +
                        "The squares of the cross entries add to the output denominator and cancel in " +
                        "the Z numerator. The sharp block in one sector and the identity in the other " +
                        "attain the vertical endpoint. Mixing the sharp block with the identity fills " +
                        "the radii. Orthogonal conjugation on the first factor supplies the directions."))),
                DescribeRole.Theorem))));
}
