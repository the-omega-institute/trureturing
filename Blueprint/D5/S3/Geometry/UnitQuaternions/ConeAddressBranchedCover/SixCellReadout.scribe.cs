using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SixCellReadoutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six address masses are normalized squared matrix entries and invariant under tetrahedral transport",
        H("The six address masses are normalized squared matrix entries and invariant under tetrahedral transport"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-readout-frame-invariance"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.address_masses_frame_invariant"),
                H("Frame invariance of the six masses"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same corner permutation acts on both endpoints. It preserves whether the sides match and whether the corner labels match, and the induced permutation of ordered cells preserves the total weight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readout-purity"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.hermitian_masses_purity_denominator"),
                H("The purity denominator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a Hermitian state, the real part of the trace of its square sums the squared moduli of all entries. Both cross-side directions are counted."))),
                DescribeRole.Theorem))));
}
