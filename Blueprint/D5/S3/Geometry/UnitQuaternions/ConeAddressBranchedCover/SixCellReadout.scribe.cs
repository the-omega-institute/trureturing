using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SixCellReadoutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six address masses are invariant under simultaneous corner relabeling",
        H("The six address masses are invariant under simultaneous corner relabeling"),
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
                DescribeId.Create("six-readout-normalization"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.address_masses_normalize"),
                H("A nonzero denominator gives total mass one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six classes partition the 64 ordered cells. Dividing each class total by the nonzero total squared norm gives mass one. Both cross-side directions are counted."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readout-affine-span"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout.six_masses_affine_span"),
                H("Rational positive definite states span the normalization hyperplane"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Six specified rational positive definite trace-one states give six fixed readout vectors. Every normalized vector has unique affine weights on them. The six readouts and the full set of rational positive definite trace-one readouts have the same affine hull."))),
                DescribeRole.Theorem))));
}
