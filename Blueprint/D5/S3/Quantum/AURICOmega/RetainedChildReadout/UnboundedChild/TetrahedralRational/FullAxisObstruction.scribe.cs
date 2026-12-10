using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational;

internal sealed class FullAxisObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The obstruction to three active axes",
        H("The obstruction to three active axes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tetrahedral-rational-no-full-axis"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/FullAxisObstruction.no_full_joint_axis"),
                H("The obstruction to three active axes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive trace-one rational realization with two child levels and the exact tetrahedral reading, pass to the real support of its rational projection. The three compressed axes have no joint eigenspace on which all three squared eigenvalues are nonzero. Such a space forces scalar squares and fills the four-dimensional support. The resulting singular cross block violates the rational norm constraint."))),
                DescribeRole.Theorem))));
}
