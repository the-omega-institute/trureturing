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
                Blocks(Paragraph(Text("Start with a positive trace-one rational matrix with two child levels and the exact tetrahedral reading. Its symmetric idempotent support projection fixes the density on both sides and has rank at most four. Compress each parent selector with this projection and multiply by four to obtain symmetric idempotents commuting with the density. The first axis is the sum of the first two positive parent projections minus the support projection and is supported on both sides. On the real support assume the three axes are symmetric and pairwise anticommute, the density commutes with the other two axes and the first squared axis has weighted trace one third of the trace of the density squared. A subspace stable under the first axis on which the three squares and the density each act by a scalar is zero if all three squared-axis scalars are nonzero. An occupied subspace would force scalar action of the first squared axis and the density on the whole four-dimensional support. The cross block M would then satisfy MM transpose equal to I divided by 48. Scaling a rational row of M by four gives the forbidden squared length one third."))),
                DescribeRole.Theorem))));
}
