using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalBoundaryMinimalFaceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalBoundaryMinimalFace", H("Exact minimal coordinate face and original closed-box reduction"), Blocks(
            Paragraph(Text("This native geometric reduction supports the manuscript Sharp boundary scale conductor for intrinsic integer boxes, including literal categorical cactus carriers (DAG_BOUNDARY_SCALE_SHARP.md), commit 23771bd61a1501a07417b6b58fd2fbfa4206306d, blob b890791a5d4d00434bfd409146262ebb3edcf174. Without assuming an exposing functional or preselected face, a free coordinate is defined by the existence of feasible points strictly above its lower bound and strictly below its upper bound. A finite average produces one strict relative-face witness simultaneously on precisely those coordinates. The remaining fixed coordinate values are integral and either zero or the upper cap. Restricting the literal matrix columns and subtracting the actual fixed baseline gives a strict real face residual. For every positive integral scale, bounded integer feasibility of the original closed box is exactly bounded feasibility on the free columns; upper and lower fixed entries are restored at their required scaled values. This includes zero caps and empty free sets. The separate period and determinant normalization are not assumptions in this reduction and are handled in the relative-face arithmetic module.")),
            Describe.Lean(DescribeId.Create("strict-free-coordinate-witness"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.strict_free_coordinate_witness"),
                H("Simultaneous exact strict witness on all free coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every free coordinate choose one feasible positive witness and one feasible below-cap witness. Average these finite tables with the initial table to obtain a feasible point strictly between both bounds at every free coordinate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("facebase-fixed"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.faceBase_fixed"),
                H("Every genuinely fixed coordinate equals its integral baseline"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A coordinate without both strict witnesses is identically zero or identically its upper cap, with the zero-cap case handled directly."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("facebase-bounds"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.faceBase_bounds"),
                H("Literal integral baseline satisfies all caps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every fixed value is zero or the integral upper bound, and all free baseline entries are zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("face-residual-strict"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.face_residual_strict"),
                H("Actual strict real residual witness on literal free columns"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Partition the original multiplication sum into fixed and free columns; subtract the fixed integral baseline to obtain the residual equation and genuine strict free-coordinate witness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("face-scaled-box-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryMinimalFace.face_scaled_box_iff"),
                H("Exact bounded integer feasibility equivalence at every positive scale"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any scaled feasible table divided by its positive scale belongs to the original real fibre and hence fixes the nonfree entries. Restricting and extending by the scaled fixed baseline gives the two directions of exact closed-box feasibility."))), DescribeRole.Theorem)
        )));
}
