using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class FourPlaneNormCompositionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rank and purity of a real five-by-five norm composition with a rank-four core.",
        H("Five-by-five norm composition with a four-dimensional core"),
        Blocks(Describe.Lean(
            DescribeId.Create("trace-and-rank-of-rank-four-core"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/FourPlaneNormComposition.trace_and_rank_of_rank_four_core"),
            H("The normal projection fixes the purity and rank"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Use orthonormal coordinates with four core coordinates and one unit normal " +
                    "in each input. The coefficient factor preserves the product of squared norms. " +
                    "Its restriction to the two core inputs has a four-dimensional output span. " +
                    "Let θ be the length of the projection of the product of the two unit normals " +
                    "onto that span. Then 0 ≤ θ ≤ 1 and the trace of the square of the raw Gram " +
                    "is 73 + 16θ². Its rank is 8 at θ = 1 and 13 for θ < 1.")),
                Paragraph(Text(
                    "Polarizing in the two normal coordinates gives the mixed Gram block. " +
                    "Each unit core slice is an isometry onto the same four-dimensional range. " +
                    "The output covariance yields the trace of the square. A Schur complement " +
                    "of the joint frame Gram gives the rank.")),
                Paragraph(Text(
                    "The ordinary tensor-product factor preserves product norms and has core rank sixteen. " +
                    "A factor with four orthonormal core columns and all other columns zero has " +
                    "core rank four and raw squared trace four. A nonzero input basis product " +
                    "maps to zero, so the factor fails norm preservation. " +
                    "Quaternion multiplication on the core with separate mixed outputs gives a model " +
                    "satisfying both hypotheses at θ = 0."))),
            DescribeRole.Theorem))));
}
