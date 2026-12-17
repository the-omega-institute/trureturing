using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class QuadraticSchurContractionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A singular quadratic block pencil forces a singular second-order Schur complement.",
        H("Quadratic Schur contraction"),
        Blocks(
            Describe.Lean(DescribeId.Create("quadratic-schur-determinant"),
                DeclarationHandle.Create(
                    "D5/S3/LinearAlgebra/QuadraticSchurContraction.quadratic_schur_det_eq_zero"),
                H("Second-order singularity on the critical block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let the upper left block be t squared times F, and the off-diagonal blocks start at order t with B and C. " +
                    "Suppose the lower right block has invertible constant term D and all blocks are quadratic in t. " +
                    "If the full matrix is singular on a positive interval abutting zero, then the Schur complement of D with blocks F, B and C is singular. " +
                    "The proof rescales the two critical-block coordinates by t, uses the determinant polynomial on the interval, and evaluates that polynomial at zero. " +
                    "This applies to degeneracy of the critical eigenspace without selecting an eigenvector that varies continuously with t."))),
                DescribeRole.Theorem))));
}
