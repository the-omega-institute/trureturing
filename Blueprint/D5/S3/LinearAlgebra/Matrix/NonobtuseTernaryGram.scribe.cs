using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class NonobtuseTernaryGramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nonobtuse unit-diagonal ternary Gram matrix has a sharp determinant bound from a Rayleigh cap.",
        H("Nonobtuse ternary Gram comparison"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("nonobtuse-ternary-gram-det-le"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/NonobtuseTernaryGram.det_le_of_rayleigh"),
                H("Sharp quadratic upper bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A Rayleigh test on a nonzero vector supplies an eigenvalue s at most the cap E. Positivity of the Gram matrix gives s nonnegative, and the unit diagonal gives the sum of eigenvalues equal to three.")),
                    Paragraph(Text("The determinant of the identity minus the Gram matrix is minus twice the product of its three pairings. Its nonpositive sign implies that the other two eigenvalues have product at most 2 minus s. Multiplication by s and monotonicity on the interval from zero to one give the stated comparison.")),
                    Paragraph(Text("Equality holds for the unit-diagonal Gram with only one nonzero pairing, equal to 1 minus E. This supplies a geometric upper bound on the same determinant used in the integral shell comparison."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nonobtuse-ternary-gram-det-lt"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/NonobtuseTernaryGram.det_lt_of_rayleigh"),
                H("Strict comparison for acute full-rank triples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Positive definiteness makes the selected eigenvalue strictly positive. Strictly positive pairings make the determinant of identity minus Gram strictly negative. The product comparison is then strict, so the geometric determinant bound is strict as well."))),
                DescribeRole.Theorem))));
}
