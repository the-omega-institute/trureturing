using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten;

internal sealed class CrossedHeinzLogMajorizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/CrossedHeinzLogMajorization";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/HilbertOperators/sababhehbourin2026crossedheinz");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Crossed-Heinz weak log-majorization",
        H("The crossed-Heinz parameter sets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("crossed-heinz-universal-weak-log"),
                DeclarationHandle.Create(Module + ".UniversalWeakLog"),
                H("Universal prefix products"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("At fixed dimension and exponent, take every pair of complex positive semidefinite "
                    + "matrices and every nonempty prefix through the full dimension. The product of that prefix of "
                    + "decreasing singular values for the crossed sum is at most the corresponding product for A+B."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("crossed-heinz-parameter-classification"),
                DeclarationHandle.Create(Module + ".classify"),
                H("The complete classification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every integer n at least two and every real t strictly between zero and one, "
                        + "the following universal comparison holds exactly when n equals two or t equals one half. "
                        + "For every pair of complex positive semidefinite n-by-n matrices A and B and every integer k "
                        + "from one through n, the product of the k largest singular values of the crossed sum "
                        + "A to the power t times B to the power (1-t) plus B to the power t times A to the power (1-t) "
                        + "is at most the product of the k largest singular values of A+B. "
                        + "This answers Sababheh and Bourin Question 2.5.")),
                    Paragraph(Text("In order two, the spectral overlap expresses the determinant of the crossed sum as "
                        + "an interpolation of two commuting determinants minus a nonnegative correction. Scalar Young "
                        + "bounds the interpolant by the determinant of the sum. A bound on the product of the "
                        + "spectral differences controls the correction by the same determinant. "
                        + "The Tian–Xu contraction argument supplies the first prefix. The midpoint uses the two Loewner "
                        + "bounds by the sum and Horn's multiplicative singular-value inequality.")),
                    Paragraph(Text("For every exponent outside the midpoint in the open unit interval, a bordered order-three construction reduces the scaled "
                        + "determinants to a quadratic form in order two through the adjugate. Unequal scales on two "
                        + "rank-one matrices give a strict excess for that exponent. A positive diagonal perturbation "
                        + "and a sufficiently small positive lift parameter preserve the excess. Adding zero blocks "
                        + "preserves the violated third prefix in every larger dimension."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sababheh-bourin-2026-crossed-heinz-question-2-5"),
                    ResolutionKind.Proved)))));
}
