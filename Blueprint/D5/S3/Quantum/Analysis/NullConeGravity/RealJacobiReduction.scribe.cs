using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class RealJacobiReductionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positive known Jacobi field determines a normalized second solution and the full real solution basis.",
        H("Real Jacobi reduction of order"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("real-jacobi-reduction"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/RealJacobiReduction.real_jacobi_reduction"),
                H("Second solution, Wronskian and unique coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On an open connected real interval, let the positive radius a solve the scalar Jacobi equation a''=Ka. Supply an antiderivative F with derivative equal to the inverse square of a. The second solution aF has derivative a'F+1/a and second derivative K aF. Its Wronskian with a equals one.")),
                    Paragraph(Text("For another solution j, the quantity a j'−a'j is constant, with value beta at the base point. The derivative of j/a−beta F then vanishes. Its constant value alpha at the base point gives j=alpha a+beta aF on the interval. These coefficients are unique, since equality of the functions gives equality of their derivatives at the interior base point.")),
                    Paragraph(Text("Along any filter where a has finite limit a_c and the supplied primitive F tends to zero, the second solution tends to zero, and the linear combination with constants alpha and beta tends to alpha a_c. In the affine null horizon the positive radius and the integral from the horizon furnish such a primitive. The geometric affine parameter and its regularity are established in the experiment. [Positive-area null horizon](https://github.com/the-omega-institute/trureturing-experiments/pull/2917)"))),
                DescribeRole.Theorem)
        ), []));
}
