using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class FrozenJacobiMeanClassificationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Evaluation at a nonzero complex point is the precise condition for a normalized frozen Laurent mean to preserve Jacobi.",
        H("Frozen Laurent means preserving Jacobi"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("frozen-jacobi-mean-classification"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/FrozenJacobiMeanClassification.frozen_jacobi_mean_classification"),
                H("The isolated Laurent coefficient and the evaluation criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take complex Laurent polynomials with the Euler derivative, and a complex-linear functional that sends the constant one to one. In each bracket remove the functional value from each input before taking the Laurent vector-field bracket.")),
                    Paragraph(Text("For input monomials of integer frequencies i, j and k, with k distinct from i and j, the coefficient of the left-nested cyclic sum at k is the negative of the product of k, the difference j minus i, and the difference between the moment at i plus j and the product of the moments at i and j.")),
                    Paragraph(Text("The frozen cyclic sum vanishes for all Laurent inputs exactly when the functional is multiplicative. Equivalently there is a nonzero complex value at which evaluating every Laurent polynomial gives the functional."))),
                DescribeRole.Theorem)
        ), []));
}
