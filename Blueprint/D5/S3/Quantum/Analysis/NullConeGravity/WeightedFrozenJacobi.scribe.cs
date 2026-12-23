using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class WeightedFrozenJacobiDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The doubled Laurent frequency detects a Jacobi defect when the material mean is frozen.",
        H("Weighted frozen Jacobi obstruction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-frozen-jacobi"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/WeightedFrozenJacobi.weighted_frozen_jacobi"),
                H("The doubled coefficient of the frozen cyclic sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take complex Laurent polynomials with the Euler derivative and a complex-linear functional that sends the constant one to one. In each bracket subtract the functional's value from each input before forming the Laurent vector-field bracket.")),
                    Paragraph(Text("On the monomials of frequencies n, minus n, and twice n, with n a nonzero integer, take the left-nested cyclic sum. Its coefficient at twice n equals four times n squared times one minus the product of the functional values on the first two monomials.")),
                    Paragraph(Text("When the two functional values are conjugate and their common modulus is strictly less than one, the cyclic sum is nonzero."))),
                DescribeRole.Theorem)
        ), []));
}
