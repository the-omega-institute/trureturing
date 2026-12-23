using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra.GeometricVertexDecomposition;

internal sealed class AffinePrimeDimensionDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/AffinePrimeDimension.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common dimension of minimal components from associated-prime heights.",
        H("Common dimension of affine minimal components"),
        Blocks(Describe.Lean(DescribeId.Create("common-component-dimension-of-associated-height"),
            DeclarationHandle.Create(Owner + "common_component_dimension_of_associated_height"),
            H("Equal finite dimensions of the minimal components"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text(
                    "Let A be a finite-type domain over a field k and I an ideal of A. " +
                    "If all associated primes of A/I have the same height in A, there is one " +
                    "natural number r such that every minimal-prime quotient of A/I has Krull " +
                    "dimension r. The affine height formula gives the dimension of each " +
                    "component from the height of its inverse-image prime in A."))),
            DescribeRole.Theorem))));
}
