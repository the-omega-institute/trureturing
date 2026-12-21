using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra.GeometricVertexDecomposition;

internal sealed class RecursionDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/Recursion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Self-injectivity at minimal primes for the modified degree-initial recursion.",
        H("Self-injectivity for recursive degree-initial decompositions"),
        Blocks(Describe.Lean(DescribeId.Create("modified-recursion-injective-at-minimal-primes"),
            DeclarationHandle.Create(Owner + "injective_atMinimalPrimes"),
            H("Self-injectivity of the recursive quotient at minimal primes"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text(
                    "Let I be an ideal in a polynomial ring over a field in finitely many variables. " +
                    "If I satisfies the modified degree-initial recursion, then its quotient " +
                    "localized at any minimal prime is self-injective. The induction treats " +
                    "zero, unit, and variable-power ideals, and uses both child ideals at a split. " +
                    "At a split, unmixedness of the original ideal supplies the common component " +
                    "dimension needed to transfer self-injectivity from the initial quotient."))),
            DescribeRole.Theorem))));
}
