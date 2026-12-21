using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra.GeometricVertexDecomposition;

internal sealed class InitialBranchesDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/InitialBranches.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Self-injectivity at minimal primes of a two-branch initial quotient.",
        H("Minimal-prime localizations of the initial branches"),
        Blocks(Describe.Lean(DescribeId.Create("two-branch-initial-quotient-injective"),
            DeclarationHandle.Create(Owner + "initial_quotient_injective"),
            H("Self-injectivity for the branch intersection"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text(
                    "Let A be a commutative Noetherian ring and let C and N be ideals of A. For d > 0, " +
                    "intersect the extension of C to A[X] with the sum of the extension of N and (Xᵈ). " +
                    "If all minimal-prime localizations of both A/C and A/N are self-injective, " +
                    "so are all minimal-prime localizations of the quotient by the intersection. " +
                    "At each such prime the localization identifies with that of a polynomial or " +
                    "truncated polynomial branch."))),
            DescribeRole.Theorem))));
}
