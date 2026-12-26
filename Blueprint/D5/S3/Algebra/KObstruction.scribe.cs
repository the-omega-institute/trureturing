using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class KObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Associativity and finiteness give separate obstructions to the K-law for total application.",
        H("Obstructions to total K-application"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("associative-k-iff"),
                DeclarationHandle.Create("D5/S3/Algebra/KObstruction.associative_k_iff"),
                H("Associative application"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For an associative total operation on a carrier, there exists an element k "
                    + "satisfying (k applied to x) applied to y = x for every x and y exactly when "
                    + "the carrier is nonempty and has at most one element. Associativity and the "
                    + "K-law force each product to be its left input, then every element equals k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-k-iff"),
                DeclarationHandle.Create("D5/S3/Algebra/KObstruction.finite_k_iff"),
                H("Finite application"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite carrier with an arbitrary total application, the same K-law "
                    + "exists exactly in the one-element case. Left application by k is injective "
                    + "since applying the result to k recovers the input. It is surjective by "
                    + "finiteness. An input sent to k then forces left application by k to be constant."))),
                DescribeRole.Theorem))));
}
