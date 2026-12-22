using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring;

internal sealed class ColumnPermutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Residual column offsets admit the explicit permutations at moduli five and seven. " +
        "For larger odd moduli a step on scaled offsets has unit displacement.",
        H("Unit displacements on residual column offsets"),
        Blocks(
            Describe.Lean(DescribeId.Create("five"), DeclarationHandle.Create(Owner + "witness5"),
                H("Modulus five"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The residual offsets form the cycle 3, 2, 4."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("seven"), DeclarationHandle.Create(Owner + "witness7"),
                H("Modulus seven"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The permutation swaps 4 and 6 and cycles through 2, 3, 5."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scaled-step"), DeclarationHandle.Create(Owner + "scaledStep_spec"),
                H("Unit displacement of the scaled step"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplication by four changes the excluded offsets to 0 and 4. " +
                    "For odd n at least nine, the step swaps 1 with n−1 and 2 with 3, cycles 5, 6, 7, " +
                    "and pairs the remaining consecutive residues. It stays in the allowed range " +
                    "and every signed displacement is congruent to ±1 or ±2 modulo n."))),
                DescribeRole.Theorem))));
}
