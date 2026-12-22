using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring;

internal sealed class ColumnPermutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Residual column offsets admit unit-displacement permutations at every odd modulus " +
        "of size at least five.",
        H("Unit displacements on residual column offsets"),
        Blocks(
            Describe.Lean(DescribeId.Create("five"), DeclarationHandle.Create(Owner + "witness5"),
                H("Modulus five"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The residual offsets form the cycle 3, 2, 4. The distinguished transition sends 3 to 2."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("seven"), DeclarationHandle.Create(Owner + "witness7"),
                H("Modulus seven"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The permutation swaps 4 and 6 and cycles through 2, 3, 5. The distinguished transition sends 4 to 6."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scaled-step"), DeclarationHandle.Create(Owner + "scaledStep_spec"),
                H("Unit displacement of the scaled step"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplication by four changes the excluded offsets to 0 and 4. " +
                    "For odd n at least nine, the step swaps 1 with n−1 and 2 with 3, cycles 5, 6, 7, " +
                    "and pairs the remaining consecutive residues. It stays in the allowed range " +
                    "and every signed displacement is congruent to ±1 or ±2 modulo n."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd"), DeclarationHandle.Create(Owner + "witnessOdd"),
                H("Odd moduli of size at least nine"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The inverse reverses the cycle through 5, 6, 7 and repeats " +
                    "each pair swap. Conjugation by multiplication by the unit four gives the " +
                    "permutation on offsets other than 0 and 1 and preserves unit displacement."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("odd-half"), DeclarationHandle.Create(Owner + "witnessOdd_half"),
                H("Distinguished transition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If four times the input offset is 2, four times the output " +
                    "offset is 3."))),
                DescribeRole.Theorem))));
}
