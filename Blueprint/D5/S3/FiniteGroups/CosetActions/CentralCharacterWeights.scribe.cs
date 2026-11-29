using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CosetActions;

internal sealed class CentralCharacterWeightsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Character weights for left and right translations of a central quotient",
        H("Character weights on a central quotient"),
        Blocks(
            Paragraph(Text("Let C be a central subgroup of H and let s be a section of the quotient map from H to H/C. " +
                "For a character of C, the left multiplier at x evaluates the correction from the chosen lift of gx to g times the chosen lift of x. " +
                "The right weight at x with label t evaluates the correction from the chosen lift of xt to the product of the chosen lifts of x and t.")),
            Describe.Lean(DescribeId.Create("central-quotient-left-multiplier-composition"),
                DeclarationHandle.Create(Module + "lambda_mul"),
                H("Composition of left multipliers"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The multiplier for gh at x is the multiplier for g at the image of x under h, times the multiplier for h at x. " +
                    "The successive corrections multiply after cancelling the common lift of the destination."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("central-quotient-weighted-edge"),
                DeclarationHandle.Create(Module + "weight_mul_lambda"),
                H("Compatibility with right translation weights"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The right weight at x times the left multiplier at xt equals the left multiplier at x times the right weight at the translate of x. " +
                    "Both routes multiply the lift of x on the left by g and on the right by the lift of t. " +
                    "Centrality moves the correction factors to the right of the common destination lift, which cancels before applying the character."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("central-quotient-multiplier-on-kernel"),
                DeclarationHandle.Create(Module + "lambda_central"),
                H("The multiplier on the central subgroup"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A central subgroup element fixes every quotient element and its multiplier is its character at every point."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("central-quotient-multiplier-relative-to-lift"),
                DeclarationHandle.Create(Module + "lambda_eq_lift_mul"),
                H("The scalar relative to a fixed lift"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two lifts a and g of the same quotient element have multipliers differing by the character of the subgroup correction from a to g. " +
                    "This scalar is independent of the source point."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("central-quotient-normalized-section-multiplier"),
                DeclarationHandle.Create(Module + "lambda_eq_section_weight"),
                H("The scalar for a normalized section"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the section sends the identity to the identity, the multiplier at the identity gives the scalar relative to the chosen section lift. " +
                    "The multiplier of that lift at x is the right weight with label x at the quotient image of g."))),
                DescribeRole.Theorem))));
}
