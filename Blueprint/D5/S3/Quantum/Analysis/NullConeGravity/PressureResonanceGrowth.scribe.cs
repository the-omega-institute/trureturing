using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class PressureResonanceGrowthDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The limiting pressure-resonance cubic has an attained maximal real part.",
        H("The pressure cutoff and its maximal growth rate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("attained-pressure-growth"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/PressureResonanceGrowth.growth_max"),
                H("An exact maximum among the complex roots"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The pressure parameter p is nonnegative and the feedback coefficient k is positive. The cubic is z cubed plus p times z minus i times k. The intermediate value theorem supplies a positive t with t squared exceeding p and t cubed minus p times t equal to k.")),
                    Paragraph(Text("The root minus i times t gives a linear factor. Completing the square on the remaining quadratic gives the upper envelope of the real parts. The envelope is half the real square root of three times t squared minus four times p. When that argument is negative the real square root is zero, and the linear factor supplies a root with real part zero.")),
                    Paragraph(Text("The envelope is positive exactly when four times p cubed is less than twenty-seven times k squared. The proof provides an attaining root at every allowed pair of parameters. In the frozen pressure model, this cubic describes the leading scaled frequency offsets."))),
                DescribeRole.Theorem)
        ), []));
}
