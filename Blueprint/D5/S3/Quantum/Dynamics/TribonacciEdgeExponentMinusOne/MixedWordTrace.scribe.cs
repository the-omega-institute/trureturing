using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne;

internal sealed class TribonacciEdgeExponentMinusOneDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordered matrix product of every finite mixed Tribonacci edge word excludes exponent minus one.",
        H("Tribonacci edge words at exponent minus one"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ordered-tribonacci-edge-trace"),
                DeclarationHandle.Create(Prefix + "orderedTrace"),
                H("Ordered signed trace"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "False denotes the matrix with rows (1, −1) and (0, θ). True denotes "
                    + "the matrix with rows (θ, 0) and (−1, 1). The product preserves the list order."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tribonacci-edge-exponent-minus-one"),
                DeclarationHandle.Create(Prefix + "mixed_word_trace_ne_exponent_minus_one"),
                H("No finite mixed word hits the requested trace"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The inputs in Requests #2048 are the real cubic root in (1, 2) "
                        + "and a finite list with both letters present. The parameter satisfies θ³ = θ² + θ + 1. The matrix trace from the "
                        + "pinned octant Tribonacci experiment differs from 1/θ + θ^(n+1), where n is the list length.")),
                    Paragraph(Text("Cyclic rotation preserves trace and reduces every mixed word "
                        + "to positive pairs of maximal runs. Short and long run counts are handled "
                        + "analytically. Four closed integer checks cover the intervening run counts; "
                        + "the cone comparison excludes finite equality even for a limiting corner "
                        + "at the threshold. No higher negative exponent or nonperiodic case is claimed."))),
                DescribeRole.Theorem))));
}
