using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61Clock;

internal sealed class Q61PellClockRateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PellClockRate";
    private const string Digest =
        "Exact Pell plateaux for the optimal reset gain of the three-state clock.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        Header(Module, Digest),
        H("Pell plateaux for the three-state reset clock"),
        Blocks(
            Paragraph(Text("Let θ = √2 − 1 and let P be the Pell sequence with P₀ = 0, P₁ = 1 "
                + "and Pₖ₊₂ = 2Pₖ₊₁ + Pₖ. The clock starts at its reset profile (0, 1, 1). "
                + "Its optimal reset gain after n unmarked steps and the final mark is the minimum of "
                + "1 and the distances of jθ to the integers for 1 ≤ j ≤ n. The mark alone has gain 1.")),
            Describe.Lean(
                DescribeId.Create("exact-pell-clock-plateau"),
                DeclarationHandle.Create(Module + ".optimalGain_eq_pell_plateau"),
                H("The exact gain on each Pell plateau"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all natural numbers k and n with Pₖ₊₁ ≤ n < Pₖ₊₂, "
                    + "the optimal reset gain is θ raised to the power k + 1. The one-mark segment "
                    + "has length n + 1, so its corresponding physical interval is "
                    + "Pₖ₊₁ < n + 1 ≤ Pₖ₊₂. Below the next Pell denominator, best approximation "
                    + "gives every positive prefix distance the lower bound θ raised to the power k + 1. "
                    + "The prefix at Pₖ₊₁ attains that bound."))),
                DescribeRole.Theorem))));
}
