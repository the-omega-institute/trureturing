using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence;

internal sealed class VasilyevQuestion73AvoidanceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Avoidance";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/vasilyev2026upordown");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Logarithmic windows and charge uniqueness bound the number of starts that hit the all-up orbit.",
        H("Avoiding the all-up orbit"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("vasilyev-question73-moving-logarithmic-window"),
                DeclarationHandle.Create(Module + ".moving_logarithmic_window"),
                H("One logarithmic window for all remaining down lengths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Suppose 0 < H, L ≤ H and H < (3/2)(L − 1). Choose the first index i₀ for which Y, the"
                        + " i₀-th up iterate of 1, exceeds L − 1. Put l = log((L − 1)/(Y + 1))/log(3/2) and h ="
                        + " log(H/Y)/log(3/2).")),
                    Paragraph(Text(
                        "If the i-th up iterate of 1 reaches a point in [L,H] after k down steps, then i ≥ i₀"
                        + " and (i − i₀) − k log(2)/log(3/2) lies in [l,h]. Use the exact down-iterate interval and"
                        + " the upper and lower up-iterate bounds from Y, then take logarithms. The same bounds"
                        + " give l ≤ h and (h − l) log(3/2) ≤ (H − L + 2)/(L − 1)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("vasilyev-question73-down-charge-unique"),
                DeclarationHandle.Create(Module + ".down_charge_unique"),
                H("One possible start per remaining down length"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For fixed k, an all-up vertex that reaches a positive start in [L,H] after k down steps"
                        + " lies between 2ᵏ(L − 1) and 2ᵏH. The inequality H < (3/2)(L − 1) makes this interval too"
                        + " narrow to contain two distinct all-up vertices. The down iterate of the unique possible"
                        + " vertex determines the start."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("vasilyev-question73-eligible-survives"),
                DeclarationHandle.Create(Module + ".eligible_survives"),
                H("A start survives both exclusions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "There are at least (15/16)(H − L) − 2 eligible integers. At most one is excluded by the"
                        + " up run, and the down exclusions inject into the set of translated-window hit indices"
                        + " with s inserted separately. Counting the union proves that a start survives when s(h −"
                        + " l) + s(sθ − r) + 5 < (15/16)(H − L)."))),
                DescribeRole.Theorem))));
}
