using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.PeriodicOrbits;

internal sealed class PeriodicOrbitReadoutDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S1/Dynamics/PeriodicOrbits/PeriodicOrbitReadout";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full-period ensemble is the multiset of observations during one return period.",
        H("Phase invariance of the ensemble readout"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ensemble-at-iterate"),
                DeclarationHandle.Create(Gid + ".ensemble_at_iterate"),
                H("The full-period ensemble is the same at every phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Advancing one phase moves the first observation to the end. This preserves "
                    + "the multiset, even when observations repeat."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ensemble-trace-constant"),
                DeclarationHandle.Create(Gid + ".ensemble_trace_constant"),
                H("Successive full-period ensemble readings form a constant list"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Phase invariance makes every observation in this ordered trace equal."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ensemble-tick-count-zero"),
                DeclarationHandle.Create(Gid + ".ensemble_tick_count_zero"),
                H("There are zero changes after stutter reduction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A nonempty constant list reduces to one observation and an empty list stays empty. "
                    + "The tick convention subtracts the first observation when it exists."))),
                DescribeRole.Theorem))));
}
