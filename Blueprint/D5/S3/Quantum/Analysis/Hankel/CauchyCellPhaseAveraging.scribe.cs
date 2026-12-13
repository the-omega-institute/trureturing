using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellPhaseAveragingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Averaging the Cauchy phase field under modulation",
        H("Averaging the Cauchy phase field under modulation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-phase-modulation-shifts-rank-one-frequency"),
                DeclarationHandle.Create(Owner + ".modulation_rankOne"),
                H("Modulation adds its frequency to a unit-cell rank-one projection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Multiplication by the phase exponential shifts the unit wave. " +
                    "Conjugating the resulting rank-one operator applies the same shift to both vectors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-modulation-trace-norm"),
                DeclarationHandle.Create(Owner + ".modulation_norm"),
                H("Modulation preserves the full trace norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The physical unit-cell modulation is an isometry. " +
                    "The trace-norm sandwich identity applies to the entire trace-class space."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-modulation-joint-continuity"),
                DeclarationHandle.Create(Owner + ".modulation_continuous"),
                H("Modulation is jointly continuous in frequency and trace-class input"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The operator-norm Lipschitz estimate for unit-cell modulations " +
                    "controls the two terms from changing the left and right factors. " +
                    "The isometry controls a change of the trace-class input."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-averaging-probability-integrable"),
                DeclarationHandle.Create(Owner + ".modulatedPhaseSample_integrable"),
                H("The translated modulated field is integrable on the product probability space"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Phase translation preserves the normalized Haar measure at " +
                    "each frequency. Modulation leaves the trace norm equal to the norm of the " +
                    "unmodulated field at that translated phase."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-probability-averaging-contraction"),
                DeclarationHandle.Create(Owner + ".phaseAverage_norm_le_profile"),
                H("Probability averaging contracts the phase-averaged trace norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The norm of a Bochner integral is at most the integral of the norm. " +
                    "Fubini, the modulation isometry, and translation invariance then recover the original " +
                    "phase mean. The argument applies to any probability distribution of frequencies."))),
                DescribeRole.Theorem))));
}
