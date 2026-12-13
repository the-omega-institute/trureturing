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
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Multiplication by the phase exponential shifts the unit wave. " +
                    "Conjugating the resulting rank-one operator applies the same shift to both vectors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-modulation-trace-norm"),
                DeclarationHandle.Create(Owner + ".modulation_norm"),
                H("Modulation preserves the full trace norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The physical unit-cell modulation is an isometry. " +
                    "The trace-norm sandwich identity applies to the entire trace-class space."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-modulation-operator-norm-lipschitz"),
                DeclarationHandle.Create(Owner + ".modulation_lipschitz"),
                H("Frequency modulation is 1-Lipschitz in operator norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Centering the phase on the unit cell leaves conjugation unchanged. " +
                    "Each operator factor then varies by at most half the frequency difference."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-modulation-joint-trace-norm"),
                DeclarationHandle.Create(Owner + ".modulation_joint_sub_norm_le"),
                H("Changing the frequency and input admits a joint trace-norm bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Changing the input costs its trace-norm distance by isometry. " +
                    "The frequency term uses the smaller input norm. The two isometries also cap the " +
                    "operator-norm difference at two."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-averaging-finite-measure-integrable"),
                DeclarationHandle.Create(Owner + ".modulatedPhaseSample_integrable"),
                H("The modulated field is integrable for any finite frequency measure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The written proof uses the exponential probability distribution. " +
                    "For a finite measure the shear preserves the whole product measure. Modulation leaves " +
                    "the norm equal to the norm of the field at the translated phase."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-averaging-exact-integrated-norm"),
                DeclarationHandle.Create(Owner + ".phaseAverage_integral_norm"),
                H("The integrated sample norm equals mass times the phase mean"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Fubini and Haar invariance give the original phase mean at each " +
                    "frequency. Integrating that constant gives the finite-measure form of the written identity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-averaging-finite-measure-bound"),
                DeclarationHandle.Create(Owner + ".phaseAverage_norm_le_profile"),
                H("Averaging bounds the phase mean by mass times the original mean"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The norm of a Bochner integral is at most the integral of the norm. " +
                    "The sample norm identity supplies the bound for a finite measure. For the exponential " +
                    "probability measure this recovers the contraction in the written proof."))),
                DescribeRole.Theorem))));
}
