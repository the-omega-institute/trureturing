using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellPhaseDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase";

    private static readonly LibraryNoteRef BookProof =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycrossover");

    private static readonly LibraryNoteRef StrictDecrease =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The equal-cell Cauchy phase mean",
        H("The equal-cell Cauchy phase mean"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-equal-cell-oscillation-periodic"),
                DeclarationHandle.Create(Owner + ".equalCellOscillation_periodic"),
                H("The signed trace-class field has period 2π"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("Adding one period shifts every alias index by one. " +
                        "The continuous reference is independent of phase."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-circle-field-phase"),
                DeclarationHandle.Create(Owner + ".equalCellCircleField_coe"),
                H("The circle field recovers the signed field on real representatives"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The periodic lift agrees with the original field at every " +
                        "representative. This identity evaluates the integrand in the phase chart."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-circle-field-integrable"),
                DeclarationHandle.Create(Owner + ".equalCellCircleField_integrable"),
                H("The circle field is Bochner integrable for positive cell widths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The sum of the norms of the rank-one terms is the alias mass. " +
                        "On the half-open phase chart the geometric mass formula bounds this " +
                        "sum by a constant at each positive cell width."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-cell-phase-profile-positive"),
                DeclarationHandle.Create(Owner + ".profile_pos"),
                H("The trace-norm phase mean is positive for positive cell widths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(BookProof),
                Blocks(Paragraph(Text("The signed field is nonzero at every phase, including the " +
                        "equal-trace phase. The integrable norm has positive integral on the " +
                        "probability circle."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-cell-phase-profile-upper"),
                DeclarationHandle.Create(Owner + ".profile_lt_two"),
                H("The trace-norm phase mean is below two for positive cell widths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(BookProof),
                Blocks(Paragraph(Text("The geometric alias mass has mean one. The continuous " +
                        "reference also has mass one. A positive alias at each phase overlaps " +
                        "the reference mixture at nearby frequencies. This gives a strict bound " +
                        "after integrating."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-cell-phase-profile-small-width"),
                DeclarationHandle.Create(Owner + ".profile_tendsto_two"),
                H("The phase mean tends to two as the cell width decreases to zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(BookProof),
                Blocks(Paragraph(Text("The absolute trace gives a lower bound of two minus twice " +
                        "the phase mean of the alias mass clipped at one. The clipped mass " +
                        "is bounded by one and tends to zero at every positive phase, so the " +
                        "lower bound tends to two by dominated convergence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-field-density-distance"),
                DeclarationHandle.Create(Owner + ".circleField_density_dist_le"),
                H("The phase-averaged trace distance is bounded by twice the density distance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(StrictDecrease),
                Blocks(Paragraph(Text("The positive-frequency aliases tile the real line when integrated over one period. The alias and continuous terms each consume one copy of the density distance."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-profile-log-distance"),
                DeclarationHandle.Create(Owner + ".profile_log_dist_le"),
                H("The phase mean obeys the ordered logarithmic bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(StrictDecrease),
                Blocks(Paragraph(Text("The reverse triangle inequality bounds the difference of the means by the averaged trace distance. Combining the field estimate with the density modulus gives the logarithmic bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-profile-log-distance-absolute"),
                DeclarationHandle.Create(Owner + ".profile_log_dist_le_abs"),
                H("The logarithmic bound holds in either order of widths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(StrictDecrease),
                Blocks(Paragraph(Text("Reversing the widths changes the sign of the logarithm and leaves its absolute value fixed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-profile-continuous-width"),
                DeclarationHandle.Create(Owner + ".profile_continuousAt"),
                H("The phase mean is continuous at every positive width"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(BookProof),
                Blocks(Paragraph(Text("The absolute logarithm of the width ratio tends to zero as one width tends to the other."))),
                DescribeRole.Theorem))));
}
