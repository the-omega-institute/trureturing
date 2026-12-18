using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;
internal sealed class PhysicalLatitudeCalibratedProbeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Opposite-pair null probes for physical latitude",
        H("Opposite-pair null probes for physical latitude"), Blocks(
            Describe.Lean(DescribeId.Create("rt-latitude-opposite-pair-probe-evaluations"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.opposite_probe_evaluations"),
                H("The two opposite source probes have exact calibrated expectations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Unit-site spinors make both diagonal parts explicit. The opposite source overlap is precisely the imbalance, not a proxy matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-opposite-pair-deficit-bound"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.opposite_pair_deficit_bound"),
                H("The smaller opposite overlap bounds any improvement below half"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both opposite real overlaps must be positive for a strict feasible improvement."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-cubic-deficit-from-one-opposite"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.cubic_deficit_of_one_opposite"),
                H("One controlled opposite overlap gives a cubic deficit bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A bound on just one opposite overlap suffices; the other coordinates remain free. This does not by itself imply localization or optimality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-balanced-jet-physical-coefficient"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.calibrated_physical_jet_exact"),
                H("The probe jet is the exact linear coefficient of the physical calibrated matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The variation uses the two original balanced spinor factors and the literal latitude source. All remaining calibrated matrix terms carry at least two powers of the imbalance."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-balanced-null-probe-families"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.balanced_calibrated_probes_are_null"),
                H("Both probe families are null for calibrated slack at balance"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Evaluation in the exact rank-one balanced slack vanishes for every real probe amplitude."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-balanced-opposite-jet-cancellation"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.balanced_opposite_jet_cancellation"),
                H("Positive first-order null compression forces opposite overlap derivatives to cancel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two physical null families each give an affine expression in the real probe amplitude, so its slope must vanish. These two linear constraints force cancellation of the opposite real overlap jets."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-quartic-deficit-of-cancelled-opposites"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeCalibratedProbe.quartic_deficit_of_cancelled_opposites"),
                H("Cancelled opposite jets give a quartic deficit bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With second-order overlap bounds, the exact opposite test precludes more than a quartic improvement below one half. Localization of arbitrary optimizing companions remains separate."))), DescribeRole.Theorem))));
}
