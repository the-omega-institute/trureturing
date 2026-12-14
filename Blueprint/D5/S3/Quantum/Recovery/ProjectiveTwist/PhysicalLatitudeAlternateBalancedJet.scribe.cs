using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;
internal sealed class PhysicalLatitudeAlternateBalancedJetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First-jet obstruction at another balanced latitude phase",
        H("First-jet obstruction at another balanced latitude phase"), Blocks(
            Describe.Lean(DescribeId.Create("rt-latitude-alternate-balanced-unit-sites"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_unit_sites"),
                H("The alternate balanced Gram is a unit-site two-factor companion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalization uses the exact square root of two on the two literal spinors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-alternate-balanced-rank-one"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_rank_one"),
                H("The alternate admissible phase has rank-one calibrated slack"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original latitude calibration at balance and one half agrees entrywise with an explicit positive outer product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-alternate-balanced-first-jet-obstruction"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_balanced_first_order_counterexample"),
                H("A zero calibrated first jet permits two favorable opposite real derivatives"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both opposite derivatives are exactly two, every unit-site first derivative vanishes, and the entire calibrated first jet is zero. This precludes extending the other balanced chart's first-order cancellation to all balanced phases; higher-order feasibility is not claimed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-alternate-circulant-two-probes"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.two_mode_evaluations"),
                H("Two nonconstant Fourier probes give exact competing signs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The recovery threshold drops out of both tests because the two probes have zero coordinate sum. No asymptotic truncation is used."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-alternate-circulant-exclusion"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.alternate_circulant_branch_impossible"),
                H("The full alternate two-mode circulant branch is infeasible away from balance"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every nonzero physical imbalance the two exact Fourier tests require opposite signs for the weight adjustment. This rules out the entire two-mode circulant correction, not general noncirculant companions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-alternate-noncirculant-second-jet"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.noncirculant_second_jet_obstruction"),
                H("Every normalized second correction to the explicit alternate jet fails a Fourier test"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Arbitrary second spinor increments are permitted, including noncirculant ones. The sum of the two calibrated second coefficients is minus twenty-four."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-alternate-split-family-pressure"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeAlternateBalancedJet.split_family_pressure_bound"),
                H("The split family has a uniform negative second pressure"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the explicit physical split family, opposite real slopes two plus or minus the splitting parameter constrain the second Fourier pressure to at most minus eight; arbitrary normalized second corrections are allowed."))), DescribeRole.Theorem))));
}
