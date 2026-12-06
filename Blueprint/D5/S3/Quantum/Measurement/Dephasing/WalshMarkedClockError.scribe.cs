using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class WalshMarkedClockErrorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact conditional error for a noisy spin mark in the finite Walsh model.",
        H("Heralded Walsh clock whitening with a noisy spin mark"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("walsh-marked-clock-success-weighted-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/WalshMarkedClockError.walsh_marked_clock_lower"),
                H("A supplied noisy mark gives a sharp success-weighted bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one of eight partially pinched Walsh inputs, with two spin labels and four spectator labels, at a rate eta strictly between zero and one. A binary mark independently reports the true spin with probability (1+k)/2, conditional on the preparation label, where k is in the closed unit interval. Each mark selects a positive complex-linear map. Average their unnormalized outputs over the mark. The sum of half trace-norm deviations from each target times its success trace is at least the sum of success traces times 3(eta/8) max(1−eta−k,0)/[(2−eta)(1+k)]. For trace-nonincreasing branches with positive total success this bounds the worst conditional distance on successful labels. The effect supported on same-spin misses and opposite-spin outcomes yields the bound by summing over labels."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("walsh-marked-clock-instrument-attainment"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/WalshMarkedClockError.walsh_marked_clock_attained"),
                H("A Walsh measurement and preparation instrument attains the bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For partial pinching and nonnegative k, each marked branch appears as the successful block of a complete channel with a separate failure outcome. The instrument always retains the measured label when its spin disagrees with the mark. On agreement it accepts with probability |1−eta−k|/(1−eta+k). On that accepted branch it retains the label when k is at least 1−eta. For smaller k it flips spin and chooses a uniform spectator label. The theorem gives an identical strictly positive weight on each input label and exact equality for its success-weighted half trace-norm error. For the physical interval 0≤k≤1, the bound therefore becomes zero precisely at k≥1−eta."))),
                DescribeRole.Theorem)
        ), []));
}
