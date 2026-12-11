using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class PhaseSamplingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lebesgue nullity of the convergence set of Fourier phases sampled at unbounded times.",
        H("Fourier phases at unbounded sampling times"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unbounded-phase-convergence-set-measure-zero"),
                DeclarationHandle.Create("D5/S3/Analytic/Fourier/PhaseSampling.volume_phase_convergence_eq_zero"),
                H("The convergence set has measure zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For an unbounded sequence of absolute real sampling times, the set of real frequencies where the complex Fourier character phases converge is Lebesgue null.")),
                    Paragraph(Text("For each index, select a second index at least as large whose sampling time differs by at least the first index. Wherever the original phases converge, the quotient of the paired phases tends to one. On any bounded measurable portion of the convergence set, its integral tends to the measure by dominated convergence and tends to zero by the Riemann–Lebesgue lemma.")),
                    Paragraph(Text("The radiation snapshot reconstruction needs a null exceptional set for the phases with exponent twice the product of frequency and sample time. Rescale the sampling times by the reciprocal of pi to use the Fourier character convention. [Radiation snapshot reconstruction](https://github.com/the-omega-institute/trureturing-experiments/issues/3365)"))),
                DescribeRole.Theorem)
        ), []));
}
