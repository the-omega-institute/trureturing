using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CenteredEvenMomentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The limit of normalized centered cosine kernels gives the extended even moment.",
        H("Even moments from centered cosine differences"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("centered-even-moment-limit"),
                DeclarationHandle.Create("D5/S3/Analytic/Fourier/CenteredEvenMoment.tendsto_centered_even_moment"),
                H("The centered cosine quotient recovers the extended even moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any positive measure on the real line, raise 2 minus twice the cosine of the phase to a natural power n and divide by the step to power 2n. As the nonzero step tends to zero, the extended integral tends to the moment of order 2n. The limit includes an infinite moment.")),
                    Paragraph(Text("The quotient factors into the even monomial times an even power of the sinc function at half the phase. Fatou's lemma gives the lower bound on the limit. The pointwise upper bound follows from the absolute value of sinc being at most one.")),
                    Paragraph(Text("In the fourth-order covariance test, n is two and the measure is the finite positive spectral measure projected onto one spatial direction. The normalized fourth difference of the real part of its Fourier covariance is the integral of the quotient. If these integrals have one finite upper bound for all sufficiently small nonzero steps, the fourth moment is finite. [Radiation experiment](https://github.com/the-omega-institute/trureturing-experiments/blob/5b5e9132ad384032803c85ee736fca590bc62dfe/experiments/quantum-geometry/massive-friedmann-regularity/README.md)"))),
                DescribeRole.Theorem)), []));
}
