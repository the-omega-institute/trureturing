using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class PrimeTripleHarmonicIdentificationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can three unnormalized readings identify the resonant prime even when the first harmonic vanishes?",
        H("Three readings identify a folded prime resonance"),
        Blocks(
            Paragraph(Text("Fix a harmonic spacing q and measure the orders q, 2q and 3q at one common installation. The prime resonance family has gain B = log p, squared radius R = 1/pᴬ for a positive integer A, and signed projected coordinate x = √R cos θ. Up to the known common normalization, order j reads B times the j-th power of the radius times cos(jθ). This is the signal supplied by the analytic prime resonance formula.")),
            Describe.Lean(DescribeId.Create("prime-triple-harmonic-identification"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/PrimeTripleHarmonicIdentification.prime_triple_harmonic_identification"),
                H("Three orders suffice and two can coincide"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("primeLaw"), Open, F.Id("offset"), Comma, Sp, F.Id("primeRead"), Open, F.Id("offset"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Two such resonances give identical first three orders exactly when they have the same prime, exponent and cosine of the relative phase. For primes two and three, each with exponent two, there are distinct installations with equal first two readings. The statement allows every common instrument offset.")),
                    Paragraph(Text("For a nonzero first reading u, write v for the second reading and t for the reciprocal gain. The third is −2u³t² + 3uvt. The bound x² ≤ R implies v ≤ u²t, which leaves at most one admissible positive root. At u = 0 the second reading is −log p divided by pᴬ. Equality of its values for two primes leads to an equality of positive integer prime powers after taking logarithms in reverse. Unique prime factorization recovers the prime; the radius then fixes the exponent.")),
                    Paragraph(Text("For the two-order example, the ratio log 3 divided by log 2 lies between three halves and two, as follows from eight being less than nine and three being less than four. The two second-order parabolas over their common first coefficient intersect inside both allowed cosine intervals. Choosing the corresponding two arccosines realizes the collision at actual angles."))),
                DescribeRole.Theorem))));
}
