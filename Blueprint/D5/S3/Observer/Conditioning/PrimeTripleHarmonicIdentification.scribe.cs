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
            Paragraph(Text("Fix positive integers A and q and a prime p. Sample the ordinates γ of the nontrivial zeta zeros at rate α = A log(p)/(2πq), with multiplicity and 0 < γ ≤ T. At each fixed integer order n ≥ 1, take X = p^(An/q). The repository theorem riemannHypothesis in module D5.S3.Zeros.GRH gives Re(ρ) = 1/2, so X^ρ/√X equals the unit phase exp(2πinαγ). The sharp-cutoff Landau sum in Appendix C.1 of Omega Unification gives the limit of the sum of these phases divided by T. It equals −log(p)/(2π√X) when q divides An and zero otherwise.")),
            Paragraph(Text("Translate the source by b turns and measure its folded distance from the instrument origin c turns. The test cos(πn y) of the folded distance y = 2 dist(αγ+b,c) reads cos(2πn(αγ+b−c)). The real limit acquires the factor cos(2πn(b−c)). At n = jq, multiplication by −2π gives (log p)p^(−Aj/2) cos(j(φ−a)), with φ = 2πqb and a = 2πqc. This is primeRead in the inverse theorem below. Ford and Zaharescu give the centered first-order circle measure and its Fourier density in equations (1.3) and (1.10), and convergence for absolutely continuous tests under RH in Corollary 5 (arXiv:math/0405459v2).")),
            Paragraph(Text("Here q specifies the common sampling stride. Before projection onto the real cosine, the smallest positive integer n for which the Landau term can occur is q/gcd(A,q), since q divides An precisely at multiples of that order. It equals q exactly when A and q are coprime. The cosine factor can vanish even at that order. For exponent two the two-prime example therefore applies to every selected stride and to every odd primitive spacing.")),
            Describe.Lean(DescribeId.Create("prime-triple-harmonic-identification"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/PrimeTripleHarmonicIdentification.prime_triple_harmonic_identification"),
                H("Three orders suffice and two can coincide"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("primeLaw"), Open, F.Id("offset"), Comma, Sp, F.Id("primeRead"), Open, F.Id("offset"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For the selected raw orders q, 2q, 3q, two resonances give identical readings exactly when they have the same prime, exponent and cosine of the relative phase. At every common instrument offset, primes two and three with exponent two admit separately chosen source phases with equal readings at q and 2q. Thus the shortest identifying prefix of q, 2q, 3q has length three.")),
                    Paragraph(Text("For a nonzero first reading u, write v for the second reading and t for the reciprocal gain. The third is −2u³t² + 3uvt. The bound x² ≤ R implies v ≤ u²t, which leaves at most one admissible positive root. At u = 0 the second reading is −log p divided by pᴬ. Equality of its values for two primes leads to an equality of positive integer prime powers after taking logarithms in reverse. Unique prime factorization recovers the prime; the radius then fixes the exponent.")),
                    Paragraph(Text("For the two-order example, the ratio log 3 divided by log 2 lies between three halves and two, as follows from eight being less than nine and three being less than four. The two second-order parabolas over their common first coefficient intersect inside both allowed cosine intervals. Choosing the corresponding two arccosines realizes the collision at actual angles."))),
                DescribeRole.Theorem))));
}
