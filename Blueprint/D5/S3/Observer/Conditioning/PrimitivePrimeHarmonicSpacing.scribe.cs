using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class PrimitivePrimeHarmonicSpacingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How can a folded prime signal reveal its harmonic spacing when its fundamental can vanish?",
        H("Recovering a primitive spacing from the first detected order"),
        Blocks(
            Paragraph(Text("An ideal single-prime resonance has a prime p, a positive numerator exponent A and a positive harmonic spacing q, with A and q coprime. Integer orders outside the multiples of q carry zero coefficient. At jq the reading is log(p) times the j-th power of the radius times cos(jθ), where the squared radius is the reciprocal of p to the power A and θ is the phase relative to the chosen instrument origin.")),
            Describe.Lean(DescribeId.Create("primitive-prime-harmonic-spacing"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/PrimitivePrimeHarmonicSpacing.primitive_prime_harmonic_spacing"),
                H("The first nonzero order and three aligned readings identify the resonance"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("spacingLaw"), Open, F.Id("offset"), Comma, Sp, F.Id("read"), Open, F.Id("offset"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Start with the earliest positive order k at which the coefficient is nonzero. Retain k and the readings at k, 2k and 3k. Two primitive resonances have equal records exactly when their primes, numerator exponents, spacings and relative phase cosines agree. The three ordinates equal the signal coefficients at those exact orders. Every order with nonzero coefficient is a multiple of k. A first detection can be certified by inspecting earlier coefficients or by inferring their zeros. For example, if order six is detected, the only earlier candidates for k are one, two and three. Certifying those three zeros establishes k=6.")),
                    Paragraph(Text("If the fundamental cosine is nonzero, k equals q. If it vanishes, the second cosine equals minus one, so k equals 2q. In that case the aligned coefficients have the same prime, doubled exponent and doubled phase. The three-order inverse gives the effective prime and exponent. The greatest common divisor of the effective exponent and k is one in the ordinary case and two in the doubled case. Dividing by that common divisor recovers the primitive exponent and spacing. The doubled case also records that the original cosine was zero."))),
                DescribeRole.Theorem))));
}
