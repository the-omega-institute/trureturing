using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanPowerSymbolDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Hilbert/NymanPowerSymbol.";

    private static DocumentBlock.Describe Definition(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum of the fractional-part autocorrelation symbol gives the exact half-line synthesis bound on powers of a fixed integer base.",
        H("Sharp half-line bound for power-supported Nyman synthesis"),
        Blocks(
            Definition("fractional-part-autocorrelation", "autocorrelation", "Fractional-part autocorrelation",
                "For real lambda, A(lambda) is the Lean Bochner integral on t>0 of the product of the fractional parts of t and lambda*t against dt/t^2. " +
                "For lambda>=0 this gives the ordinary integral. Lean assigns zero when the integrand is nonintegrable."),
            Definition("power-lag-coefficient", "powerCoeff", "Coefficient at a power lag",
                "For natural p and k, b_p(k) is sqrt(p^k) times A((p^k)^(-1)), with powers and the inverse taken in the reals. " +
                "The real inverse in Lean sends zero to zero."),
            Definition("power-autocorrelation-symbol", "symbol", "Autocorrelation symbol",
                "For natural p and real theta, S_p(theta) is b_p(0) plus twice the Lean total sum of b_p(k) cos(k theta) over integers k>=1. " +
                "Lean assigns zero to a nonsummable tail. For p>=2 the sum is the ordinary convergent cosine series."),
            Definition("power-support", "SupportsPower", "Support on powers of one base",
                "For natural p and N and complex coefficients c_1 through c_N, the predicate holds if for each n in 1 through N with c_n nonzero, n=p^a for some natural exponent a. " +
                "The exponent zero allows index one."),
            Describe.Lean(
                DescribeId.Create("power-synthesis-sharp"),
                DeclarationHandle.Create(
                    "D5/S3/Observer/Hilbert/NymanPowerSymbol.power_synthesis_sharp"),
                H("The symbol minimum is the greatest uniform lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/baezduartebalazardlandreausaias2005autocorrelation"),
                    LibraryNoteRef.Create("D5/L/HilbertOperators/gray2006toeplitz")),
                Blocks(
                    Paragraph(Text("For every integer p>=2 the cosine series for S_p converges absolutely at each real phase and uniformly over the real line. " +
                        "There is a phase theta in the closed interval from zero to twice pi that minimizes S_p on that interval.")),
                    Paragraph(Text("For every natural cutoff N and complex coefficients c_1 through c_N supported on powers of p, " +
                        "the actual synthesis T_N c at x>0 is the sum from n=1 through N of c_n times the fractional part of 1/(n*x). " +
                        "Its squared L2 norm for Lebesgue measure on the positive real half-line is at least S_p(theta) times the sum from n=1 through N of |c_n|^2/n. " +
                        "Every real constant for which this inequality holds at all such cutoffs and coefficient vectors is at most S_p(theta). " +
                        "For cutoff zero both the vector sum and coefficient energy are zero.")),
                    Paragraph(Text("After changing to reciprocal coordinates and rescaling, the Gram entries depend only on the difference of the two exponents. " +
                        "Splitting the autocorrelation integral at one and at the reciprocal dilation bounds the coefficients by a summable geometric sequence with a linear factor.")),
                    Paragraph(Text("Integrating the symbol times the squared modulus of a finite trigonometric polynomial gives that vector's Gram energy. " +
                        "For the reverse bound, unit-modulus phase vectors on M consecutive exponents 0 through M-1 give geometric sums on the circle for M>0. " +
                        "Under normalized Haar measure their squared modulus has mass M. On every closed set separated from the chosen phase it is bounded independently of M. After division by M this concentrates the energy at that phase, including at a minimizer. " +
                        "Multiply each exponent coefficient at a by sqrt(p^a) to obtain the arithmetic coefficient at index p^a, with p^M a sufficient arithmetic cutoff. This preserves the quotient for the original synthesis.")),
                    Paragraph(Text("The result applies separately to each integer base, including composite bases. It characterizes the optimum without identifying a minimizing phase or its numerical value."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanBeurlingFiniteGramDistance"))
        ]));
}
