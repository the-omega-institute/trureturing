using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PrimeCounts;

internal sealed class PrimeCountingSecantsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/PrimeCounts/PrimeCountingSecants";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prime counting from the integrated explicit formula",
        H("Prime counting from the integrated explicit formula"),
        Blocks(
            Describe.Lean(DescribeId.Create("prime-counting-error"),
                DeclarationHandle.Create(Module + ".primeCounting_sub_logIntegral_bound"),
                H("A power-saving estimate for inclusive prime counts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every real x at least 2, the inclusive prime count differs from the integral of 1/log(t) from 2 to x by at most a fixed constant times x to the power 3/4.")),
                    Paragraph(Text("The frozen riemannHypothesis in D5.S3.Zeros.GRH puts the zero occurrences on the critical line. The resulting square-root bound for the actual zero series, the trivial-zero mass bound and the frozen integrated von Mangoldt formula bound the integrated ramp error. The inclusive Mangoldt sum weighted by 1/n lies between the backward and forward secants of the actual ramps with step x to the power 3/4. Combining this with the exact finite ramp identity bounds Chebyshev's psi. The pinned prime-power and partial summation identities transfer this bound to the prime count."))),
                DescribeRole.Theorem))));
}
