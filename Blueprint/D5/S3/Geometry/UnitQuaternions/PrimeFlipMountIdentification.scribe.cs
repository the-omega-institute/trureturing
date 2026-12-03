using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class PrimeFlipMountIdentificationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can a wrong half-turn fit a second observation with an unknown dwell-time law?",
        H("Identifying the chart of a three-prime clock"),
        Blocks(
            Paragraph(Text("A right half-turn permutes the eight native Hurwitz rotations. Take the bitwise differences between the addresses of two exposures and order the axes cyclically, starting with the fixed axis. In this order the fixed bit stays put. Each of the other bits becomes the exclusive-or of the fixed bit with the opposite bit.")),
            Describe.Lean(DescribeId.Create("prime-flip-mount-identification"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/PrimeFlipMountIdentification.prime_flip_mount_identification"),
                H("The nuisance second moment disappears from the orientation statistic"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("mountLaw"), Open, F.Id("e"), Comma, Sp, F.Id("mountRead"), Open, F.Id("e"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Given the dwell time x, use the product of three Bernoulli weights with parameters r_i x, r_j x and r_k x. For a probability interpretation the mixing law is a probability measure and the parameters lie in the unit interval almost surely. The algebraic identities require integrable first and second moments. They also allow continuous mixing laws. The first clean marginal is r_i times the mean. A turned exclusive-or marginal equals the sum of its two single-bit rates times the mean, less twice their product times the second moment.")),
                    Paragraph(Text("Write the observed marginals as u_i, u_j and u_k. The contrast r_i r_j u_j − r_i r_k u_k − (r_j² − r_k²)u_i vanishes for every clean candidate mean. On the turned chart it equals r_i(r_j − r_k)(r_i − r_j − r_k) times the true mean. At rates log(p)/π, log(q)/π and log(t)/π with q and t distinct primes, the coefficient is nonzero. Every nonzero true mean therefore excludes every proposed clean mean. For two equal-mass mask laws with the corresponding marginals, their total variation times the sum of the absolute contrast coefficients bounds the absolute signal. The fixed-duration product assumption is part of the instrument model."))),
                DescribeRole.Theorem))));
}
