using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanAnchorTailPhaseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two centered periodic prefix sums control the omitted Nyman anchor cross-moment.",
        H("Phase correction for the omitted Nyman anchor cross-moment"),
        Blocks(
            Paragraph(Text(
                "For a positive index k and cutoff M, the anchor cross-moment integrates "
                + "the centered fractional-part function against the fractional part of 1/x "
                + "over 0 < x <= 1/M. On the reciprocal cell indexed by j it equals "
                + "the residue (j mod k)/k times w(j). The weight w(j) is the integral "
                + "of t/(j+t)^2 on the unit interval.")),
            Describe.Lean(
                DescribeId.Create("actual-anchor-tail-bound"),
                DeclarationHandle.Create("D5/S3/Observer/Hilbert/NymanAnchorTailPhase.actual_anchor_tail_bound"),
                H("Phase-dependent bound for the actual omitted anchor integral"),
                StatementSource.FromAuthor(Disp(Seq(
                    Lvert, Sp, F.Id("Q"), Minus, F.Id("A"), Rvert, Le, Sp,
                    F.Id("E"), Sp, F.Id("W")))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Q is the actual integral. A is the residue mean times H(M)-log(M)-gamma "
                        + "plus D times w(M), where H(M) is the harmonic number and gamma is "
                        + "Euler's constant. D averages the first centered prefix over one "
                        + "period beginning at M.")),
                    Paragraph(Text(
                        "E is the largest absolute prefix after centering once more, and W "
                        + "is w(M)-w(M+1). The actual cell integral gives the extra factor t. "
                        + "The identity w(j)=log((j+1)/j)-1/(j+1) gives the exact sum of weights. "
                        + "The difference of two consecutive kernels is the sum of two "
                        + "nonnegative functions that decrease with j, so the two Abel "
                        + "summations bound the remainder by E times W."))),
                DescribeRole.Theorem)),
        []));
}
