using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class OddSineClockDriftDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many odd clock harmonics can conceal nonzero drift on a finite set of cuts?",
        H("Odd sine moments identify directed clock drift"),
        Blocks(
            Paragraph(Text("A nearest-neighbor coupling with given height marginals has a fixed directed mass on each cut. It equals cumulative source mass minus target mass. The imaginary part of a Fourier observation sees the difference between the two directions. An exchange added in both directions changes its cosine contribution and cancels out of its sine contribution. Write θᵢ for the phase gap on edge i and aᵢ for its signed flow.")),
            Describe.Lean(DescribeId.Create("odd-sine-drift"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/OddSineClockDrift.silent_iff_zero"),
                H("Identification by the first n odd sine measurements"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Forall, Sp, F.Id("j"), Sp, F.Id("in"), Sp, F.Id("J"), Comma, Sp, F.Id("M"), Open, F.Id("j"), Close, Sp, Eq, Sp, D(0), Close,
                    Sp, Leftrightarrow, Sp, F.Id("a"), Sp, Eq, Sp, D(0)))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("On n specified gaps take J to be the indices from zero to n−1 and M(j) the sum of aᵢ sin((2j+1)θᵢ). Assume that each sin θᵢ is nonzero and the numbers Xᵢ=2 cos(2θᵢ) are pairwise distinct. All these measurements vanish exactly when every drift coefficient is zero. Applying this result to the difference of two flows identifies one flow from its measurements when both have the specified support. If the union of their supports is larger, the statement uses the size of that union.")),
                    Paragraph(Text("Write Sⱼ(θ)=sin((2j+1)θ). Product to sum gives XS₀=S₁−S₀ and XSⱼ₊₁=Sⱼ₊₂+Sⱼ. Starting with n vanished rows, these identities inductively force the sum of aᵢ Xᵢᵏ Sⱼ(θᵢ) to vanish whenever k+j<n. At j=0 this gives n power moments of aᵢ sin θᵢ. The Vandermonde matrix on the distinct Xᵢ is invertible. Hence every aᵢ sin θᵢ vanishes, and division by its nonzero sine gives the claim. Repeated X coordinates can identify two columns, and a zero fundamental sine makes an entire column silent.")),
                    Paragraph(Text("For the prime 2647 clock, independent delayed measurements retain odd frequency orders 3(2j+1) on each side. The cited interval experiment checks distinct Xᵢ and nonvanishing sines across its 379 adjacent gaps. On any k specified active cuts, some odd drift moment among the first k is visible, regardless of the symmetric part of the coupling. A single shifted output marginal already gives a fixed quadrature measurement at six exposures. The interval and physical-model calculations supply this application. https://github.com/the-omega-institute/trureturing/issues/38591#issuecomment-7355728539 https://github.com/the-omega-institute/trureturing/issues/38598#issuecomment-7355992147"))),
                DescribeRole.Theorem))));
}
