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
            Paragraph(Text("A nearest-neighbor coupling with given height marginals has a fixed directed mass on each cut. It equals cumulative source mass minus target mass. The imaginary part of a Fourier observation sees the difference between the two directions. An exchange added in both directions can change its cosine contribution and cancels out of its sine contribution. Fix n phase gaps θᵢ and their signed flows aᵢ. Let J={0,…,n−1}, M(j)=Σᵢaᵢ sin((2j+1)θᵢ) and Xᵢ=2cos(2θᵢ). In the displayed hypothesis V means all the fundamental sines are nonzero, and S means these doubled-cosine nodes are pairwise distinct.")),
            Describe.Lean(DescribeId.Create("odd-sine-drift"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/OddSineClockDrift.silent_iff_zero"),
                H("Identification by the first n odd sine measurements"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, F.Id("V"), Sp, Land, Sp, F.Id("S"), Close, Sp, Implies, Sp, Open,
                    Open, Forall, Sp, F.Id("j"), Sp, F.Id("in"), Sp, F.Id("J"), Comma, Sp, F.Id("M"), Open, F.Id("j"), Close, Sp, Eq, Sp, D(0), Close,
                    Sp, Leftrightarrow, Sp, F.Id("a"), Sp, Eq, Sp, D(0), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("On n specified gaps take J to be the indices from zero to n−1 and M(j) the sum of aᵢ sin((2j+1)θᵢ). Assume that each sin θᵢ is nonzero and the numbers Xᵢ=2 cos(2θᵢ) are pairwise distinct. All these measurements vanish exactly when every drift coefficient is zero. Applying this result to the difference of two flows identifies one flow from its measurements when both have the specified support. If the union of their supports is larger, the statement uses the size of that union.")),
                    Paragraph(Text("Write Sⱼ(θ)=sin((2j+1)θ). Product to sum gives XS₀=S₁−S₀ and XSⱼ₊₁=Sⱼ₊₂+Sⱼ. Starting with n vanished rows, these identities inductively force the sum of aᵢ Xᵢᵏ Sⱼ(θᵢ) to vanish whenever k+j<n. At j=0 this gives n power moments of aᵢ sin θᵢ. The Vandermonde matrix on the distinct Xᵢ is invertible. Hence every aᵢ sin θᵢ vanishes, and division by its nonzero sine gives the claim. Repeated X coordinates can identify two columns, and a zero fundamental sine makes an entire column silent.")),
                    Paragraph(Text("For one fixed angle π, the fundamental sine vanishes and a nonzero flow has zero sine measurements at every odd order. For the two angles π/6 and 5π/6 the nodes X coincide, and weights 1 and −1 cancel at all odd orders. These examples explain the two separate hypotheses. Equal exchange in both directions always cancels in the imaginary part. Its effect on the real part depends on the chosen harmonic and its cosine. The theorem applies to any finite list for which visibility and separation have been checked."))),
                DescribeRole.Theorem))));
}
