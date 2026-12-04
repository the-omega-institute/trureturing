using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class PairedPrimeShutterOrientationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which shutter separations retain the direction of a prime harmonic for every spacing?",
        H("Recovering the signed direction with two folded shutters"),
        Blocks(
            Paragraph(Text("The observation model provides exact real cosine coefficients of a single prime harmonic with a fixed common normalization at both shutters. A single folded origin records the cosine of a phase and identifies a direction with its reflection. Move a second shutter by Δ turns. A signal supported at multiples of q then presents an angular offset of 2πqΔ between the two views. At every absolute order j outside these multiples both readings vanish.")),
            Describe.Lean(DescribeId.Create("paired-prime-shutter-orientation"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/PairedPrimeShutterOrientation.paired_prime_shutter_orientation"),
                H("An irrational separation distinguishes every signed resonance direction"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("orientationLaw"), Open, F.Id("delta"), Comma, Sp, F.Id("read"), Open, F.Id("delta"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For irrational Δ the two fundamental readings cannot vanish together. Hence the first positive index with a nonzero pair equals q. At 2q the two real readings determine the two components of a vector with angle 2θ and length log(p) divided by p to the power A. Equality of this length identifies the prime p and positive exponent A. The known double angle determines which fundamental reading distinguishes the two possible signed phases. Use the first origin unless the doubled vector points along the negative real axis, in which case use the second.")),
                    Paragraph(Text("The retained report contains q, the two readings at 2q and the selected reading at q. Equality of reports is equivalent to equality of q, p, A, cos θ and sin θ. Every earlier positive paired coefficient is zero. Testing the paired coefficients for exact equality to zero locates q after q positive indices. The primitive spacing q ranges over all positive integers, so the family has no common finite scan limit. An application to samples of zeta zeros would also need to establish that the samples yield these coefficients in the common normalization. The present classification uses the exact single-prime model directly. The two reported doubled-order entries equal the actual pair at 2q, and the reported fundamental entry equals the channel selected from the pair at q by the doubled-order data. At rational Δ some spacing makes the two views have the same orientation. There the phases π/2 and −π/2 produce identical pairs at every absolute order while having opposite signed sine coordinates."))),
                DescribeRole.Theorem))));
}
