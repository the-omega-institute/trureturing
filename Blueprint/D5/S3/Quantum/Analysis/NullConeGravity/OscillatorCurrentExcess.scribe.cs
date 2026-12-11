using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class OscillatorCurrentExcessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The squared oscillator pairing coefficient equals the product of two oriented energy squares.",
        H("Oscillator current and instantaneous energy excess"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("oscillator-current-excess"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/OscillatorCurrentExcess.oscillator_current_excess"),
                H("Pairing factorization and sharp oriented equality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let z=a+ib be the position and v=x+iy the velocity. Set the signed current j=−2 Im(conj(z)v)=2(bx−ay), the energy coefficient G=|v|²+w²|z|² and the pair coefficient F=v²+w²z². All variables are represented by real coordinates. For every real frequency w, the theorem proves G−wj=|v+iwz|², G+wj=|v−iwz|² and |F|²=(G−wj)(G+wj)=G²−w²j².")),
                    Paragraph(Text("For w>0 and j>0, G≥wj and the excess vanishes exactly when v=−iwz. The same equality holds exactly when F vanishes. At equality 2w|z|²=j, which fixes the size of each quadrature at the supplied current and frequency.")),
                    Paragraph(Text("The charged anisotropic stress cutoff uses unit current, so the single-mode pairing factor in the variance is G²−w². The moment calculation, uniform mode estimates and cutoff passage are established in the experiment. [Charged anisotropic stress cutoff](https://github.com/the-omega-institute/trureturing-experiments/pull/2999)"))),
                DescribeRole.Theorem)
        ), []));
}
