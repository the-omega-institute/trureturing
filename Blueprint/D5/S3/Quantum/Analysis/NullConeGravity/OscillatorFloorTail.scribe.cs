using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class OscillatorFloorTailDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite pairing-square budget controls the first absolute moment and positive tail of a centered law.",
        H("Oscillator floor deficit and centered concentration"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("oscillator-floor-tail"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/OscillatorFloorTail.oscillator_floor_tail"),
                H("Finite deficit and shifted Markov bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On a finite band let d_i≥d_min>0 and |b_i|≤d_i. The sum S of d_i−√(d_i²−b_i²) equals the sum of b_i²/(d_i+√(d_i²−b_i²)). Each radicand is nonnegative. The denominator bound gives 0≤S≤(Σ b_i²)/d_min.")),
                    Paragraph(Text("For an integrable probability law of a real X with mean zero and X≥−S almost everywhere, the pointwise bound |X|≤X+2S gives E|X|≤2S. The nonnegative shift X+S has mean S. Markov's inequality gives (ε+S) P(X≥ε)≤S for ε>0.")),
                    Paragraph(Text("The moving radiation-window example supplies the lower spectral bound from explicit oscillator diagonalization. It uses the finite deficit estimate and the shifted Markov bound to establish weak concentration while the variance has a positive limit. [Joint radiation window limits](https://github.com/the-omega-institute/trureturing-experiments/issues/3045)"))),
                DescribeRole.Theorem)
        ), []));
}
