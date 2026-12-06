using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Clock;

internal sealed class CyclicPhaseCorrelationBodyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which cyclic four-path correlation matrices arise from a finite law of ordinary unit phases?",
        H("Finite phase realization of the full cyclic correlation matrix"),
        Blocks(
            Node("synthesis", "synthesis", "Path amplitudes from the four port coefficients",
                "The first coordinate is the quiet path. The remaining three Fourier columns are 1, ωʲ and ω⁻ʲ with ω=(−1+i√3)/2. The inverse rows carry the factor one third."),
            Node("physical", "physical", "Transform both indices",
                "The port covariance A gives the actual path covariance S A S†. The kernel checks both inverse identities and the image of a coherent rank-one matrix."),
            Node("law", "Toroidal", "Probability law of physical unit phases",
                "A finite set of shots has nonnegative weights summing to one. Each shot has a unit complex amplitude at each of the four paths. Their weighted rank-one matrices must agree with the full target."),
            Node("endpoint", "endpoint", "Measured cyclic endpoint",
                "The quiet diagonal is one. The outer block has entries P+Uωⁱ⁻ʲ+Vωʲ⁻ⁱ. All outer-to-quiet coherences equal the same complex h; the reverse entries are conjugates."),
            Describe.Lean(DescribeId.Create("classification"), DeclarationHandle.Create(Module+"classification"),
                H("Necessary and sufficient population and coherence inequalities"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Quantum/omega2026thermalfourpath")),
                Blocks(
                    Paragraph(Text("The matrix has a finite phase realization exactly if P,U,V are nonnegative, P+U+V=1, |h|²≤P and |h|≤P+√(UV). Both implications include zero populations and equality. The last condition can be tested with calibrated interference intensities.")),
                    Paragraph(Text("For any physical phase law the port populations are averages of squared magnitudes. The unit-coefficient cofactor gives |m|≤|m|²+|s||t|. Weighted Cauchy–Schwarz gives both coherence bounds. The unit physical diagonal forces the three populations to sum to one.")),
                    Paragraph(Text("After calibrating the phase of h, write H=|h|. If H≤P, mix the three Fourier characters and choose the relative sign of the quiet branch. If P<H, set x=(H−P)/(1−H), k=(1−H)/(1−x). Their ranges are 0≤x<1 and 0≤k≤1. Use the constant configuration with weight 1−k. The rest uses cyclic rotations of the three-phase pattern with real Fourier coefficients x,s,t where s+t=1−x and st=−x(1−x). The three rotations cancel all off-sector entries.")),
                    Paragraph(Text("At fixed P and H the two dark intensities of this construction add to U+V and have product (H−P)². The assumed bound places U between these intensities. Mixing the pattern and its reflection gives both prescribed values exactly. Rotating only the quiet path restores the complex h. The classified object is the cyclic slice with a common reference coherence; arbitrary four-path correlation matrices have additional observable parameters."))), DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module+name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(body))), DescribeRole.Definition);
}
