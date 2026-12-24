using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CarlemanFourierDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CarlemanFourier";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026fixedspacing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Fourier transform of the logarithmic Gram kernel",
        H("The Fourier transform of the logarithmic Gram kernel"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("continuous-kernel-fourier"),
                DeclarationHandle.Create(Owner + ".continuousKernel_fourier"),
                H("The Hankel kernel has the squared Carleman multiplier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The logarithmic change of variables identifies the continuous "
                    + "Hankel kernel with the self-convolution of the even Carleman density. "
                    + "The substitution from the real line into the beta integral gives the density's "
                    + "Fourier transform. The convolution theorem squares it at angular frequency ξ."))),
                DescribeRole.Theorem))));
}
