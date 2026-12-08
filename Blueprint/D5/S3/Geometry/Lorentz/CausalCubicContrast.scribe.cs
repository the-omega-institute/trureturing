using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class CausalCubicContrastDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Additive responses to earlier slots cancel in a three-slot product contrast with matching proper marginals.",
        H("Causal tails in a cubic contrast"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cubic-contrast-with-causal-tails"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/CausalCubicContrast.cubic_contrast"),
                H("Three-slot contrast and diagonal gains"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A linear contrast vanishes on each function of any two of the three inputs. Each readout has constant gain on its own slot. The first also has a constant offset. The second can add any function of the first input and the third can add any function of the first two inputs.")),
                    Paragraph(Text("Expanding the product gives the product of the three gains times the original three-input product. The remaining three terms respectively depend on the first and second, first and third, and second and third inputs. Thus they all vanish after applying the contrast. The experiment obtains the matching marginals by tracing the rotor after three angular measurements. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/2004"))),
                DescribeRole.Theorem)), []));
}
