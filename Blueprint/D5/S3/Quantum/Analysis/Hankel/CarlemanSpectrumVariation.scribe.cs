using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CarlemanSpectrumVariationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026uniformwidth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Variation of the squared Carleman multiplier",
        H("Variation of the squared Carleman multiplier"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("carleman-spectrum-variation"),
                DeclarationHandle.Create(Owner + ".carlemanSpectrum_variation"),
                H("The squared Carleman multiplier has variation at most one half"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The reviewed phase quadrature computes the integral of the "
                        + "absolute derivative as one half. Evenness, monotonicity on either "
                        + "side of zero, and decay determine the whole-line variation.")),
                    Paragraph(Text("The theorem derives that exact variation from the two "
                        + "half-lines and bounds the variation on any set by restriction."))),
                DescribeRole.Theorem))));
}
