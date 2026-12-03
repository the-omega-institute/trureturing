using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class ComplexDistancesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/ComplexDistances";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Taking real and imaginary parts of the nine squared moduli forces the same five coefficients up to a unit complex phase.",
        H("Complex cross-distance reconstruction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-complexdistances-complex-distances"),
                DeclarationHandle.Create(Module + ".complex_distances"),
                H("Complex distances"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The norms of b, c, e are 16, 9, 25 in squared units. The three squared distances from a are 49, 36, 64 and from d are 16, 25, 9. The complex amplitude coefficients are 3, -4, -3, -8, -5 times one unit scalar."))),
                DescribeRole.Theorem)),
        []));
}
