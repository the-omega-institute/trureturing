using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class SingletSupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/SingletSupport";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The twenty weight-three coordinates can be reconstructed from five selected coordinates and fifteen Walsh coordinates outside weight three. The rational matrix identity forces the latter contributions to vanish.",
        H("Weight-three support reconstruction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-singletsupport-singlet-span"),
                DeclarationHandle.Create(Module + ".singlet_span"),
                H("Singlet span"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every complex six-qubit amplitude v supported on weight three whose Walsh transform also has weight-three support, there exists a complex five-vector z with Vz=v."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-singletsupport-target-support"),
                DeclarationHandle.Create(Module + ".target_support"),
                H("Target support"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every labelled word of weight different from three the unnormalized target amplitude vanishes."))),
                DescribeRole.Theorem)),
        []));
}
