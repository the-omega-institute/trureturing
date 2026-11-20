using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks;

internal sealed class PeriodicMPSAntiunitaryFiberDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPSAntiunitaryFiber";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual periodic reflections at zero chirality",
        H("Actual periodic reflections at zero chirality"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodicmpsantiunitaryfiber-actual-reflection-fiber-of-det-zero"),
                DeclarationHandle.Create(Module + ".actual_reflection_fiber_of_det_zero"),
                H("Actual periodic reflections at zero chirality"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the Krylov determinant vanishes, a collective antiunitary reflection of the actual core produces a ray in the same adjacent marginal fiber. The theorem identifies the fixed-ray alternative and preserves length-two spanning."))),
                DescribeRole.Theorem))));
}
