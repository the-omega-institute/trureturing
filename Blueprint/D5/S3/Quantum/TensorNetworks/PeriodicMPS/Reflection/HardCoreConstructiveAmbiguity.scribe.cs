using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection;

internal sealed class HardCoreConstructiveAmbiguityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreConstructiveAmbiguity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A five-parameter family of equal adjacent marginals",
        H("A five-parameter family of equal adjacent marginals"),
        Blocks(
            Describe.Lean(DescribeId.Create("hardcoreconstructiveambiguity-exists-five-parameter-actual-collisions"),
                DeclarationHandle.Create(Module + ".exists_five_parameter_actual_collisions"),
                H("A five-parameter family of equal adjacent marginals"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix the three odd readouts at zero and parameterize four even readouts and one nonzero signed imaginary coordinate. Conjugation gives distinct actual states with the same adjacent density, and the full-state decoder recovers the signed coordinate."))),
                DescribeRole.Theorem))));
}
