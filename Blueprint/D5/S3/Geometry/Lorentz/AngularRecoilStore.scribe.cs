using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class AngularRecoilStoreDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An axial charge transfer changes the quadratic rotor energy supplied by a store.",
        H("Joint angular and energy recoil of a rotor"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("matching-angular-recoil"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/AngularRecoilStore.matching_recoil_iff"),
                H("Matching final rotor and store labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each path, subtract the emitted charge from the incoming rotor charge. Add the incoming rotor energy and subtract the outgoing rotor energy from the store. Equality of the two final pairs is equivalent to two equations. The difference of the initial rotor charges equals the difference of the emitted charges. The increase of the second initial store label over the first equals that charge difference times the sum of the initial rotor charges.")),
                    Paragraph(Text("For equal initial store labels and outgoing charges one and minus one, the matching inputs have rotor charges one and minus one. Different initial store labels can also put the two inputs in the same total-energy eigenspace. The experiment applies this criterion when tracing over both registers. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1958"))),
                DescribeRole.Theorem)), []));
}
