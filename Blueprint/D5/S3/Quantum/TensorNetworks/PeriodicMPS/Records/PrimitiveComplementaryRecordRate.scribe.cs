using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Records;

internal sealed class PrimitiveComplementaryRecordRateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Records/PrimitiveComplementaryRecordRate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact rate for a complementary record of a hidden label",
        H("The exact rate for a complementary record of a hidden label"),
        Blocks(
            Describe.Lean(DescribeId.Create("primitivecomplementaryrecordrate-collision-complementary-record-rate"),
                DeclarationHandle.Create(Module + ".collision_complementary_record_rate"),
                H("The exact rate for a complementary record of a hidden label"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Geometry/critchmorton2014mps")),
                Blocks(Paragraph(Text("For the two primitive periodic trace states with identical adjacent marginals, observing the complementary qubits gives an explicit support projection decoder. Both its equiprobable error and the infimum error over all binary effects have the same nth-root limit ((3+√41)/10)² with n the total ring length. The upper bound uses the mixed transfer and the lower bound uses the full-state overlap. The result concerns finite states and effects."))),
                DescribeRole.Theorem))));
}
