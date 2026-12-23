using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class FixedTracesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FixedTraces.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed points and blocks of a seven-group.",
        H("Fixed incidence structure"),
        Blocks(
            Describe.Lean(DescribeId.Create("fixed-traces"),
                DeclarationHandle.Create(Prefix + "fixed_traces"),
                H("A fixed trace of size seven"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A stable set and its fixed part have congruent sizes modulo seven. Hence the common neighbors of two fixed objects are both fixed. A fixed object has four or eleven fixed neighbors. Eleven would force every object on its own side to be fixed. Counting incidences with the other fixed objects gives twice their number equal to four times three. Duality gives seven on each side if either fixed set is nonempty."))),
                DescribeRole.Theorem)),
        []));
}
