using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class CoefficientPositivityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/CoefficientPositivity";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A scalar lowering either cancels or is the value of a bounded partition of size one less. The last positive row provides a strictly positive summand in the recurrence. The empty weight evaluates to one.", H("CoefficientPositivity"), Blocks(
            Paragraph(Text("A scalar lowering either cancels or is the value of a bounded partition of size one less. The last positive row provides a strictly positive summand in the recurrence. The empty weight evaluates to one.")),
            Describe.Lean(DescribeId.Create("coefficientpositivity-sourcecoefficient-pos"),
                DeclarationHandle.Create(Module + ".sourceCoefficient_pos"), H("sourceCoefficient_pos"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sourceCoefficient_pos (m : Multiplicities k) : 0 < sourceCoefficient m"))), DescribeRole.Theorem)), []));
}
