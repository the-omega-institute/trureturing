using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class DeepChoiceDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/StatisticalMechanics/CellularAutomata/DeepChoice";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The choice rule compares shell and environment parity before reading the internal layers.",
        H("Exact bit sensitivity of the parity choice rule"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("balanced-bit-flip"),
                DeclarationHandle.Create(Gid + ".balanced_bit_flip"),
                H("Any single internal bit flips the balanced output"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The XOR of the layers changes by the same single-bit mask, which reverses its parity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unbalanced-independence"),
                DeclarationHandle.Create(Gid + ".unbalanced_independence"),
                H("The unbalanced output is independent of the internal layers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When shell and environment parity differ, the rule selects the shell parity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("every-positive-depth-boundary-sensitivity"),
                DeclarationHandle.Create(Gid + ".every_positive_depth_boundary_sensitivity"),
                H("Every shell and environment bit has a sensitivity witness at positive depth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The one-layer witnesses extend to any larger depth by inserting layers of zeros."))),
                DescribeRole.Theorem))));
}
