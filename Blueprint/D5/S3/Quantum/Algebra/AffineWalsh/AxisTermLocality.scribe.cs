using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AxisTermLocalityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed composition, XOR and halfword exchange preserve all three axis relations.",
        H("Preservation of individual axes by affine words"),
        Blocks(
            Paragraph(Text("An axis reads both the scale digit and shift digit of a word in that position. The allowed fixed terms use variables, arbitrary fixed constants, composition, packed XOR and halfword exchange.")),
            Describe.Lean(
                DescribeId.Create("eval-axis-congr"),
                DeclarationHandle.Create($"{Module}.eval_axis_congr"),
                H("Agreement on an axis survives evaluation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every term and every axis, if two assignments agree on both digits of that axis for every variable, their outputs agree on those two digits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exchange-not-represented"),
                DeclarationHandle.Create($"{Module}.exchange_not_represented"),
                H("Exchanging two axes escapes the fixed language"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The fixed exchange of axes zero and one in both halves distinguishes inputs coded 0 and 4 on axis zero. These inputs agree on axis zero before exchange. No one-variable term in the original language performs this exchange."))),
                DescribeRole.Theorem))));
}
