using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class SignatureCompressionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/SignatureCompression";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compressing all unused depths.",
        H("Compressing all unused depths"),
        Blocks(
            Describe.Lean(DescribeId.Create("indep-num-congr"), DeclarationHandle.Create(Module + ".indepNum_congr"),
                H("Indepnum congr"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An equivalence of finite vertex types preserving and reflecting adjacency preserves the independence number."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("compressed-acceptance"), DeclarationHandle.Create(Module + ".compressed_acceptance"),
                H("Compressed acceptance"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive bases and signatures contained below the specified heights, multiplying the graph's independence number by k gives the graph order exactly when the same equation holds after replacing all used depths by their ranks. At each deletion the two sides scale by the same positive base."))), DescribeRole.Theorem))));
}
